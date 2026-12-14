import Mathlib.LinearAlgebra.Multilinear.Basic
import AxQM.Postulates.PiTensor
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.PiTensorProduct.InnerProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumReverse
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.PiTensorProduct
import ToMathlib.Analysis.InnerProductSpace.PiTensorProductMap
import QITFoundation.R50.Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Mathlib.DensityOperator

/-! # The n-use channel `E^{⊗n}`, constructed

Ported from the Wilde formalization `Wilde/Core/Coding/TensorPower.lean` (Apache-2.0); Wilde, *Quantum Information
Theory*, §4.6.3 and Part V (memoryless n-use channels), N&C Theorem 8.1 and Eq. (8.33).

Every `IsChannel` is Kraus-presented (`exists_kraus_of_isChannel`: the operator-sum theorem
`SatisfiesOperationAxioms.isOperatorSum` plus the trace-preservation sharpening
`sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq`). Given a complete Kraus family `A : κ → S →L S`, the
n-use channel has one Kraus operator per choice function `k : Fin n → κ`, namely `⨂ᵢ A (k i)`
(`krausPow`). Completeness transfers because the tensor map distributes a per-slot sum into a sum over
choice functions (`mapCLM_sum_pi`), so `Σ_k (⨂ᵢ A(kᵢ))† (⨂ᵢ A(kᵢ)) = ⨂ᵢ (Σ_a A_a† A_a) = ⨂ᵢ 1 = 1`.

Adaptation to ax-foundations: `S ^⊗ₛ n` lives on the Hilbert synonym
`PiTensorProduct.HilbertTensor ℂ (fun _ : Fin n => S.space)`, so `mapCLM` here is
`PiTensorProduct.mapCLM` of `QITFoundation.Mathlib.PiTensorProduct.InnerProduct` (with `mapCLM_tprod`,
`mapCLM_comp`, `adjoint_mapCLM`), and pure-tensor extensionality is `HilbertTensor.induction_on`.
Mathlib names were checked against the pinned upstream source (ctx7-exempt: the lane forbids network).
-/

namespace Wilde.Core.Coding

open AxQM PiTensorProduct ContinuousLinearMap
open scoped TensorProduct

noncomputable section

section Map

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
  {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)]
    [∀ i, FiniteDimensional ℂ (E' i)]

omit [∀ i, FiniteDimensional ℂ (E' i)] in
/-- **The n-ary tensor map distributes a per-slot sum into a sum over choice functions**:
`Σ_{k : ι → κ} ⨂ᵢ B i (k i) = ⨂ᵢ (Σ_a B i a)`. Multilinearity of `tprod` (`MultilinearMap.map_sum`),
written as an expansion; it carries the Kraus completeness relation from one use to `n`. -/
theorem mapCLM_sum_pi (B : ∀ i, κ → (E i →L[ℂ] E' i)) :
    ∑ k : ι → κ, mapCLM (fun i => B i (k i)) = mapCLM (fun i => ∑ a, B i a) := by
  refine ext_tprod fun x => ?_
  simp only [sum_apply, mapCLM_tprod]
  exact ((MultilinearMap.map_sum (PiTensorProduct.tprod ℂ) fun i a => B i a (x i))).symm

end Map

/-- **Original-statement form of `mapCLM_sum_pi`** (R50 fidelity, FIDELITY-REVIEW.md): the same distribution
law for the continuous upgrade of `PiTensorProduct.map` on the algebraic tensor product (the original
`PiTensorProduct.mapCLM`, unfolded), with no finite-dimensionality assumption on the codomain factors.
Proof: multilinearity of `PiTensorProduct.mapMultilinear` (`MultilinearMap.map_sum`). -/
theorem mapCLM_sum_pi_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)]
    {E' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)]
    (B : ∀ i, κ → (E i →L[ℂ] E' i)) :
    ∑ k : ι → κ, LinearMap.toContinuousLinearMap
        (PiTensorProduct.map fun i => (B i (k i)).toLinearMap) =
      LinearMap.toContinuousLinearMap
        (PiTensorProduct.map fun i => (∑ a, B i a).toLinearMap) := by
  rw [← _root_.map_sum]
  congr 1
  have h := (PiTensorProduct.mapMultilinear ℂ (fun i => E i) (fun i => E' i)).map_sum
    (fun i a => (B i a).toLinearMap)
  simp only [PiTensorProduct.mapMultilinear_apply] at h
  rw [← h]
  congr 1; funext i; simp

namespace R50Aux

/-- The tensor map of identities is the identity of the Hilbert tensor product. -/
theorem mapCLM_one {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] :
    mapCLM (fun i => (1 : E i →L[ℂ] E i)) = 1 :=
  mapCLM_id

/-- Completeness of the n-fold family, on the Hilbert tensor product itself. -/
theorem sum_adjoint_mapCLM_comp_mapCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    [Fintype κ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : κ → H →L[ℂ] H) (hA : ∑ a, adjoint (A a) ∘L A a = 1) :
    ∑ k : ι → κ, adjoint (mapCLM fun i : ι => A (k i)) ∘L (mapCLM fun i : ι => A (k i)) = 1 := by
  have hstep : ∀ k : ι → κ, adjoint (mapCLM fun i : ι => A (k i)) ∘L (mapCLM fun i : ι => A (k i))
      = mapCLM (fun i : ι => adjoint (A (k i)) ∘L A (k i)) := by
    intro k
    rw [adjoint_mapCLM, mapCLM_comp]
  rw [Finset.sum_congr rfl fun k _ => hstep k,
    mapCLM_sum_pi (fun _ : ι => fun a => adjoint (A a) ∘L A a), hA]
  exact mapCLM_one

end R50Aux

variable {S : QSystem}

namespace R50Aux

/-- A complete Kraus family maps density operators to density operators. -/
theorem isDensityOp_krausSumₗ {κ : Type*} [Fintype κ] (A : κ → S.space →L[ℂ] S.space)
    (hA : ∑ a, adjoint (A a) ∘L A a = 1) {ρ : S.space →L[ℂ] S.space} (hρ : ρ.IsDensityOp) :
    (krausSumₗ A ρ).IsDensityOp where
  left := krausSumₗ_isPositive A hρ.isPositive
  right := by
    rw [trace_krausSumₗ, hA, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact hρ.trace_eq_one

end R50Aux

/-- The Kraus index type the operator-sum theorem produces: at most `d²` operation elements. -/
abbrev krausIdx (S : QSystem) : Type := Fin (Module.finrank ℂ (S.space ⊗[ℂ] S.space))

/-- **Every quantum channel is Kraus-presented** with the completeness relation `Σᵢ Aᵢ† Aᵢ = 1`
(N&C Theorem 8.1 via the Choi construction, sharpened by trace preservation, N&C Eq. (8.33)). Trace
preservation also gives trace non-increase, which is what the operator-sum theorem needs. -/
theorem exists_kraus_of_isChannel {E : State S → State S} (h : IsChannel E) :
    ∃ A : krausIdx S → S.space →L[ℂ] S.space,
      (∑ i, adjoint (A i) ∘L A i = 1) ∧ ∀ ρ : State S, (E ρ).op = krausSumₗ A ρ.op := by
  obtain ⟨Φ, hCP, hTP, hEq⟩ := h
  have hTNI : ContinuousLinearMap.IsTraceNonIncreasing Φ := by intro ρ _; rw [hTP ρ]
  obtain ⟨A, hA1, _⟩ := ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hCP, hTNI⟩
  refine ⟨A, ?_, ?_⟩
  · exact ContinuousLinearMap.sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq A
      (fun ρ => by rw [← hA1]; exact hTP ρ)
  · intro ρ; rw [hEq ρ, hA1]

/-- **The n-fold Kraus family**: one operation element per choice function `k : Fin n → κ`, namely
`⨂ᵢ A (k i)`, on `S ^⊗ₛ n = ⨂ₛ _ : Fin n, S`. -/
def krausPow {κ : Type*} (A : κ → S.space →L[ℂ] S.space) (n : ℕ)
    (k : Fin n → κ) : (S ^⊗ₛ n).space →L[ℂ] (S ^⊗ₛ n).space :=
  mapCLM fun i => A (k i)

/-- **The n-fold family is complete when the single-use family is**:
`Σ_k (⨂ᵢ A(kᵢ))† (⨂ᵢ A(kᵢ)) = ⨂ᵢ (Σ_a A_a† A_a) = ⨂ᵢ 1 = 1`. -/
theorem krausPow_complete {κ : Type*} [Fintype κ] (A : κ → S.space →L[ℂ] S.space)
    (hA : ∑ a, adjoint (A a) ∘L A a = 1) (n : ℕ) :
    ∑ k : Fin n → κ, adjoint (krausPow A n k) ∘L krausPow A n k = 1 := by
  unfold krausPow
  exact R50Aux.sum_adjoint_mapCLM_comp_mapCLM A hA

/-- The state map of a complete Kraus family, `ρ ↦ Σₐ Aₐ ρ Aₐ†`. -/
def krausState {κ : Type*} [Fintype κ] (A : κ → S.space →L[ℂ] S.space)
    (hA : ∑ a, adjoint (A a) ∘L A a = 1) (ρ : State S) : State S where
  op := krausSumₗ A ρ.op
  isDensity := R50Aux.isDensityOp_krausSumₗ A hA ρ.isDensity

/-- The state map of a complete Kraus family is a quantum channel. -/
theorem isChannel_krausState {κ : Type*} [Fintype κ] (A : κ → S.space →L[ℂ] S.space)
    (hA : ∑ a, adjoint (A a) ∘L A a = 1) : IsChannel (krausState A hA) :=
  isChannel_of_kraus A hA (fun _ => rfl)

/-- **The n-use channel `E^{⊗n}`**, defined only on channels: it takes the channel witness `hE`, so
non-channels are not silently assigned an n-use map. Since `IsChannel E` is a `Prop`, the value
depends on `E` alone. -/
def blockChannel (E : State S → State S) (hE : IsChannel E) (n : ℕ) :
    State (S ^⊗ₛ n) → State (S ^⊗ₛ n) :=
  krausState (krausPow (Classical.choose (exists_kraus_of_isChannel hE)) n)
    (krausPow_complete _ (Classical.choose_spec (exists_kraus_of_isChannel hE)).1 n)

/-- The unfolding lemma for `blockChannel`. -/
theorem blockChannel_eq_krausState {E : State S → State S} (h : IsChannel E) (n : ℕ) :
    blockChannel E h n
      = krausState (krausPow (Classical.choose (exists_kraus_of_isChannel h)) n)
          (krausPow_complete _ (Classical.choose_spec (exists_kraus_of_isChannel h)).1 n) :=
  rfl

/-- `E^{⊗n}` is a quantum channel. -/
theorem isChannel_blockChannel {E : State S → State S} (h : IsChannel E) (n : ℕ) :
    IsChannel (blockChannel E h n) := by
  rw [blockChannel_eq_krausState h]
  exact isChannel_krausState _ _

end

end Wilde.Core.Coding
