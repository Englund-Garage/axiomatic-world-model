import QITFoundation.R50.Wilde.Ch21.DephasingChannel
import QITFoundation.R50.Wilde.Ch20.Theorem20_4_1
import QITFoundation.R50.Wilde.Core.ChannelDilationUnitary
import QITFoundation.R50.Wilde.Core.ComplementFromAppendVec
import QITFoundation.R50.Wilde.Applications.DephasingDilationTools
import ToMathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Concrete.Pauli
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic

/-! Concrete environment vectors and dilation for qubit dephasing.
Ported from the Apache-2.0 formalization of Wilde's text by the same author. -/
namespace Wilde.Applications
open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct

noncomputable def dephasingEnvVec (p : ℝ) (i : Fin 2) : qubit.space :=
  (Real.sqrt (1 - p / 2) : ℂ) • (qubitBasis 0).vec +
    ((Real.sqrt (p / 2) : ℂ) * (-1 : ℂ) ^ (i : ℕ)) • (qubitBasis 1).vec

theorem dephasingEnvVec_norm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 2) :
    ‖dephasingEnvVec p i‖ = 1 := by
  have hc : 0 ≤ 1 - p / 2 := by linarith
  have hs : 0 ≤ p / 2 := by linarith
  rw [@norm_eq_sqrt_re_inner ℂ]
  have hi : inner ℂ (dephasingEnvVec p i) (dephasingEnvVec p i) = 1 := by
    fin_cases i <;>
      simp only [dephasingEnvVec, pow_zero, pow_one,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        qubitBasis_inner_qubitBasis, reduceIte, Complex.conj_ofReal, map_mul,
        map_neg, map_one] <;>
      simp only [mul_one, mul_neg, neg_mul] <;>
      simp only [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        ite_false, mul_zero, add_zero, zero_add] <;> norm_cast <;> nlinarith [Real.sq_sqrt hc, Real.sq_sqrt hs]
  rw [hi]
  norm_num

theorem qubitDephasingChannel_diagonal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : State qubit) (i : Fin 2) :
    inner ℂ (qubitBasis i).vec
      ((Wilde.Ch21.qubitDephasingChannel p hp0 hp1 ρ).op (qubitBasis i).vec) =
    inner ℂ (qubitBasis i).vec (ρ.op (qubitBasis i).vec) := by
  have hz : adjoint pauliZGate.op = pauliZGate.op := by
    exact (Matrix.toEuclideanCLM_conjTranspose_eq_adjoint Concrete.pauliZ).symm.trans
      (congrArg (fun m => Matrix.toEuclideanCLM (𝕜 := ℂ) m) Concrete.pauliZ_isHermitian.eq)
  rw [Wilde.Ch21.qubitDephasingChannel_op, add_apply, smul_apply, smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right, Evolution.evolve_op,
    comp_apply, comp_apply, hz, pauliZGate_op_apply_qubitBasis, map_smul]
  rw [← adjoint_inner_left pauliZGate.op, hz, pauliZGate_op_apply_qubitBasis,
    inner_smul_left, inner_smul_right]
  fin_cases i <;> simp <;> ring

/-- The concrete Kraus family realizes the state-map channel. -/
theorem qubitDephasingChannel_krausSum (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : State qubit) :
    (Wilde.Ch21.qubitDephasingChannel p hp0 hp1 ρ).op =
      krausSumₗ (Wilde.Ch21.dephKraus p) ρ.op := by
  have hc : Real.sqrt (1 - p / 2) * Real.sqrt (1 - p / 2) = 1 - p / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs : Real.sqrt (p / 2) * Real.sqrt (p / 2) = p / 2 :=
    Real.mul_self_sqrt (by linarith)
  rw [Wilde.Ch21.qubitDephasingChannel_op, krausSumₗ_apply, Fin.sum_univ_two]
  simp only [Wilde.Ch21.dephKraus, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_smulₛₗ, Complex.conj_ofReal, smul_comp, comp_smul,
    smul_smul, ← Complex.ofReal_mul, hc, hs, ContinuousLinearMap.one_def,
    id_comp, comp_id, adjoint_id]
  rfl

/-- Dephasing is degradable in the Ch13 sense, via one common unitary dilation. -/
theorem qubitDephasingChannel_isDegradable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Wilde.Ch13.IsDegradable (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) := by
  classical
  let b : OrthonormalBasis (Fin 2) ℂ qubit.space := EuclideanSpace.basisFun (Fin 2) ℂ
  have hb : ∀ i, b i = (qubitBasis i).vec := by
    intro i
    exact EuclideanSpace.basisFun_apply (Fin 2) ℂ i
  let a : Fin 2 → Fin 2 → ℂ := fun k i =>
    ![(Real.sqrt (1 - p / 2) : ℂ), (Real.sqrt (p / 2) : ℂ) * (-1 : ℂ) ^ (i : ℕ)] k
  have hA : ∀ k i, Wilde.Ch21.dephKraus p k (b i) = a k i • b i := by
    intro k i
    fin_cases k
    · change ((Real.sqrt (1 - p / 2) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space)) (b i) =
        (Real.sqrt (1 - p / 2) : ℂ) • b i
      simp only [smul_apply, one_apply_eq_self]
    · change ((Real.sqrt (p / 2) : ℂ) • pauliZGate.op) (b i) =
        ((Real.sqrt (p / 2) : ℂ) * (-1 : ℂ) ^ (i : ℕ)) • b i
      rw [smul_apply, hb, pauliZGate_op_apply_qubitBasis, smul_smul]
  have hxi : ∀ i, (∑ k, a k i • b k) = dephasingEnvVec p i := by
    intro i
    simp [Fin.sum_univ_two, a, hb, dephasingEnvVec]
  let V := Wilde.Core.stinespringIsometryOf b (Wilde.Ch21.dephKraus p)
  have hV : adjoint V ∘L V = 1 :=
    Wilde.Core.adjoint_stinespringIsometryOf_comp_self b
      (Wilde.Ch21.dephKraus_completeness p hp0 hp1)
  obtain ⟨U, hU⟩ := Wilde.Core.exists_evolution_comp_appendVec (qubitBasis 0) V hV
  let N := Wilde.Ch21.qubitDephasingChannel p hp0 hp1
  let Nc : State qubit → State qubit := fun ρ => (U.evolve (ρ ⊗ (qubitBasis 0).toState)).reducedRight
  have hsys : ∀ ρ : State qubit, (N ρ).op =
      Wilde.Core.partialTraceRightQ b (V ∘L ρ.op ∘L adjoint V) := by
    intro ρ
    rw [Wilde.Core.partialTraceRightQ_stinespringIsometryOf_conj]
    exact qubitDephasingChannel_krausSum p hp0 hp1 ρ
  have hc : Wilde.Core.IsComplementary N Nc :=
    ⟨U, qubitBasis 0, fun ρ => Wilde.Core.dilatedChannel_of_comp_appendVec b _ hU N hsys ρ,
      fun _ => rfl⟩
  have H : Wilde.Ch20.HadamardPresentation N Nc := {
    idx := Fin 2
    b := b
    ξ := dephasingEnvVec p
    ζ := fun i => (qubitBasis i).vec
    unit := dephasingEnvVec_norm p hp0 hp1
    hNc := by
      intro ρ
      rw [Wilde.Core.reducedRight_evolve_of_comp_appendVec b (qubitBasis 0) hU ρ]
      rw [partialTraceLeftQ_stinespringIsometryOf_conj_of_diagonal b b
        (Wilde.Ch21.dephKraus p) a hA]
      simp_rw [hxi]
      simp only [hb]
    hdiag := by
      intro ρ i
      simpa only [hb] using qubitDephasingChannel_diagonal p hp0 hp1 ρ i
  }
  exact H.isDegradable hc

end Wilde.Applications
