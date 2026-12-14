import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.QA.Concrete.AmplitudeDampingChannel
import AxQM.Concrete.QubitBasisOperators
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import AxQM.Concrete.AmplitudeDampingCircuit

-- ctx7-exempt: every Mathlib name used here was checked by grep against the pinned upstream source
-- in .lake/packages/mathlib (lane rule 6); lane rule 9 forbids network use (ctx7 is a network CLI).

/-!
# The circuit model of amplitude damping (Nielsen & Chuang Figure 8.13, Exercise 8.20)

The two-qubit circuit of N&C Figure 8.13 — a controlled-`R_y(θ)` from the system (left factor)
onto an environment (right factor) prepared in `|0⟩`, followed by a CNOT from the environment back
onto the system — models the amplitude-damping channel with `γ = sin²(θ/2)`.

* `qubitRotYGen b = |1⟩⟨0| - |0⟩⟨1|` and `qubitRotY b θ = cos(θ/2) I + sin(θ/2) G` (N&C §4.2);
* `ampDampCRy b θ = P₀ ⊗ I + P₁ ⊗ R_y(θ)`, `ampDampCNOT b = I ⊗ P₀ + X ⊗ P₁`, and the circuit
  unitary `ampDampCircuit b θ = CNOT ∘ CRy(θ)`, which is unitary
  (`adjoint_ampDampCircuit_comp_self`);
* the dilation `ampDampCircuitDilation b θ = U (· ⊗ |0⟩)`, its action
  `U (x ⊗ |0⟩) = ⟨0|x⟩ |00⟩ + cos(θ/2)⟨1|x⟩ |10⟩ + sin(θ/2)⟨1|x⟩ |01⟩`
  (`ampDampCircuit_apply_tmul_zero`), and the modelled channel
  `ampDampCircuitChannel b θ ρ = tr_env (V ρ V†)`;
* **Exercise 8.20**: `ampDampCircuitChannel b θ = ampDampChannel b (sin²(θ/2))` for `0 ≤ θ ≤ π`
  (`ampDampCircuit_reduced_eq_ampDampChannel`).

The unitarity proof is algebraic: the projector algebra `P₀² = P₀`, `P₁² = P₁`, `P₀P₁ = P₁P₀ = 0`,
`P₀ + P₁ = I` passes through `TensorProduct.map` (`TensorProduct.map_comp`,
`TensorProduct.adjoint_map`), together with `X² = I` and `R_y(θ)† R_y(θ) = I`. The channel identity
is the operator-sum form of the partial trace (`LinearMap.partialTraceRight_conj_eq_sum_krausOp`)
with the two operation elements `⟨k|U|0⟩` identified with `E₀`, `E₁` of the amplitude-damping
channel, using `√(1 - sin²(θ/2)) = cos(θ/2)` and `√(sin²(θ/2)) = sin(θ/2)` on `0 ≤ θ ≤ π`.
-/

open scoped TensorProduct InnerProductSpace

noncomputable section

namespace AxQM.Concrete

-- One binder block in the original order, so that every declaration carries its instance binders
-- in the the original's order (`[FiniteDimensional ℂ H] [CompleteSpace H]` before `b`); declarations
-- whose original signatures lack them `omit` them.
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] (b : OrthonormalBasis (Fin 2) ℂ H)

namespace R50Aux

/-! ### Basis actions of the single-qubit gates -/

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `X |0⟩ = |1⟩`. -/
theorem qubitFlip_apply_zero : qubitFlip b (b 0) = b 1 := by
  simp [qubitFlip, InnerProductSpace.rankOne_apply, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `X |1⟩ = |0⟩`. -/
theorem qubitFlip_apply_one : qubitFlip b (b 1) = b 0 := by
  simp [qubitFlip, InnerProductSpace.rankOne_apply, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `G |0⟩ = |1⟩`. -/
theorem qubitRotYGen_apply_zero : qubitRotYGen b (b 0) = b 1 := by
  simp [qubitRotYGen, InnerProductSpace.rankOne_apply, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `G |1⟩ = -|0⟩`. -/
theorem qubitRotYGen_apply_one : qubitRotYGen b (b 1) = -b 0 := by
  simp [qubitRotYGen, InnerProductSpace.rankOne_apply, b.inner_eq_ite]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `R_y(θ) |0⟩ = cos(θ/2) |0⟩ + sin(θ/2) |1⟩`. -/
theorem qubitRotY_apply_zero (θ : ℝ) :
    qubitRotY b θ (b 0) = (Real.cos (θ / 2) : ℂ) • b 0 + (Real.sin (θ / 2) : ℂ) • b 1 := by
  simp [qubitRotY]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `R_y(θ) |1⟩ = cos(θ/2) |1⟩ - sin(θ/2) |0⟩`. -/
theorem qubitRotY_apply_one (θ : ℝ) :
    qubitRotY b θ (b 1) = (Real.cos (θ / 2) : ℂ) • b 1 - (Real.sin (θ / 2) : ℂ) • b 0 := by
  simp [qubitRotY, qubitRotYGen_apply_one, sub_eq_add_neg]

/-! ### Single-qubit operator identities -/

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- Completeness of the computational basis: `P₀ + P₁ = I` (the `Fin 2`, bare-linear-map form of
`OrthonormalBasis.sum_rankOne_eq_id`). -/
theorem qubitProj_zero_add_one : qubitProj b 0 + qubitProj b 1 = LinearMap.id := by
  simpa [qubitProj, Fin.sum_univ_two] using
    congrArg ContinuousLinearMap.toLinearMap b.sum_rankOne_eq_id

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- Orthogonality of the computational projectors: `Pᵢ Pⱼ = δᵢⱼ Pᵢ`. -/
theorem qubitProj_comp_qubitProj (i j : Fin 2) :
    qubitProj b i ∘ₗ qubitProj b j = if i = j then qubitProj b i else 0 := by
  ext x
  by_cases h : i = j
  · subst h; simp [qubitProj_apply]
  · simp [qubitProj_apply, b.inner_eq_ite, h]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The bit flip is an involution: `X X = I`. -/
theorem qubitFlip_comp_qubitFlip : qubitFlip b ∘ₗ qubitFlip b = LinearMap.id := by
  refine b.toBasis.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)

set_option linter.unusedSectionVars false in
/-- The computational projectors are self-adjoint: `Pᵢ† = Pᵢ`. -/
theorem adjoint_qubitProj (i : Fin 2) : LinearMap.adjoint (qubitProj b i) = qubitProj b i := by
  refine LinearMap.IsSymmetric.adjoint_eq fun x y => ?_
  simp only [qubitProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

set_option linter.unusedSectionVars false in
/-- The bit flip is self-adjoint: `X† = X`. -/
theorem adjoint_qubitFlip : LinearMap.adjoint (qubitFlip b) = qubitFlip b := by
  refine LinearMap.IsSymmetric.adjoint_eq fun x y => ?_
  simp only [qubitFlip, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

set_option linter.unusedSectionVars false in
/-- `R_y(θ)` is unitary: `R_y(θ)† R_y(θ) = I`, tested against the basis on both sides
(`⟨j|R†R|i⟩ = ⟨R j|R i⟩`; the diagonal entries are `cos² + sin² = 1`, the off-diagonal ones
cancel). -/
theorem adjoint_qubitRotY_comp_self (θ : ℝ) :
    LinearMap.adjoint (qubitRotY b θ) ∘ₗ qubitRotY b θ = LinearMap.id := by
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
      + (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have h01 : ⟪b 0, b 1⟫_ℂ = 0 := b.inner_eq_zero (by decide)
  have h10 : ⟪b 1, b 0⟫_ℂ = 0 := b.inner_eq_zero (by decide)
  refine b.toBasis.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine InnerProductSpace.ext_inner_left_basis b.toBasis (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.adjoint_inner_right, qubitRotY_apply_zero, qubitRotY_apply_one, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      b.inner_eq_one, h01, h10, Complex.conj_ofReal, mul_zero, mul_one, add_zero, zero_add,
      sub_zero, zero_sub] <;>
    first | ring1 | linear_combination hcs

/-! ### The two gates are unitary -/

set_option linter.unusedSectionVars false in
/-- The CNOT is self-adjoint: `CNOT† = CNOT`. -/
theorem adjoint_ampDampCNOT : LinearMap.adjoint (ampDampCNOT b) = ampDampCNOT b := by
  simp only [ampDampCNOT, map_add, TensorProduct.adjoint_map, LinearMap.adjoint_id,
    adjoint_qubitProj, adjoint_qubitFlip]

set_option linter.unusedSectionVars false in
/-- The CNOT is unitary: `CNOT† CNOT = I` (it is a self-adjoint involution:
`(I ⊗ P₀ + X ⊗ P₁)² = I ⊗ P₀ + X² ⊗ P₁ = I ⊗ (P₀ + P₁)`). -/
theorem adjoint_ampDampCNOT_comp_self :
    LinearMap.adjoint (ampDampCNOT b) ∘ₗ ampDampCNOT b = LinearMap.id := by
  rw [adjoint_ampDampCNOT]
  simp only [ampDampCNOT, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
    LinearMap.id_comp, LinearMap.comp_id, qubitProj_comp_qubitProj, qubitFlip_comp_qubitFlip]
  simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one,
    TensorProduct.map_zero_right, add_zero, zero_add]
  rw [← TensorProduct.map_add_right, qubitProj_zero_add_one, TensorProduct.map_id]

set_option linter.unusedSectionVars false in
/-- The controlled rotation is unitary: `CRy(θ)† CRy(θ) = I`
(`= P₀ ⊗ I + P₁ ⊗ R_y(θ)† R_y(θ) = (P₀ + P₁) ⊗ I`). -/
theorem adjoint_ampDampCRy_comp_self (θ : ℝ) :
    LinearMap.adjoint (ampDampCRy b θ) ∘ₗ ampDampCRy b θ = LinearMap.id := by
  simp only [ampDampCRy, map_add, TensorProduct.adjoint_map, LinearMap.adjoint_id,
    adjoint_qubitProj, LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp,
    LinearMap.id_comp, qubitProj_comp_qubitProj, adjoint_qubitRotY_comp_self]
  simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one,
    TensorProduct.map_zero_left, add_zero, zero_add]
  rw [← TensorProduct.map_add_left, qubitProj_zero_add_one, TensorProduct.map_id]

end R50Aux

namespace R50Aux

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The controlled rotation on the product basis states with the environment in `|0⟩`:
`CRy |00⟩ = |00⟩` and `CRy |10⟩ = cos(θ/2) |10⟩ + sin(θ/2) |11⟩`. -/
theorem ampDampCRy_apply_basis_tmul_zero (θ : ℝ) :
    ampDampCRy b θ (b 0 ⊗ₜ[ℂ] b 0) = b 0 ⊗ₜ[ℂ] b 0 ∧
      ampDampCRy b θ (b 1 ⊗ₜ[ℂ] b 0)
        = (Real.cos (θ / 2) : ℂ) • (b 1 ⊗ₜ[ℂ] b 0) + (Real.sin (θ / 2) : ℂ) • (b 1 ⊗ₜ[ℂ] b 1) := by
  refine ⟨by simp [ampDampCRy, qubitProj_apply, b.inner_eq_ite,
        TensorProduct.tmul_add, TensorProduct.tmul_smul],
    by simp [ampDampCRy, qubitProj_apply, b.inner_eq_ite,
        TensorProduct.tmul_add, TensorProduct.tmul_smul]⟩

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The CNOT on the three product basis states the circuit reaches:
`CNOT |00⟩ = |00⟩`, `CNOT |10⟩ = |10⟩`, `CNOT |11⟩ = |01⟩`. -/
theorem ampDampCNOT_apply_basis :
    ampDampCNOT b (b 0 ⊗ₜ[ℂ] b 0) = b 0 ⊗ₜ[ℂ] b 0 ∧
      ampDampCNOT b (b 1 ⊗ₜ[ℂ] b 0) = b 1 ⊗ₜ[ℂ] b 0 ∧
      ampDampCNOT b (b 1 ⊗ₜ[ℂ] b 1) = b 0 ⊗ₜ[ℂ] b 1 := by
  refine ⟨by simp [ampDampCNOT, qubitProj_apply, b.inner_eq_ite],
    by simp [ampDampCNOT, qubitProj_apply, b.inner_eq_ite],
    by simp [ampDampCNOT, qubitProj_apply, b.inner_eq_ite]⟩

end R50Aux

namespace R50Aux

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- Contracting the environment factor of a product: `(I ⊗ ⟨k|)(y ⊗ z) = ⟨k|z⟩ y`. -/
theorem restrictRight_tmul (k : Fin 2) (y z : H) :
    LinearMap.restrictRight b k (y ⊗ₜ[ℂ] z) = (inner ℂ (b k) z) • y := by
  simp [LinearMap.restrictRight]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The first operation element of the circuit, `E₀ = ⟨0|U|0⟩ = diag(1, cos(θ/2))`, is the
amplitude-damping element `ampDampKrausZero` at `γ = sin²(θ/2)` for `0 ≤ θ ≤ π`
(`√(1 - sin²(θ/2)) = cos(θ/2)` since `cos(θ/2) ≥ 0` there). -/
theorem krausOp_ampDampCircuitDilation_zero (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    LinearMap.krausOp b (ampDampCircuitDilation b θ) 0
      = ampDampKrausZero b (Real.sin (θ / 2) ^ 2) := by
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hc : Real.sqrt (1 - Real.sin (θ / 2) ^ 2) = Real.cos (θ / 2) := by
    rw [← Real.cos_sq', Real.sqrt_sq hcos]
  ext x
  simp only [LinearMap.krausOp, ampDampCircuitDilation, LinearMap.comp_apply,
    LinearMap.embedRight_apply, ampDampCircuit_apply_tmul_zero, map_add, map_smul,
    restrictRight_tmul, b.inner_eq_ite, ampDampKrausZero, hc, LinearMap.add_apply,
    LinearMap.smul_apply, qubitProj_apply]
  simp only [Fin.isValue, ite_true, ite_false, zero_ne_one, one_smul, zero_smul]
  module

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The second operation element of the circuit, `E₁ = ⟨1|U|0⟩ = sin(θ/2) |0⟩⟨1|`, is the
amplitude-damping element `ampDampKrausOne` at `γ = sin²(θ/2)` for `0 ≤ θ ≤ π`
(`√(sin²(θ/2)) = sin(θ/2)` since `sin(θ/2) ≥ 0` there). -/
theorem krausOp_ampDampCircuitDilation_one (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    LinearMap.krausOp b (ampDampCircuitDilation b θ) 1
      = ampDampKrausOne b (Real.sin (θ / 2) ^ 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs : Real.sqrt (Real.sin (θ / 2) ^ 2) = Real.sin (θ / 2) := Real.sqrt_sq hsin
  ext x
  simp only [LinearMap.krausOp, ampDampCircuitDilation, LinearMap.comp_apply,
    LinearMap.embedRight_apply, ampDampCircuit_apply_tmul_zero, map_add, map_smul,
    restrictRight_tmul, b.inner_eq_ite, ampDampKrausOne, hs, LinearMap.smul_apply,
    qubitLower_apply]
  simp only [Fin.isValue, ite_true, ite_false, one_ne_zero, one_smul, zero_smul]
  module

end R50Aux

end AxQM.Concrete
