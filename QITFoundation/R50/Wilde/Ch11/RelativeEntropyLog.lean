/- Wilde, Quantum Information Theory, Chapter 11. Operator logarithms without strict positivity.
Ported from the Apache-2.0 Wilde formalization. -/
import QITFoundation.API.Entropy
import ToMathlib.Analysis.InnerProductSpace.CFC
import QITFoundation.Mathlib.CFCSpectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ToMathlib.Analysis.InnerProductSpace.CFCTensor
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.DensityOperatorOps
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Trace
import QITFoundation.Mathlib.QuantumRelativeEntropy
import QITFoundation.R50.Wilde.Ch11.Exercise11_8_6
import QITFoundation.R50.Wilde.Core.RelativeEntropyTensor

namespace Wilde.Ch11
open AxQM ContinuousLinearMap
open scoped TensorProduct InnerProductSpace
section Operators
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- The quadratic form of `T†T` is bounded by the squared operator norm. -/
theorem re_inner_adjoint_comp_self_le (T : E →L[ℂ] F) (x : E) :
    RCLike.re ⟪(adjoint T ∘L T) x, x⟫_ℂ ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← apply_norm_sq_eq_inner_adjoint_left]
  have h := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
  simpa only [mul_pow] using h

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- The operator-norm bound in the Loewner order. -/
theorem adjoint_comp_self_le_algebraMap_opNorm_sq (T : E →L[ℂ] F) :
    adjoint T ∘L T ≤ algebraMap ℂ (E →L[ℂ] E) ((‖T‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.le_def]
  have hpos := isPositive_adjoint_comp_self T
  have hsa : IsSelfAdjoint (algebraMap ℂ (E →L[ℂ] E) ((‖T‖ ^ 2 : ℝ) : ℂ) - adjoint T ∘L T) :=
    IsSelfAdjoint.sub (IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal _)) hpos.isSelfAdjoint
  refine ⟨hsa.isSymmetric, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    inner_smul_left, Complex.conj_ofReal]
  have h1 : RCLike.re (((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪x, x⟫_ℂ) = ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im]
    ring
  rw [h1]
  linarith [re_inner_adjoint_comp_self_le T x]

/-- Logarithm commutes with tensoring by the identity, including at zero eigenvalues. -/
theorem cfc_log_mapL_one_of_isSelfAdjoint {σ : F →L[ℂ] F} (hσ : IsSelfAdjoint σ) :
    cfc Real.log (TensorProduct.mapL (1 : E →L[ℂ] E) σ)
      = TensorProduct.mapL (1 : E →L[ℂ] E) (cfc Real.log σ) := by
  set bE := stdOrthonormalBasis ℂ E
  set bF := hσ.isSymmetric.eigenvectorBasis rfl
  have hone : IsSelfAdjoint (1 : E →L[ℂ] E) := IsSelfAdjoint.one _
  refine ContinuousLinearMap.coe_injective ((bE.tensorProduct bF).toBasis.ext fun ⟨i, j⟩ ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply, ContinuousLinearMap.coe_coe]
  have hev : σ (bF j) = ((hσ.isSymmetric.eigenvalues rfl j : ℝ) : ℂ) • bF j :=
    hσ.isSymmetric.apply_eigenvectorBasis rfl j
  have hμ : TensorProduct.mapL (1 : E →L[ℂ] E) σ (bE i ⊗ₜ bF j)
      = ((hσ.isSymmetric.eigenvalues rfl j : ℝ) : ℂ) • (bE i ⊗ₜ bF j) := by
    rw [TensorProduct.mapL_tmul, one_apply_eq_self, hev, TensorProduct.tmul_smul]
  rw [(hone.tensorMapL hσ).cfc_apply_smul_of_apply_eq_smul rfl ((hone.tensorMapL hσ).continuousOn_log_spectrum) hμ,
    TensorProduct.mapL_tmul, one_apply_eq_self,
    hσ.cfc_apply_smul_of_apply_eq_smul rfl hσ.continuousOn_log_spectrum hev, TensorProduct.tmul_smul]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- An eigenvalue of an idempotent is zero or one. -/
theorem eigenvalue_of_isIdempotentElem {P : E →L[ℂ] E} (hP : IsIdempotentElem P) {x : E} (hx : x ≠ 0) {μ : ℝ}
    (hμ : P x = (μ : ℂ) • x) : μ = 0 ∨ μ = 1 := by
  have h2 : P (P x) = P x := by
    have := congrArg (fun T : E →L[ℂ] E => T x) hP.eq
    simpa [mul_apply_eq_comp] using this
  rw [hμ, map_smul, hμ, smul_smul] at h2
  have h3 : ((μ : ℂ) * μ - μ) • x = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h | h
  · have h4 : (μ * μ - μ : ℝ) = 0 := by exact_mod_cast h
    have h5 : μ * (μ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (by linarith)
  · exact absurd h hx

/-- The logarithm of a star projection vanishes. -/
theorem cfc_log_eq_zero_of_isStarProjection {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    cfc Real.log P = 0 := by
  have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
  set b := hsa.isSymmetric.eigenvectorBasis rfl
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, zero_apply]
  have hev : P (b i) = ((hsa.isSymmetric.eigenvalues rfl i : ℝ) : ℂ) • b i :=
    hsa.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hsa.cfc_apply_smul_of_apply_eq_smul rfl hsa.continuousOn_log_spectrum hev]
  rcases eigenvalue_of_isIdempotentElem hP.isIdempotentElem (b.orthonormal.ne_zero i) hev with h | h
  · rw [h, Real.log_zero]; simp
  · rw [h, Real.log_one]; simp

/-- Von Neumann entropy is invariant under isometric conjugation. -/
theorem vonNeumannEntropy_conj_isometry [IsScalarTower ℝ ℂ (E →L[ℂ] E)] [IsScalarTower ℝ ℂ (F →L[ℂ] F)]
    {V : E →L[ℂ] F} (hV : adjoint V ∘L V = 1) {ρ : E →L[ℂ] E} (hρ : ρ.IsDensityOp) :
    (V ∘L ρ ∘L adjoint V).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  have hρV : (V ∘L ρ ∘L adjoint V).IsDensityOp := ContinuousLinearMap.IsDensityOp.conj_isometry hV hρ
  have hD := Wilde.Ch11.quantumRelativeEntropy_conj_isometry' hV hρ.isPositive.isSelfAdjoint
    (IsSelfAdjoint.one (E →L[ℂ] E)) (V := V)
  rw [hρV.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub, hρ.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub,
    cfc_log_eq_zero_of_isStarProjection (IsStarProjection.one (E →L[ℂ] E)),
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at hD
  have hproj : IsStarProjection (V ∘L adjoint V) := by
    constructor
    · show (V ∘L adjoint V) * (V ∘L adjoint V) = V ∘L adjoint V
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (adjoint V), hV,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
  rw [cfc_log_eq_zero_of_isStarProjection hproj] at hD
  simp at hD
  linarith

/-- Composition preserves the isometry equation. -/
theorem adjoint_comp_comp_self_of_isometries {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : E →L[ℂ] F) (W : F →L[ℂ] G) (hV : adjoint V ∘L V = 1) (hW : adjoint W ∘L W = 1) :
    adjoint (W ∘L V) ∘L (W ∘L V) = 1 := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (adjoint W) W V, hW, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, hV]
end Operators

section States
variable {A B : QSystem}
/-- Conditional entropy expressed as a real-valued relative entropy for every state. -/
theorem condEntropy_eq_neg_quantumRelativeEntropy_mapL_one (ρ : State (A ⊗ B)) :
    ρ.condVonNeumannEntropy
      = -ContinuousLinearMap.quantumRelativeEntropy ρ.op
          (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) ρ.reducedRight.op) := by
  have hlog : cfc Real.log (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) ρ.reducedRight.op :
        (A.compose B).space →L[ℂ] (A.compose B).space)
      = (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) (cfc Real.log ρ.reducedRight.op) :
        (A.compose B).space →L[ℂ] (A.compose B).space) :=
    cfc_log_mapL_one_of_isSelfAdjoint ρ.reducedRight.isDensity.isPositive.isSelfAdjoint
  have h : RCLike.re (LinearMap.trace ℂ (A.compose B).space
      ((TensorProduct.mapL (1 : A.space →L[ℂ] A.space) (cfc Real.log ρ.reducedRight.op)).toLinearMap ∘ₗ ρ.op.toLinearMap))
      = -ρ.reducedRight.vonNeumannEntropy :=
    (Wilde.Core.re_trace_mapL_one_comp ρ _).trans ρ.reducedRight.isDensity.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy
  have key : RCLike.re (LinearMap.trace ℂ (A.compose B).space
      ((cfc Real.log (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) ρ.reducedRight.op :
          (A.compose B).space →L[ℂ] (A.compose B).space)).toLinearMap ∘ₗ ρ.op.toLinearMap))
      = -ρ.reducedRight.vonNeumannEntropy := by
    have := congrArg (fun X : (A.compose B).space →L[ℂ] (A.compose B).space =>
      RCLike.re (LinearMap.trace ℂ (A.compose B).space (X.toLinearMap ∘ₗ ρ.op.toLinearMap))) hlog
    exact this.trans h
  erw [ρ.isDensity.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub]
  erw [key]
  rw [State.condVonNeumannEntropy_def, State.vonNeumannEntropy_def, State.vonNeumannEntropy_def]
  ring
end States
end Wilde.Ch11
