/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy

/-!
# Operations that preserve density operators

* `ContinuousLinearMap.IsDensityOp.conjStarAlgEquiv`: conjugation by an isometric isomorphism
  (a change of description of the same system).
* `ContinuousLinearMap.IsDensityOp.mapL`: `ρ ⊗ σ` is a density operator (Wilde, Definition 4.3.1,
  product states; Nielsen & Chuang §2.4.3).
* `ContinuousLinearMap.IsDensityOp.norm_sum_sqrt_tmul_single`: the canonical purification vector
  `(√ρ ⊗ I) ∑ᵢ |i⟩|i⟩` of a density operator is a unit vector (Wilde, Exercise 5.1.2, eq. (5.4),
  with the reference system written on the right).
-/

open scoped TensorProduct InnerProductSpace
open InnerProductSpace

namespace ContinuousLinearMap

section Conj

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  [CompleteSpace E] [CompleteSpace F]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Conjugating a density operator by an isometric isomorphism gives a density operator. -/
theorem IsDensityOp.conjStarAlgEquiv {A : E →L[𝕜] E} (hA : A.IsDensityOp) (e : E ≃ₗᵢ[𝕜] F) :
    (e.conjStarAlgEquiv A).IsDensityOp where
  left := (LinearMap.isPositive_linearIsometryEquiv_conj_iff e).mpr hA.toLinearMap_isPositive
  right := by
    change LinearMap.trace 𝕜 F (e.toLinearEquiv.conj (A : E →ₗ[𝕜] E)) = 1
    rw [LinearMap.trace_conj', hA.trace_eq_one]

end Conj

section Complex

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The tensor product of positive operators is positive. -/
theorem IsPositive.mapL {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : A.IsPositive) (hB : B.IsPositive) :
    (TensorProduct.mapL A B).IsPositive := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.completeSpace ℂ F
  have : CompleteSpace (E ⊗[ℂ] F) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_isPositive.mpr hA)
  obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_isPositive.mpr hB)
  rw [TensorProduct.mapL_mul, star_eq_adjoint, star_eq_adjoint, ← TensorProduct.adjoint_mapL]
  exact isPositive_adjoint_comp_self _

/-- The canonical purification vector `∑ᵢ √A |bᵢ⟩ ⊗ |i⟩` of a density operator has norm one. -/
theorem IsDensityOp.norm_sum_sqrt_tmul_single {A : E →L[ℂ] E} (hA : A.IsDensityOp) :
    ‖∑ i, CFC.sqrt A (stdOrthonormalBasis ℂ E i) ⊗ₜ[ℂ]
      EuclideanSpace.single i (1 : ℂ)‖ = 1 := by
  have := FiniteDimensional.completeSpace ℂ E
  set b := stdOrthonormalBasis ℂ E
  have hinner : ⟪∑ i, CFC.sqrt A (b i) ⊗ₜ[ℂ] EuclideanSpace.single i (1 : ℂ),
      ∑ i, CFC.sqrt A (b i) ⊗ₜ[ℂ] EuclideanSpace.single i (1 : ℂ)⟫_ℂ = 1 := by
    have hsq : ∀ i, ⟪CFC.sqrt A (b i), CFC.sqrt A (b i)⟫_ℂ = ⟪b i, A (b i)⟫_ℂ := by
      intro i
      rw [← adjoint_inner_right, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).adjoint_eq,
        ← comp_apply, ← mul_def, CFC.sqrt_mul_sqrt_self A (nonneg_iff_isPositive.mpr hA.isPositive)]
    simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, EuclideanSpace.inner_single_left,
      PiLp.single_apply, map_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hsq]
    exact (LinearMap.trace_eq_sum_inner (A : E →ₗ[ℂ] E) b).symm.trans hA.trace_eq_one
  have h3 : ‖∑ i, CFC.sqrt A (b i) ⊗ₜ[ℂ] EuclideanSpace.single i (1 : ℂ)‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, hinner, RCLike.one_re]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3

end Complex

end ContinuousLinearMap
