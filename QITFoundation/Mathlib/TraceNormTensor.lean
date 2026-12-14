/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.TraceNorm
import ToMathlib.Analysis.InnerProductSpace.TraceNormTensor

/-!
# The trace norm of a tensor product (complex scalars)

Over `ℂ`, the absolute value of `QITFoundation.Mathlib.TraceNorm` is Mathlib's `CFC.abs`
(`ContinuousLinearMap.absoluteValue_eq_abs`), which gives `|A ⊗ B| = |A| ⊗ |B|` and
`‖A ⊗ B‖₁ = ‖A‖₁ ‖B‖₁`. Mathlib's continuous functional calculus for operators exists only over
`ℂ`, so these statements are complex-only.
-/

open scoped InnerProductSpace TensorProduct ComplexOrder
open InnerProductSpace

namespace ContinuousLinearMap

section OneSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

-- provenance: N&C §2.1.10 (|A| = √(A†A) is positive).
/-- `|A|` is a positive operator. -/
theorem isPositive_cfcAbs (A : E →L[ℂ] E) : (CFC.abs A).IsPositive :=
  nonneg_iff_isPositive.mp (CFC.abs_nonneg A)

-- provenance: N&C §2.1.8 (the square root of a positive operator) and Theorem 2.3 (J = √(A†A)).
/-- Over `ℂ`, the eigenbasis absolute value is the continuous-functional-calculus one. -/
theorem absoluteValue_eq_abs (A : E →L[ℂ] E) : A.absoluteValue = CFC.abs A := by
  have hpos : 0 ≤ A.absoluteValue :=
    nonneg_iff_isPositive.mpr
      ((isPositive_toLinearMap_iff _).mp (LinearMap.isPositive_absoluteValue A.toLinearMap))
  have hsq : A.absoluteValue * A.absoluteValue = star A * A := by
    ext x
    have h := congrArg (fun f : E →ₗ[ℂ] E => f x)
      (LinearMap.absoluteValue_comp_absoluteValue A.toLinearMap)
    simp only [LinearMap.comp_apply] at h
    rw [star_eq_adjoint]
    change A.toLinearMap.absoluteValue (A.toLinearMap.absoluteValue x) = adjoint A (A x)
    rw [h, adjoint_toLinearMap]
    rfl
  rw [CFC.abs]
  exact (CFC.sqrt_unique hsq hpos).symm

-- provenance: Wilde Def. 9.1.1 / Prop. 9.1.1 (‖A‖₁ = Tr |A| = Tr √(A†A) equals the sum of the singular
-- values).
/-- Wilde's definition of the trace norm, `‖A‖₁ = re Tr √(A†A)` with Mathlib's `CFC.abs`, for a square
complex operator. -/
theorem traceNorm_eq_re_trace_abs (A : E →L[ℂ] E) :
    A.traceNorm = RCLike.re (LinearMap.trace ℂ E (CFC.abs A).toLinearMap) := by
  rw [← absoluteValue_eq_abs, ← traceNorm_toLinearMap, LinearMap.traceNorm_eq_re_trace_absoluteValue]
  rfl

end OneSpace

section Two

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]

-- provenance: N&C §2.1.10 (|A| = √(A†A)), applied to A ⊗ B; N&C Exercise 2.31 (a tensor product of
-- positive operators is positive).
/-- `|A ⊗ B| = |A| ⊗ |B|` for the continuous-functional-calculus absolute value. -/
theorem abs_mapL (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    CFC.abs (TensorProduct.mapL A B) = TensorProduct.mapL (CFC.abs A) (CFC.abs B) := by
  have : CompleteSpace (E ⊗[ℂ] F) := FiniteDimensional.completeSpace ℂ _
  have hnn : 0 ≤ TensorProduct.mapL (CFC.abs A) (CFC.abs B) :=
    nonneg_iff_isPositive.mpr ((isPositive_cfcAbs A).mapL (isPositive_cfcAbs B))
  rw [CFC.abs]
  refine CFC.sqrt_unique ?_ hnn
  rw [← TensorProduct.mapL_mul, CFC.abs_mul_abs, CFC.abs_mul_abs, star_eq_adjoint, star_eq_adjoint,
    star_eq_adjoint, TensorProduct.adjoint_mapL, TensorProduct.mapL_mul]

end Two

end ContinuousLinearMap
