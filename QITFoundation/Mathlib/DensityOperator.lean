/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import ToMathlib.Analysis.InnerProductSpace.Density

/-!
# Density operators

A density operator on a finite-dimensional inner product space is a positive operator with
unit trace (Nielsen & Chuang §2.4.2, Theorem 2.5; Wilde, *Quantum Information Theory*,
Definition 4.1.3).

## Main definitions

* `ContinuousLinearMap.IsDensityOp`: `A` is positive and `tr A = 1`.

## Main results

* `ContinuousLinearMap.isDensityOp_rankOne_self`: `|x⟩⟨x|` is a density operator for a unit
  vector `x`.
-/

open scoped InnerProductSpace
open InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace IsDensityOp

variable [FiniteDimensional 𝕜 E] {A : E →L[𝕜] E}

omit [FiniteDimensional 𝕜 E] in
theorem toLinearMap_isPositive (hA : A.IsDensityOp) : (A : E →ₗ[𝕜] E).IsPositive :=
  (A.isPositive_toLinearMap_iff).mpr hA.isPositive

omit [FiniteDimensional 𝕜 E] in
/-- A density operator lives on a nontrivial space: the trace on the zero space is `0 ≠ 1`. -/
theorem nontrivial (hA : A.IsDensityOp) : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 : (A : E →ₗ[𝕜] E) = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  have := hA.trace_eq_one
  rw [h0, map_zero] at this
  exact zero_ne_one this

end IsDensityOp

end ContinuousLinearMap
