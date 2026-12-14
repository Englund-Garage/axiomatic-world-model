/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import Mathlib.Analysis.InnerProductSpace.Positive
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction

/-!
# Wilde.Core — density operators span the operators

On a nontrivial finite-dimensional complex Hilbert space `E`, the density operators span
`E →L[ℂ] E` (Wilde, *Quantum Information Theory*, §4.1 and §4.6: a linear map on operators is
determined by its action on states; Nielsen & Chuang §2.4 and §8.2). Consequently two linear maps
out of `E →L[ℂ] E` that agree on every density operator are equal
(`linearMap_eq_of_eq_on_isDensityOp`), which promotes an identity known only on states (e.g. a
lossless code's Kraus sum) to all operators.

## The route

1. `1 ∈ W`, since `d⁻¹ • 1` is the maximally mixed state.                  `one_mem_densitySpan`
2. positive `P` ⇒ `P ∈ W`: the *shift* `P + 1` has trace `tr P + d` with positive real part, so it
   normalises to a density operator, and `P = (P + 1) - 1`.                  `isPositive_mem_densitySpan`
3. self-adjoint `H` ⇒ `H ∈ W`, via `H = (‖H‖ • 1 + H) - ‖H‖ • 1`.            `isSelfAdjoint_mem_densitySpan`
4. general `A = ℜA + i • ℑA`.                                                `mem_densitySpan`

then `span = ⊤` (`span_isDensityOp_eq_top`) and the extensionality bridge.

Shifting by `1` in step 2 makes the trace nonzero unconditionally, so the textbook case split on
`tr P = 0` (which would need "a positive trace-zero operator is zero") never arises.

Upstream Mathlib's `CStarAlgebra.span_nonneg` (span of the nonnegative elements is `⊤`) is the
C⋆-algebra analogue of steps 3–4, but it does not normalise to unit trace, so it does not give the
density-operator statement by itself.

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Core/DensitySpan.lean` (Apache-2.0).
-/

namespace Wilde.Core

open ContinuousLinearMap RCLike
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

-- provenance: Wilde §4.1 / N&C §2.1.6 (positive operators); Cauchy–Schwarz + operator-norm bound.
/-- **A self-adjoint operator becomes positive after shifting by its norm.** `‖H‖ • 1 + H` is
positive: on any `x`, `re ⟪Hx, x⟫ ≥ -‖H‖ ‖x‖²` by Cauchy–Schwarz and the operator-norm bound, and
the shift contributes exactly `‖H‖ ‖x‖²`. -/
theorem isPositive_norm_smul_one_add {H : E →L[ℂ] E} (h : IsSelfAdjoint H) :
    (((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) + H).IsPositive := by
  have hsa : IsSelfAdjoint (((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) + H) :=
    IsSelfAdjoint.add (by simp [IsSelfAdjoint, star_smul]) h
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, ?_⟩
  intro x
  have hcs : ‖(inner ℂ (H x) x : ℂ)‖ ≤ ‖H‖ * ‖x‖ * ‖x‖ :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact H.le_opNorm x)
  have hre : -(‖H‖ * ‖x‖ * ‖x‖) ≤ RCLike.re (inner ℂ (H x) x : ℂ) :=
    (abs_le.mp ((abs_re_le_norm (inner ℂ (H x) x : ℂ)).trans hcs)).1
  simp only [ContinuousLinearMap.reApplyInnerSelf, _root_.add_apply, _root_.smul_apply,
    _root_.one_apply_eq_self, inner_add_left, map_add, inner_smul_left,
    Complex.conj_ofReal]
  have hnorm : RCLike.re ((‖H‖ : ℂ) * (inner ℂ x x : ℂ)) = ‖H‖ * ‖x‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  rw [hnorm]
  nlinarith [sq_nonneg ‖x‖, norm_nonneg H, norm_nonneg x]

variable [FiniteDimensional ℂ E]

-- provenance: Wilde §4.1 eq. (4.20) (maximally mixed state `π = I/d`).
omit [CompleteSpace E] in
/-- **Step 1: the identity is in the span of the density operators**, as `d • (d⁻¹ • 1)` with
`d⁻¹ • 1` the maximally mixed state. -/
theorem one_mem_densitySpan [Nontrivial E] :
    (1 : E →L[ℂ] E) ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} := by
  have hd : (0 : ℕ) < Module.finrank ℂ E := Module.finrank_pos
  have hmem : ((Module.finrank ℂ E : ℂ)⁻¹ • (1 : E →L[ℂ] E)) ∈
      Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} :=
    Submodule.subset_span (s := {T : E →L[ℂ] E | T.IsDensityOp})
      ContinuousLinearMap.isDensityOp_finrank_inv_smul_one
  have hne : (Module.finrank ℂ E : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 := Submodule.smul_mem _ (Module.finrank ℂ E : ℂ) hmem
  rwa [smul_smul, mul_inv_cancel₀ hne, one_smul] at h2

-- provenance: N&C §2.4.2 Thm 2.5 (positive + unit trace = density operator); Wilde Def 4.1.3.
omit [CompleteSpace E] in
/-- **Step 2: every positive operator is in the span of the density operators.** The shift
`P + 1` has trace `tr P + d` with positive real part, so `(tr (P + 1))⁻¹ • (P + 1)` is a density
operator, and `P = (P + 1) - 1`. -/
theorem isPositive_mem_densitySpan [Nontrivial E] {P : E →L[ℂ] E} (hP : P.IsPositive) :
    P ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} := by
  have hd : (0 : ℕ) < Module.finrank ℂ E := Module.finrank_pos
  have hP1 : (P + 1).IsPositive := hP.add ContinuousLinearMap.isPositive_one
  set t : ℂ := LinearMap.trace ℂ E ((P + 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) with ht
  have htr : t = LinearMap.trace ℂ E (P : E →ₗ[ℂ] E) + (Module.finrank ℂ E : ℂ) := by
    rw [ht, ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_one,
      LinearMap.trace_one]
  have hPnn : (0 : ℂ) ≤ LinearMap.trace ℂ E (P : E →ₗ[ℂ] E) := hP.toLinearMap.trace_nonneg
  have hre : (0 : ℝ) < RCLike.re t := by
    rw [htr, map_add]
    have h1 : (0 : ℝ) ≤ RCLike.re (LinearMap.trace ℂ E (P : E →ₗ[ℂ] E)) :=
      (RCLike.nonneg_iff.mp hPnn).1
    have h2 : (0 : ℝ) < RCLike.re ((Module.finrank ℂ E : ℂ)) := by
      simp only [RCLike.natCast_re]; exact_mod_cast hd
    linarith
  have htne : t ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hinv : (0 : ℂ) ≤ t⁻¹ := by
    have him : RCLike.im t = 0 := by
      rw [htr, map_add, (RCLike.nonneg_iff.mp hPnn).2]; simp
    have hteq : t = ((RCLike.re t : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    rw [hteq, ← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hre.le)
  have hdensity : (t⁻¹ • (P + 1)).IsDensityOp := by
    refine ⟨ContinuousLinearMap.IsPositive.smul_of_nonneg hP1 hinv, ?_⟩
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, ← ht, inv_mul_cancel₀ htne]
  have hmem : (P + 1) ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} := by
    have hmem0 : (t⁻¹ • (P + 1)) ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} :=
      Submodule.subset_span (s := {T : E →L[ℂ] E | T.IsDensityOp}) hdensity
    have h2 := Submodule.smul_mem _ t hmem0
    rwa [smul_smul, mul_inv_cancel₀ htne, one_smul] at h2
  have hsub : P = (P + 1) - 1 := by abel
  rw [hsub]
  exact Submodule.sub_mem _ hmem one_mem_densitySpan

-- provenance: Wilde §4.1 (observables are self-adjoint); shift argument of `isPositive_norm_smul_one_add`.
/-- **Step 3: every self-adjoint operator is in the span**, via `H = (‖H‖ • 1 + H) - ‖H‖ • 1` with
the first summand positive by `isPositive_norm_smul_one_add`. -/
theorem isSelfAdjoint_mem_densitySpan [Nontrivial E] {H : E →L[ℂ] E} (h : IsSelfAdjoint H) :
    H ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} := by
  have hpos : (((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) + H) ∈
      Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} :=
    isPositive_mem_densitySpan (isPositive_norm_smul_one_add h)
  have hone : ((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) ∈
      Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} :=
    Submodule.smul_mem _ _ one_mem_densitySpan
  have hsub : H = (((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) + H) - ((‖H‖ : ℂ) • (1 : E →L[ℂ] E)) := by abel
  rw [hsub]
  exact Submodule.sub_mem _ hpos hone

-- provenance: Cartesian decomposition `A = ℜA + i ℑA` (upstream `realPart_add_I_smul_imaginaryPart`).
/-- **Step 4: every operator is in the span**, via `A = ℜA + i • ℑA` with both parts
self-adjoint. -/
theorem mem_densitySpan [Nontrivial E] (A : E →L[ℂ] E) :
    A ∈ Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} := by
  have h1 := isSelfAdjoint_mem_densitySpan (realPart A).2
  have h2 := isSelfAdjoint_mem_densitySpan (imaginaryPart A).2
  have h3 := Submodule.add_mem _ h1 (Submodule.smul_mem _ Complex.I h2)
  rwa [realPart_add_I_smul_imaginaryPart] at h3

-- provenance: Wilde §4.6 (a linear map on operators is determined by its action on states).
/-- **Density operators span the operators.** -/
theorem span_isDensityOp_eq_top [Nontrivial E] :
    Submodule.span ℂ {T : E →L[ℂ] E | T.IsDensityOp} = ⊤ :=
  eq_top_iff.mpr fun A _ => mem_densitySpan A

-- provenance: Wilde §4.6 (channels are fixed by their action on density operators).
/-- **Two linear maps agreeing on density operators agree everywhere.** Promotes an identity known
only on states (e.g. the Kraus sum of a lossless code) to all operators. -/
theorem linearMap_eq_of_eq_on_isDensityOp [Nontrivial E] {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : (E →L[ℂ] E) →ₗ[ℂ] M} (h : ∀ T : E →L[ℂ] E, T.IsDensityOp → f T = g T) : f = g :=
  LinearMap.ext_on span_isDensityOp_eq_top h

end Wilde.Core
