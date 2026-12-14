/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import QITFoundation.Mathlib.Eigenbasis
import ToMathlib.Analysis.InnerProductSpace.Polar
import ToMathlib.Analysis.InnerProductSpace.TraceNorm

/-!
# The trace norm

The trace norm of a linear map `T : E → F` between finite-dimensional inner product spaces over
`𝕜 = ℝ` or `ℂ` is `‖T‖₁ = Tr |T|`, `|T| = √(T†T)` (Wilde, Definition 9.1.1), which is the sum of
the singular values of `T` (Wilde, Proposition 9.1.1). It is defined here from Mathlib's
`LinearMap.singularValues`; maps may be rectangular.

## Main definitions

* `LinearMap.traceNorm`, `ContinuousLinearMap.traceNorm`: the sum of the singular values.
* `LinearMap.absoluteValue`, `ContinuousLinearMap.absoluteValue`: `|T| = ∑ sᵢ |bᵢ⟩⟨bᵢ|` in an
  orthonormal eigenbasis `b` of `T†T`.

## Main results

* `LinearMap.norm_trace_comp_le`: Hölder, `|Tr(W T)| ≤ ‖W‖ ‖T‖₁`, and
  `LinearMap.exists_opNorm_le_one_trace_comp_eq_traceNorm`: it is attained by a contraction
  (Wilde, Property 9.1.6; Nielsen & Chuang, Lemma 9.5).
* the norm laws (Wilde, Properties 9.1.1-9.1.3): `traceNorm_nonneg`, `traceNorm_eq_zero_iff`,
  `traceNorm_smul`, `traceNorm_add_le`, `traceNorm_sub_le`, `traceNorm_sum_le`;
* invariance (Wilde, Property 9.1.4, eq. (9.9)): `traceNorm_linearIsometry_comp`,
  `traceNorm_conjStarAlgEquiv`, `traceNorm_adjoint`;
* `traceNorm_comp_le`, `opNorm_le_traceNorm`, `traceNorm_rankOne`,
  `LinearMap.IsSymmetric.traceNorm_eq_sum_abs_eigenvalues`, `traceNorm_eq_re_trace_of_isPositive`.

Duality with unitaries and the polar decomposition are in `QITFoundation.Mathlib.Polar`.
-/

open scoped InnerProductSpace
open InnerProductSpace Module

namespace LinearMap

section TraceNormFrame

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- provenance: Wilde Proposition 9.1.1, eqs. (9.3)-(9.8), evaluated in a singular basis of our choosing.
/-- `‖T‖₁ = ∑ⱼ ‖T cⱼ‖` for any orthonormal eigenbasis `c` of `T†T`. -/
theorem traceNorm_eq_sum_norm_apply_of_eigenbasis (T : E →ₗ[𝕜] F) {κ : Type*} [Fintype κ]
    (c : OrthonormalBasis κ 𝕜 E) {ν : κ → ℝ}
    (hc : ∀ j, (T.adjoint ∘ₗ T) (c j) = (ν j : 𝕜) • c j) :
    T.traceNorm = ∑ j, ‖T (c j)‖ := by
  have hν : ∀ j, ν j = ‖T (c j)‖ ^ 2 := fun j => by
    have h := congrArg (fun x => ⟪c j, x⟫_𝕜) (hc j)
    simp only [LinearMap.comp_apply, adjoint_inner_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, c.orthonormal.1 j, RCLike.ofReal_one, one_pow, mul_one] at h
    exact_mod_cast h.symm
  rw [traceNorm_eq]
  simp_rw [singularValues_fin T rfl]
  rw [T.isSymmetric_adjoint_comp_self.sum_comp_eigenvalues_eq_of_eigenbasis rfl c hc Real.sqrt]
  simp_rw [hν, Real.sqrt_sq (norm_nonneg _)]

-- provenance: N&C §2.1.10, proof of Theorem 2.3 (the images of the singular vectors are orthogonal).
/-- `⟪T bᵢ, T bⱼ⟫ = λⱼ ⟪bᵢ, bⱼ⟫` in the eigenbasis of `T†T`. -/
theorem inner_apply_eigenvectorBasis_adjoint_comp_self (T : E →ₗ[𝕜] F)
    (i j : Fin (finrank 𝕜 E)) :
    ⟪T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i),
        T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j)⟫_𝕜 =
      (T.isSymmetric_adjoint_comp_self.eigenvalues rfl j : 𝕜) *
        ⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i,
          T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j⟫_𝕜 := by
  rw [← adjoint_inner_right, ← LinearMap.comp_apply,
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis, inner_smul_right]

-- provenance: Wilde eqs. (9.4)-(9.7) (the singular values are the square roots of the eigenvalues of M†M).
/-- `‖T bᵢ‖ = sᵢ`, the `i`-th singular value. -/
theorem norm_apply_eigenvectorBasis_adjoint_comp_self (T : E →ₗ[𝕜] F)
    (i : Fin (finrank 𝕜 E)) :
    ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)‖ = T.singularValues i := by
  have h := inner_apply_eigenvectorBasis_adjoint_comp_self T i i
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).orthonormal.1 i] at h
  simp only [RCLike.ofReal_one, one_pow, mul_one] at h
  have h' : ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)‖ ^ 2 =
      T.isSymmetric_adjoint_comp_self.eigenvalues rfl i := by exact_mod_cast h
  rw [singularValues_fin T rfl i, ← h', Real.sqrt_sq (norm_nonneg _)]

-- provenance: Wilde Property 9.1.6, eqs. (9.17)-(9.19), with a contraction in place of the unitary;
-- N&C Lemma 9.5, eq. (9.63).
/-- Hölder for the trace: `|Tr(W T)| ≤ ‖W‖ ‖T‖₁`. -/
theorem norm_trace_comp_le (T : E →ₗ[𝕜] F) (W : F →L[𝕜] E) :
    ‖LinearMap.trace 𝕜 E (W.toLinearMap ∘ₗ T)‖ ≤ ‖W‖ * T.traceNorm := by
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [LinearMap.trace_eq_sum_inner _ b, traceNorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← norm_apply_eigenvectorBasis_adjoint_comp_self]
  calc ‖⟪b i, (W.toLinearMap ∘ₗ T) (b i)⟫_𝕜‖ ≤ ‖b i‖ * ‖W (T (b i))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖W‖ * ‖T (b i)‖) := by
        gcongr
        · exact (b.orthonormal.1 i).le
        · exact W.le_opNorm _
    _ = ‖W‖ * ‖T (b i)‖ := one_mul _

-- provenance: Wilde Property 9.1.6, the equality case after (9.20); N&C Lemma 9.5.
/-- The bound is attained: `Tr(W T) = ‖T‖₁` for some contraction `W` (the adjoint of the partial
isometry `bᵢ ↦ T bᵢ / sᵢ`). -/
theorem exists_opNorm_le_one_trace_comp_eq_traceNorm (T : E →ₗ[𝕜] F) :
    ∃ W : F →L[𝕜] E, ‖W‖ ≤ 1 ∧
      LinearMap.trace 𝕜 E (W.toLinearMap ∘ₗ T) = (T.traceNorm : 𝕜) := by
  classical
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl with hb
  set lam := T.isSymmetric_adjoint_comp_self.eigenvalues rfl with hlam
  set s : Fin (finrank 𝕜 E) → ℝ := fun i => T.singularValues i with hs_def
  have hTb : ∀ i j, ⟪T (b i), T (b j)⟫_𝕜 = if i = j then (lam i : 𝕜) else 0 := fun i j => by
    rw [inner_apply_eigenvectorBasis_adjoint_comp_self, b.inner_eq_ite]
    split_ifs with h
    · subst h; simp [hlam]
    · simp
  have hs : ∀ i, s i ^ 2 = lam i := fun i => by
    simp only [hs_def]
    rw [singularValues_fin T rfl i,
      Real.sq_sqrt (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl i)]
  have hs0 : ∀ i, 0 ≤ s i := fun i => T.singularValues_nonneg _
  have hcoef : ∀ i, (s i)⁻¹ * lam i = s i := fun i => by
    rcases (hs0 i).eq_or_lt with h | h
    · rw [← h, inv_zero, zero_mul]
    · rw [← hs i]; field_simp
  have hcoef2 : ∀ i, (s i)⁻¹ ^ 2 * lam i ≤ 1 := fun i => by
    rcases (hs0 i).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [← hs i, inv_pow, inv_mul_cancel₀ (by positivity)]
  let V : E →L[𝕜] F := ∑ i, ((s i)⁻¹ : 𝕜) • rankOne 𝕜 (T (b i)) (b i)
  have hVx : ∀ x, V x = ∑ i, (((s i)⁻¹ : 𝕜) * ⟪b i, x⟫_𝕜) • T (b i) := fun x => by
    simp [V, rankOne_apply, smul_smul]
  have hVb : ∀ j, V (b j) = ((s j)⁻¹ : 𝕜) • T (b j) := fun j => by
    rw [hVx]; simp [b.inner_eq_ite]
  refine ⟨ContinuousLinearMap.adjoint V, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hin : ⟪V x, V x⟫_𝕜 =
        ∑ i, (((‖(((s i)⁻¹ : 𝕜) * ⟪b i, x⟫_𝕜)‖ ^ 2 * lam i : ℝ)) : 𝕜) := by
      rw [hVx, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, hTb]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← mul_assoc, RCLike.conj_mul]
      push_cast
      ring
    have key : ‖V x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x, @norm_sq_eq_re_inner 𝕜, hin, map_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [RCLike.ofReal_re, norm_mul, mul_pow, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (hs0 i)]
      calc ((s i)⁻¹ ^ 2 * ‖⟪b i, x⟫_𝕜‖ ^ 2 * lam i)
          = ‖⟪b i, x⟫_𝕜‖ ^ 2 * ((s i)⁻¹ ^ 2 * lam i) := by ring
        _ ≤ ‖⟪b i, x⟫_𝕜‖ ^ 2 * 1 := by gcongr; exact hcoef2 i
        _ = ‖⟪b i, x⟫_𝕜‖ ^ 2 := mul_one _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key
  · rw [LinearMap.trace_eq_sum_inner _ b, traceNorm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪b j, ContinuousLinearMap.adjoint V (T (b j))⟫_𝕜 = _
    rw [ContinuousLinearMap.adjoint_inner_right, hVb, inner_smul_left, hTb]
    simp only [↓reduceIte]
    rw [map_inv₀, RCLike.conj_ofReal, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, hcoef]

-- provenance: Wilde eq. (9.9) (M and M† have the same singular values), by duality.
/-- `‖T†‖₁ ≤ ‖T‖₁`: attain `‖T†‖₁` with a contraction `W`, then `Tr(W T†) = conj Tr(W† T)`. -/
theorem traceNorm_adjoint_le (T : E →ₗ[𝕜] F) : T.adjoint.traceNorm ≤ T.traceNorm :=
  (LinearMap.traceNorm_adjoint T).le

-- provenance: Wilde Property 9.1.6 applied to the rank-one contraction |x⟩⟨y|.
/-- `|⟪y, T x⟫| ≤ ‖x‖ ‖y‖ ‖T‖₁`: Hölder against the rank-one contraction `|x⟩⟨y|`. -/
theorem norm_inner_apply_le_traceNorm (T : E →ₗ[𝕜] F) (x : E) (y : F) :
    ‖⟪y, T x⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ * T.traceNorm := by
  have h : trace 𝕜 E ((rankOne 𝕜 x y).toLinearMap ∘ₗ T) = ⟪y, T x⟫_𝕜 := by
    rw [trace_comp_comm']
    have h' : T ∘ₗ (rankOne 𝕜 x y).toLinearMap = (rankOne 𝕜 (T x) y).toLinearMap := by
      ext z
      simp [rankOne_apply]
    rw [h', InnerProductSpace.trace_rankOne]
  calc ‖⟪y, T x⟫_𝕜‖ = ‖trace 𝕜 E ((rankOne 𝕜 x y).toLinearMap ∘ₗ T)‖ := by rw [h]
    _ ≤ ‖rankOne 𝕜 x y‖ * T.traceNorm := norm_trace_comp_le T _
    _ = ‖x‖ * ‖y‖ * T.traceNorm := by rw [norm_rankOne]

end TraceNormFrame

section AbsoluteValueDef

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable (T : E →ₗ[𝕜] F)

end AbsoluteValueDef

section TraceNormFrame'

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

section AbsoluteValue

variable (T : E →ₗ[𝕜] F)

-- provenance: Wilde eq. (9.7).
/-- `|T| bⱼ = sⱼ bⱼ`. -/
theorem absoluteValue_apply_eigenvectorBasis (j : Fin (finrank 𝕜 E)) :
    T.absoluteValue (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j) =
      ((T.singularValues j : ℝ) : 𝕜) • T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j := by
  classical
  simp [absoluteValue, rankOne_apply, OrthonormalBasis.inner_eq_ite]

-- provenance: N&C §2.1.10, Theorem 2.3 (J is positive).
/-- `|T|` is positive. -/
theorem isPositive_absoluteValue : T.absoluteValue.IsPositive :=
  isPositive_of_eigenbasis _ (absoluteValue_apply_eigenvectorBasis T)
    (fun _ => T.singularValues_nonneg _)

-- provenance: Wilde Def. 9.1.1, eq. (9.1), read back.
/-- `Tr |T| = ‖T‖₁`. -/
theorem trace_absoluteValue_eq_ofReal_traceNorm :
    LinearMap.trace 𝕜 E T.absoluteValue = ((T.traceNorm : ℝ) : 𝕜) := by
  rw [trace_eq_sum_inner _ (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl), traceNorm_eq]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [absoluteValue_apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).orthonormal.1 j]
  simp

-- provenance: Wilde eqs. (9.6)-(9.7) (|M|² = M†M).
/-- `|T| |T| = T†T`. -/
theorem absoluteValue_comp_absoluteValue :
    T.absoluteValue ∘ₗ T.absoluteValue = T.adjoint ∘ₗ T := by
  refine (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).toBasis.ext fun j => ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, absoluteValue_apply_eigenvectorBasis,
    map_smul, absoluteValue_apply_eigenvectorBasis, smul_smul,
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis, ← RCLike.ofReal_mul,
    ← sq, singularValues_fin T rfl j,
    Real.sq_sqrt (T.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl j)]

-- provenance: N&C §2.1.10, proof of Theorem 2.3 (‖|A| x‖² = ⟨x, A†A x⟩ = ‖A x‖²).
/-- `‖|T| x‖ = ‖T x‖`. -/
theorem norm_absoluteValue_apply (x : E) : ‖T.absoluteValue x‖ = ‖T x‖ := by
  have key : ⟪T.absoluteValue x, T.absoluteValue x⟫_𝕜 = ⟪T x, T x⟫_𝕜 := by
    rw [(isPositive_absoluteValue T).isSymmetric, ← LinearMap.comp_apply,
      absoluteValue_comp_absoluteValue, LinearMap.comp_apply, adjoint_inner_right]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← @inner_self_eq_norm_sq 𝕜,
    ← @inner_self_eq_norm_sq 𝕜, key]

end AbsoluteValue

-- provenance: Wilde Property 9.1.3, eq. (9.13), by duality (Wilde Exercise 9.1.1's hint, for
-- rectangular maps).
/-- The triangle inequality for linear maps. -/
theorem traceNorm_add_le (T S : E →ₗ[𝕜] F) : (T + S).traceNorm ≤ T.traceNorm + S.traceNorm := by
  obtain ⟨W, hW, htr⟩ := exists_opNorm_le_one_trace_comp_eq_traceNorm (T + S)
  have h : (T + S).traceNorm =
      ‖trace 𝕜 E (W.toLinearMap ∘ₗ T) + trace 𝕜 E (W.toLinearMap ∘ₗ S)‖ := by
    rw [← map_add, ← LinearMap.comp_add, htr, RCLike.norm_ofReal,
      abs_of_nonneg (traceNorm_nonneg _)]
  rw [h]
  calc _ ≤ ‖trace 𝕜 E (W.toLinearMap ∘ₗ T)‖ + ‖trace 𝕜 E (W.toLinearMap ∘ₗ S)‖ := norm_add_le _ _
    _ ≤ ‖W‖ * T.traceNorm + ‖W‖ * S.traceNorm :=
        add_le_add (norm_trace_comp_le T W) (norm_trace_comp_le S W)
    _ ≤ 1 * T.traceNorm + 1 * S.traceNorm :=
        add_le_add (mul_le_mul_of_nonneg_right hW (traceNorm_nonneg T))
          (mul_le_mul_of_nonneg_right hW (traceNorm_nonneg S))
    _ = T.traceNorm + S.traceNorm := by ring

end TraceNormFrame'

end LinearMap

namespace ContinuousLinearMap

section TraceNormFrame

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

end TraceNormFrame

section AbsoluteValueDef

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
variable (T : E →L[𝕜] F)

end AbsoluteValueDef

section TraceNormFrame'

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

-- provenance: unfolding lemma for `absoluteValue`.
theorem absoluteValue_toLinearMap (T : E →L[𝕜] F) :
    T.absoluteValue.toLinearMap = T.toLinearMap.absoluteValue := rfl

section VariationalCharacterization

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

end VariationalCharacterization

end TraceNormFrame'

end ContinuousLinearMap
