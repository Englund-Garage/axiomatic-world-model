/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.CFCSpectral
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.Eigenbasis
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import ToMathlib.Analysis.InnerProductSpace.VonNeumannEntropy

/-!
# The von Neumann entropy

`S(A) = -Tr A log A` (Wilde, Definition 11.1.1; Nielsen & Chuang §11.3), in nats. For a
symmetric map it is the Shannon entropy of the eigenvalues (Wilde, Exercise 11.1.1), which is how
it is defined here, over `𝕜 = ℝ` or `ℂ`, with Mathlib's `LinearMap.IsSymmetric.eigenvalues`. A map
that is not symmetric gets the junk value `0`.

## Main definitions

* `LinearMap.vonNeumannEntropy`, `ContinuousLinearMap.vonNeumannEntropy`.

## Main results

* `ContinuousLinearMap.vonNeumannEntropy_eq_entropy_of_eigenbasis`: `S(A) = H(μ)` in any
  orthonormal eigenbasis.
* `IsDensityOp.vonNeumannEntropy_nonneg`, `IsDensityOp.vonNeumannEntropy_le_log_dim`:
  `0 ≤ S(ρ) ≤ log d` (Wilde, Properties 11.1.1 and 11.1.3; Nielsen & Chuang, Theorem 11.8 (1), (2)).
* `vonNeumannEntropy_rankOne_self`: a pure state has entropy `0` (Wilde, Property 11.1.2).
* `vonNeumannEntropy_finrank_inv_smul_one`: `S(I/d) = log d`.
* `vonNeumannEntropy_conjStarAlgEquiv`: isometric invariance (Wilde, Property 11.1.5).
* `IsDensityOp.vonNeumannEntropy_tensorMap`: `S(ρ ⊗ σ) = S(ρ) + S(σ)` (Wilde, Property 11.2.1).
-/

open scoped InnerProductSpace TensorProduct
open InnerProductSpace Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

-- provenance: Wilde Exercise 11.1.1 (H(ρ) is the entropy of the eigenvalues, in any spectral
-- decomposition); N&C §11.3.
/-- In any orthonormal eigenbasis with real eigenvalues `μ`, `S(A) = H(μ)`. -/
theorem vonNeumannEntropy_eq_entropy_of_eigenbasis {A : E →ₗ[𝕜] E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ} (hb : ∀ i, A (b i) = (μ i : 𝕜) • b i) :
    A.vonNeumannEntropy = Real.entropy μ := by
  have h := isSymmetric_of_eigenbasis b hb
  rw [vonNeumannEntropy_of_isSymmetric h, Real.entropy_eq, Real.entropy_eq]
  exact h.sum_comp_eigenvalues_eq_of_eigenbasis rfl b hb Real.negMulLog

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

-- provenance: Wilde Exercise 11.1.1; N&C §11.3.
/-- In any orthonormal eigenbasis with real eigenvalues `μ`, `S(A) = H(μ)`. -/
theorem vonNeumannEntropy_eq_entropy_of_eigenbasis {A : E →L[𝕜] E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ} (h : ∀ i, A (b i) = (μ i : 𝕜) • b i) :
    A.vonNeumannEntropy = Real.entropy μ :=
  LinearMap.vonNeumannEntropy_eq_entropy_of_eigenbasis b h

-- provenance: N&C §2.4.2, Theorem 2.5 in spectral form (the eigenvalues of ρ are a probability
-- distribution).
omit [FiniteDimensional 𝕜 E] in
/-- The eigenvalues of a density operator, in any orthonormal eigenbasis, are nonnegative and sum
to one. -/
theorem IsDensityOp.nonneg_and_sum_eq_one_of_eigenbasis {A : E →L[𝕜] E} (hA : A.IsDensityOp)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ}
    (h : ∀ i, A (b i) = (μ i : 𝕜) • b i) : (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 := by
  have hμ : ∀ i, RCLike.re ⟪b i, A (b i)⟫_𝕜 = μ i := fun i => by
    rw [h i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  refine ⟨fun i => hμ i ▸ hA.isPositive.re_inner_nonneg_right (b i), ?_⟩
  have htr := hA.trace_eq_one
  rw [LinearMap.trace_eq_sum_inner _ b] at htr
  simpa [map_sum, hμ] using congrArg RCLike.re htr

end ContinuousLinearMap
