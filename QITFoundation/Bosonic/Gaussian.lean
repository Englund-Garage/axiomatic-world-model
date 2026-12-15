/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Bosonic Gaussian States, Symplectic Group, and Robertson–Schrödinger Bona-Fide Condition

Continuous-variable `n`-mode bosonic Gaussian states represented by their displacement vector
`d : Fin n ⊕ Fin n → ℝ` (`inl k = q_k`, `inr k = p_k`) and covariance matrix `Σ` in the normalized
quadrature convention `[q_j, p_k] = 2i δ_{jk}`, so the vacuum state has covariance `Σ_vac = I`,
symplectic form `Ω = [[0, I], [-I, 0]]`, and the quantum uncertainty principle (Robertson–Schrödinger
bona-fide criterion) is `Σ + iΩ ≥ 0` (`PosSemidef`).

## Main definitions

* `QITFoundation.Bosonic.Gaussian.omegaMatrix`: canonical symplectic form `Ω = [[0, I], [-I, 0]]`.
* `QITFoundation.Bosonic.Gaussian.IsSymplectic`: `S * Ω * Sᵀ = Ω`.
* `QITFoundation.Bosonic.Gaussian.uncertaintyMatrix`: Hermitian complex matrix `Σ + iΩ`.
* `QITFoundation.Bosonic.Gaussian.GaussianState`: `(d, Σ)` with `Σᵀ = Σ` and `(Σ + iΩ).PosSemidef`.
* Explicit constructors: `vacuum`, `thermal`, `squeezedSingleMode`, `symplecticMap`, `thermalAttenuator`.

* `QITFoundation.Bosonic.Gaussian.unitaryToSymplectic`: passive `U(M) → Sp(2M, ℝ)` quadrature block embedding.
* `QITFoundation.Bosonic.Gaussian.PassiveLossyChannel`: multi-mode Heisenberg–Langevin channel
  preserving Robertson–Schrödinger bona-fide covariances and closed under channel cascading.
* `QITFoundation.Bosonic.Gaussian.embedModes`, `embedPhaseShifter`, `embedBeamSplitter`,
  `embedSqueezer`: `M`-mode embedded lattice primitives preserving `IsSymplectic`.

## Main results

* `QITFoundation.Bosonic.Gaussian.GaussianState.cov_posSemidef`: `(Σ + iΩ) ≥ 0 → Σ ≥ 0`.
* `QITFoundation.Bosonic.Gaussian.GaussianState.cov_posDef`: `(Σ + iΩ) ≥ 0 → Σ > 0` (`PosDef`).
* `QITFoundation.Bosonic.Gaussian.GaussianState.singleMode_robertson_schrodinger`:
  `1 ≤ σ_qq * σ_pp - σ_qp²` for every 1-mode Gaussian state.
* `QITFoundation.Bosonic.Gaussian.squeezedSingleMode_saturates`: `e^{-2r} * e^{2r} - 0² = 1`.
* `QITFoundation.Bosonic.Gaussian.unitaryToSymplectic_isSymplectic_and_orthogonal`:
  `Uᴴ * U = 1 → IsSymplectic (unitaryToSymplectic U) ∧ (unitaryToSymplectic U)ᵀ * unitaryToSymplectic U = 1`.
* `QITFoundation.Bosonic.Gaussian.PassiveLossyChannel.apply_cascade`: exact cascading of
  multi-mode Heisenberg–Langevin channels on tensor-product environments.
-/

open Matrix
open scoped ComplexOrder ComplexConjugate BigOperators

noncomputable section

namespace QITFoundation.Bosonic.Gaussian

/-- Quadrature index for `n` bosonic modes: `inl k` is position `q_k`, `inr k` is momentum `p_k`. -/
abbrev ModeIdx (n : ℕ) := Fin n ⊕ Fin n

/-! ## Canonical Symplectic Form and Symplectic Group -/

/-- Canonical `2n × 2n` symplectic form matrix `Ω = [[0, I], [-I, 0]]`. -/
def omegaMatrix (n : ℕ) : Matrix (ModeIdx n) (ModeIdx n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem omegaMatrix_transpose (n : ℕ) : (omegaMatrix n)ᵀ = -(omegaMatrix n) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · by_cases hij : i = j
      · subst hij; simp [omegaMatrix, Matrix.fromBlocks, Matrix.transpose_apply]
      · simp [omegaMatrix, Matrix.fromBlocks, Matrix.transpose_apply, hij, Ne.symm hij]

theorem omegaMatrix_sq (n : ℕ) : omegaMatrix n * omegaMatrix n = -1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · by_cases hij : i = j
      · subst hij; simp [omegaMatrix, Matrix.fromBlocks_multiply]
      · simp [omegaMatrix, Matrix.fromBlocks_multiply, hij]

/-- Hermitian imaginary symplectic matrix `i Ω` on `ℂ^{2n}`. -/
def iOmegaMatrix (n : ℕ) : Matrix (ModeIdx n) (ModeIdx n) ℂ :=
  Complex.I • (omegaMatrix n).map Complex.ofReal

theorem iOmegaMatrix_isHermitian (n : ℕ) : (iOmegaMatrix n).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · by_cases hij : i = j
      · subst hij; simp [iOmegaMatrix, omegaMatrix, Matrix.fromBlocks, Matrix.conjTranspose_apply]
      · simp [iOmegaMatrix, omegaMatrix, Matrix.fromBlocks, Matrix.conjTranspose_apply,
          hij, Ne.symm hij]

/-- Symplectic predicate: `S * Ω * Sᵀ = Ω`. -/
def IsSymplectic {n : ℕ} (S : Matrix (ModeIdx n) (ModeIdx n) ℝ) : Prop :=
  S * omegaMatrix n * Sᵀ = omegaMatrix n

theorem omegaMatrix_eq_neg_J (n : ℕ) :
    omegaMatrix n = -Matrix.J (Fin n) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · by_cases hij : i = j
      · subst hij; simp [omegaMatrix, Matrix.J, Matrix.fromBlocks]
      · simp [omegaMatrix, Matrix.J, Matrix.fromBlocks, hij]

theorem isSymplectic_iff_mem_symplecticGroup {n : ℕ}
    {S : Matrix (ModeIdx n) (ModeIdx n) ℝ} :
    IsSymplectic S ↔ S ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [IsSymplectic, SymplecticGroup.mem_iff, omegaMatrix_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- View an `IsSymplectic` matrix as an element of Mathlib's `Matrix.symplecticGroup (Fin n) ℝ`. -/
def toSymplecticGroup {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨S, isSymplectic_iff_mem_symplecticGroup.mp hS⟩

theorem isSymplectic_one (n : ℕ) :
    IsSymplectic (1 : Matrix (ModeIdx n) (ModeIdx n) ℝ) := by
  simp [IsSymplectic]

theorem isSymplectic_mul {n : ℕ} {S₁ S₂ : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (h₁ : IsSymplectic S₁) (h₂ : IsSymplectic S₂) : IsSymplectic (S₁ * S₂) := by
  unfold IsSymplectic at *
  rw [Matrix.transpose_mul]
  calc
    (S₁ * S₂) * omegaMatrix n * (S₂ᵀ * S₁ᵀ)
      = S₁ * (S₂ * omegaMatrix n * S₂ᵀ) * S₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = S₁ * omegaMatrix n * S₁ᵀ := by rw [h₂]
    _ = omegaMatrix n := h₁

theorem IsSymplectic.isUnit_det {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : IsUnit S.det :=
  SymplecticGroup.symplectic_det (isSymplectic_iff_mem_symplecticGroup.mp hS)

theorem IsSymplectic.isUnit {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : IsUnit S :=
  ⟨⟨S, S⁻¹, Matrix.mul_nonsing_inv S hS.isUnit_det, Matrix.nonsing_inv_mul S hS.isUnit_det⟩, rfl⟩

theorem IsSymplectic.det_eq_one {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : S.det = 1 :=
  SymplecticGroup.det_eq_one (isSymplectic_iff_mem_symplecticGroup.mp hS)

theorem IsSymplectic.transpose {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : IsSymplectic Sᵀ :=
  isSymplectic_iff_mem_symplecticGroup.mpr
    (SymplecticGroup.transpose_mem (isSymplectic_iff_mem_symplecticGroup.mp hS))

theorem IsSymplectic.inv {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : IsSymplectic S⁻¹ := by
  rw [isSymplectic_iff_mem_symplecticGroup]
  let g : Matrix.symplecticGroup (Fin n) ℝ := toSymplecticGroup hS
  have hinv : (↑g⁻¹ : Matrix (ModeIdx n) (ModeIdx n) ℝ) = S⁻¹ :=
    SymplecticGroup.coe_inv' g
  rw [← hinv]
  exact g⁻¹.2

theorem isSymplectic_inv {n : ℕ} {S : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hS : IsSymplectic S) : IsSymplectic S⁻¹ := hS.inv

/-- Single-mode squeezer `S(r) = diag(e^{-r}, e^r)`. -/
def singleModeSqueezer (r : ℝ) : Matrix (ModeIdx 1) (ModeIdx 1) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ => Real.exp (-r)) 0 0
    (Matrix.diagonal fun _ => Real.exp r)

theorem isSymplectic_singleModeSqueezer (r : ℝ) : IsSymplectic (singleModeSqueezer r) := by
  unfold IsSymplectic singleModeSqueezer omegaMatrix
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp
  · fin_cases i; fin_cases j
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.diagonal_transpose, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
      Matrix.mul_neg, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · fin_cases i; fin_cases j
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.diagonal_transpose, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · simp

/-- Single-mode phase rotation `R(φ) = [[cos φ, sin φ], [-sin φ, cos φ]]`. -/
def phaseShifter (φ : ℝ) : Matrix (ModeIdx 1) (ModeIdx 1) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ => Real.cos φ)
    (Matrix.diagonal fun _ => Real.sin φ)
    (Matrix.diagonal fun _ => -Real.sin φ)
    (Matrix.diagonal fun _ => Real.cos φ)

theorem isSymplectic_phaseShifter (φ : ℝ) : IsSymplectic (phaseShifter φ) := by
  unfold IsSymplectic phaseShifter omegaMatrix
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    fin_cases i; fin_cases j
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.mul_apply]
    linarith [Real.sin_sq_add_cos_sq φ]

/-- Two-mode beam-splitter symplectic matrix `[[cos θ, -sin θ; sin θ, cos θ] ⊕ [cos θ, -sin θ; sin θ, cos θ]]`. -/
def beamSplitterSymplectic (θ : ℝ) : Matrix (ModeIdx 2) (ModeIdx 2) ℝ :=
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  Matrix.fromBlocks R 0 0 R

theorem isSymplectic_beamSplitterSymplectic (θ : ℝ) :
    IsSymplectic (beamSplitterSymplectic θ) := by
  unfold IsSymplectic beamSplitterSymplectic omegaMatrix
  set R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  have hRR : R * Rᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    · nlinarith [Real.sin_sq_add_cos_sq θ]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_neg, neg_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_one, hRR]

/-! ## Uncertainty Matrix and Bona-Fide Gaussian States -/

/-- Hermitian quantum uncertainty matrix `covMat + i Ω`. -/
def uncertaintyMatrix {n : ℕ} (covMat : Matrix (ModeIdx n) (ModeIdx n) ℝ) :
    Matrix (ModeIdx n) (ModeIdx n) ℂ :=
  covMat.map Complex.ofReal + iOmegaMatrix n

theorem uncertaintyMatrix_isHermitian {n : ℕ} {covMat : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hCov : covMat.IsSymm) : (uncertaintyMatrix covMat).IsHermitian := by
  refine IsHermitian.add ?_ (iOmegaMatrix_isHermitian n)
  ext i j
  have hij : covMat j i = covMat i j := congrArg (fun M : Matrix _ _ ℝ => M i j) hCov.eq
  simp [Matrix.conjTranspose_apply, hij]

/-- Bona-fide quantum Gaussian covariance predicate: `Σᵀ = Σ` and `Σ + iΩ ≥ 0`. -/
def IsBonaFideCovariance {n : ℕ} (covMat : Matrix (ModeIdx n) (ModeIdx n) ℝ) : Prop :=
  covMat.IsSymm ∧ (uncertaintyMatrix covMat).PosSemidef

/-- An `n`-mode bosonic Gaussian state `(d, Σ)` satisfying `Σᵀ = Σ` and `Σ + i Ω ≥ 0`. -/
structure GaussianState (n : ℕ) where
  mean : ModeIdx n → ℝ
  cov : Matrix (ModeIdx n) (ModeIdx n) ℝ
  cov_symm : cov.IsSymm
  bonafide : (uncertaintyMatrix cov).PosSemidef

namespace GaussianState

theorem isBonaFideCovariance {n : ℕ} (g : GaussianState n) : IsBonaFideCovariance g.cov :=
  ⟨g.cov_symm, g.bonafide⟩

private theorem complex_quad_conj_pair {n : ℕ} {covMat : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hCov : covMat.IsSymm) (v : ModeIdx n → ℂ) :
    star v ⬝ᵥ (uncertaintyMatrix covMat) *ᵥ v +
      star (star ∘ v) ⬝ᵥ (uncertaintyMatrix covMat) *ᵥ (star ∘ v) =
      (2 : ℂ) * (star v ⬝ᵥ (covMat.map Complex.ofReal) *ᵥ v) := by
  have h1 : star (star ∘ v) ⬝ᵥ (covMat.map Complex.ofReal) *ᵥ (star ∘ v) =
      star v ⬝ᵥ (covMat.map Complex.ofReal) *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Pi.star_apply, star_star,
      Matrix.map_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : covMat i j = covMat j i := by
      simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix _ _ ℝ => M j i) hCov.eq
    rw [hij]
    ring
  have h2 : star (star ∘ v) ⬝ᵥ (iOmegaMatrix n) *ᵥ (star ∘ v) =
      -(star v ⬝ᵥ (iOmegaMatrix n) *ᵥ v) := by
    simp only [iOmegaMatrix, dotProduct, Matrix.mulVec, Function.comp_apply, Pi.star_apply,
      star_star, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : omegaMatrix n i j = -omegaMatrix n j i := by
      have ht := congrArg (fun M : Matrix _ _ ℝ => M j i) (omegaMatrix_transpose n)
      simpa [Matrix.transpose_apply] using ht
    rw [hij]
    push_cast
    ring
  simp only [uncertaintyMatrix, Matrix.add_mulVec, dotProduct_add]
  rw [h1, h2]
  ring

private theorem real_quad_im_zero {n : ℕ} {covMat : Matrix (ModeIdx n) (ModeIdx n) ℝ}
    (hCov : covMat.IsSymm) (v : ModeIdx n → ℂ) :
    (star v ⬝ᵥ (covMat.map Complex.ofReal) *ᵥ v).im = 0 := by
  have hHerm : (covMat.map Complex.ofReal).IsHermitian := by
    ext i j
    have hij : covMat j i = covMat i j := congrArg (fun M : Matrix _ _ ℝ => M i j) hCov.eq
    simp [Matrix.conjTranspose_apply, hij]
  have hconj := hHerm.star_dotProduct_mulVec_comm v v
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Any bona-fide Gaussian covariance matrix `Σ` (`Σ + iΩ ≥ 0`) is positive semidefinite over `ℝ`. -/
theorem cov_posSemidef {n : ℕ} (g : GaussianState n) : g.cov.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg g.cov_symm fun x => ?_
  let v : ModeIdx n → ℂ := fun i => (x i : ℂ)
  have hv1 := g.bonafide.dotProduct_mulVec_nonneg v
  have hv2 := g.bonafide.dotProduct_mulVec_nonneg (star ∘ v)
  have hsum : (0 : ℂ) ≤ star v ⬝ᵥ uncertaintyMatrix g.cov *ᵥ v +
      star (star ∘ v) ⬝ᵥ uncertaintyMatrix g.cov *ᵥ (star ∘ v) := add_nonneg hv1 hv2
  rw [complex_quad_conj_pair g.cov_symm v] at hsum
  have hre := (Complex.nonneg_iff.mp hsum).1
  have hquad : (star v ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ v).re = x ⬝ᵥ g.cov *ᵥ x := by
    have hcast : star v ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ v = ((x ⬝ᵥ g.cov *ᵥ x : ℝ) : ℂ) := by
      simp only [v, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal]
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have him : ((2 : ℂ) * (star v ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ v)).re =
      2 * (x ⬝ᵥ g.cov *ᵥ x) := by
    rw [Complex.mul_re, hquad]
    simp [real_quad_im_zero g.cov_symm v]
  rw [him] at hre
  simpa only [star_trivial] using (by linarith : 0 ≤ x ⬝ᵥ g.cov *ᵥ x)

private theorem complex_uncertainty_posDef_helper {n : ℕ} (g : GaussianState n)
    (x : ModeIdx n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ g.cov *ᵥ x := by
  have hge : 0 ≤ x ⬝ᵥ g.cov *ᵥ x := g.cov_posSemidef.dotProduct_mulVec_nonneg x
  by_contra hlt
  have hzero : x ⬝ᵥ g.cov *ᵥ x = 0 := le_antisymm (not_lt.mp hlt) hge
  let u : ModeIdx n → ℂ := fun i => (x i : ℂ)
  let w : ModeIdx n → ℝ := omegaMatrix n *ᵥ x
  let z₀ : ModeIdx n → ℂ := fun i => Complex.I * (w i : ℂ)
  have hu : star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ u = 0 := by
    have hCovu : star u ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ u = 0 := by
      have : star u ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ u = ((x ⬝ᵥ g.cov *ᵥ x : ℝ) : ℂ) := by
        simp only [u, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
          Complex.conj_ofReal]
        push_cast; rfl
      rw [this, hzero, Complex.ofReal_zero]
    have hΩu : star u ⬝ᵥ (iOmegaMatrix n) *ᵥ u = 0 := by
      have ht : x ⬝ᵥ (omegaMatrix n *ᵥ x) = 0 := by
        have h1 : x ⬝ᵥ (omegaMatrix n *ᵥ x) = -(x ⬝ᵥ (omegaMatrix n *ᵥ x)) := by
          calc
            x ⬝ᵥ (omegaMatrix n *ᵥ x)
              = (omegaMatrix n)ᵀ *ᵥ x ⬝ᵥ x := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = -(omegaMatrix n *ᵥ x) ⬝ᵥ x := by rw [omegaMatrix_transpose, Matrix.neg_mulVec]
            _ = -(x ⬝ᵥ (omegaMatrix n *ᵥ x)) := by rw [neg_dotProduct, dotProduct_comm]
        linarith
      have hΩc : star u ⬝ᵥ (iOmegaMatrix n) *ᵥ u =
          Complex.I * ((x ⬝ᵥ (omegaMatrix n *ᵥ x) : ℝ) : ℂ) := by
        simp only [iOmegaMatrix, u, dotProduct, Matrix.mulVec, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
        push_cast
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hΩc, ht, Complex.ofReal_zero, mul_zero]
    simp only [uncertaintyMatrix, Matrix.add_mulVec, dotProduct_add, hCovu, hΩu, add_zero]
  have hcross : (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀).re = x ⬝ᵥ x := by
    have hCovPart : (star u ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ z₀).re = 0 := by
      have eqI : star u ⬝ᵥ (g.cov.map Complex.ofReal) *ᵥ z₀ =
          Complex.I * ((x ⬝ᵥ (g.cov *ᵥ w) : ℝ) : ℂ) := by
        simp only [u, z₀, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal]
        push_cast
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [eqI]
      simp
    have hΩ : (star u ⬝ᵥ (iOmegaMatrix n) *ᵥ z₀).re = x ⬝ᵥ x := by
      have hsq : x ⬝ᵥ (omegaMatrix n *ᵥ w) = -(x ⬝ᵥ x) := by
        rw [Matrix.mulVec_mulVec, omegaMatrix_sq, Matrix.neg_mulVec, Matrix.one_mulVec,
          dotProduct_neg]
      have eqΩ : star u ⬝ᵥ (iOmegaMatrix n) *ᵥ z₀ = -((x ⬝ᵥ (omegaMatrix n *ᵥ w) : ℝ) : ℂ) := by
        simp only [iOmegaMatrix, u, z₀, dotProduct, Matrix.mulVec, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
        push_cast
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc
          (x i : ℂ) * (Complex.I * (omegaMatrix n i j : ℂ) * (Complex.I * (w j : ℂ)))
            = (Complex.I * Complex.I) * ((x i : ℂ) * (omegaMatrix n i j : ℂ) * (w j : ℂ)) := by ring
          _ = -((x i : ℂ) * ((omegaMatrix n i j : ℂ) * (w j : ℂ))) := by
            rw [Complex.I_mul_I]; ring
      rw [eqΩ, hsq]
      simp
    simp only [uncertaintyMatrix, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hCovPart, hΩ,
      zero_add]
  have hnorm_pos : 0 < x ⬝ᵥ x := by
    have hle : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    refine lt_of_le_of_ne hle fun heq => hx ?_
    ext i
    have hsq0 : x i * x i = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j)) |>.mp heq.symm
      exact this i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq0
  set c : ℝ := (star z₀ ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀).re
  let t : ℝ := -(c + 1) / (2 * (x ⬝ᵥ x))
  let v : ModeIdx n → ℂ := (t : ℂ) • u + z₀
  have hv := (Complex.nonneg_iff.mp (g.bonafide.dotProduct_mulVec_nonneg v)).1
  have hHerm : (uncertaintyMatrix g.cov).IsHermitian := g.bonafide.isHermitian
  have hswap : star z₀ ⬝ᵥ uncertaintyMatrix g.cov *ᵥ u =
      star (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀) := by
    simpa using (hHerm.star_dotProduct_mulVec_comm u z₀).symm
  have hexpand : star v ⬝ᵥ uncertaintyMatrix g.cov *ᵥ v =
      ((t : ℂ) * (t : ℂ)) * (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ u) +
        (t : ℂ) * (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀ +
          star (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀)) +
        (star z₀ ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀) := by
    simp only [v, star_add, star_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hswap]
    ring
  rw [hexpand, hu, mul_zero, zero_add] at hv
  have hconj_add : (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀ +
      star (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀)).re =
      2 * (star u ⬝ᵥ uncertaintyMatrix g.cov *ᵥ z₀).re := by
    simp; ring
  have hre : (0 : ℝ) ≤ t * (2 * (x ⬝ᵥ x)) + c := by
    simpa [c, hcross, hconj_add, Complex.add_re, Complex.mul_re, two_mul] using hv
  have hval : t * (2 * (x ⬝ᵥ x)) + c = -1 := by
    dsimp [t]
    have h2ne : 2 * (x ⬝ᵥ x) ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Every bona-fide Gaussian covariance matrix `Σ` (`Σ + iΩ ≥ 0`) is strictly positive definite. -/
theorem cov_posDef {n : ℕ} (g : GaussianState n) : g.cov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨g.cov_symm, fun x hx => ?_⟩
  simpa using complex_uncertainty_posDef_helper g x hx

/-- Every quadrature variance `Σ_{ii}` of a bona-fide Gaussian state is strictly positive. -/
theorem diag_pos {n : ℕ} (g : GaussianState n) (i : ModeIdx n) : 0 < g.cov i i := by
  simpa using g.cov_posDef.diag_pos (i := i)

/-- **Single-mode Robertson–Schrödinger uncertainty relation**: for any `GaussianState 1`,
`1 ≤ σ_qq * σ_pp - σ_qp²`. -/
theorem singleMode_robertson_schrodinger (g : GaussianState 1) :
    1 ≤ g.cov (Sum.inl 0) (Sum.inl 0) * g.cov (Sum.inr 0) (Sum.inr 0) -
      g.cov (Sum.inl 0) (Sum.inr 0) ^ 2 := by
  set a : ℝ := g.cov (Sum.inl 0) (Sum.inl 0)
  set b : ℝ := g.cov (Sum.inl 0) (Sum.inr 0)
  set c : ℝ := g.cov (Sum.inr 0) (Sum.inr 0)
  have ha : 0 < a := g.diag_pos (Sum.inl 0)
  have hba : g.cov (Sum.inr 0) (Sum.inl 0) = b := by
    simpa [b] using congrArg (fun M : Matrix _ _ ℝ => M (Sum.inl 0) (Sum.inr 0)) g.cov_symm.eq
  let v : ModeIdx 1 → ℂ := Sum.elim (fun _ => (b : ℂ) + Complex.I) (fun _ => -(a : ℂ))
  have hv := (Complex.nonneg_iff.mp (g.bonafide.dotProduct_mulVec_nonneg v)).1
  have hform : star v ⬝ᵥ uncertaintyMatrix g.cov *ᵥ v = ((a * (a * c - b ^ 2 - 1) : ℝ) : ℂ) := by
    simp only [uncertaintyMatrix, iOmegaMatrix, omegaMatrix, dotProduct, Matrix.mulVec,
      Fintype.sum_sum_type, Fin.sum_univ_one, v, Sum.elim_inl, Sum.elim_inr,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply, hba,
      Pi.star_apply, Complex.star_def, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I,
      smul_eq_mul]
    have hcpx : ((b : ℂ) + -Complex.I) * ((((a : ℂ) + 0) * ((b : ℂ) + Complex.I)) +
          (((b : ℂ) + Complex.I * 1) * (-(a : ℂ)))) +
        -(a : ℂ) * ((((b : ℂ) + Complex.I * (-1)) * ((b : ℂ) + Complex.I)) +
          (((c : ℂ) + 0) * (-(a : ℂ)))) =
        ((a * (a * c - b ^ 2 - 1) : ℝ) : ℂ) := by
      push_cast
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        ((b : ℂ) + -Complex.I) * ((((a : ℂ) + 0) * ((b : ℂ) + Complex.I)) +
              (((b : ℂ) + Complex.I * 1) * (-(a : ℂ)))) +
            -(a : ℂ) * ((((b : ℂ) + Complex.I * (-1)) * ((b : ℂ) + Complex.I)) +
              (((c : ℂ) + 0) * (-(a : ℂ))))
          = -(a : ℂ) * ((b : ℂ) ^ 2 - Complex.I ^ 2 - (a : ℂ) * (c : ℂ)) := by ring
        _ = ((a : ℂ) * ((a : ℂ) * (c : ℂ) - (b : ℂ) ^ 2 - 1)) := by
          rw [hi2]; ring
    simpa [a, b, c] using hcpx
  rw [hform, Complex.ofReal_re] at hv
  nlinarith

/-- **Single-mode Heisenberg quadrature bound**: `1 ≤ σ_qq * σ_pp`. -/
theorem singleMode_heisenberg (g : GaussianState 1) :
    1 ≤ g.cov (Sum.inl 0) (Sum.inl 0) * g.cov (Sum.inr 0) (Sum.inr 0) := by
  have hrs := singleMode_robertson_schrodinger g
  have hsq : 0 ≤ g.cov (Sum.inl 0) (Sum.inr 0) ^ 2 := sq_nonneg _
  linarith

end GaussianState

/-! ## Explicit Physical States and Gaussian Channels -/

/-- `n`-mode vacuum state `(0, I)`. -/
def vacuum (n : ℕ) : GaussianState n where
  mean := 0
  cov := 1
  cov_symm := Matrix.isHermitian_one
  bonafide := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · exact uncertaintyMatrix_isHermitian (covMat := (1 : Matrix (ModeIdx n) (ModeIdx n) ℝ))
        Matrix.isHermitian_one
    · let u : ModeIdx n → ℂ := v + Complex.I • ((omegaMatrix n).map Complex.ofReal *ᵥ v)
      have hnorm : star u ⬝ᵥ u = (2 : ℂ) * (star v ⬝ᵥ uncertaintyMatrix (1 : Matrix _ _ ℝ) *ᵥ v) := by
        have hΩHerm_aux : ∀ x y : ModeIdx n → ℂ,
            star ((omegaMatrix n).map Complex.ofReal *ᵥ x) ⬝ᵥ y =
              -(star x ⬝ᵥ ((omegaMatrix n).map Complex.ofReal *ᵥ y)) := by
          intro x y
          rw [Matrix.star_mulVec]
          have hct : ((omegaMatrix n).map Complex.ofReal)ᴴ =
              -((omegaMatrix n).map Complex.ofReal) := by
            ext i j
            have ht := congrArg (fun M : Matrix _ _ ℝ => M i j) (omegaMatrix_transpose n)
            simp [Matrix.conjTranspose_apply] at ht ⊢
            exact_mod_cast (by simpa [Matrix.transpose_apply] using ht : omegaMatrix n j i = -omegaMatrix n i j)
          rw [hct, Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]
        have h1 : star u ⬝ᵥ u =
            star v ⬝ᵥ v +
              Complex.I * (star v ⬝ᵥ ((omegaMatrix n).map Complex.ofReal *ᵥ v)) -
              Complex.I * (star ((omegaMatrix n).map Complex.ofReal *ᵥ v) ⬝ᵥ v) +
              (star ((omegaMatrix n).map Complex.ofReal *ᵥ v) ⬝ᵥ
                ((omegaMatrix n).map Complex.ofReal *ᵥ v)) := by
          simp only [u, star_add, star_smul, Complex.star_def,
            Complex.conj_I, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul]
          ring_nf
          simp only [Complex.I_sq]
          ring
        have h2 := hΩHerm_aux v v
        have h3 := hΩHerm_aux v ((omegaMatrix n).map Complex.ofReal *ᵥ v)
        have hΩsq : ((omegaMatrix n).map Complex.ofReal) *ᵥ ((omegaMatrix n).map Complex.ofReal *ᵥ v) =
            -v := by
          change ((omegaMatrix n).map Complex.ofRealHom) *ᵥ
              ((omegaMatrix n).map Complex.ofRealHom *ᵥ v) = -v
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := Complex.ofRealHom)]
          simp only [omegaMatrix_sq]
          have hneg1 : (-1 : Matrix (ModeIdx n) (ModeIdx n) ℝ).map Complex.ofRealHom = -1 := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hneg1, Matrix.neg_mulVec, Matrix.one_mulVec]
        rw [h2, h3, hΩsq, dotProduct_neg] at h1
        have hmap1 : (1 : Matrix (ModeIdx n) (ModeIdx n) ℝ).map Complex.ofReal = 1 := by
          ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have hM : star v ⬝ᵥ uncertaintyMatrix (1 : Matrix _ _ ℝ) *ᵥ v =
            star v ⬝ᵥ v + Complex.I * (star v ⬝ᵥ ((omegaMatrix n).map Complex.ofReal *ᵥ v)) := by
          simp only [uncertaintyMatrix, iOmegaMatrix, Matrix.add_mulVec, dotProduct_add,
            hmap1, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [h1, hM]
        ring
      have h0 : (0 : ℂ) ≤ star u ⬝ᵥ u := by
        simp only [dotProduct]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
      rw [hnorm] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      have him : (star v ⬝ᵥ uncertaintyMatrix (1 : Matrix _ _ ℝ) *ᵥ v).im = 0 := by
        have hc := (uncertaintyMatrix_isHermitian (covMat := (1 : Matrix (ModeIdx n) (ModeIdx n) ℝ))
          Matrix.isHermitian_one).star_dotProduct_mulVec_comm v v
        have hi := congrArg Complex.im hc
        simp only [Complex.star_def, Complex.conj_im] at hi
        linarith
      rw [Complex.nonneg_iff]
      refine ⟨by simpa [Complex.mul_re, him] using hre, him.symm⟩

/-- `n`-mode uncorrelated thermal state with quadrature variances `ν_k ≥ 1`. -/
def thermal (n : ℕ) (ν : Fin n → ℝ) (hν : ∀ k, 1 ≤ ν k) : GaussianState n where
  mean := 0
  cov := Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν)
  cov_symm := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · by_cases hij : i = j
        · subst hij; simp [Matrix.fromBlocks]
        · simp [Matrix.fromBlocks, hij, Ne.symm hij]
  bonafide := by
    have hHerm : (uncertaintyMatrix
        (Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν))).IsHermitian := by
      refine uncertaintyMatrix_isHermitian ?_
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        · by_cases hij : i = j
          · subst hij; simp [Matrix.fromBlocks]
          · simp [Matrix.fromBlocks, hij, Ne.symm hij]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    let D : Matrix (ModeIdx n) (ModeIdx n) ℝ :=
      Matrix.fromBlocks (Matrix.diagonal fun k => ν k - 1) 0 0 (Matrix.diagonal fun k => ν k - 1)
    have hD : (D.map Complex.ofReal).PosSemidef := by
      have hdsym : D.IsSymm := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          · by_cases hij : i = j
            · subst hij; simp [D]
            · simp [D, hij, Ne.symm hij]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
          ext i j
          rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply,
            Complex.star_def, Complex.conj_ofReal]
          congr 1
          simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix _ _ ℝ => M i j) hdsym.eq)
        fun x => ?_
      have hquad : star x ⬝ᵥ (D.map Complex.ofReal) *ᵥ x =
          ∑ k : Fin n, (((ν k - 1 : ℝ) : ℂ) * (star (x (Sum.inl k)) * x (Sum.inl k) +
            star (x (Sum.inr k)) * x (Sum.inr k))) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.map_apply,
          D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Complex.ofReal_zero, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.star_apply, Matrix.diagonal_apply, apply_ite Complex.ofReal, Complex.ofReal_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        push_cast; ring
      rw [hquad]
      refine Finset.sum_nonneg fun k _ => mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr (hν k))) ?_
      refine add_nonneg ?_ ?_ <;>
        (rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]; exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _))
    have hsum : uncertaintyMatrix (Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν)) =
        D.map Complex.ofReal + uncertaintyMatrix (1 : Matrix _ _ ℝ) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        · by_cases hij : i = j
          · subst hij; simp [D, uncertaintyMatrix, iOmegaMatrix, omegaMatrix, Matrix.fromBlocks]
          · simp [D, uncertaintyMatrix, iOmegaMatrix, Matrix.fromBlocks, hij]
    rw [hsum, Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hD.dotProduct_mulVec_nonneg v) ((vacuum n).bonafide.dotProduct_mulVec_nonneg v)

/-- Symplectic Gaussian unitary image of `g` under `(d₀, S)` (`d' = d₀ + S d`, `Σ' = S Σ Sᵀ`). -/
def symplecticMap {n : ℕ} (d₀ : ModeIdx n → ℝ) (S : Matrix (ModeIdx n) (ModeIdx n) ℝ)
    (hS : IsSymplectic S) (g : GaussianState n) : GaussianState n where
  mean := d₀ + S *ᵥ g.mean
  cov := S * g.cov * Sᵀ
  cov_symm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      g.cov_symm.eq, Matrix.mul_assoc]
  bonafide := by
    let SC : Matrix (ModeIdx n) (ModeIdx n) ℂ := S.map Complex.ofReal
    have hST : SCᴴ = (Sᵀ).map Complex.ofReal := by
      ext i j; simp [SC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hcong : uncertaintyMatrix (S * g.cov * Sᵀ) = SC * uncertaintyMatrix g.cov * SCᴴ := by
      rw [hST]
      simp only [uncertaintyMatrix, iOmegaMatrix, Matrix.mul_add, Matrix.add_mul, SC]
      congr 1
      · change ((S * g.cov * Sᵀ).map Complex.ofRealHom) =
            S.map Complex.ofRealHom * g.cov.map Complex.ofRealHom * (Sᵀ).map Complex.ofRealHom
        simp only [Matrix.map_mul, Matrix.mul_assoc]
      · rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        change ((omegaMatrix n).map Complex.ofRealHom) =
            S.map Complex.ofRealHom * (omegaMatrix n).map Complex.ofRealHom * (Sᵀ).map Complex.ofRealHom
        rw [← Matrix.map_mul, ← Matrix.map_mul]
        congr 1
        exact hS.symm
    rw [hcong]
    exact g.bonafide.mul_mul_conjTranspose_same SC

theorem GaussianState.ext_fields {n : ℕ} {g₁ g₂ : GaussianState n}
    (hm : g₁.mean = g₂.mean) (hc : g₁.cov = g₂.cov) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hm; cases hc; rfl

theorem symplecticMap_inv {n : ℕ} (d₀ : ModeIdx n → ℝ)
    (S : Matrix (ModeIdx n) (ModeIdx n) ℝ) (hS : IsSymplectic S) (g : GaussianState n) :
    symplecticMap (-S⁻¹ *ᵥ d₀) S⁻¹ hS.inv (symplecticMap d₀ S hS g) = g := by
  have hu : IsUnit S.det := hS.isUnit_det
  have huT : IsUnit Sᵀ.det := by rw [Matrix.det_transpose]; exact hu
  refine GaussianState.ext_fields ?_ ?_
  · simp only [symplecticMap, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [Matrix.neg_mulVec, neg_add_cancel_left]
  · simp only [symplecticMap, Matrix.transpose_nonsing_inv]
    calc
      S⁻¹ * (S * g.cov * Sᵀ) * (Sᵀ)⁻¹
          = (S⁻¹ * S) * g.cov * (Sᵀ * (Sᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * g.cov * 1 := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ huT]
      _ = g.cov := by simp only [Matrix.one_mul, Matrix.mul_one]

theorem symplecticMap_mul {n : ℕ} (d₁ d₂ : ModeIdx n → ℝ)
    (S₁ S₂ : Matrix (ModeIdx n) (ModeIdx n) ℝ)
    (hS₁ : IsSymplectic S₁) (hS₂ : IsSymplectic S₂) (g : GaussianState n) :
    symplecticMap d₂ S₂ hS₂ (symplecticMap d₁ S₁ hS₁ g) =
      symplecticMap (d₂ + S₂ *ᵥ d₁) (S₂ * S₁) (isSymplectic_mul hS₂ hS₁) g := by
  refine GaussianState.ext_fields ?_ ?_
  · simp [symplecticMap, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  · simp [symplecticMap, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Single-mode squeezed vacuum state `|r⟩` with `cov = diag(e^{-2r}, e^{2r})`. -/
def squeezedSingleMode (r : ℝ) : GaussianState 1 :=
  symplecticMap 0 (singleModeSqueezer r) (isSymplectic_singleModeSqueezer r) (vacuum 1)

theorem squeezedSingleMode_cov_qq (r : ℝ) :
    (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inl 0) = Real.exp (-2 * r) := by
  simp only [squeezedSingleMode, symplecticMap, vacuum, Matrix.mul_one, singleModeSqueezer,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  rw [← Real.exp_add]
  ring_nf

theorem squeezedSingleMode_cov_pp (r : ℝ) :
    (squeezedSingleMode r).cov (Sum.inr 0) (Sum.inr 0) = Real.exp (2 * r) := by
  simp only [squeezedSingleMode, symplecticMap, vacuum, Matrix.mul_one, singleModeSqueezer,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_apply₂₂,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  rw [← Real.exp_add]
  ring_nf

theorem squeezedSingleMode_cov_qp (r : ℝ) :
    (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inr 0) = 0 := by
  simp [squeezedSingleMode, symplecticMap, vacuum, singleModeSqueezer]

/-- Minimum-uncertainty saturation of the squeezed single-mode state:
`σ_qq σ_pp - σ_qp² = 1`. -/
theorem squeezedSingleMode_saturates (r : ℝ) :
    (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inl 0) *
        (squeezedSingleMode r).cov (Sum.inr 0) (Sum.inr 0) -
      (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inr 0) ^ 2 = 1 := by
  rw [squeezedSingleMode_cov_qq, squeezedSingleMode_cov_pp, squeezedSingleMode_cov_qp]
  rw [← Real.exp_add]
  simp

/-- Thermal-attenuator (lossy/noisy) Gaussian channel: transmissivity `η ∈ [0, 1]` mixes signal `g`
with environment `gEnv` (`Σ' = η Σ + (1 - η) Σ_env`, `d' = √η d + √(1 - η) d_env`). -/
def thermalAttenuator {n : ℕ} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (g gEnv : GaussianState n) : GaussianState n where
  mean := Real.sqrt η • g.mean + Real.sqrt (1 - η) • gEnv.mean
  cov := η • g.cov + (1 - η) • gEnv.cov
  cov_symm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      g.cov_symm.eq, gEnv.cov_symm.eq]
  bonafide := by
    have hdecomp : uncertaintyMatrix (η • g.cov + (1 - η) • gEnv.cov) =
        (η : ℂ) • uncertaintyMatrix g.cov + ((1 - η : ℝ) : ℂ) • uncertaintyMatrix gEnv.cov := by
      ext i j
      simp only [uncertaintyMatrix, iOmegaMatrix, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      push_cast
      ring
    have hHerm : (uncertaintyMatrix (η • g.cov + (1 - η) • gEnv.cov)).IsHermitian :=
      uncertaintyMatrix_isHermitian (by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
          g.cov_symm.eq, gEnv.cov_symm.eq])
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    rw [hdecomp, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg
      (mul_nonneg (Complex.zero_le_real.mpr hη0) (g.bonafide.dotProduct_mulVec_nonneg v))
      (mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hη1))
        (gEnv.bonafide.dotProduct_mulVec_nonneg v))

/-- Phase-insensitive thermal attenuator channel coupling signal `g` with a zero-mean thermal
environment `thermal n ν hν` (`ν_k ≥ 1`) at transmissivity `η ∈ [0, 1]`. -/
def pureThermalAttenuator {n : ℕ} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ν : Fin n → ℝ) (hν : ∀ k, 1 ≤ ν k) (g : GaussianState n) : GaussianState n :=
  thermalAttenuator η hη0 hη1 g (thermal n ν hν)

@[simp]
theorem thermalAttenuator_mean_one {n : ℕ} (g gEnv : GaussianState n) :
    (thermalAttenuator 1 zero_le_one le_rfl g gEnv).mean = g.mean := by
  simp [thermalAttenuator]

@[simp]
theorem thermalAttenuator_mean_zero {n : ℕ} (g gEnv : GaussianState n) :
    (thermalAttenuator 0 le_rfl zero_le_one g gEnv).mean = gEnv.mean := by
  simp [thermalAttenuator]

@[simp]
theorem thermalAttenuator_cov_one {n : ℕ} (g gEnv : GaussianState n) :
    (thermalAttenuator 1 zero_le_one le_rfl g gEnv).cov = g.cov := by
  simp [thermalAttenuator]

@[simp]
theorem thermalAttenuator_cov_zero {n : ℕ} (g gEnv : GaussianState n) :
    (thermalAttenuator 0 le_rfl zero_le_one g gEnv).cov = gEnv.cov := by
  simp [thermalAttenuator]

/-- Displaced `n`-mode Gaussian state `(d, g.cov)` obtained from `g` by displacement `d`. -/
def displaced {n : ℕ} (d : ModeIdx n → ℝ) (g : GaussianState n) : GaussianState n :=
  symplecticMap d 1 (isSymplectic_one n) g

@[simp]
theorem displaced_vacuum_mean {n : ℕ} (d : ModeIdx n → ℝ) :
    (displaced d (vacuum n)).mean = d := by
  simp [displaced, symplecticMap, vacuum]

/-- Concrete unequal-mean endpoint check on the actual `thermalAttenuator` constructor: at `η = 1`,
mixing signal `vacuum 1` (zero mean) with displaced environment `displaced (fun _ => 1) (vacuum 1)`
preserves the signal mean `0 ≠ 1` and signal covariance `1 ≠ 2`. -/
theorem thermalAttenuator_one_unequal_mean_cov :
    let g := vacuum 1
    let gEnv := displaced (fun _ => 1) (thermal 1 (fun _ => 2) (fun _ => by norm_num))
    (thermalAttenuator 1 zero_le_one le_rfl g gEnv).mean (Sum.inl 0) = 0 ∧
      (thermalAttenuator 1 zero_le_one le_rfl g gEnv).mean (Sum.inl 0) ≠ gEnv.mean (Sum.inl 0) ∧
      (thermalAttenuator 1 zero_le_one le_rfl g gEnv).cov (Sum.inl 0) (Sum.inl 0) = 1 ∧
      (thermalAttenuator 1 zero_le_one le_rfl g gEnv).cov (Sum.inl 0) (Sum.inl 0) ≠
        gEnv.cov (Sum.inl 0) (Sum.inl 0) := by
  intro g gEnv
  have hm : (thermalAttenuator 1 zero_le_one le_rfl g gEnv).mean (Sum.inl 0) = 0 := by
    simp [g, vacuum]
  have hmenv : gEnv.mean (Sum.inl 0) = 1 := by
    simp [gEnv, displaced, symplecticMap, thermal]
  have hc : (thermalAttenuator 1 zero_le_one le_rfl g gEnv).cov (Sum.inl 0) (Sum.inl 0) = 1 := by
    simp [g, vacuum]
  have hcenv : gEnv.cov (Sum.inl 0) (Sum.inl 0) = 2 := by
    simp [gEnv, displaced, symplecticMap, thermal]
  refine ⟨hm, ?_, hc, ?_⟩
  · rw [hm, hmenv]; norm_num
  · rw [hc, hcenv]; norm_num

/-! ## Multi-Mode Unitary-to-Symplectic Passive Embedding -/

/-- Real quadrature block matrix `[[Re A, -Im A], [Im A, Re A]]` induced by a complex
mode-operator matrix `A : Matrix (Fin M) (Fin N) ℂ`. -/
def quadratureMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (ModeIdx M) (ModeIdx N) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

/-- Passive `U(M) → Sp(2M, ℝ)` quadrature block embedding of an `M`-mode scattering matrix `U`. -/
abbrev unitaryToSymplectic {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  quadratureMatrix U

@[simp]
theorem quadratureMatrix_one (M : ℕ) :
    quadratureMatrix (1 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · by_cases hij : i = j <;> simp [quadratureMatrix, Matrix.fromBlocks, Matrix.one_apply, hij]

@[simp]
theorem unitaryToSymplectic_one (M : ℕ) :
    unitaryToSymplectic (1 : Matrix (Fin M) (Fin M) ℂ) = 1 :=
  quadratureMatrix_one M

theorem quadratureMatrix_add {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ) :
    quadratureMatrix (A + B) = quadratureMatrix A + quadratureMatrix B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [quadratureMatrix, Matrix.fromBlocks, add_comm]

theorem quadratureMatrix_mul {M K N : ℕ}
    (A : Matrix (Fin M) (Fin K) ℂ) (B : Matrix (Fin K) (Fin N) ℂ) :
    quadratureMatrix (A * B) = quadratureMatrix A * quadratureMatrix B := by
  unfold quadratureMatrix
  rw [Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.mul_apply, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
      first
      | · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
      | · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring

theorem unitaryToSymplectic_mul {M : ℕ} (U₁ U₂ : Matrix (Fin M) (Fin M) ℂ) :
    unitaryToSymplectic (U₁ * U₂) = unitaryToSymplectic U₁ * unitaryToSymplectic U₂ :=
  quadratureMatrix_mul U₁ U₂

theorem quadratureMatrix_conjTranspose {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    quadratureMatrix Aᴴ = (quadratureMatrix A)ᵀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [quadratureMatrix, Matrix.fromBlocks, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem unitaryToSymplectic_conjTranspose {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) :
    unitaryToSymplectic Uᴴ = (unitaryToSymplectic U)ᵀ :=
  quadratureMatrix_conjTranspose U

theorem quadratureMatrix_mul_omega {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    quadratureMatrix A * omegaMatrix N = omegaMatrix M * quadratureMatrix A := by
  unfold quadratureMatrix omegaMatrix
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero]

theorem unitaryToSymplectic_mul_omega {M : ℕ} (U : Matrix (Fin M) (Fin M) ℂ) :
    unitaryToSymplectic U * omegaMatrix M = omegaMatrix M * unitaryToSymplectic U :=
  quadratureMatrix_mul_omega U

/-- Every finite-dimensional unitary matrix `U` (`Uᴴ * U = 1`) embeds into both `Sp(2M, ℝ)`
(`IsSymplectic`) and `O(2M, ℝ)` (`Sᵀ * S = 1`). -/
theorem unitaryToSymplectic_isSymplectic_and_orthogonal {M : ℕ}
    {U : Matrix (Fin M) (Fin M) ℂ} (hU : Uᴴ * U = 1) :
    IsSymplectic (unitaryToSymplectic U) ∧
      (unitaryToSymplectic U)ᵀ * unitaryToSymplectic U = 1 := by
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hOrth : (unitaryToSymplectic U)ᵀ * unitaryToSymplectic U = 1 := by
    rw [← unitaryToSymplectic_conjTranspose, ← unitaryToSymplectic_mul, hU, unitaryToSymplectic_one]
  have hRight : unitaryToSymplectic U * (unitaryToSymplectic U)ᵀ = 1 := by
    rw [← unitaryToSymplectic_conjTranspose, ← unitaryToSymplectic_mul, hUUh,
      unitaryToSymplectic_one]
  refine ⟨?_, hOrth⟩
  unfold IsSymplectic
  rw [unitaryToSymplectic_mul_omega, Matrix.mul_assoc, hRight, Matrix.mul_one]

theorem isSymplectic_unitaryToSymplectic {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : Uᴴ * U = 1) : IsSymplectic (unitaryToSymplectic U) :=
  (unitaryToSymplectic_isSymplectic_and_orthogonal hU).1

theorem unitaryToSymplectic_orthogonal {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : Uᴴ * U = 1) : (unitaryToSymplectic U)ᵀ * unitaryToSymplectic U = 1 :=
  (unitaryToSymplectic_isSymplectic_and_orthogonal hU).2

theorem unitaryToSymplectic_mul_transpose {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : Uᴴ * U = 1) : unitaryToSymplectic U * (unitaryToSymplectic U)ᵀ = 1 := by
  rw [← unitaryToSymplectic_conjTranspose, ← unitaryToSymplectic_mul,
    mul_eq_one_comm.mp hU, unitaryToSymplectic_one]

/-- Complex 2-mode beam-splitter unitary matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def beamSplitterUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

theorem beamSplitterUnitary_unitary (θ : ℝ) :
    (beamSplitterUnitary θ)ᴴ * beamSplitterUnitary θ = 1 := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, beamSplitterUnitary, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- `beamSplitterSymplectic θ` is an exact instance of `unitaryToSymplectic`. -/
theorem beamSplitterSymplectic_eq_unitaryToSymplectic (θ : ℝ) :
    beamSplitterSymplectic θ = unitaryToSymplectic (beamSplitterUnitary θ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i <;> fin_cases j <;>
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, beamSplitterSymplectic,
          unitaryToSymplectic, quadratureMatrix, beamSplitterUnitary]

/-- Complex 1-mode phase-shifter unitary `[[exp (-i φ)]]`. -/
def phaseShifterUnitary (φ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  !![Complex.exp (-Complex.I * (φ : ℂ))]

theorem phaseShifterUnitary_unitary (φ : ℝ) :
    (phaseShifterUnitary φ)ᴴ * phaseShifterUnitary φ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [phaseShifterUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq]
  have hconj : star (Complex.exp (-Complex.I * (φ : ℂ))) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  rw [hconj, ← Complex.exp_add]
  simp

/-- `phaseShifter φ` is an exact instance of `unitaryToSymplectic`. -/
theorem phaseShifter_eq_unitaryToSymplectic (φ : ℝ) :
    phaseShifter φ = unitaryToSymplectic (phaseShifterUnitary φ) := by
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    rw [show -Complex.I * (φ : ℂ) = ((-(φ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hre : (Complex.exp (-(Complex.I * (φ : ℂ)))).re = Real.cos φ := by
    rw [← neg_mul, hexp]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : (Complex.exp (-(Complex.I * (φ : ℂ)))).im = -Real.sin φ := by
    rw [← neg_mul, hexp]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i; fin_cases j
      simp only [phaseShifter, unitaryToSymplectic, quadratureMatrix, phaseShifterUnitary,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, Matrix.map_apply, Matrix.neg_apply,
        Matrix.of_apply, Matrix.cons_val_fin_one]
      simp [hre, him]

/-- Forward complex 1-mode phase shift `phaseShifterUnitary (-φ) = [[exp (i φ)]]`.
Note sign convention: `phaseShifter φ` matches `exp (-i φ)` (`phaseShifterUnitary φ`), whereas
arm delays written `exp (+i φ)` correspond to `phaseShifter (-φ)` (`phaseShifterUnitary (-φ)`). -/
theorem phaseShifterUnitary_neg_eq (φ : ℝ) :
    phaseShifterUnitary (-φ) = !![Complex.exp (Complex.I * (φ : ℂ))] := by
  simp [phaseShifterUnitary]

/-- Complex 2-mode symmetric directional coupler unitary `[[c, i s], [i s, c]]` matching
integrated-photonics couplers with `+i s` cross coupling when `c ^ 2 + s ^ 2 = 1`. -/
def directionalCouplerUnitary (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ), Complex.I * (s : ℂ); Complex.I * (s : ℂ), (c : ℂ)]

theorem directionalCouplerUnitary_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (directionalCouplerUnitary c s)ᴴ * directionalCouplerUnitary c s = 1 := by
  have hcsC : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
    exact_mod_cast (by linarith [sq c, sq s] : c * c + s * s = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directionalCouplerUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.conj_ofReal]
  · calc (c : ℂ) * (c : ℂ) - Complex.I * (s : ℂ) * (Complex.I * (s : ℂ))
        = (c : ℂ) * (c : ℂ) - (Complex.I * Complex.I) * ((s : ℂ) * (s : ℂ)) := by ring
      _ = (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = 1 := hcsC
  · ring
  · ring
  · calc -(Complex.I * (s : ℂ) * (Complex.I * (s : ℂ))) + (c : ℂ) * (c : ℂ)
        = (c : ℂ) * (c : ℂ) - (Complex.I * Complex.I) * ((s : ℂ) * (s : ℂ)) := by ring
      _ = (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = 1 := hcsC

/-- Real `ModeIdx 2` symplectic matrix for a directional coupler `[[c, i s], [i s, c]]`. -/
noncomputable def directionalCouplerSymplectic (c s : ℝ) : Matrix (ModeIdx 2) (ModeIdx 2) ℝ :=
  unitaryToSymplectic (directionalCouplerUnitary c s)

theorem isSymplectic_directionalCouplerSymplectic {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsSymplectic (directionalCouplerSymplectic c s) :=
  isSymplectic_unitaryToSymplectic (directionalCouplerUnitary_unitary hcs)

theorem directionalCouplerSymplectic_mul_transpose {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    directionalCouplerSymplectic c s * (directionalCouplerSymplectic c s)ᵀ = 1 :=
  unitaryToSymplectic_mul_transpose (directionalCouplerUnitary_unitary hcs)

/-- Reindex `ModeIdx 2` `(q₀, q₁, p₀, p₁)` to interleaved mode-major quadrature order
`(q₀, p₀, q₁, p₁) : Fin 4`. -/
def modeIdxTwoInterleavedEquiv : ModeIdx 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inr 0 => 1
    | Sum.inl 1 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

/-- Interleaved `(q₀, p₀, q₁, p₁)` quadrature matrix of `directionalCouplerSymplectic c s`. -/
theorem directionalCouplerSymplectic_interleaved_eq (c s : ℝ) :
    (directionalCouplerSymplectic c s).submatrix modeIdxTwoInterleavedEquiv.symm
        modeIdxTwoInterleavedEquiv.symm =
      !![c, 0, 0, -s;
         0, c, s, 0;
         0, -s, c, 0;
         s, 0, 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directionalCouplerSymplectic, unitaryToSymplectic, quadratureMatrix,
      directionalCouplerUnitary, modeIdxTwoInterleavedEquiv]

/-! ## Multi-Mode Heisenberg–Langevin Lossy Channel and Cascading -/

/-- Canonical equivalence regrouping `(E₁ + E₂)` quadrature indices into `ModeIdx E₁ ⊕ ModeIdx E₂`. -/
def modeIdxSumEquiv (E₁ E₂ : ℕ) : ModeIdx (E₁ + E₂) ≃ ModeIdx E₁ ⊕ ModeIdx E₂ where
  toFun
    | Sum.inl x => match finSumFinEquiv.symm x with
        | Sum.inl a => Sum.inl (Sum.inl a)
        | Sum.inr b => Sum.inr (Sum.inl b)
    | Sum.inr x => match finSumFinEquiv.symm x with
        | Sum.inl c => Sum.inl (Sum.inr c)
        | Sum.inr d => Sum.inr (Sum.inr d)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (finSumFinEquiv (Sum.inl a))
    | Sum.inr (Sum.inl b) => Sum.inl (finSumFinEquiv (Sum.inr b))
    | Sum.inl (Sum.inr c) => Sum.inr (finSumFinEquiv (Sum.inl c))
    | Sum.inr (Sum.inr d) => Sum.inr (finSumFinEquiv (Sum.inr d))
  left_inv := by
    rintro (x | x) <;> rcases h : finSumFinEquiv.symm x with a | b <;>
      simp [h, (finSumFinEquiv.symm_apply_eq.mp h).symm]
  right_inv := by rintro ((a | c) | (b | d)) <;> simp

private theorem omegaMatrix_sum_submatrix (E₁ E₂ : ℕ) :
    (omegaMatrix (E₁ + E₂)).submatrix (modeIdxSumEquiv E₁ E₂).symm (modeIdxSumEquiv E₁ E₂).symm =
      Matrix.fromBlocks (omegaMatrix E₁) 0 0 (omegaMatrix E₂) := by
  have hinj_ll (a b : Fin E₁) : Fin.castAdd E₂ a = Fin.castAdd E₂ b ↔ a = b := by
    simp [Fin.ext_iff]
  have hinj_rr (a b : Fin E₂) : Fin.natAdd E₁ a = Fin.natAdd E₁ b ↔ a = b := by
    simp [Fin.ext_iff]
  have hne_lr (a : Fin E₁) (b : Fin E₂) : Fin.castAdd E₂ a ≠ Fin.natAdd E₁ b := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hne_rl (a : Fin E₂) (b : Fin E₁) : Fin.natAdd E₁ a ≠ Fin.castAdd E₂ b :=
    (hne_lr b a).symm
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [modeIdxSumEquiv, omegaMatrix, Matrix.one_apply, hinj_ll, hinj_rr, hne_lr, hne_rl]

/-- Tensor product of independent `E₁`-mode and `E₂`-mode Gaussian states into `E₁ + E₂` modes. -/
def GaussianState.tensor {E₁ E₂ : ℕ} (g₁ : GaussianState E₁) (g₂ : GaussianState E₂) :
    GaussianState (E₁ + E₂) where
  mean := Sum.elim g₁.mean g₂.mean ∘ modeIdxSumEquiv E₁ E₂
  cov := (Matrix.fromBlocks g₁.cov 0 0 g₂.cov).submatrix
    (modeIdxSumEquiv E₁ E₂) (modeIdxSumEquiv E₁ E₂)
  cov_symm := by
    simp only [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, g₁.cov_symm.eq, g₂.cov_symm.eq]
  bonafide := by
    let e := modeIdxSumEquiv E₁ E₂
    have hreidx : uncertaintyMatrix
        ((Matrix.fromBlocks g₁.cov 0 0 g₂.cov).submatrix e e) =
        (Matrix.fromBlocks (uncertaintyMatrix g₁.cov) 0 0 (uncertaintyMatrix g₂.cov)).submatrix
          e e := by
      ext i j
      have hΩ := congrArg (fun M : Matrix _ _ ℝ => M (e i) (e j)) (omegaMatrix_sum_submatrix E₁ E₂)
      dsimp only [e] at hΩ
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hΩ
      simp only [uncertaintyMatrix, iOmegaMatrix, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.submatrix_apply, smul_eq_mul]
      rw [hΩ]
      rcases e i with i₁ | i₁ <;> rcases e j with j₁ | j₁ <;> simp [Matrix.fromBlocks]
    rw [hreidx]
    refine (Matrix.posSemidef_submatrix_equiv e).mpr ?_
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [(uncertaintyMatrix_isHermitian g₁.cov_symm).apply,
          (uncertaintyMatrix_isHermitian g₂.cov_symm).apply]
    · have hq : star v ⬝ᵥ
          Matrix.fromBlocks (uncertaintyMatrix g₁.cov) 0 0 (uncertaintyMatrix g₂.cov) *ᵥ v =
          star (v ∘ Sum.inl) ⬝ᵥ uncertaintyMatrix g₁.cov *ᵥ (v ∘ Sum.inl) +
            star (v ∘ Sum.inr) ⬝ᵥ uncertaintyMatrix g₂.cov *ᵥ (v ∘ Sum.inr) := by
        simp [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        rfl
      rw [hq]
      exact add_nonneg (g₁.bonafide.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (g₂.bonafide.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- Lift a finite-mode bijection `e : Fin E₁ ≃ Fin E₂` to `ModeIdx E₁ ≃ ModeIdx E₂`. -/
def modeIdxEquiv {E₁ E₂ : ℕ} (e : Fin E₁ ≃ Fin E₂) : ModeIdx E₁ ≃ ModeIdx E₂ :=
  Equiv.sumCongr e e

private theorem omegaMatrix_submatrix_modeIdxEquiv {E₁ E₂ : ℕ} (e : Fin E₁ ≃ Fin E₂) :
    (omegaMatrix E₂).submatrix (modeIdxEquiv e) (modeIdxEquiv e) = omegaMatrix E₁ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [omegaMatrix, modeIdxEquiv, Matrix.one_apply, e.apply_eq_iff_eq]

/-- Reindex modes of a `GaussianState E₁` along a bijection `e : Fin E₁ ≃ Fin E₂`. -/
def GaussianState.reindex {E₁ E₂ : ℕ} (e : Fin E₁ ≃ Fin E₂) (g : GaussianState E₁) :
    GaussianState E₂ where
  mean := g.mean ∘ modeIdxEquiv e.symm
  cov := g.cov.submatrix (modeIdxEquiv e.symm) (modeIdxEquiv e.symm)
  cov_symm := by
    simp only [Matrix.IsSymm, Matrix.transpose_submatrix, g.cov_symm.eq]
  bonafide := by
    let ee := modeIdxEquiv e.symm
    have hreidx : uncertaintyMatrix (g.cov.submatrix ee ee) =
        (uncertaintyMatrix g.cov).submatrix ee ee := by
      ext i j
      have hΩ := congrArg (fun M : Matrix _ _ ℝ => M i j)
        (omegaMatrix_submatrix_modeIdxEquiv e.symm)
      simpa [ee, uncertaintyMatrix, iOmegaMatrix, modeIdxEquiv, Matrix.submatrix_apply] using
        congrArg (fun x : ℝ => (g.cov (ee i) (ee j) : ℂ) + Complex.I * (x : ℂ)) hΩ.symm
    rw [hreidx]
    exact (Matrix.posSemidef_submatrix_equiv ee).mpr g.bonafide

/-- Complex Heisenberg–Langevin passivity and CCR condition `T * Tᴴ + L * Lᴴ = 1` ensuring
`[a_out, a_out†] = T T† + L L† = I_M`. (Note that `Tᴴ * T + Lᴴ * L = 1` alone is insufficient
for non-normal `T` when `T` maps two modes into one.) -/
def IsPassiveComplexPair {M E : ℕ} (T : Matrix (Fin M) (Fin M) ℂ)
    (L : Matrix (Fin M) (Fin E) ℂ) : Prop :=
  T * Tᴴ + L * Lᴴ = 1

theorem isPassiveComplexPair_of_normal {M : ℕ} (T L : Matrix (Fin M) (Fin M) ℂ)
    (hTn : T * Tᴴ = Tᴴ * T) (hLn : L * Lᴴ = Lᴴ * L) (hTL : Tᴴ * T + Lᴴ * L = 1) :
    IsPassiveComplexPair T L := by
  rw [IsPassiveComplexPair, hTn, hLn, hTL]

/-- Multi-mode passive/lossy Gaussian channel transforming `M` signal modes via coupling to
`E` environment modes in real quadratures:
`r_out = X r_sig + Y r_env`, satisfying the Heisenberg CCR identity
`X * Ω_M * Xᵀ + Y * Ω_E * Yᵀ = Ω_M` and passive normalization `X * Xᵀ + Y * Yᵀ = 1`. -/
structure PassiveLossyChannel (M E : ℕ) where
  sigMat : Matrix (ModeIdx M) (ModeIdx M) ℝ
  envMat : Matrix (ModeIdx M) (ModeIdx E) ℝ
  ccr_eq : sigMat * omegaMatrix M * sigMatᵀ + envMat * omegaMatrix E * envMatᵀ = omegaMatrix M
  passive_eq : sigMat * sigMatᵀ + envMat * envMatᵀ = 1

namespace PassiveLossyChannel

/-- Propagate `(g, gEnv)` through passive/lossy channel `(X, Y)`, proving preservation of
symmetry and the Robertson–Schrödinger bona-fide condition `Σ_out + i Ω ≥ 0`. -/
def apply {M E : ℕ} (C : PassiveLossyChannel M E)
    (g : GaussianState M) (gEnv : GaussianState E) : GaussianState M where
  mean := C.sigMat *ᵥ g.mean + C.envMat *ᵥ gEnv.mean
  cov := C.sigMat * g.cov * C.sigMatᵀ + C.envMat * gEnv.cov * C.envMatᵀ
  cov_symm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, g.cov_symm.eq, gEnv.cov_symm.eq, Matrix.mul_assoc,
      Matrix.mul_assoc]
  bonafide := by
    let XC : Matrix (ModeIdx M) (ModeIdx M) ℂ := C.sigMat.map Complex.ofReal
    let YC : Matrix (ModeIdx M) (ModeIdx E) ℂ := C.envMat.map Complex.ofReal
    have hXT : XCᴴ = (C.sigMatᵀ).map Complex.ofReal := by
      ext i j; simp [XC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hYT : YCᴴ = (C.envMatᵀ).map Complex.ofReal := by
      ext i j; simp [YC, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hdecomp : uncertaintyMatrix (C.sigMat * g.cov * C.sigMatᵀ + C.envMat * gEnv.cov * C.envMatᵀ) =
        XC * uncertaintyMatrix g.cov * XCᴴ + YC * uncertaintyMatrix gEnv.cov * YCᴴ := by
      have hcov :
          (C.sigMat * g.cov * C.sigMatᵀ + C.envMat * gEnv.cov * C.envMatᵀ).map Complex.ofReal =
            XC * g.cov.map Complex.ofReal * XCᴴ + YC * gEnv.cov.map Complex.ofReal * YCᴴ := by
        ext i j
        simp [XC, YC, hXT, hYT, Matrix.mul_apply]
      have hccr : (omegaMatrix M).map Complex.ofReal =
          XC * (omegaMatrix M).map Complex.ofReal * XCᴴ +
            YC * (omegaMatrix E).map Complex.ofReal * YCᴴ := by
        have hcr := congrArg (fun N : Matrix _ _ ℝ => N.map Complex.ofReal) C.ccr_eq
        ext i j
        have hij := congrArg (fun N : Matrix _ _ ℂ => N i j) hcr
        simpa [XC, YC, hXT, hYT, Matrix.mul_apply] using hij.symm
      simp only [uncertaintyMatrix, iOmegaMatrix]
      rw [hcov]
      nth_rw 1 [hccr]
      rw [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, add_add_add_comm]
    rw [hdecomp]
    exact PosSemidef.add (g.bonafide.mul_mul_conjTranspose_same XC)
      (gEnv.bonafide.mul_mul_conjTranspose_same YC)

theorem apply_cov_bonafide {M E : ℕ} (C : PassiveLossyChannel M E)
    (g : GaussianState M) (gEnv : GaussianState E) :
    IsBonaFideCovariance (C.apply g gEnv).cov :=
  (C.apply g gEnv).isBonaFideCovariance

/-- Every passive lossy channel leaves the multimode vacuum invariant when coupled to vacuum. -/
theorem apply_vacuum {M E : ℕ} (C : PassiveLossyChannel M E) :
    C.apply (vacuum M) (vacuum E) = vacuum M := by
  refine GaussianState.ext_fields ?_ ?_
  · simp [apply, vacuum]
  · simpa [apply, vacuum] using C.passive_eq

/-- Build a `PassiveLossyChannel M E` from complex Heisenberg–Langevin matrices `(T, L)`
satisfying `T * Tᴴ + L * Lᴴ = 1`. -/
def ofComplex {M E : ℕ} (T : Matrix (Fin M) (Fin M) ℂ) (L : Matrix (Fin M) (Fin E) ℂ)
    (hTL : IsPassiveComplexPair T L) : PassiveLossyChannel M E where
  sigMat := quadratureMatrix T
  envMat := quadratureMatrix L
  ccr_eq := by
    rw [quadratureMatrix_mul_omega, quadratureMatrix_mul_omega,
      Matrix.mul_assoc, Matrix.mul_assoc,
      ← quadratureMatrix_conjTranspose, ← quadratureMatrix_conjTranspose,
      ← quadratureMatrix_mul, ← quadratureMatrix_mul,
      ← Matrix.mul_add, ← quadratureMatrix_add, hTL, quadratureMatrix_one, Matrix.mul_one]
  passive_eq := by
    rw [← quadratureMatrix_conjTranspose, ← quadratureMatrix_conjTranspose,
      ← quadratureMatrix_mul, ← quadratureMatrix_mul, ← quadratureMatrix_add, hTL,
      quadratureMatrix_one]

/-- Build a `PassiveLossyChannel M E` from any unitary Stinespring dilation block matrix
`U = [[T, L], [R, Q]]` satisfying `Uᴴ * U = 1`. -/
def ofDilationUnitary {M E : ℕ} (T : Matrix (Fin M) (Fin M) ℂ) (L : Matrix (Fin M) (Fin E) ℂ)
    (R : Matrix (Fin E) (Fin M) ℂ) (Q : Matrix (Fin E) (Fin E) ℂ)
    (hU : (Matrix.fromBlocks T L R Q)ᴴ * Matrix.fromBlocks T L R Q = 1) :
    PassiveLossyChannel M E :=
  ofComplex T L <| by
    have hUUh : Matrix.fromBlocks T L R Q * (Matrix.fromBlocks T L R Q)ᴴ = 1 :=
      mul_eq_one_comm.mp hU
    have htop := congrArg Matrix.toBlocks₁₁ hUUh
    have h11 : (1 : Matrix (Fin M ⊕ Fin E) (Fin M ⊕ Fin E) ℂ).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    simpa [IsPassiveComplexPair, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      h11] using htop

/-- Embed scalar `thermalAttenuator η` into `PassiveLossyChannel M M`. -/
def ofThermalAttenuator (M : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PassiveLossyChannel M M :=
  ofComplex (Real.sqrt η • (1 : Matrix (Fin M) (Fin M) ℂ))
    (Real.sqrt (1 - η) • (1 : Matrix (Fin M) (Fin M) ℂ)) <| by
      unfold IsPassiveComplexPair
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        star_trivial, star_trivial, Real.mul_self_sqrt hη0,
        Real.mul_self_sqrt (sub_nonneg.mpr hη1), ← add_smul, add_sub_cancel, one_smul]

theorem apply_ofThermalAttenuator_eq {M : ℕ} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (g gEnv : GaussianState M) :
    (ofThermalAttenuator M η hη0 hη1).apply g gEnv = thermalAttenuator η hη0 hη1 g gEnv := by
  have hsig : (ofThermalAttenuator M η hη0 hη1).sigMat =
      Real.sqrt η • (1 : Matrix (ModeIdx M) (ModeIdx M) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · by_cases hij : i = j <;>
          simp [ofThermalAttenuator, ofComplex, quadratureMatrix, Matrix.fromBlocks, hij]
  have henv : (ofThermalAttenuator M η hη0 hη1).envMat =
      Real.sqrt (1 - η) • (1 : Matrix (ModeIdx M) (ModeIdx M) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · by_cases hij : i = j <;>
          simp [ofThermalAttenuator, ofComplex, quadratureMatrix, Matrix.fromBlocks, hij]
  refine GaussianState.ext_fields ?_ ?_
  · simp [apply, thermalAttenuator, hsig, henv, Matrix.smul_mulVec]
  · simp [apply, thermalAttenuator, hsig, henv, ← smul_assoc,
      Real.mul_self_sqrt hη0, Real.mul_self_sqrt (sub_nonneg.mpr hη1)]

/-- Cascade two passive lossy channels `c₁` then `c₂`, combining their environment couplings
into `E₁ + E₂` modes. -/
def cascade {M E₁ E₂ : ℕ} (c₂ : PassiveLossyChannel M E₂)
    (c₁ : PassiveLossyChannel M E₁) : PassiveLossyChannel M (E₁ + E₂) where
  sigMat := c₂.sigMat * c₁.sigMat
  envMat := (Matrix.fromCols (c₂.sigMat * c₁.envMat) c₂.envMat).submatrix id (modeIdxSumEquiv E₁ E₂)
  ccr_eq := by
    let e := modeIdxSumEquiv E₁ E₂
    let Eblk := Matrix.fromCols (c₂.sigMat * c₁.envMat) c₂.envMat
    have hT : (Eblk.submatrix id e)ᵀ = Eblkᵀ.submatrix e id := Matrix.transpose_submatrix _ _ _
    have hΩ : omegaMatrix (E₁ + E₂) =
        (Matrix.fromBlocks (omegaMatrix E₁) 0 0 (omegaMatrix E₂)).submatrix e e := by
      have hs := congrArg (fun M : Matrix _ _ ℝ => M.submatrix e e) (omegaMatrix_sum_submatrix E₁ E₂)
      simpa only [e, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using
        hs
    have hmid : Eblk.submatrix id e * omegaMatrix (E₁ + E₂) * (Eblk.submatrix id e)ᵀ =
        Eblk * Matrix.fromBlocks (omegaMatrix E₁) 0 0 (omegaMatrix E₂) * Eblkᵀ := by
      rw [hT, hΩ, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_id_id, ← Matrix.mul_assoc]
    rw [Matrix.transpose_mul, hmid]
    dsimp only [Eblk]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    calc
      (c₂.sigMat * c₁.sigMat) * omegaMatrix M * (c₁.sigMatᵀ * c₂.sigMatᵀ) +
          ((c₂.sigMat * c₁.envMat * omegaMatrix E₁) * (c₂.sigMat * c₁.envMat)ᵀ +
            c₂.envMat * omegaMatrix E₂ * c₂.envMatᵀ)
        = c₂.sigMat * (c₁.sigMat * omegaMatrix M * c₁.sigMatᵀ +
            c₁.envMat * omegaMatrix E₁ * c₁.envMatᵀ) * c₂.sigMatᵀ +
          c₂.envMat * omegaMatrix E₂ * c₂.envMatᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
              add_assoc]
      _ = c₂.sigMat * omegaMatrix M * c₂.sigMatᵀ + c₂.envMat * omegaMatrix E₂ * c₂.envMatᵀ := by
            rw [c₁.ccr_eq]
      _ = omegaMatrix M := c₂.ccr_eq
  passive_eq := by
    let Eblk := Matrix.fromCols (c₂.sigMat * c₁.envMat) c₂.envMat
    have hmid : Eblk.submatrix id (modeIdxSumEquiv E₁ E₂) *
        (Eblk.submatrix id (modeIdxSumEquiv E₁ E₂))ᵀ = Eblk * Eblkᵀ :=
      Matrix.submatrix_mul_transpose_submatrix (modeIdxSumEquiv E₁ E₂) Eblk
    rw [Matrix.transpose_mul, hmid]
    dsimp only [Eblk]
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    calc
      (c₂.sigMat * c₁.sigMat) * (c₁.sigMatᵀ * c₂.sigMatᵀ) +
          ((c₂.sigMat * c₁.envMat) * (c₂.sigMat * c₁.envMat)ᵀ + c₂.envMat * c₂.envMatᵀ)
        = c₂.sigMat * (c₁.sigMat * c₁.sigMatᵀ + c₁.envMat * c₁.envMatᵀ) * c₂.sigMatᵀ +
          c₂.envMat * c₂.envMatᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
              add_assoc]
      _ = c₂.sigMat * 1 * c₂.sigMatᵀ + c₂.envMat * c₂.envMatᵀ := by rw [c₁.passive_eq]
      _ = 1 := by simpa using c₂.passive_eq

theorem apply_cascade {M E₁ E₂ : ℕ} (c₂ : PassiveLossyChannel M E₂)
    (c₁ : PassiveLossyChannel M E₁) (g : GaussianState M)
    (g₁ : GaussianState E₁) (g₂ : GaussianState E₂) :
    (c₂.cascade c₁).apply g (g₁.tensor g₂) = c₂.apply (c₁.apply g g₁) g₂ := by
  let e := modeIdxSumEquiv E₁ E₂
  let Eblk := Matrix.fromCols (c₂.sigMat * c₁.envMat) c₂.envMat
  refine GaussianState.ext_fields ?_ ?_
  · have hm : Eblk.submatrix id e *ᵥ (Sum.elim g₁.mean g₂.mean ∘ e) =
        c₂.sigMat *ᵥ (c₁.envMat *ᵥ g₁.mean) + c₂.envMat *ᵥ g₂.mean := by
      have h1 : Eblk.submatrix id e *ᵥ (Sum.elim g₁.mean g₂.mean ∘ e) =
          Eblk *ᵥ Sum.elim g₁.mean g₂.mean := by
        ext i
        simp [Matrix.mulVec, dotProduct, ← e.bijective.sum_comp]
      rw [h1]
      dsimp only [Eblk]
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_mulVec]
    change (c₂.sigMat * c₁.sigMat) *ᵥ g.mean + Eblk.submatrix id e *ᵥ (Sum.elim g₁.mean g₂.mean ∘ e) =
      c₂.sigMat *ᵥ (c₁.sigMat *ᵥ g.mean + c₁.envMat *ᵥ g₁.mean) + c₂.envMat *ᵥ g₂.mean
    rw [hm, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  · have hcov : Eblk.submatrix id e *
        ((Matrix.fromBlocks g₁.cov 0 0 g₂.cov).submatrix e e) *
        (Eblk.submatrix id e)ᵀ =
        (c₂.sigMat * c₁.envMat) * g₁.cov * (c₂.sigMat * c₁.envMat)ᵀ +
          c₂.envMat * g₂.cov * c₂.envMatᵀ := by
      have hT : (Eblk.submatrix id e)ᵀ = Eblkᵀ.submatrix e id := Matrix.transpose_submatrix _ _ _
      have h1 : Eblk.submatrix id e *
          ((Matrix.fromBlocks g₁.cov 0 0 g₂.cov).submatrix e e) *
          (Eblk.submatrix id e)ᵀ =
          Eblk * Matrix.fromBlocks g₁.cov 0 0 g₂.cov * Eblkᵀ := by
        rw [hT, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_id_id, ← Matrix.mul_assoc]
      rw [h1]
      dsimp only [Eblk]
      rw [Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    change (c₂.sigMat * c₁.sigMat) * g.cov * (c₂.sigMat * c₁.sigMat)ᵀ +
        Eblk.submatrix id e * ((Matrix.fromBlocks g₁.cov 0 0 g₂.cov).submatrix e e) *
          (Eblk.submatrix id e)ᵀ =
      c₂.sigMat * (c₁.sigMat * g.cov * c₁.sigMatᵀ + c₁.envMat * g₁.cov * c₁.envMatᵀ) *
        c₂.sigMatᵀ + c₂.envMat * g₂.cov * c₂.envMatᵀ
    rw [hcov]
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]

/-- Transport environment modes of a `PassiveLossyChannel` along a bijection `e : Fin E₁ ≃ Fin E₂`. -/
def reindexEnv {M E₁ E₂ : ℕ} (c : PassiveLossyChannel M E₁) (e : Fin E₁ ≃ Fin E₂) :
    PassiveLossyChannel M E₂ where
  sigMat := c.sigMat
  envMat := c.envMat.submatrix id (modeIdxEquiv e.symm)
  ccr_eq := by
    let ee := modeIdxEquiv e.symm
    have hT : (c.envMat.submatrix id ee)ᵀ = c.envMatᵀ.submatrix ee id :=
      Matrix.transpose_submatrix _ _ _
    have hΩ : omegaMatrix E₂ = (omegaMatrix E₁).submatrix ee ee := by
      simpa [ee] using (omegaMatrix_submatrix_modeIdxEquiv e.symm).symm
    have hmid : c.envMat.submatrix id ee * omegaMatrix E₂ * (c.envMat.submatrix id ee)ᵀ =
        c.envMat * omegaMatrix E₁ * c.envMatᵀ := by
      rw [hT, hΩ, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_id_id, ← Matrix.mul_assoc]
    dsimp only [ee] at hmid
    rw [hmid]
    exact c.ccr_eq
  passive_eq := by
    let ee := modeIdxEquiv e.symm
    have hmid := Matrix.submatrix_mul_transpose_submatrix ee c.envMat
    dsimp only [ee] at hmid
    rw [Matrix.transpose_submatrix, hmid]
    exact c.passive_eq

theorem apply_reindexEnv {M E₁ E₂ : ℕ} (c : PassiveLossyChannel M E₁) (e : Fin E₁ ≃ Fin E₂)
    (g : GaussianState M) (gEnv : GaussianState E₁) :
    (c.reindexEnv e).apply g (gEnv.reindex e) = c.apply g gEnv := by
  let ee := modeIdxEquiv e.symm
  refine GaussianState.ext_fields ?_ ?_
  · have hm : c.envMat.submatrix id ee *ᵥ (gEnv.mean ∘ ee) = c.envMat *ᵥ gEnv.mean := by
      ext i
      simp [Matrix.mulVec, dotProduct, ← ee.bijective.sum_comp]
    dsimp only [ee] at hm
    simp [apply, reindexEnv, GaussianState.reindex, hm]
  · have hT : (c.envMat.submatrix id ee)ᵀ = c.envMatᵀ.submatrix ee id :=
      Matrix.transpose_submatrix _ _ _
    have hc : c.envMat.submatrix id ee * (gEnv.cov.submatrix ee ee) *
        (c.envMat.submatrix id ee)ᵀ = c.envMat * gEnv.cov * c.envMatᵀ := by
      rw [hT, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_id_id, ← Matrix.mul_assoc]
    dsimp only [ee] at hc
    simp only [apply, reindexEnv, GaussianState.reindex]
    rw [hc]

private theorem mul_submatrix_id_left {m n k l : Type*} [Fintype n]
    {α : Type*} [NonUnitalNonAssocSemiring α]
    (A : Matrix m n α) (B : Matrix n k α) (e : l → k) :
    A * B.submatrix id e = (A * B).submatrix id e := by
  ext i j
  simp [Matrix.mul_apply]

/-- Channel-level associativity of `cascade` up to the canonical `(E₁ + E₂) + E₃ ≃ E₁ + (E₂ + E₃)`
environment mode reindexing. -/
theorem cascade_assoc {M E₁ E₂ E₃ : ℕ} (c₃ : PassiveLossyChannel M E₃)
    (c₂ : PassiveLossyChannel M E₂) (c₁ : PassiveLossyChannel M E₁) :
    (c₃.cascade c₂).cascade c₁ =
      (c₃.cascade (c₂.cascade c₁)).reindexEnv (finCongr (Nat.add_assoc E₁ E₂ E₃)) := by
  have hext : ∀ cA cB : PassiveLossyChannel M (E₁ + (E₂ + E₃)),
      cA.sigMat = cB.sigMat → cA.envMat = cB.envMat → cA = cB := by
    rintro ⟨sA, eA, _, _⟩ ⟨sB, eB, _, _⟩ rfl rfl
    rfl
  apply hext
  · simp [cascade, reindexEnv, Matrix.mul_assoc]
  · have finSum_castAdd {A B : ℕ} (a : Fin A) :
        finSumFinEquiv.symm (Fin.castAdd B a) = Sum.inl a := by
      rw [Equiv.symm_apply_eq]; ext; simp
    have finSum_natAdd {A B : ℕ} (b : Fin B) :
        finSumFinEquiv.symm (Fin.natAdd A b) = Sum.inr b := by
      rw [Equiv.symm_apply_eq]; ext; simp
    have fin_split_add {A B : ℕ} (k : Fin (A + B)) :
        (∃ a : Fin A, k = Fin.castAdd B a) ∨ (∃ b : Fin B, k = Fin.natAdd A b) := by
      by_cases h : k.val < A
      · exact Or.inl ⟨⟨k.val, h⟩, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨k.val - A, by omega⟩, Fin.ext ?_⟩
        simp only [Fin.natAdd, Fin.val_mk]
        omega
    ext i j
    simp only [cascade, reindexEnv, modeIdxEquiv, mul_submatrix_id_left, Matrix.mul_fromCols,
      Matrix.submatrix_apply, id_eq]
    rcases j with k | k
    · rcases fin_split_add k with ⟨a, rfl⟩ | ⟨jk, rfl⟩
      · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm (Fin.castAdd (E₂ + E₃) a) =
            Fin.castAdd E₃ (Fin.castAdd E₂ a) := by
          ext; simp
        simp [modeIdxSumEquiv, finSum_castAdd, hcast, Matrix.mul_assoc]
      · rcases fin_split_add jk with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm
              (Fin.natAdd E₁ (Fin.castAdd E₃ b)) = Fin.castAdd E₃ (Fin.natAdd E₁ b) := by
            ext; simp
          simp [modeIdxSumEquiv, finSum_natAdd, finSum_castAdd, hcast]
        · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm
              (Fin.natAdd E₁ (Fin.natAdd E₂ c)) = Fin.natAdd (E₁ + E₂) c := by
            ext; simp [Nat.add_assoc]
          simp [modeIdxSumEquiv, finSum_natAdd, hcast]
    · rcases fin_split_add k with ⟨a, rfl⟩ | ⟨jk, rfl⟩
      · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm (Fin.castAdd (E₂ + E₃) a) =
            Fin.castAdd E₃ (Fin.castAdd E₂ a) := by
          ext; simp
        simp [modeIdxSumEquiv, finSum_castAdd, hcast, Matrix.mul_assoc]
      · rcases fin_split_add jk with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm
              (Fin.natAdd E₁ (Fin.castAdd E₃ b)) = Fin.castAdd E₃ (Fin.natAdd E₁ b) := by
            ext; simp
          simp [modeIdxSumEquiv, finSum_natAdd, finSum_castAdd, hcast]
        · have hcast : Fin.cast (Nat.add_assoc E₁ E₂ E₃).symm
              (Fin.natAdd E₁ (Fin.natAdd E₂ c)) = Fin.natAdd (E₁ + E₂) c := by
            ext; simp [Nat.add_assoc]
          simp [modeIdxSumEquiv, finSum_natAdd, hcast]

/-- Embed a passive lossless symplectic orthogonal map (`S * Ω * Sᵀ = Ω`, `S * Sᵀ = 1`)
as a `PassiveLossyChannel M 0`. -/
def ofSymplecticOrthogonal {M : ℕ} (S : Matrix (ModeIdx M) (ModeIdx M) ℝ)
    (hS : IsSymplectic S) (hOrth : S * Sᵀ = 1) : PassiveLossyChannel M 0 where
  sigMat := S
  envMat := 0
  ccr_eq := by simpa [IsSymplectic] using hS
  passive_eq := by simpa using hOrth

theorem apply_ofSymplecticOrthogonal {M : ℕ} (S : Matrix (ModeIdx M) (ModeIdx M) ℝ)
    (hS : IsSymplectic S) (hOrth : S * Sᵀ = 1) (g : GaussianState M) :
    (ofSymplecticOrthogonal S hS hOrth).apply g (vacuum 0) = symplecticMap 0 S hS g := by
  refine GaussianState.ext_fields ?_ ?_ <;> simp [apply, ofSymplecticOrthogonal, symplecticMap]

end PassiveLossyChannel

/-! ## M-Mode Embedded Symplectic Primitives (Phase Shifter, Squeezer, Beam Splitter) -/

private noncomputable def preimage? {r M : ℕ} (f : Fin r ↪ Fin M) (i : Fin M) : Option (Fin r) :=
  if h : ∃ a : Fin r, f a = i then some h.choose else none

private theorem preimage?_apply {r M : ℕ} (f : Fin r ↪ Fin M) (a : Fin r) :
    preimage? f (f a) = some a := by
  unfold preimage?
  have h : ∃ b : Fin r, f b = f a := ⟨a, rfl⟩
  simp only [h, ↓reduceDIte, Option.some.injEq]
  exact f.injective h.choose_spec

private theorem preimage?_eq_some {r M : ℕ} {f : Fin r ↪ Fin M} {i : Fin M} {a : Fin r}
    (h : preimage? f i = some a) : f a = i := by
  unfold preimage? at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

private theorem preimage?_eq_none {r M : ℕ} {f : Fin r ↪ Fin M} {i : Fin M}
    (h : preimage? f i = none) (a : Fin r) : f a ≠ i := by
  unfold preimage? at h
  split_ifs at h with hex
  intro ha
  exact hex ⟨a, ha⟩

/-- Lift an `r × r` block matrix along an embedding `f : Fin r ↪ Fin M`, setting the off-range
diagonal entries to `d`. -/
noncomputable def embedBlock {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) :
    Matrix (Fin M) (Fin M) α :=
  Matrix.of fun i j =>
    match preimage? f i, preimage? f j with
    | some a, some b => A a b
    | none, none => if i = j then d else 0
    | _, _ => 0

private theorem preimage?_eq_none_iff {r M : ℕ} {f : Fin r ↪ Fin M} {i : Fin M} :
    preimage? f i = none ↔ ∀ a : Fin r, f a ≠ i := by
  refine ⟨preimage?_eq_none, fun hi => ?_⟩
  cases h : preimage? f i with
  | none => rfl
  | some a => exact False.elim (hi a (preimage?_eq_some h))

@[simp]
theorem embedBlock_apply_emb {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) (a b : Fin r) :
    embedBlock f A d (f a) (f b) = A a b := by
  simp [embedBlock, preimage?_apply]

theorem embedBlock_apply_not_mem_left {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) {i j : Fin M}
    (hi : ∀ a : Fin r, f a ≠ i) :
    embedBlock f A d i j = if i = j then d else 0 := by
  have hpi : preimage? f i = none := preimage?_eq_none_iff.mpr hi
  cases hpj : preimage? f j with
  | none => simp [embedBlock, hpi, hpj]
  | some b =>
      have hij : i ≠ j := fun h => hi b (by rw [preimage?_eq_some hpj, h])
      simp [embedBlock, hpi, hpj, hij]

theorem embedBlock_apply_not_mem_right {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) {i j : Fin M}
    (hj : ∀ b : Fin r, f b ≠ j) :
    embedBlock f A d i j = if i = j then d else 0 := by
  have hpj : preimage? f j = none := preimage?_eq_none_iff.mpr hj
  cases hpi : preimage? f i with
  | none => simp [embedBlock, hpi, hpj]
  | some a =>
      have hij : i ≠ j := fun h => hj a (by rw [preimage?_eq_some hpi, h])
      simp [embedBlock, hpi, hpj, hij]

theorem embedBlock_mulVec_emb {r M : ℕ} {α : Type*} [NonUnitalNonAssocSemiring α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) (v : Fin M → α) (a : Fin r) :
    (embedBlock f A d *ᵥ v) (f a) = (A *ᵥ (v ∘ f)) a := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hterm : ∀ k : Fin M,
      embedBlock f A d (f a) k * v k =
        if k ∈ Finset.univ.image f then
          match preimage? f k with | some b => A a b * v (f b) | none => 0
        else 0 := by
    intro k
    cases hk : preimage? f k with
    | none =>
        have hnot : k ∉ Finset.univ.image f := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact preimage?_eq_none hk
        simp [embedBlock, preimage?_apply, hk, hnot]
    | some b =>
        have hkb : f b = k := preimage?_eq_some hk
        have hin : k ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hkb⟩
        simp [embedBlock, preimage?_apply, hk, hin, hkb]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_image (fun x _ y _ hxy => f.injective hxy)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [preimage?_apply]

theorem embedBlock_mulVec_not_mem {r M : ℕ} {α : Type*} [NonUnitalNonAssocSemiring α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) (v : Fin M → α) {i : Fin M}
    (hi : ∀ a : Fin r, f a ≠ i) :
    (embedBlock f A d *ᵥ v) i = d * v i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin M, embedBlock f A d i k * v k = if k = i then d * v i else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [embedBlock_apply_not_mem_left f A d hi]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [embedBlock_apply_not_mem_left f A d hi, hik, hki]
  simp [hterm]

private theorem embedBlock_mul_entry_of_disjoint {r₁ r₂ M : ℕ} {α : Type*} [CommSemiring α]
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (A : Matrix (Fin r₁) (Fin r₁) α) (B : Matrix (Fin r₂) (Fin r₂) α) (d₁ d₂ : α)
    (i j : Fin M) :
    (embedBlock f A d₁ * embedBlock g B d₂) i j =
      match preimage? f i, preimage? f j, preimage? g i, preimage? g j with
      | some a, some b, _, _ => A a b * d₂
      | _, _, some a, some b => d₁ * B a b
      | none, none, none, none => if i = j then d₁ * d₂ else 0
      | _, _, _, _ => 0 := by
  rw [Matrix.mul_apply]
  cases hfi : preimage? f i with
  | some a =>
      have ha : f a = i := preimage?_eq_some hfi
      have hgi : preimage? g i = none :=
        preimage?_eq_none_iff.mpr fun b h => hfg a b (ha.trans h.symm)
      have hsum : (∑ k : Fin M, embedBlock f A d₁ i k * embedBlock g B d₂ k j) =
          d₂ * embedBlock f A d₁ i j := by
        have hterm : ∀ k : Fin M,
            embedBlock f A d₁ i k * embedBlock g B d₂ k j =
              if k = j then d₂ * embedBlock f A d₁ i j else 0 := by
          intro k
          cases hfk : preimage? f k with
          | none =>
              by_cases hkj : k = j
              · subst hkj; simp [embedBlock, hfi, hfk]
              · simp [embedBlock, hfi, hfk, hkj]
          | some c =>
              have hkc : f c = k := preimage?_eq_some hfk
              have hng : ∀ b, g b ≠ k := fun b h => hfg c b (hkc.trans h.symm)
              rw [embedBlock_apply_not_mem_left g B d₂ hng]
              by_cases hkj : k = j
              · subst hkj; simp [mul_comm]
              · simp [hkj]
        simp_rw [hterm]
        simp
      cases hfj : preimage? f j with
      | some b =>
          cases hgj : preimage? g j with
          | none => rw [hsum]; simp [embedBlock, hfi, hfj, mul_comm]
          | some c =>
              exfalso
              exact hfg b c ((preimage?_eq_some hfj).trans (preimage?_eq_some hgj).symm)
      | none =>
          cases hgj : preimage? g j <;>
            · rw [hsum]; simp [embedBlock, hfi, hfj, hgi]
  | none =>
      have hni : ∀ a, f a ≠ i := preimage?_eq_none hfi
      have hsum : (∑ k : Fin M, embedBlock f A d₁ i k * embedBlock g B d₂ k j) =
          d₁ * embedBlock g B d₂ i j := by
        have hterm : ∀ k : Fin M,
            embedBlock f A d₁ i k * embedBlock g B d₂ k j =
              if k = i then d₁ * embedBlock g B d₂ i j else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [embedBlock_apply_not_mem_left f A d₁ hni]
          · simp [embedBlock_apply_not_mem_left f A d₁ hni, Ne.symm hki, hki]
        simp_rw [hterm]
        simp
      cases hgi : preimage? g i with
      | some a =>
          cases hgj : preimage? g j with
          | some b =>
              cases hfj : preimage? f j with
              | none => rw [hsum]; simp [embedBlock, hgi, hgj]
              | some c =>
                  exfalso
                  exact hfg c b ((preimage?_eq_some hfj).trans (preimage?_eq_some hgj).symm)
          | none =>
              cases hfj : preimage? f j <;>
                · rw [hsum]; simp [embedBlock, hgi, hgj]
      | none =>
          cases hfj : preimage? f j with
          | none =>
              cases hgj : preimage? g j with
              | none => rw [hsum]; by_cases hij : i = j <;> simp [embedBlock, hgi, hgj, hij]
              | some b => rw [hsum]; simp [embedBlock, hgi, hgj]
          | some b =>
              have hne_ij : i ≠ j := fun h => hni b ((preimage?_eq_some hfj).trans h.symm)
              cases hgj : preimage? g j with
              | none => rw [hsum]; simp [embedBlock, hgi, hgj, hne_ij]
              | some c =>
                  exfalso
                  exact hfg b c ((preimage?_eq_some hfj).trans (preimage?_eq_some hgj).symm)

theorem embedBlock_comm_of_disjoint {r₁ r₂ M : ℕ} {α : Type*} [CommSemiring α]
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (A : Matrix (Fin r₁) (Fin r₁) α) (B : Matrix (Fin r₂) (Fin r₂) α) (d₁ d₂ : α) :
    embedBlock f A d₁ * embedBlock g B d₂ = embedBlock g B d₂ * embedBlock f A d₁ := by
  ext i j
  have hgf : ∀ a b, g a ≠ f b := fun a b h => hfg b a h.symm
  rw [embedBlock_mul_entry_of_disjoint f g hfg, embedBlock_mul_entry_of_disjoint g f hgf]
  cases hfi : preimage? f i <;> cases hfj : preimage? f j <;>
    cases hgi : preimage? g i <;> cases hgj : preimage? g j
  all_goals
    first
    | exact False.elim (hfg _ _ ((preimage?_eq_some hfi).trans (preimage?_eq_some hgi).symm))
    | exact False.elim (hfg _ _ ((preimage?_eq_some hfj).trans (preimage?_eq_some hgj).symm))
    | simp [mul_comm]

theorem embedBlock_mul_zero_of_disjoint {r₁ r₂ M : ℕ} {α : Type*} [CommSemiring α]
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (A : Matrix (Fin r₁) (Fin r₁) α) (B : Matrix (Fin r₂) (Fin r₂) α) :
    embedBlock f A 0 * embedBlock g B 0 = 0 := by
  ext i j
  rw [embedBlock_mul_entry_of_disjoint f g hfg]
  cases preimage? f i <;> cases preimage? f j <;> cases preimage? g i <;> cases preimage? g j <;>
    simp

theorem embedBlock_mul_zero_right_of_disjoint {r₁ r₂ M : ℕ} {α : Type*} [CommSemiring α]
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (A : Matrix (Fin r₁) (Fin r₁) α) (B : Matrix (Fin r₂) (Fin r₂) α) :
    embedBlock f A 1 * embedBlock g B 0 = embedBlock g B 0 := by
  ext i j
  rw [embedBlock_mul_entry_of_disjoint f g hfg]
  cases hfi : preimage? f i <;> cases hfj : preimage? f j <;>
    cases hgi : preimage? g i <;> cases hgj : preimage? g j
  all_goals
    first
    | exact False.elim (hfg _ _ ((preimage?_eq_some hfi).trans (preimage?_eq_some hgi).symm))
    | exact False.elim (hfg _ _ ((preimage?_eq_some hfj).trans (preimage?_eq_some hgj).symm))
    | simp [embedBlock, hgi, hgj]

theorem embedBlock_zero_mul_one_of_disjoint {r₁ r₂ M : ℕ} {α : Type*} [CommSemiring α]
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (A : Matrix (Fin r₁) (Fin r₁) α) (B : Matrix (Fin r₂) (Fin r₂) α) :
    embedBlock f A 0 * embedBlock g B 1 = embedBlock f A 0 := by
  have hgf : ∀ a b, g a ≠ f b := fun a b h => hfg b a h.symm
  rw [embedBlock_comm_of_disjoint f g hfg, embedBlock_mul_zero_right_of_disjoint g f hgf]

theorem embedBlock_add {r M : ℕ} {α : Type*} [AddZeroClass α]
    (f : Fin r ↪ Fin M) (A B : Matrix (Fin r) (Fin r) α) (d₁ d₂ : α) :
    embedBlock f (A + B) (d₁ + d₂) = embedBlock f A d₁ + embedBlock f B d₂ := by
  ext i j
  cases h₁ : preimage? f i with
  | none =>
      cases h₂ : preimage? f j with
      | none => by_cases hij : i = j <;> simp [embedBlock, h₁, h₂, hij]
      | some b => simp [embedBlock, h₁, h₂]
  | some a =>
      cases h₂ : preimage? f j <;> simp [embedBlock, h₁, h₂]

theorem embedBlock_neg {r M : ℕ} {α : Type*} [AddGroup α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) :
    embedBlock f (-A) (-d) = -embedBlock f A d := by
  ext i j
  cases h₁ : preimage? f i with
  | none =>
      cases h₂ : preimage? f j with
      | none => by_cases hij : i = j <;> simp [embedBlock, h₁, h₂, hij]
      | some b => simp [embedBlock, h₁, h₂]
  | some a =>
      cases h₂ : preimage? f j <;> simp [embedBlock, h₁, h₂]

theorem embedBlock_transpose {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) (A : Matrix (Fin r) (Fin r) α) (d : α) :
    (embedBlock f A d)ᵀ = embedBlock f Aᵀ d := by
  ext i j
  cases h₁ : preimage? f i with
  | none =>
      cases h₂ : preimage? f j with
      | none => by_cases hij : i = j <;> simp [embedBlock, h₁, h₂, hij, Ne.symm]
      | some b => simp [embedBlock, h₁, h₂]
  | some a =>
      cases h₂ : preimage? f j <;> simp [embedBlock, h₁, h₂]

theorem embedBlock_one_one {r M : ℕ} {α : Type*} [Zero α] [One α]
    (f : Fin r ↪ Fin M) :
    embedBlock f (1 : Matrix (Fin r) (Fin r) α) 1 = 1 := by
  ext i j
  cases h₁ : preimage? f i with
  | none =>
      cases h₂ : preimage? f j with
      | none => by_cases h : i = j <;> simp [embedBlock, h₁, h₂, Matrix.one_apply, h]
      | some b =>
          have hne : i ≠ j := fun h => preimage?_eq_none h₁ b (by rw [preimage?_eq_some h₂, h])
          simp only [embedBlock, Matrix.of_apply, h₁, h₂, Matrix.one_apply_ne hne]
  | some a =>
      cases h₂ : preimage? f j with
      | none =>
          have hne : i ≠ j := fun h => preimage?_eq_none h₂ a (by rw [preimage?_eq_some h₁, ← h])
          simp only [embedBlock, Matrix.of_apply, h₁, h₂, Matrix.one_apply_ne hne]
      | some b =>
          have hi := preimage?_eq_some h₁
          have hj := preimage?_eq_some h₂
          by_cases h : i = j
          · subst h
            have hab := f.injective (hi.trans hj.symm)
            subst hab
            simp only [embedBlock, Matrix.of_apply, h₁, Matrix.one_apply_eq]
          · have hne : a ≠ b := fun hab => h (by rw [← hi, ← hj, hab])
            simp only [embedBlock, Matrix.of_apply, h₁, h₂, Matrix.one_apply_ne h,
              Matrix.one_apply_ne hne]

theorem embedBlock_zero_zero {r M : ℕ} {α : Type*} [Zero α]
    (f : Fin r ↪ Fin M) :
    embedBlock f (0 : Matrix (Fin r) (Fin r) α) 0 = 0 := by
  ext i j
  cases h₁ : preimage? f i <;> cases h₂ : preimage? f j <;>
    simp [embedBlock, h₁, h₂]

theorem embedBlock_mul {r M : ℕ} {α : Type*} [NonUnitalNonAssocSemiring α]
    (f : Fin r ↪ Fin M) (A B : Matrix (Fin r) (Fin r) α) (d₁ d₂ : α) :
    embedBlock f A d₁ * embedBlock f B d₂ = embedBlock f (A * B) (d₁ * d₂) := by
  ext i j
  rw [Matrix.mul_apply]
  cases h₁ : preimage? f i <;> cases h₂ : preimage? f j
  · have hsum : (∑ k : Fin M, embedBlock f A d₁ i k * embedBlock f B d₂ k j) =
        if i = j then d₁ * d₂ else 0 := by
      have hterm : ∀ k : Fin M,
          embedBlock f A d₁ i k * embedBlock f B d₂ k j =
          if k = i then (if i = j then d₁ * d₂ else 0) else 0 := by
        intro k
        by_cases hki : k = i
        · subst k
          by_cases hij : i = j <;> simp [embedBlock, h₁, h₂, hij]
        · have hik : i ≠ k := fun h => hki h.symm
          cases hk : preimage? f k <;> simp [embedBlock, h₁, hk, hik, hki]
      simp_rw [hterm]
      simp
    simpa [embedBlock, h₁, h₂] using hsum
  · have hzero : ∀ k : Fin M,
        embedBlock f A d₁ i k * embedBlock f B d₂ k j = 0 := by
      intro k
      cases hk : preimage? f k <;> simp [embedBlock, h₁, h₂, hk]
    rw [Finset.sum_eq_zero (fun k _ => hzero k)]
    simp [embedBlock, h₁, h₂]
  · have hzero : ∀ k : Fin M,
        embedBlock f A d₁ i k * embedBlock f B d₂ k j = 0 := by
      intro k
      cases hk : preimage? f k <;> simp [embedBlock, h₁, h₂, hk]
    rw [Finset.sum_eq_zero (fun k _ => hzero k)]
    simp [embedBlock, h₁, h₂]
  · rename_i a b
    have hterm : ∀ k : Fin M,
        embedBlock f A d₁ i k * embedBlock f B d₂ k j =
        if k ∈ Finset.univ.image f then
          match preimage? f k with | some c => A a c * B c b | none => 0
        else 0 := by
      intro k
      cases hk : preimage? f k
      · have hnot : k ∉ Finset.univ.image f := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact preimage?_eq_none hk
        simp [embedBlock, h₁, h₂, hk, hnot]
      · rename_i c
        have hin : k ∈ Finset.univ.image f :=
          Finset.mem_image.mpr ⟨c, Finset.mem_univ _, preimage?_eq_some hk⟩
        simp [embedBlock, h₁, h₂, hk, hin]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_image (fun x _ y _ hxy => f.injective hxy)]
    simp only [preimage?_apply, embedBlock, Matrix.of_apply, h₁, h₂, Matrix.mul_apply]

private theorem toBlocks_mul₁₁ {r : ℕ} (X Y : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem toBlocks_mul₁₂ {r : ℕ} (X Y : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₁ * Y.toBlocks₁₂ + X.toBlocks₁₂ * Y.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem toBlocks_mul₂₁ {r : ℕ} (X Y : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    (X * Y).toBlocks₂₁ = X.toBlocks₂₁ * Y.toBlocks₁₁ + X.toBlocks₂₂ * Y.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem toBlocks_mul₂₂ {r : ℕ} (X Y : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem fromBlocks_embedBlock_mul {r M : ℕ} (f : Fin r ↪ Fin M)
    (A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix (Fin r) (Fin r) ℝ)
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ) :
    Matrix.fromBlocks (embedBlock f A₁₁ a₁₁) (embedBlock f A₁₂ a₁₂)
        (embedBlock f A₂₁ a₂₁) (embedBlock f A₂₂ a₂₂) *
      Matrix.fromBlocks (embedBlock f B₁₁ b₁₁) (embedBlock f B₁₂ b₁₂)
        (embedBlock f B₂₁ b₂₁) (embedBlock f B₂₂ b₂₂) =
      Matrix.fromBlocks
        (embedBlock f (A₁₁ * B₁₁ + A₁₂ * B₂₁) (a₁₁ * b₁₁ + a₁₂ * b₂₁))
        (embedBlock f (A₁₁ * B₁₂ + A₁₂ * B₂₂) (a₁₁ * b₁₂ + a₁₂ * b₂₂))
        (embedBlock f (A₂₁ * B₁₁ + A₂₂ * B₂₁) (a₂₁ * b₁₁ + a₂₂ * b₂₁))
        (embedBlock f (A₂₁ * B₁₂ + A₂₂ * B₂₂) (a₂₁ * b₁₂ + a₂₂ * b₂₂)) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [embedBlock_mul, ← embedBlock_add]

/-- Lift an `r`-mode quadrature matrix `S : Matrix (ModeIdx r) (ModeIdx r) ℝ` to `M` modes along
an embedding `f : Fin r ↪ Fin M`, acting as the identity on all unaddressed modes. -/
noncomputable def embedModes {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) : Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  Matrix.fromBlocks
    (embedBlock f S.toBlocks₁₁ 1)
    (embedBlock f S.toBlocks₁₂ 0)
    (embedBlock f S.toBlocks₂₁ 0)
    (embedBlock f S.toBlocks₂₂ 1)

theorem embedModes_one {r M : ℕ} (f : Fin r ↪ Fin M) :
    embedModes f 1 = 1 := by
  unfold embedModes
  have h11 : (1 : Matrix (ModeIdx r) (ModeIdx r) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (ModeIdx r) (ModeIdx r) ℝ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : (1 : Matrix (ModeIdx r) (ModeIdx r) ℝ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : (1 : Matrix (ModeIdx r) (ModeIdx r) ℝ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [h11, h12, h21, h22, embedBlock_one_one, embedBlock_zero_zero, Matrix.fromBlocks_one]

theorem embedModes_transpose {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    (embedModes f S)ᵀ = embedModes f Sᵀ := by
  unfold embedModes
  rw [Matrix.fromBlocks_transpose, embedBlock_transpose, embedBlock_transpose,
    embedBlock_transpose, embedBlock_transpose]
  have ht11 : (Sᵀ).toBlocks₁₁ = S.toBlocks₁₁ᵀ := rfl
  have ht12 : (Sᵀ).toBlocks₁₂ = S.toBlocks₂₁ᵀ := rfl
  have ht21 : (Sᵀ).toBlocks₂₁ = S.toBlocks₁₂ᵀ := rfl
  have ht22 : (Sᵀ).toBlocks₂₂ = S.toBlocks₂₂ᵀ := rfl
  rw [ht11, ht12, ht21, ht22]

theorem embedModes_mul {r M : ℕ} (f : Fin r ↪ Fin M)
    (S₁ S₂ : Matrix (ModeIdx r) (ModeIdx r) ℝ) :
    embedModes f (S₁ * S₂) = embedModes f S₁ * embedModes f S₂ := by
  unfold embedModes
  rw [fromBlocks_embedBlock_mul, toBlocks_mul₁₁, toBlocks_mul₁₂, toBlocks_mul₂₁, toBlocks_mul₂₂]
  norm_num

theorem isSymplectic_embedModes {r M : ℕ} (f : Fin r ↪ Fin M)
    {S : Matrix (ModeIdx r) (ModeIdx r) ℝ} (hS : IsSymplectic S) :
    IsSymplectic (embedModes f S) := by
  have hω : omegaMatrix M =
      Matrix.fromBlocks
        (embedBlock f (omegaMatrix r).toBlocks₁₁ 0)
        (embedBlock f (omegaMatrix r).toBlocks₁₂ 1)
        (embedBlock f (omegaMatrix r).toBlocks₂₁ (-1))
        (embedBlock f (omegaMatrix r).toBlocks₂₂ 0) := by
    have h11 : (omegaMatrix r).toBlocks₁₁ = 0 := rfl
    have h12 : (omegaMatrix r).toBlocks₁₂ = 1 := rfl
    have h21 : (omegaMatrix r).toBlocks₂₁ = -1 := rfl
    have h22 : (omegaMatrix r).toBlocks₂₂ = 0 := rfl
    rw [h11, h12, h21, h22, embedBlock_zero_zero, embedBlock_one_one,
      show (-1 : Matrix (Fin r) (Fin r) ℝ) = -(1 : Matrix (Fin r) (Fin r) ℝ) by rfl,
      embedBlock_neg, embedBlock_one_one]
    rfl
  unfold IsSymplectic
  rw [embedModes_transpose]
  calc
    embedModes f S * omegaMatrix M * embedModes f Sᵀ
      = Matrix.fromBlocks
          (embedBlock f (S * omegaMatrix r * Sᵀ).toBlocks₁₁ 0)
          (embedBlock f (S * omegaMatrix r * Sᵀ).toBlocks₁₂ 1)
          (embedBlock f (S * omegaMatrix r * Sᵀ).toBlocks₂₁ (-1))
          (embedBlock f (S * omegaMatrix r * Sᵀ).toBlocks₂₂ 0) := by
          unfold embedModes
          nth_rw 1 [hω]
          rw [fromBlocks_embedBlock_mul, fromBlocks_embedBlock_mul,
            toBlocks_mul₁₁ (S * omegaMatrix r) Sᵀ, toBlocks_mul₁₂ (S * omegaMatrix r) Sᵀ,
            toBlocks_mul₂₁ (S * omegaMatrix r) Sᵀ, toBlocks_mul₂₂ (S * omegaMatrix r) Sᵀ,
            toBlocks_mul₁₁ S (omegaMatrix r), toBlocks_mul₁₂ S (omegaMatrix r),
            toBlocks_mul₂₁ S (omegaMatrix r), toBlocks_mul₂₂ S (omegaMatrix r)]
          norm_num
    _ = omegaMatrix M := by rw [hS]; exact hω.symm

/-- Single-mode index embedding `(0 : Fin 1) ↦ k` inside `Fin M`. -/
def singleModeEmb (M : ℕ) (k : Fin M) : Fin 1 ↪ Fin M :=
  ⟨fun _ => k, fun a b _ => Subsingleton.elim a b⟩

/-- Two-mode index embedding `(0 ↦ j, 1 ↦ k)` inside `Fin M` for distinct `j ≠ k`. -/
def twoModeEmb (M : ℕ) (j k : Fin M) (hjk : j ≠ k) : Fin 2 ↪ Fin M :=
  ⟨![j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hjk
    · rfl⟩

/-- `M`-mode embedded phase shifter applying `phaseShifter φ` to mode `k : Fin M` and the
identity to all other modes. -/
noncomputable def embedPhaseShifter (M : ℕ) (k : Fin M) (φ : ℝ) :
    Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  embedModes (singleModeEmb M k) (phaseShifter φ)

theorem isSymplectic_embedPhaseShifter (M : ℕ) (k : Fin M) (φ : ℝ) :
    IsSymplectic (embedPhaseShifter M k φ) :=
  isSymplectic_embedModes (singleModeEmb M k) (isSymplectic_phaseShifter φ)

/-- `M`-mode embedded single-mode squeezer applying `singleModeSqueezer r` to mode `k : Fin M`. -/
noncomputable def embedSqueezer (M : ℕ) (k : Fin M) (r : ℝ) :
    Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  embedModes (singleModeEmb M k) (singleModeSqueezer r)

theorem isSymplectic_embedSqueezer (M : ℕ) (k : Fin M) (r : ℝ) :
    IsSymplectic (embedSqueezer M k r) :=
  isSymplectic_embedModes (singleModeEmb M k) (isSymplectic_singleModeSqueezer r)

/-- `M`-mode embedded two-mode beam splitter applying `beamSplitterSymplectic θ` to modes `(j, k)`. -/
noncomputable def embedBeamSplitter (M : ℕ) (j k : Fin M) (hjk : j ≠ k) (θ : ℝ) :
    Matrix (ModeIdx M) (ModeIdx M) ℝ :=
  embedModes (twoModeEmb M j k hjk) (beamSplitterSymplectic θ)

theorem isSymplectic_embedBeamSplitter (M : ℕ) (j k : Fin M) (hjk : j ≠ k) (θ : ℝ) :
    IsSymplectic (embedBeamSplitter M j k hjk θ) :=
  isSymplectic_embedModes (twoModeEmb M j k hjk) (isSymplectic_beamSplitterSymplectic θ)

theorem embedPhaseShifter_mul_transpose (M : ℕ) (k : Fin M) (φ : ℝ) :
    embedPhaseShifter M k φ * (embedPhaseShifter M k φ)ᵀ = 1 := by
  have h1 : phaseShifter φ * (phaseShifter φ)ᵀ = 1 := by
    rw [phaseShifter_eq_unitaryToSymplectic]
    exact unitaryToSymplectic_mul_transpose (phaseShifterUnitary_unitary φ)
  rw [embedPhaseShifter, embedModes_transpose, ← embedModes_mul, h1, embedModes_one]

theorem embedBeamSplitter_mul_transpose (M : ℕ) (j k : Fin M) (hjk : j ≠ k) (θ : ℝ) :
    embedBeamSplitter M j k hjk θ * (embedBeamSplitter M j k hjk θ)ᵀ = 1 := by
  have h1 : beamSplitterSymplectic θ * (beamSplitterSymplectic θ)ᵀ = 1 := by
    rw [beamSplitterSymplectic_eq_unitaryToSymplectic]
    exact unitaryToSymplectic_mul_transpose (beamSplitterUnitary_unitary θ)
  rw [embedBeamSplitter, embedModes_transpose, ← embedModes_mul, h1, embedModes_one]

theorem embedPhaseShifter_one_eq (φ : ℝ) :
    embedPhaseShifter 1 0 φ = phaseShifter φ := by
  have hp : preimage? (singleModeEmb 1 0) 0 = some 0 := preimage?_apply (singleModeEmb 1 0) 0
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i; fin_cases j
      simp [embedPhaseShifter, embedModes, embedBlock, hp, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

theorem embedBeamSplitter_two_eq (θ : ℝ) :
    embedBeamSplitter 2 0 1 (by decide) θ = beamSplitterSymplectic θ := by
  have h0 : preimage? (twoModeEmb 2 0 1 (by decide)) 0 = some 0 :=
    preimage?_apply (twoModeEmb 2 0 1 (by decide)) 0
  have h1 : preimage? (twoModeEmb 2 0 1 (by decide)) 1 = some 1 :=
    preimage?_apply (twoModeEmb 2 0 1 (by decide)) 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i <;> fin_cases j <;>
        simp [embedBeamSplitter, embedModes, embedBlock, h0, h1, Matrix.toBlocks₁₁,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

@[simp]
theorem embedModes_apply_emb_inl_inl {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (a b : Fin r) :
    embedModes f S (Sum.inl (f a)) (Sum.inl (f b)) = S (Sum.inl a) (Sum.inl b) := by
  simp [embedModes]; rfl

@[simp]
theorem embedModes_apply_emb_inl_inr {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (a b : Fin r) :
    embedModes f S (Sum.inl (f a)) (Sum.inr (f b)) = S (Sum.inl a) (Sum.inr b) := by
  simp [embedModes]; rfl

@[simp]
theorem embedModes_apply_emb_inr_inl {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (a b : Fin r) :
    embedModes f S (Sum.inr (f a)) (Sum.inl (f b)) = S (Sum.inr a) (Sum.inl b) := by
  simp [embedModes]; rfl

@[simp]
theorem embedModes_apply_emb_inr_inr {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (a b : Fin r) :
    embedModes f S (Sum.inr (f a)) (Sum.inr (f b)) = S (Sum.inr a) (Sum.inr b) := by
  simp [embedModes]; rfl

/-- A gate embedded along `f` acts as the identity on the `q`-quadrature of any spectator mode. -/
theorem embedModes_mulVec_spectator_inl {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (v : ModeIdx M → ℝ) {i : Fin M}
    (hi : ∀ a : Fin r, f a ≠ i) :
    (embedModes f S *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
  change (Matrix.fromBlocks (embedBlock f S.toBlocks₁₁ 1) (embedBlock f S.toBlocks₁₂ 0)
      (embedBlock f S.toBlocks₂₁ 0) (embedBlock f S.toBlocks₂₂ 1) *ᵥ v) (Sum.inl i) = _
  rw [Matrix.fromBlocks_mulVec]
  simp [embedBlock_mulVec_not_mem f _ _ _ hi]

/-- A gate embedded along `f` acts as the identity on the `p`-quadrature of any spectator mode. -/
theorem embedModes_mulVec_spectator_inr {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (v : ModeIdx M → ℝ) {i : Fin M}
    (hi : ∀ a : Fin r, f a ≠ i) :
    (embedModes f S *ᵥ v) (Sum.inr i) = v (Sum.inr i) := by
  change (Matrix.fromBlocks (embedBlock f S.toBlocks₁₁ 1) (embedBlock f S.toBlocks₁₂ 0)
      (embedBlock f S.toBlocks₂₁ 0) (embedBlock f S.toBlocks₂₂ 1) *ᵥ v) (Sum.inr i) = _
  rw [Matrix.fromBlocks_mulVec]
  simp [embedBlock_mulVec_not_mem f _ _ _ hi]

/-- Action of `embedModes f S` on addressed `q`-quadratures restricts to `S` on the image of `f`. -/
theorem embedModes_mulVec_emb_inl {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (v : ModeIdx M → ℝ) (a : Fin r) :
    (embedModes f S *ᵥ v) (Sum.inl (f a)) = (S *ᵥ (v ∘ Sum.map f f)) (Sum.inl a) := by
  change (Matrix.fromBlocks (embedBlock f S.toBlocks₁₁ 1) (embedBlock f S.toBlocks₁₂ 0)
      (embedBlock f S.toBlocks₂₁ 0) (embedBlock f S.toBlocks₂₂ 1) *ᵥ v) (Sum.inl (f a)) = _
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, embedBlock_mulVec_emb]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]

/-- Action of `embedModes f S` on addressed `p`-quadratures restricts to `S` on the image of `f`. -/
theorem embedModes_mulVec_emb_inr {r M : ℕ} (f : Fin r ↪ Fin M)
    (S : Matrix (ModeIdx r) (ModeIdx r) ℝ) (v : ModeIdx M → ℝ) (a : Fin r) :
    (embedModes f S *ᵥ v) (Sum.inr (f a)) = (S *ᵥ (v ∘ Sum.map f f)) (Sum.inr a) := by
  change (Matrix.fromBlocks (embedBlock f S.toBlocks₁₁ 1) (embedBlock f S.toBlocks₁₂ 0)
      (embedBlock f S.toBlocks₂₁ 0) (embedBlock f S.toBlocks₂₂ 1) *ᵥ v) (Sum.inr (f a)) = _
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, embedBlock_mulVec_emb]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Two gates embedded along embeddings `f` and `g` with disjoint mode supports commute. -/
theorem embedModes_comm_of_disjoint {r₁ r₂ M : ℕ}
    (f : Fin r₁ ↪ Fin M) (g : Fin r₂ ↪ Fin M) (hfg : ∀ a b, f a ≠ g b)
    (S₁ : Matrix (ModeIdx r₁) (ModeIdx r₁) ℝ)
    (S₂ : Matrix (ModeIdx r₂) (ModeIdx r₂) ℝ) :
    embedModes f S₁ * embedModes g S₂ = embedModes g S₂ * embedModes f S₁ := by
  have hgf : ∀ a b, g a ≠ f b := fun a b h => hfg b a h.symm
  unfold embedModes
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · rw [embedBlock_mul_zero_of_disjoint f g hfg, embedBlock_mul_zero_of_disjoint g f hgf,
      embedBlock_comm_of_disjoint f g hfg]
  · rw [embedBlock_mul_zero_right_of_disjoint f g hfg, embedBlock_zero_mul_one_of_disjoint f g hfg,
      embedBlock_mul_zero_right_of_disjoint g f hgf, embedBlock_zero_mul_one_of_disjoint g f hgf,
      add_comm]
  · rw [embedBlock_zero_mul_one_of_disjoint f g hfg, embedBlock_mul_zero_right_of_disjoint f g hfg,
      embedBlock_zero_mul_one_of_disjoint g f hgf, embedBlock_mul_zero_right_of_disjoint g f hgf,
      add_comm]
  · rw [embedBlock_mul_zero_of_disjoint f g hfg, embedBlock_mul_zero_of_disjoint g f hgf,
      embedBlock_comm_of_disjoint f g hfg]

end QITFoundation.Bosonic.Gaussian
