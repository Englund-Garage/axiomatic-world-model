/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Matrix.Block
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

## Main results

* `QITFoundation.Bosonic.Gaussian.GaussianState.cov_posSemidef`: `(Σ + iΩ) ≥ 0 → Σ ≥ 0`.
* `QITFoundation.Bosonic.Gaussian.GaussianState.cov_posDef`: `(Σ + iΩ) ≥ 0 → Σ > 0` (`PosDef`).
* `QITFoundation.Bosonic.Gaussian.GaussianState.singleMode_robertson_schrodinger`:
  `1 ≤ σ_qq * σ_pp - σ_qp²` for every 1-mode Gaussian state.
* `QITFoundation.Bosonic.Gaussian.squeezedSingleMode_saturates`: `e^{-2r} * e^{2r} - 0² = 1`.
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

end QITFoundation.Bosonic.Gaussian
