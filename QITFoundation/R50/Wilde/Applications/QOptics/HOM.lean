import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Wilde.Applications.QOptics.BeamSplitter

/-!
# Hong–Ou–Mandel interference from the beam-splitter exponential

Port of the Apache-2.0 Wilde formalization. On modes truncated at `N+2`,
the two-photon action follows from eigenvectors of the beam-splitter generator.
At the balanced splitter the coincidence amplitude vanishes.
-/

open Matrix
namespace Wilde.Applications.QOptics
noncomputable section

theorem fin3_val_one (N : ℕ) : ((1 : Fin (N + 3)) : ℕ) = 1 := by simp
theorem fin3_val_two (N : ℕ) : ((2 : Fin (N + 3)) : ℕ) = 2 := by simp

theorem ann2_one_right (N : ℕ) (i : Fin (N + 3)) : ann (N + 2) i 1 = if i = 0 then 1 else 0 := by
  simpa [Nat.add_assoc] using ann_one_right (N + 1) i

theorem ann2_two_right (N : ℕ) (i : Fin (N + 3)) :
    ann (N + 2) i 2 = if i = 1 then (Real.sqrt 2 : ℂ) else 0 := by
  unfold ann
  rw [fin3_val_two]
  by_cases hi : i = 1
  · subst hi; rw [fin3_val_one, ite_eq_left rfl, ite_eq_left rfl]; norm_num
  · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext (by rw [h, fin3_val_one]))
    rw [ite_eq_right (by omega), ite_eq_right hi]

theorem annH2_zero_right (N : ℕ) (i : Fin (N + 3)) :
    (ann (N + 2))ᴴ i 0 = if i = 1 then 1 else 0 := by
  simpa [Nat.add_assoc] using annH_zero_right (N + 1) i

theorem annH2_one_right (N : ℕ) (i : Fin (N + 3)) :
    (ann (N + 2))ᴴ i 1 = if i = 2 then (Real.sqrt 2 : ℂ) else 0 := by
  rw [conjTranspose_apply]
  unfold ann
  rw [fin3_val_one]
  by_cases hi : i = 2
  · subst hi; rw [fin3_val_two, ite_eq_left rfl, ite_eq_left rfl]; simp
  · have : (i : ℕ) ≠ 2 := fun h => hi (Fin.ext (by rw [h, fin3_val_two]))
    rw [ite_eq_right (by omega), ite_eq_right hi, star_zero]

theorem bsGen2_one_one (N : ℕ) :
    bsGen (N + 2) *ᵥ ket 1 1 = (Real.sqrt 2 : ℂ) • ket 2 0 - (Real.sqrt 2 : ℂ) • ket 0 2 := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann2_one_right, annH2_one_right,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs <;> simp_all

theorem bsGen2_two_zero (N : ℕ) : bsGen (N + 2) *ᵥ ket 2 0 = -((Real.sqrt 2 : ℂ) • ket 1 1) := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann_zero_right, ann2_two_right,
    annH2_zero_right, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs <;> simp_all

theorem bsGen2_zero_two (N : ℕ) : bsGen (N + 2) *ᵥ ket 0 2 = (Real.sqrt 2 : ℂ) • ket 1 1 := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann_zero_right, ann2_two_right,
    annH2_zero_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs <;> simp_all

theorem sqrt2_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Eigenvectors of the two-photon generator with eigenvalues `2 s i θ`. -/
theorem bsGen2_eigen (N : ℕ) (θ : ℝ) (s : ℂ) (hs : s * s = 1) :
    ((θ : ℂ) • bsGen (N + 2)) *ᵥ
        (ket 2 0 + (s * Complex.I * (Real.sqrt 2 : ℂ)) • ket 1 1 - ket 0 2)
      = (s * 2 * Complex.I * θ) •
        (ket 2 0 + (s * Complex.I * (Real.sqrt 2 : ℂ)) • ket 1 1 - ket 0 2) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, bsGen2_one_one,
    bsGen2_two_zero, bsGen2_zero_two]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination ((θ : ℂ) * s * Complex.I * (ket 2 0 p - ket 0 2 p)) * sqrt2_mul_self
    + (-2 * (θ : ℂ) * (Real.sqrt 2 : ℂ) * ket 1 1 p * s ^ 2) * Complex.I_mul_I
    + (2 * (θ : ℂ) * (Real.sqrt 2 : ℂ) * ket 1 1 p) * hs

/-- Two-photon beam-splitter action derived from the exponential at every truncation. -/
theorem bs_one_one (N : ℕ) (θ : ℝ) :
    bs (N + 2) θ *ᵥ ket 1 1
      = ((Real.sin (2 * θ) / Real.sqrt 2 : ℝ) : ℂ) • ket 2 0 + (Real.cos (2 * θ) : ℂ) • ket 1 1
        - ((Real.sin (2 * θ) / Real.sqrt 2 : ℝ) : ℂ) • ket 0 2 := by
  have hp := exp_mulVec_of_eigen _ _ _ (bsGen2_eigen N θ 1 (by ring))
  have hm := exp_mulVec_of_eigen _ _ _ (bsGen2_eigen N θ (-1) (by ring))
  rw [show (1 : ℂ) * 2 * Complex.I * θ = (2 * θ) * Complex.I by ring] at hp
  rw [show (-1 : ℂ) * 2 * Complex.I * θ = -(2 * θ) * Complex.I by ring] at hm
  have hr := sqrt2_mul_self
  have hr0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hr; norm_num at hr
  have hrinv : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr0
  have hsplit : ket (N := N + 2) 1 1 = (-Complex.I * (Real.sqrt 2 : ℂ) / 4) •
      ((ket 2 0 + ((1 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ)) • ket 1 1 - ket 0 2)
        - (ket 2 0 + ((-1 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ)) • ket 1 1 - ket 0 2)) := by
    funext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (ket 1 1 p * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2) * Complex.I_mul_I
      - (ket 1 1 p / 2) * hr
  rw [bs, hsplit, Matrix.mulVec_smul, Matrix.mulVec_sub, hp, hm, ← Complex.exp_eq_exp_ℂ]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.cos, Complex.sin, div_eq_mul_inv, Complex.ofReal_inv]
  linear_combination
    (-Complex.I * (ket 2 0 p - ket 0 2 p) * (Complex.exp (2 * (θ : ℂ) * Complex.I)
      - Complex.exp (-(2 * (θ : ℂ)) * Complex.I)) * (Real.sqrt 2 : ℂ)⁻¹ / 4) * hr
    + (Complex.I * (ket 2 0 p - ket 0 2 p) * (Complex.exp (2 * (θ : ℂ) * Complex.I)
      - Complex.exp (-(2 * (θ : ℂ)) * Complex.I)) * (Real.sqrt 2 : ℂ) / 4) * hrinv

/-- Balanced-splitter bunching and the vanishing coincidence amplitude. -/
theorem hom_bunching (N : ℕ) :
    bs (N + 2) (Real.pi / 4) *ᵥ ket 1 1
      = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 2 0 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 0 2 ∧
    (bs (N + 2) (Real.pi / 4) *ᵥ ket 1 1) (1, 1) = 0 := by
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hU : bs (N + 2) (Real.pi / 4) *ᵥ ket 1 1
      = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 2 0 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 0 2 := by
    rw [bs_one_one, h2, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  refine ⟨hU, ?_⟩
  rw [hU]
  have h12 : (1 : Fin (N + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h; rw [fin3_val_one, fin3_val_two] at this; omega
  have h10 : (1 : Fin (N + 3)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [fin3_val_one] at this; simp at this
  simp [ket_apply, h12, h10]

end
end Wilde.Applications.QOptics
