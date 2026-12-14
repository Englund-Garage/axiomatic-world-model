import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Wilde.Applications.QOptics.BeamSplitter

/-!
# QuREBB emission and dark counts as matrix Kraus maps

Port of the Apache-2.0 formalization of Wilde's text by the same author.
Source model: QuREBB (QuTech-Delft, BSD-3-Clause, © 2023 QuTech),
`spontaneous_emission_fock_spi` and `dark_counts`; arXiv:2310.19878 Table 1.
Spin 0 is dark and spin 1 is bright; photon, loss and incoherent modes start in vacuum.
The shipped map attenuates the dark branch by `pc`; the corrected map preserves it.
All statements remain at matrix level, including the shipped trace-preservation defect.
-/

open Matrix
open scoped ComplexOrder

namespace Wilde.Applications.QOptics.QuREBB
noncomputable section

/-- Output `(spin, photon, loss, incoherent)` with photon cutoff 2. -/
abbrev EOut := Fin 2 × Fin 3 × Fin 2 × Fin 2

/-- The output Fock ket `|s,p,l,i⟩`. -/
def eket (s : Fin 2) (p : Fin 3) (l i : Fin 2) : EOut → ℂ := Pi.single (s, p, l, i) 1

/-- The matrix unit `|o⟩⟨s|`. -/
def eop (o : EOut) (s : Fin 2) : Matrix EOut (Fin 2) ℂ := fun x y => if x = o ∧ y = s then 1 else 0

def Ccoh : Matrix EOut (Fin 2) ℂ := eop (0, 0, 0, 0) 0 + eop (1, 1, 0, 0) 1
def Closs : Matrix EOut (Fin 2) ℂ := eop (1, 0, 1, 0) 1
def Cincoh : Matrix EOut (Fin 2) ℂ := eop (1, 0, 0, 1) 1
def C2ph : Matrix EOut (Fin 2) ℂ := eop (1, 2, 0, 0) 1

/-- Operator sum `ρ ↦ Σ K ρ K†`. -/
def krausMap {m n ι : Type*} [Fintype ι] [Fintype n] (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    Matrix m m ℂ :=
  ∑ k, K k * ρ * (K k)ᴴ

/-- Shipped QuREBB / Table 1 emission. -/
def shippedKraus (pc pi p2 pl : ℝ) : Fin 3 → Matrix EOut (Fin 2) ℂ :=
  ![(Real.sqrt pc : ℂ) • Ccoh + (Real.sqrt pl : ℂ) • Closs, (Real.sqrt pi : ℂ) • Cincoh,
    (Real.sqrt p2 : ℂ) • C2ph]

/-- Corrected emission: the dark branch carries amplitude 1. -/
def correctedKraus (pc pi p2 pl : ℝ) : Fin 3 → Matrix EOut (Fin 2) ℂ :=
  ![eop (0, 0, 0, 0) 0 + (Real.sqrt pc : ℂ) • eop (1, 1, 0, 0) 1 + (Real.sqrt pl : ℂ) • Closs,
    (Real.sqrt pi : ℂ) • Cincoh, (Real.sqrt p2 : ℂ) • C2ph]

def darkDM : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))
def brightDM : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (Pi.single 1 1) (star (Pi.single 1 1))

theorem krausMap_trace {m n ι : Type*} [Fintype ι] [Fintype n] [Fintype m] (K : ι → Matrix m n ℂ)
    (ρ : Matrix n n ℂ) : (krausMap K ρ).trace = ((∑ k, (K k)ᴴ * K k) * ρ).trace := by
  simp only [krausMap, Matrix.trace_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

theorem krausMap_posSemidef {m n ι : Type*} [Fintype ι] [Fintype n] [Fintype m]
    (K : ι → Matrix m n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : (krausMap K ρ).PosSemidef := by
  unfold krausMap
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hρ.mul_mul_conjTranspose_same (K a)).add ih

theorem krausMap_vecMulVec {m n ι : Type*} [Fintype ι] [Fintype n] (K : ι → Matrix m n ℂ)
    (u : n → ℂ) : krausMap K (vecMulVec u (star u)) = ∑ k, vecMulVec (K k *ᵥ u) (star (K k *ᵥ u)) := by
  unfold krausMap
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem eop_mulVec_single (o : EOut) (s t : Fin 2) :
    eop o s *ᵥ Pi.single t 1 = if s = t then Pi.single o 1 else 0 := by
  funext x
  simp only [eop, mulVec, dotProduct]
  rw [Finset.sum_eq_single t (fun y _ hy => by simp [hy]) (by simp)]
  by_cases h : s = t
  · subst h; by_cases hx : x = o
    · subst hx; simp
    · simp [hx]
  · simp [h, Ne.symm h]

theorem eop_ct_mul_eop (o o' : EOut) (s s' : Fin 2) :
    (eop o s)ᴴ * eop o' s' = if o = o' then vecMulVec (Pi.single s 1) (Pi.single s' 1) else 0 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, eop]
  rw [Finset.sum_eq_single o' (fun x _ hx => by simp [hx]) (by simp)]
  by_cases h : o = o'
  · subst h; by_cases ha : a = s <;> by_cases hb : b = s' <;> simp [ha, hb, vecMulVec_apply]
  · simp only [h, ite_false, Matrix.zero_apply]
    by_cases ha : a = s <;> by_cases hb : b = s' <;> simp [ha, hb, Ne.symm h]

theorem sqrt_mul_self_c {p : ℝ} (hp : 0 ≤ p) : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = p := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]

theorem shipped_kraus_sum (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2) (hl : 0 ≤ pl) :
    ∑ k, (shippedKraus pc pi p2 pl k)ᴴ * shippedKraus pc pi p2 pl k =
      !![(pc : ℂ), 0; 0, pc + pl + pi + p2] := by
  have ec := sqrt_mul_self_c hc; have el := sqrt_mul_self_c hl
  have ei := sqrt_mul_self_c hi; have e2 := sqrt_mul_self_c h2
  simp only [Fin.sum_univ_three, shippedKraus, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Ccoh, Closs, Cincoh, C2ph,
    conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, eop_ct_mul_eop]
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Matrix.add_apply, Matrix.smul_apply]
    simp [vecMulVec_apply, Prod.ext_iff, Complex.conj_ofReal]
  all_goals first
    | linear_combination ec
    | linear_combination ec + el + ei + e2

theorem corrected_kraus_sum (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2) (hl : 0 ≤ pl) :
    ∑ k, (correctedKraus pc pi p2 pl k)ᴴ * correctedKraus pc pi p2 pl k =
      !![(1 : ℂ), 0; 0, pc + pl + pi + p2] := by
  have ec := sqrt_mul_self_c hc; have el := sqrt_mul_self_c hl
  have ei := sqrt_mul_self_c hi; have e2 := sqrt_mul_self_c h2
  simp only [Fin.sum_univ_three, correctedKraus, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Closs, Cincoh, C2ph,
    conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, eop_ct_mul_eop]
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [Matrix.add_apply, Matrix.smul_apply]
    simp [vecMulVec_apply, Prod.ext_iff, Complex.conj_ofReal]
  first
    | linear_combination ec
    | linear_combination ec + el + ei + e2

theorem shipped_dark_trace (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2) (hl : 0 ≤ pl) :
    (krausMap (shippedKraus pc pi p2 pl) darkDM).trace = pc := by
  rw [krausMap_trace, shipped_kraus_sum pc pi p2 pl hc hi h2 hl]
  simp [Matrix.trace, Fin.sum_univ_two, darkDM, vecMulVec_apply, Pi.single_apply,
    Matrix.vecMul, dotProduct]

theorem shipped_not_tracePreserving (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2)
    (hl : 0 ≤ pl) (h1 : pc < 1) :
    ¬ ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, (krausMap (shippedKraus pc pi p2 pl) ρ).trace = ρ.trace := by
  intro h
  have e := h darkDM
  rw [shipped_dark_trace pc pi p2 pl hc hi h2 hl] at e
  have : darkDM.trace = 1 := by
    simp [Matrix.trace, darkDM, vecMulVec_apply, Pi.single_apply]
  rw [this] at e
  have : pc = 1 := by exact_mod_cast e
  linarith

/-- On the bright spin the shipped map preserves trace. -/
theorem shipped_bright_trace (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2) (hl : 0 ≤ pl)
    (hsum : pc + pi + p2 + pl = 1) :
    (krausMap (shippedKraus pc pi p2 pl) brightDM).trace = 1 := by
  rw [krausMap_trace, shipped_kraus_sum pc pi p2 pl hc hi h2 hl]
  simp [Matrix.trace, Fin.sum_univ_two, brightDM, vecMulVec_apply, Pi.single_apply,
    Matrix.vecMul, dotProduct]
  have : ((pc + pl + pi + p2 : ℝ) : ℂ) = 1 := by rw [show pc + pl + pi + p2 = 1 by linarith]; simp
  push_cast at this; exact this

theorem corrected_kraus_complete (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2)
    (hl : 0 ≤ pl) (hsum : pc + pi + p2 + pl = 1) :
    ∑ k, (correctedKraus pc pi p2 pl k)ᴴ * correctedKraus pc pi p2 pl k = 1 := by
  rw [corrected_kraus_sum pc pi p2 pl hc hi h2 hl]
  have : ((pc + pl + pi + p2 : ℝ) : ℂ) = 1 := by rw [show pc + pl + pi + p2 = 1 by linarith]; simp
  push_cast at this
  rw [this]
  ext a b; fin_cases a <;> fin_cases b <;> simp

theorem corrected_tracePreserving (pc pi p2 pl : ℝ) (hc : 0 ≤ pc) (hi : 0 ≤ pi) (h2 : 0 ≤ p2)
    (hl : 0 ≤ pl) (hsum : pc + pi + p2 + pl = 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (krausMap (correctedKraus pc pi p2 pl) ρ).trace = ρ.trace := by
  rw [krausMap_trace, corrected_kraus_complete pc pi p2 pl hc hi h2 hl hsum, Matrix.one_mul]

/-- Kraus form tensored with an arbitrary finite ancilla preserves PSD. -/
theorem corrected_completelyPositive (pc pi p2 pl : ℝ) {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Matrix (Fin 2 × A) (Fin 2 × A) ℂ) (hρ : ρ.PosSemidef) :
    (krausMap (fun k => kronecker (correctedKraus pc pi p2 pl k) (1 : Matrix A A ℂ)) ρ).PosSemidef :=
  krausMap_posSemidef _ ρ hρ

theorem corrected_dark (pc pi p2 pl : ℝ) :
    krausMap (correctedKraus pc pi p2 pl) darkDM = vecMulVec (eket 0 0 0 0) (star (eket 0 0 0 0)) := by
  rw [darkDM, krausMap_vecMulVec, Fin.sum_univ_three]
  simp only [correctedKraus, Closs, Cincoh, C2ph, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.add_mulVec,
    Matrix.smul_mulVec, eop_mulVec_single]
  simp [eket]

theorem corrected_eq_shipped_bright (pc pi p2 pl : ℝ) :
    krausMap (correctedKraus pc pi p2 pl) brightDM = krausMap (shippedKraus pc pi p2 pl) brightDM := by
  rw [brightDM, krausMap_vecMulVec, krausMap_vecMulVec, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [correctedKraus, shippedKraus, Ccoh, Closs, Cincoh, C2ph, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.add_mulVec, Matrix.smul_mulVec, eop_mulVec_single]
  simp

/-- QuREBB dark counts `dc · a†ρa + (1 − dc)ρ`, with photon cutoff 2. -/
def darkCounts (dc : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (dc : ℂ) • ((ann 2)ᴴ * ρ * ann 2) + ((1 - dc : ℝ) : ℂ) • ρ

def onePhotonDM : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec (Pi.single 1 1) (star (Pi.single 1 1))

theorem darkCounts_one_photon (dc : ℝ) (hdc : 0 < dc) :
    (darkCounts dc onePhotonDM).trace = 1 + dc ∧ 1 < (darkCounts dc onePhotonDM).trace.re := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have ht : (darkCounts dc onePhotonDM).trace = 1 + dc := by
    simp only [darkCounts, Matrix.trace, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diag_apply]
    simp [onePhotonDM, Fin.sum_univ_three, Matrix.mul_apply,
      conjTranspose_apply, ann, vecMulVec_apply, Pi.single_apply,
      Complex.conj_ofReal]
    linear_combination (dc : ℂ) * h2
  refine ⟨ht, ?_⟩
  rw [ht]; simp; linarith

end
end Wilde.Applications.QOptics.QuREBB
