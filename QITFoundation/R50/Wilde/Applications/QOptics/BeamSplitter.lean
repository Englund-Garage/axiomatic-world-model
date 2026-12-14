/- Port of the Apache-2.0 Wilde formalization; Wilde §5.2 / N&C §7.4.2
(beam splitter `U(θ) = exp(θ(a†b − ab†))`, single-photon action `|1,0⟩ ↦ cos θ|1,0⟩ − sin θ|0,1⟩`),
Wilde §21.6 / N&C §8.3.5 (pure loss on the photon qubit is amplitude damping with `γ = sin²θ`).
API names checked against the pinned Mathlib source under `.lake/packages/mathlib` (lane rule 6);
ctx7-exempt: the ctx7 CLI is not permitted in this lane, the pinned source is the version-exact reference. -/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Algebra.Order.Floor.Defs
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampMatrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Truncated bosonic modes, the beam splitter, and pure loss 

Two bosonic modes truncated at `N` photons; annihilation `a|n⟩ = √n|n−1⟩`; beam-splitter unitary
`U(θ) = exp(θ(a†⊗e − a⊗e†))` (a genuine matrix exponential). We prove the truncated CCR, the
single-photon action of `U(θ)` (from the exponential, via an eigenvector lemma), and that
environment-in-vacuum pure loss restricted to the photon qubit `span{|0⟩,|1⟩}` is the
amplitude-damping matrix map `adMat (sin²θ)` (for `cos θ ≥ 0`), at every truncation level.
-/

open Matrix

namespace Wilde.Applications.QOptics
noncomputable section

/-- Annihilation on one mode truncated at `N` photons: `a i j = √j` when `j = i + 1`. -/
def ann (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => if (j : ℕ) = (i : ℕ) + 1 then (Real.sqrt (j : ℕ) : ℂ) else 0

/-- Two-mode index `(n_signal, n_env)`. -/
abbrev TwoMode (N : ℕ) := Fin (N + 1) × Fin (N + 1)

/-- Beam-splitter generator `G = a† ⊗ e − a ⊗ e†`. -/
def bsGen (N : ℕ) : Matrix (TwoMode N) (TwoMode N) ℂ :=
  Matrix.kronecker (ann N)ᴴ (ann N) - Matrix.kronecker (ann N) (ann N)ᴴ

/-- Beam-splitter unitary `U(θ) = exp(θ G)`; transmissivity `η = cos²θ`. -/
def bs (N : ℕ) (θ : ℝ) : Matrix (TwoMode N) (TwoMode N) ℂ :=
  NormedSpace.exp ((θ : ℂ) • bsGen N)

/-- Fock ket `|m, n⟩`. -/
def ket {N : ℕ} (m n : Fin (N + 1)) : TwoMode N → ℂ := Pi.single (m, n) 1

/-! ### Exponential on an eigenvector -/

set_option backward.isDefEq.respectTransparency false in
/-- If `M e = c e` then `exp M e = exp c • e` (termwise on the exponential series). -/
theorem exp_mulVec_of_eigen {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (e : n → ℂ) (c : ℂ) (h : M *ᵥ e = c • e) :
    NormedSpace.exp M *ᵥ e = NormedSpace.exp c • e := by
  open scoped Norms.Operator in
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ e = c ^ k • e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ',
        mul_comm]
  let L : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun A => A *ᵥ e
      map_add' := fun A B => Matrix.add_mulVec A B e
      map_smul' := fun r A => Matrix.smul_mulVec r A e }
  have hM := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map L
    (LinearMap.continuous_of_finiteDimensional L)
  have hc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const e
  have : (fun k : ℕ => L (((k.factorial : ℂ)⁻¹) • M ^ k))
      = fun k => (((k.factorial : ℂ)⁻¹) • c ^ k) • e := by
    funext k
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, hpow, smul_smul,
      smul_eq_mul]
  rw [Function.comp_def, this] at hM
  exact hM.unique hc

/-! ### Ladder-operator entries on the low-photon sector -/

theorem ann_zero_right (N : ℕ) (i : Fin (N + 1)) : ann N i 0 = 0 := by
  simp [ann]

theorem ann_one_right (N : ℕ) (i : Fin (N + 2)) : ann (N + 1) i 1 = if i = 0 then 1 else 0 := by
  unfold ann
  by_cases hi : i = 0
  · subst hi; simp
  · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi]

theorem annH_zero_right (N : ℕ) (i : Fin (N + 2)) :
    (ann (N + 1))ᴴ i 0 = if i = 1 then 1 else 0 := by
  rw [conjTranspose_apply]
  unfold ann
  by_cases hi : i = 1
  · subst hi; simp
  · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext (by simp [h]))
    simp [hi, this]

theorem kron_mulVec_ket {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (m n : Fin (N + 1)) :
    Matrix.kronecker A B *ᵥ ket m n = fun p => A p.1 m * B p.2 n := by
  funext p
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

theorem ket_apply {N : ℕ} (m n : Fin (N + 1)) (p : TwoMode N) :
    ket m n p = if p.1 = m ∧ p.2 = n then 1 else 0 := by
  simp [ket, Pi.single_apply, Prod.ext_iff]

theorem bsGen_vacuum (N : ℕ) : bsGen (N + 1) *ᵥ ket 0 0 = 0 := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann_zero_right, Pi.sub_apply,
    mul_zero, zero_mul, sub_zero, Pi.zero_apply]

theorem bsGen_one_zero (N : ℕ) : bsGen (N + 1) *ᵥ ket 1 0 = -ket 0 1 := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann_zero_right, ann_one_right,
    annH_zero_right, Pi.sub_apply, Pi.neg_apply, ket_apply]
  split_ifs <;> simp_all

theorem bsGen_zero_one (N : ℕ) : bsGen (N + 1) *ᵥ ket 0 1 = ket 1 0 := by
  funext p
  simp only [bsGen, Matrix.sub_mulVec, kron_mulVec_ket, ann_zero_right, ann_one_right,
    annH_zero_right, Pi.sub_apply, ket_apply]
  split_ifs <;> simp_all

/-! ### Beam-splitter action, derived from the exponential -/

theorem bs_vacuum (N : ℕ) (θ : ℝ) : bs (N + 1) θ *ᵥ ket 0 0 = ket 0 0 := by
  have h : ((θ : ℂ) • bsGen (N + 1)) *ᵥ ket 0 0 = (0 : ℂ) • ket 0 0 := by
    rw [Matrix.smul_mulVec, bsGen_vacuum, smul_zero, zero_smul]
  rw [bs, exp_mulVec_of_eigen _ _ _ h, NormedSpace.exp_zero, one_smul]

/-- Eigenvectors `|1,0⟩ ± i|0,1⟩` of `θG` with eigenvalues `±iθ`. -/
theorem bsGen_eigen (N : ℕ) (θ : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ((θ : ℂ) • bsGen (N + 1)) *ᵥ (ket 1 0 + (s * Complex.I) • ket 0 1)
      = ((s * Complex.I) * θ) • (ket 1 0 + (s * Complex.I) • ket 0 1) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, bsGen_one_zero, bsGen_zero_one]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (θ : ℂ) * ket 0 1 p * (hs2 * (-1) - Complex.I_mul_I * (s * s)) +
    2 * (θ : ℂ) * ket 0 1 p * hs2

theorem bs_one_zero (N : ℕ) (θ : ℝ) :
    bs (N + 1) θ *ᵥ ket 1 0 = (Real.cos θ : ℂ) • ket 1 0 - (Real.sin θ : ℂ) • ket 0 1 := by
  have hp := exp_mulVec_of_eigen _ _ _ (bsGen_eigen N θ 1 (Or.inl rfl))
  have hm := exp_mulVec_of_eigen _ _ _ (bsGen_eigen N θ (-1) (Or.inr rfl))
  have hsplit : ket (N := N + 1) 1 0 = (1 / 2 : ℂ) • ((ket 1 0 + ((1 : ℂ) * Complex.I) • ket 0 1)
      + (ket 1 0 + ((-1 : ℂ) * Complex.I) • ket 0 1)) := by
    funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [bs, hsplit, Matrix.mulVec_smul, Matrix.mulVec_add, hp, hm, ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_cos, Complex.ofReal_sin]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.cos, Complex.sin]
  ring_nf

theorem bs_zero_one (N : ℕ) (θ : ℝ) :
    bs (N + 1) θ *ᵥ ket 0 1 = (Real.sin θ : ℂ) • ket 1 0 + (Real.cos θ : ℂ) • ket 0 1 := by
  have hp := exp_mulVec_of_eigen _ _ _ (bsGen_eigen N θ 1 (Or.inl rfl))
  have hm := exp_mulVec_of_eigen _ _ _ (bsGen_eigen N θ (-1) (Or.inr rfl))
  have hsplit : ket (N := N + 1) 0 1 = (-Complex.I / 2 : ℂ) • ((ket 1 0 + ((1 : ℂ) * Complex.I) • ket 0 1)
      - (ket 1 0 + ((-1 : ℂ) * Complex.I) • ket 0 1)) := by
    funext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (ket 0 1 p) * Complex.I_mul_I
  rw [show (1 : ℂ) * Complex.I * θ = θ * Complex.I by ring] at hp
  rw [show (-1 : ℂ) * Complex.I * θ = -θ * Complex.I by ring] at hm
  rw [bs, hsplit, Matrix.mulVec_smul, Matrix.mulVec_sub, hp, hm, ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_cos, Complex.ofReal_sin]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.cos, Complex.sin]
  ring

/-! ### Pure loss on the photon qubit -/

/-- Partial trace over the environment mode, at the matrix tier. -/
def traceEnv {ι κ : Type*} [Fintype κ] (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑ k, M (i, k) (j, k)

/-- The photon qubit `span{|0⟩, |1⟩}` inside the truncated signal mode. -/
def toFock {N : ℕ} (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  fun i j => if h : (i : ℕ) < 2 ∧ (j : ℕ) < 2 then ρ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Read back the `{|0⟩,|1⟩}` block. -/
def ofFock {N : ℕ} (M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => M (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)

/-- **The pure-loss channel on the photon qubit**: environment in vacuum, beam splitter, trace out
the environment, read back the `{|0⟩,|1⟩}` block. -/
def lossQubit (N : ℕ) (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ofFock (traceEnv (bs (N + 1) θ * (Matrix.kronecker (toFock ρ) (Matrix.single 0 0 1))
    * (bs (N + 1) θ)ᴴ))

/-- Embedding of the photon-qubit label into the truncated mode. -/
abbrev emb {N : ℕ} (a : Fin 2) : Fin (N + 2) := Fin.castLE (by omega) a

theorem sum_emb {N : ℕ} (r : Fin (N + 2)) (f : Fin 2 → ℂ) :
    (∑ a : Fin 2, if r = emb a then f a else 0) = if h : (r : ℕ) < 2 then f ⟨r, h⟩ else 0 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.ext_iff, Fin.val_castLE]
  by_cases h0 : (r : ℕ) = 0
  · have : (⟨r, by omega⟩ : Fin 2) = 0 := Fin.ext h0
    simp [h0]
  · by_cases h1 : (r : ℕ) = 1
    · have : (⟨r, by omega⟩ : Fin 2) = 1 := Fin.ext h1
      simp [h1]
    · have : ¬ (r : ℕ) < 2 := by omega
      simp [h0, h1, this]

theorem kron_toFock_eq_sum {N : ℕ} (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kronecker (toFock (N := N) ρ) (Matrix.single 0 0 1)
      = ∑ a : Fin 2, ∑ b : Fin 2, ρ a b • vecMulVec (ket (emb a) 0) (ket (emb b) 0) := by
  ext ⟨r1, r2⟩ ⟨s1, s2⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, ket_apply, smul_eq_mul]
  have hL : Matrix.kronecker (toFock (N := N) ρ) (Matrix.single 0 0 1) (r1, r2) (s1, s2)
      = toFock ρ r1 s1 * Matrix.single (0 : Fin (N + 2)) 0 (1 : ℂ) r2 s2 := rfl
  rw [hL]
  have : ∀ a b : Fin 2, ρ a b * ((if r1 = emb a ∧ r2 = 0 then (1 : ℂ) else 0) *
      (if s1 = emb b ∧ s2 = 0 then 1 else 0))
      = (if r2 = 0 ∧ s2 = 0 then 1 else 0) *
        (if r1 = emb a then (if s1 = emb b then ρ a b else 0) else 0) := by
    intro a b; split_ifs <;> simp_all
  have key : ∀ a : Fin 2, (∑ b : Fin 2, if r1 = emb a then (if s1 = emb b then ρ a b else 0) else 0)
      = if r1 = emb a then (if h : (s1 : ℕ) < 2 then ρ a ⟨s1, h⟩ else 0) else 0 := by
    intro a
    by_cases h1 : r1 = emb a
    · simp only [h1, ite_true]; exact sum_emb s1 (ρ a)
    · simp [h1]
  simp_rw [this, ← Finset.mul_sum, key, sum_emb]
  unfold toFock
  rw [Matrix.single_apply]
  by_cases hr : (r1 : ℕ) < 2 <;> by_cases hs : (s1 : ℕ) < 2 <;>
    by_cases h2 : r2 = 0 <;> by_cases h3 : s2 = 0
  all_goals first
    | (simp only [hr, hs, h2, h3, and_self, and_true, true_and, and_false,
        ite_true, ite_false, mul_one, mul_zero, zero_mul, one_mul,
        dite_eq_left_of_eq_true, dite_eq_right_of_eq_false]; done)
    | simp [hr, hs, h2, h3, Ne.symm h2, Ne.symm h3]
    | simp [hr, hs, h2, h3, Ne.symm h2]
    | simp [hr, hs, h2, h3, Ne.symm h3]

theorem conj_vecMulVec {n : Type*} [Fintype n] (U : Matrix n n ℂ) (u v : n → ℂ) :
    U * vecMulVec u v * Uᴴ = vecMulVec (U *ᵥ u) (star (U *ᵥ star v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, star_star]

theorem star_ket {N : ℕ} (m n : Fin (N + 1)) : star (ket m n) = ket m n := by
  funext p; rw [Pi.star_apply, ket_apply]; split_ifs <;> simp

theorem emb_zero {N : ℕ} (h : 2 ≤ N + 2) : Fin.castLE h (0 : Fin 2) = 0 := Fin.ext rfl
theorem emb_one {N : ℕ} (h : 2 ≤ N + 2) : Fin.castLE h (1 : Fin 2) = 1 := Fin.ext (by simp)

/-- **Pure loss IS amplitude damping** with `γ = sin²θ = 1 − η`, at every truncation level
(phase convention `cos θ ≥ 0`; for `cos θ < 0` the channel is AD followed by a `Z` conjugation). -/
theorem lossQubit_eq_adMat (N : ℕ) (θ : ℝ) (hθ : 0 ≤ Real.cos θ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    lossQubit N θ ρ = adMat (Real.sin θ ^ 2) ρ := by
  unfold lossQubit
  rw [kron_toFock_eq_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [conj_vecMulVec]
  simp only [star_ket]
  simp only [Fin.sum_univ_two, emb_zero, emb_one]
  simp only [bs_vacuum, bs_one_zero]
  have hc : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
    rw [← Real.cos_sq', Real.sqrt_sq hθ]
  have hs : (Real.sqrt (Real.sin θ ^ 2) : ℂ) * (Real.sqrt (Real.sin θ ^ 2) : ℂ)
      = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sq_nonneg _), ← Complex.ofReal_mul, sq]
  have hs2 : ((Real.sqrt (Real.sin θ ^ 2) : ℝ) : ℂ) ^ 2 = Complex.sin (θ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sq_nonneg _), Complex.ofReal_pow, Complex.ofReal_sin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofFock, traceEnv, vecMulVec_apply, ket_apply, adMat, adK0, adK1, Matrix.mul_apply,
      Fin.sum_univ_two, hc, Complex.conj_ofReal, emb_one, Finset.sum_ite_eq',
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, star_ket,
      Matrix.vecMul, dotProduct, star_sub, star_smul]
  all_goals simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]
  all_goals try (rw [Fintype.sum_eq_add 0 1 zero_ne_one (by rintro x ⟨h0, h1⟩; simp [h0, h1])])
  all_goals simp
  all_goals first
    | ring1
    | linear_combination (ρ 1 1) * hs
    | linear_combination (-(ρ 1 1)) * hs
    | linear_combination (-(ρ 1 1)) * hs2

/-! ### Truncated canonical commutation relation `[a, a†] = 1 − (N+1)|N⟩⟨N|` -/

theorem ann_mul_annH_apply (N : ℕ) (i j : Fin (N + 1)) :
    (ann N * (ann N)ᴴ) i j = if i = j ∧ (i : ℕ) < N then ((i : ℕ) + 1 : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, ann]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = (i : ℕ) + 1 then (Real.sqrt k : ℂ) else 0) *
    star (if k = (j : ℕ) + 1 then (Real.sqrt k : ℂ) else 0)) (N + 1)]
  simp only [apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def, Complex.conj_ofReal, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Fin.ext_iff]
  by_cases hij : (i : ℕ) = j
  · by_cases hN : (i : ℕ) < N
    · have hN' : (j : ℕ) < N := hij ▸ hN
      simp only [hij, hN', ite_true, and_self]
      rw [ite_eq_left (by omega), ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    · have hN' : ¬ (j : ℕ) < N := hij ▸ hN
      simp [hij, hN']
  · simp [hij]

theorem annH_mul_ann_apply (N : ℕ) (i j : Fin (N + 1)) :
    ((ann N)ᴴ * ann N) i j = if i = j then ((i : ℕ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, ann]
  rw [Fin.sum_univ_eq_sum_range (fun k => star (if (i : ℕ) = k + 1 then (Real.sqrt (i : ℕ) : ℂ) else 0) *
    (if (j : ℕ) = k + 1 then (Real.sqrt (j : ℕ) : ℂ) else 0)) (N + 1)]
  simp only [apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def, Complex.conj_ofReal]
  by_cases hi0 : (i : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun k _ => by rw [ite_eq_right (by omega), zero_mul])]
    by_cases hij : i = j
    · subst hij; simp [hi0]
    · simp [hij]
  · rw [Finset.sum_eq_single ((i : ℕ) - 1)]
    · rw [ite_eq_left (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left (by omega), ite_eq_left rfl, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        norm_cast
      · have : (j : ℕ) ≠ (i : ℕ) - 1 + 1 := by
          intro h; apply hij; ext; omega
        rw [ite_eq_right this, ite_eq_right hij, mul_zero]
    · intro b _ hb
      rw [ite_eq_right (by omega), zero_mul]
    · intro h; exfalso; simp at h

theorem ann_truncated_ccr (N : ℕ) :
    ann N * (ann N)ᴴ - (ann N)ᴴ * ann N
      = 1 - ((N + 1 : ℕ) : ℂ) • Matrix.single (Fin.last N) (Fin.last N) (1 : ℂ) := by
  ext i j
  rw [Matrix.sub_apply, ann_mul_annH_apply, annH_mul_ann_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hN : (i : ℕ) < N
    · have : Fin.last N ≠ i := by intro h; rw [← h] at hN; simp at hN
      simp [hN, this]
    · have : Fin.last N = i := by ext; simp; omega
      simp [hN, this]; omega
  · simp [hij]
    intro h1 h2; exact absurd (h1.symm.trans h2) hij

end
end Wilde.Applications.QOptics
