/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer F: number-basis diagonal states and product thermal states
`τ_N^{⊗n}` for every `N ≥ 0` (including the vacuum `N = 0`), their finite energy `n N`, and
`S(τ_N^{⊗n}) = n g(N)`.
`diagonalVector`, `diagonalState`, `diagonalState_entropy` follow openai/math
`OAI.InformationTheory.PhotonNumber.SpectralLog`/`Entropy` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb). Everything else (product sums over
`ℕⁿ`, thermal weights for `N ≥ 0`, moment and entropy computations, matrix-element uniqueness) is
own work; OpenAI's thermal state needs `N > 0` and obtains the energy from its generator layer. -/
import QITFoundation.R50.Native.Fock.Entropy

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal

/-! ## Operators are determined by their number-basis matrix elements -/

theorem op_ext_mel {n : ℕ} {T S : FockSpace n →L[ℂ] FockSpace n}
    (h : ∀ k l, mel T k l = mel S k l) : T = S := by
  have hb (l : Occ n) : T (ket l) = S (ket l) := by
    apply (numberBasis n).repr.injective
    ext k
    simp only [HilbertBasis.repr_apply_apply, numberBasis_apply]
    exact h k l
  refine ContinuousLinearMap.ext (fun x => ?_)
  have h1 := T.hasSum ((numberBasis n).hasSum_repr x)
  have h2 := S.hasSum ((numberBasis n).hasSum_repr x)
  simp only [map_smul, numberBasis_apply, hb] at h1 h2
  exact h1.unique h2

theorem FState.ext_mel {n : ℕ} {ρ σ : FState n} (h : ∀ k l, mel ρ.op k l = mel σ.op k l) :
    ρ = σ := by
  have he : ρ.op = σ.op := op_ext_mel h
  cases ρ; cases σ
  simp only at he
  subst he
  rfl

/-! ## Diagonal states -/

namespace TraceEnsemble
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

def diagonalVector (b : HilbertBasis I ℂ E) (p : I → ℝ) (i : I) : E :=
  (Real.sqrt (p i) : ℂ) • b i

omit [CompleteSpace E] in
@[simp] theorem diagonalVector_norm_sq (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (i : I) : ‖diagonalVector b p i‖^2 = p i := by
  simp [diagonalVector, norm_smul, b.orthonormal.norm_eq_one, Real.sq_sqrt (hp i)]

theorem diagonalVector_eigen (b : HilbertBasis I ℂ E) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (i : I) :
    operator (diagonalVector b p) (b i) = (p i : ℂ) • b i := by
  classical
  have hv : Summable (fun j => ‖diagonalVector b p j‖^2) := by
    simpa only [diagonalVector_norm_sq b p hp] using hs
  have he (j : I) : InnerProductSpace.rankOne ℂ (diagonalVector b p j)
      (diagonalVector b p j) (b i) = if j=i then (p i : ℂ) • b i else 0 := by
    simp only [InnerProductSpace.rankOne_apply, diagonalVector, inner_smul_left,
      orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with h
    · subst j
      have hsq : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (hp i)
      simp only [Complex.conj_ofReal, mul_one, smul_smul, hsq]
    · simp only [mul_zero, zero_smul]
  have hh := ((ContinuousLinearMap.apply ℂ E (b i)).hasSum (hasSum_rankOne hv))
  simpa only [ContinuousLinearMap.apply_apply, he, tsum_ite_eq] using hh.tsum_eq.symm

end TraceEnsemble

/-- The state with number-basis diagonal `p` (and zero off-diagonal). -/
def diagonalState {n : ℕ} (p : Occ n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) : FState n where
  op := TraceEnsemble.operator (TraceEnsemble.diagonalVector (numberBasis n) p)
  pos := TraceEnsemble.positive
    (by simpa only [TraceEnsemble.diagonalVector_norm_sq _ p hp] using hs.summable)
  trace_one := by
    simpa only [numberBasis_apply, mel] using TraceEnsemble.trace
      (by simpa only [TraceEnsemble.diagonalVector_norm_sq _ p hp] using hs :
        HasSum (fun k => ‖TraceEnsemble.diagonalVector (numberBasis n) p k‖^2) 1) (numberBasis n)

theorem diagonalState_eigen {n : ℕ} (p : Occ n → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (k : Occ n) :
    (diagonalState p hp hs).op (numberBasis n k) = (p k : ℂ) • numberBasis n k :=
  TraceEnsemble.diagonalVector_eigen _ _ hp hs.summable k

theorem diagonalState_mel {n : ℕ} (p : Occ n → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (k l : Occ n) :
    mel (diagonalState p hp hs).op k l = if k = l then (p k : ℂ) else 0 := by
  rw [mel, ← numberBasis_apply n l, diagonalState_eigen, inner_smul_right,
    ← numberBasis_apply n k, orthonormal_iff_ite.mp (numberBasis n).orthonormal k l]
  split_ifs with h
  · subst h; simp
  · simp

theorem diagonalState_entropy {n : ℕ} (p : Occ n → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    entropy (diagonalState p hp hs) = ∑' k, Real.negMulLog (p k) := by
  rw [entropy_eq_quantumTrace]
  congr 1
  funext k
  rw [QuantumTrace.entropyOperator_apply_eigenvector (diagonalState p hp hs).pos.isSymmetric
    (diagonalState_eigen p hp hs k), inner_smul_right,
    orthonormal_iff_ite.mp (numberBasis n).orthonormal k k]
  simp

/-! ## Sums of products over `ℕⁿ` -/

theorem tsum_pi_prod_ennreal (n : ℕ) (w : Fin n → ℕ → ℝ≥0∞) :
    (∑' k : Occ n, ∏ j, w j (k j)) = ∏ j, ∑' m, w j m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod']
    simp only [ENNReal.tsum_mul_left, ih (fun j => w j.succ), ENNReal.tsum_mul_right]

theorem hasSum_pi_prod {n : ℕ} (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hf0 : ∀ j m, 0 ≤ f j m) (hf : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun k : Occ n => ∏ j, f j (k j)) (∏ j, s j) := by
  have hs0 (j : Fin n) : 0 ≤ s j := (hf j).nonneg (hf0 j)
  have ht : (∑' k : Occ n, ENNReal.ofReal (∏ j, f j (k j))) = ENNReal.ofReal (∏ j, s j) := by
    simp only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => hf0 _ _)]
    rw [tsum_pi_prod_ennreal n (fun j m => ENNReal.ofReal (f j m)),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hs0 j)]
    congr 1; funext j
    rw [← ENNReal.ofReal_tsum_of_nonneg (hf0 j) (hf j).summable, (hf j).tsum_eq]
  have hfin : (∑' k : Occ n, ENNReal.ofReal (∏ j, f j (k j))) ≠ ⊤ := by
    rw [ht]; exact ENNReal.ofReal_ne_top
  have hh := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ht,
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun j _ => hs0 j))] at hh
  simpa only [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun _ _ => hf0 _ _))] using hh

/-! ## Thermal weights -/

/-- One-mode thermal (geometric) weight `N^m/(N+1)^(m+1)`. -/
def thermal1 (N : ℝ) (m : ℕ) : ℝ := N ^ m / (N + 1) ^ (m + 1)

/-- Product thermal weight on `ℕⁿ`. -/
def thermalWeight (n : ℕ) (N : ℝ) (k : Occ n) : ℝ := ∏ j, thermal1 N (k j)

theorem thermal1_nonneg {N : ℝ} (hN : 0 ≤ N) (m : ℕ) : 0 ≤ thermal1 N m := by
  unfold thermal1; positivity

theorem thermalWeight_nonneg {n : ℕ} {N : ℝ} (hN : 0 ≤ N) (k : Occ n) :
    0 ≤ thermalWeight n N k :=
  Finset.prod_nonneg (fun _ _ => thermal1_nonneg hN _)

theorem thermal1_eq {N : ℝ} (hN : 0 ≤ N) (m : ℕ) :
    thermal1 N m = (N + 1)⁻¹ * (N / (N + 1)) ^ m := by
  have h1 : (N + 1) ≠ 0 := by positivity
  unfold thermal1
  rw [div_pow, pow_succ]
  field_simp

theorem ratio_lt_one {N : ℝ} (hN : 0 ≤ N) : N / (N + 1) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

theorem hasSum_thermal1 {N : ℝ} (hN : 0 ≤ N) : HasSum (thermal1 N) 1 := by
  have h1 : (N + 1) ≠ 0 := by positivity
  have hg := (hasSum_geometric_of_lt_one (div_nonneg hN (by linarith)) (ratio_lt_one hN)).mul_left
    (N + 1)⁻¹
  have hv : (N + 1)⁻¹ * (1 - N / (N + 1))⁻¹ = 1 := by
    have : 1 - N / (N + 1) = (N + 1)⁻¹ := by field_simp; ring
    rw [this, inv_inv, inv_mul_cancel₀ h1]
  rw [hv] at hg
  have he : thermal1 N = fun m => (N + 1)⁻¹ * (N / (N + 1)) ^ m := funext (thermal1_eq hN)
  rw [he]; exact hg

theorem hasSum_mul_thermal1 {N : ℝ} (hN : 0 ≤ N) :
    HasSum (fun m : ℕ => (m : ℝ) * thermal1 N m) N := by
  have h1 : (N + 1) ≠ 0 := by positivity
  have hr : ‖N / (N + 1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hN (by linarith))]; exact ratio_lt_one hN
  have hg := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (N + 1)⁻¹
  have hv : (N + 1)⁻¹ * (N / (N + 1) / (1 - N / (N + 1)) ^ 2) = N := by
    have : 1 - N / (N + 1) = (N + 1)⁻¹ := by field_simp; ring
    rw [this]; field_simp
  rw [hv] at hg
  convert hg using 1
  funext m
  rw [thermal1_eq hN]; ring

theorem hasSum_thermalWeight (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    HasSum (thermalWeight n N) 1 := by
  have h := hasSum_pi_prod (n := n) (fun _ => thermal1 N) (fun _ => 1) (fun _ m => thermal1_nonneg hN m)
      (fun _ => hasSum_thermal1 hN)
  simp only [Finset.prod_const_one] at h
  exact h

/-- Mean photon number of `τ_N^{⊗n}`: `∑ₖ |k| w(k) = n N`. -/
theorem hasSum_photons_thermalWeight (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    HasSum (fun k : Occ n => (photons k : ℝ) * thermalWeight n N k) (n * N) := by
  classical
  let f (j : Fin n) (i : Fin n) (m : ℕ) : ℝ := (if i = j then (m : ℝ) else 1) * thermal1 N m
  have hf (j : Fin n) : HasSum (fun k : Occ n => ∏ i, f j i (k i))
      (∏ i, if i = j then N else 1) := by
    apply hasSum_pi_prod
    · intro i m; exact mul_nonneg (by split_ifs <;> positivity) (thermal1_nonneg hN m)
    · intro i
      unfold f
      split_ifs
      · exact hasSum_mul_thermal1 hN
      · simpa only [one_mul] using hasSum_thermal1 hN
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hf j)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  convert hsum using 1
  funext k
  simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    photons, Nat.cast_sum, Finset.sum_mul, thermalWeight]

/-- `−log` of a one-mode weight, valid for all `N ≥ 0` with Lean's `log 0 = 0`. -/
theorem neg_log_thermal1 {N : ℝ} (hN : 0 ≤ N) (m : ℕ) :
    -Real.log (thermal1 N m) = (m + 1) * Real.log (N + 1) - m * Real.log N := by
  have h1 : (N + 1) ≠ 0 := by positivity
  rcases hN.eq_or_lt with h0 | hpos
  · subst h0
    rcases m with _ | m
    · simp [thermal1]
    · simp [thermal1]
  · unfold thermal1
    rw [Real.log_div (pow_ne_zero _ hpos.ne') (pow_ne_zero _ h1), Real.log_pow, Real.log_pow]
    push_cast; ring

theorem negMulLog_thermalWeight {n : ℕ} {N : ℝ} (hN : 0 ≤ N) (k : Occ n) :
    Real.negMulLog (thermalWeight n N k) =
      thermalWeight n N k * (n * Real.log (N + 1)) +
        ((photons k : ℝ) * thermalWeight n N k) * (Real.log (N + 1) - Real.log N) := by
  rw [Real.negMulLog]
  by_cases hz : thermalWeight n N k = 0
  · simp [hz]
  · have hne : ∀ j ∈ Finset.univ, thermal1 N (k j) ≠ 0 := by
      intro j _ hj
      exact hz (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hl : -Real.log (thermalWeight n N k) =
        n * Real.log (N + 1) + (photons k : ℝ) * (Real.log (N + 1) - Real.log N) := by
      rw [thermalWeight, Real.log_prod hne, ← Finset.sum_neg_distrib]
      have hj : ∀ j, ((k j : ℕ) + 1 : ℝ) * Real.log (N + 1) - (k j : ℝ) * Real.log N =
          Real.log (N + 1) + (k j : ℝ) * (Real.log (N + 1) - Real.log N) := by intro j; ring
      simp only [neg_log_thermal1 hN, hj, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, photons, Nat.cast_sum, Finset.sum_mul]
    calc -thermalWeight n N k * Real.log (thermalWeight n N k)
        = thermalWeight n N k * (-Real.log (thermalWeight n N k)) := by ring
      _ = _ := by rw [hl]; ring

theorem tsum_negMulLog_thermalWeight (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (∑' k : Occ n, Real.negMulLog (thermalWeight n N k)) = n * g N := by
  simp only [negMulLog_thermalWeight hN]
  have h1 := (hasSum_thermalWeight n hN).mul_right (n * Real.log (N + 1))
  have h2 := (hasSum_photons_thermalWeight n hN).mul_right (Real.log (N + 1) - Real.log N)
  rw [(h1.add h2).tsum_eq, g]
  ring

/-! ## The product thermal state -/

/-- `τ_N^{⊗n}`, defined for all `N ≥ 0` (`N = 0` is the vacuum). -/
def thermalState (n : ℕ) {N : ℝ} (hN : 0 ≤ N) : FState n :=
  diagonalState (thermalWeight n N) (thermalWeight_nonneg hN) (hasSum_thermalWeight n hN)

theorem isThermal_thermalState (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    IsThermal N (thermalState n hN) := by
  intro k l
  rw [thermalState, diagonalState_mel]
  rfl

theorem finiteEnergy_thermalState (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    FiniteEnergy (thermalState n hN) := by
  unfold FiniteEnergy
  convert (hasSum_photons_thermalWeight n hN).summable using 2 with k
  rw [thermalState, diagonalState_mel]
  simp

theorem eq_thermalState {n : ℕ} {N : ℝ} (hN : 0 ≤ N) {τ : FState n} (hτ : IsThermal N τ) :
    τ = thermalState n hN := by
  apply FState.ext_mel
  intro k l
  rw [hτ k l, isThermal_thermalState n hN k l]

theorem entropy_thermalState (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    entropy (thermalState n hN) = n * g N := by
  rw [thermalState, diagonalState_entropy, tsum_negMulLog_thermalWeight n hN]

end

end Native.Fock
