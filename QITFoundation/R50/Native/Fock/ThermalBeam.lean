/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer, own work: a passive beam splitter maps a product of thermal inputs
`τ_r ⊗ τ_{N_B}` to the thermal output `τ_{ηr+(1−η)N_B}` on the retained port, for all `r, N_B ≥ 0`
(boundary cases `r = 0`, `N_B = 0` included; no positivity needed).
Proof: one-mode "doubled binomial" identity in `ℝ[X,Y][X',Y']`
`Σ_a C(T,a) x^a y^{T−a} A^aB^{T−a}(X,Y) A^aB^{T−a}(X',Y') = (X·M₁(X',Y') + Y·M₂(X',Y'))^T`
(`A, B` the rotated creators of `Beam.lean`), which yields
`Σ_a bs1(k,e,a,T−a)² x^a y^{T−a} = [X^kY^e] (mX+qY)^k (qX+pY)^e`; then a negative-binomial series in
the discarded number `e` and a product over modes. -/
import QITFoundation.R50.Native.Fock.BeamOutput

namespace Native.Fock

noncomputable section

open MvPolynomial FischerBeam

namespace ThermalBeam

/-- Polynomials in two outer variables with coefficients in `Poly = ℝ[X',Y']`. -/
abbrev Q := MvPolynomial (Fin 2) Poly

/-- Embedding of `Poly` as the outer variables. -/
def ι : Poly →+* Q := MvPolynomial.map C

theorem ι_X (i : Fin 2) : ι (X i) = X i := map_X _ _

theorem ι_C (c : ℝ) : ι (C c) = C (C c) := map_C _ _

theorem ι_smul (c : ℝ) (P : Poly) : ι (c • P) = C (C c) * ι P := by
  rw [smul_eq_C_mul, map_mul, ι, map_C]

theorem key_base (c s x y : ℝ) :
    C (C x) * ι (creatorA c s) * C (creatorA c s) + C (C y) * ι (creatorB c s) * C (creatorB c s) =
      X 0 * C ((x*c^2+y*s^2) • X 0 + ((y-x)*c*s) • X 1) +
        X 1 * C (((y-x)*c*s) • X 0 + (x*s^2+y*c^2) • X 1) := by
  simp only [creatorA, creatorB, map_sub, map_add, ι_X, smul_eq_C_mul, map_mul, ι_C]
  simp only [map_pow]
  ring

theorem key_poly (c s x y : ℝ) (T : ℕ) :
    ∑ a ∈ Finset.range (T+1), C (C ((T.choose a : ℝ) * x^a * y^(T-a))) *
        (ι (rotated c s a (T-a)) * C (rotated c s a (T-a))) =
      (X 0 * C ((x*c^2+y*s^2) • X 0 + ((y-x)*c*s) • X 1) +
        X 1 * C (((y-x)*c*s) • X 0 + (x*s^2+y*c^2) • X 1))^T := by
  rw [← key_base, add_pow]
  apply Finset.sum_congr rfl
  intro a _
  simp only [rotated, map_mul, map_pow, map_natCast]
  ring

theorem coeff_mul_C' {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    (p * C a).coeff m = p.coeff m * a := by
  rw [mul_comm, coeff_C_mul, mul_comm]

theorem coeff_coeff_lhs (c s x y : ℝ) (T : ℕ) (m : Fin 2 →₀ ℕ) :
    ((∑ a ∈ Finset.range (T+1), C (C ((T.choose a : ℝ) * x^a * y^(T-a))) *
        (ι (rotated c s a (T-a)) * C (rotated c s a (T-a)))).coeff m).coeff m =
      ∑ a ∈ Finset.range (T+1), (T.choose a : ℝ) * x^a * y^(T-a) *
        ((rotated c s a (T-a)).coeff m)^2 := by
  simp only [coeff_sum, coeff_C_mul, coeff_mul_C', ι, coeff_map]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem X_mul_pow (U W : Poly) (j i : ℕ) :
    (X 0 * C U : Q)^j * (X 1 * C W)^i = monomial (degree j i) (U^j * W^i) := by
  have h : (monomial (degree j i) (U^j * W^i) : Q) = C (U^j * W^i) * (X 0^j * X 1^i) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one,
      degree]
  rw [h, map_mul, map_pow, map_pow]
  ring

theorem coeff_coeff_rhs (U W : Poly) (k e : ℕ) :
    (((X 0 * C U + X 1 * C W : Q)^(k+e)).coeff (degree k e)).coeff (degree k e) =
      ((k+e).choose k : ℝ) * (U^k * W^e).coeff (degree k e) := by
  rw [add_pow, coeff_sum, coeff_sum, Finset.sum_eq_single k]
  · rw [Nat.add_sub_cancel_left, X_mul_pow, ← Nat.cast_comm, ← C_eq_natCast, coeff_C_mul,
      coeff_monomial]
    simp only [↓reduceIte]
    rw [← map_natCast (C : ℝ →+* Poly), coeff_C_mul]
  · intro j _ hj
    rw [X_mul_pow, ← Nat.cast_comm, ← C_eq_natCast, coeff_C_mul, coeff_monomial]
    have hne : degree j (k + e - j) ≠ degree k e := fun h => hj ((degree_eq_iff _ _ _ _).mp h).1
    simp only [hne, ↓reduceIte, mul_zero]
    rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The squared one-mode coefficient rewritten through the Fischer polynomial coefficient. -/
theorem bs1_sq (η : ℝ) (k e a b : ℕ) :
    bs1 η k e a b ^ 2 = ((k.factorial : ℝ) * e.factorial) / (a.factorial * b.factorial) *
      ((rotated (Real.sqrt η) (Real.sqrt (1-η)) a b).coeff (degree k e))^2 := by
  rw [EntropyPhotonNumber.oneModeBeamCoefficient_eq, mul_pow, div_pow, Real.sq_sqrt (by rw [weight_degree]; positivity),
    Real.sq_sqrt (by rw [weight_degree]; positivity), weight_degree, weight_degree]

/-- Core one-mode identity: the `x,y`-weighted sum of squared beam coefficients over the input
splittings of `T = k+e` is the `(k,e)` coefficient of `U^k W^e`. Pure algebra, any `η, x, y`. -/
theorem core_identity (η x y : ℝ) (k e : ℕ) :
    ∑ a ∈ Finset.range (k+e+1), bs1 η k e a (k+e-a) ^ 2 * x^a * y^(k+e-a) =
      (((x*Real.sqrt η^2+y*Real.sqrt (1-η)^2) • X 0 + ((y-x)*Real.sqrt η*Real.sqrt (1-η)) • X 1)^k *
        (((y-x)*Real.sqrt η*Real.sqrt (1-η)) • X 0 +
          (x*Real.sqrt (1-η)^2+y*Real.sqrt η^2) • X 1)^e : Poly).coeff (degree k e) := by
  set c := Real.sqrt η
  set s := Real.sqrt (1-η)
  have hT := congrArg (fun P : Q => (P.coeff (degree k e)).coeff (degree k e)) (key_poly c s x y (k+e))
  rw [coeff_coeff_lhs, coeff_coeff_rhs] at hT
  have hch : ((k+e).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k e)).ne'
  apply mul_left_cancel₀ hch
  rw [← hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ k + e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [bs1_sq]
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k e)
  have h2 := Nat.choose_mul_factorial_mul_factorial ha'
  rw [Nat.add_sub_cancel_left] at h1
  have hf : ((a.factorial : ℝ) * (k+e-a).factorial) ≠ 0 := by positivity
  have h1' : ((k+e).choose k : ℝ) * k.factorial * e.factorial = (k+e).factorial := by exact_mod_cast h1
  have h2' : ((k+e).choose a : ℝ) * a.factorial * (k+e-a).factorial = (k+e).factorial := by
    exact_mod_cast h2
  field_simp
  linear_combination ((x^a * y^(k+e-a) * ((rotated c s a (k+e-a)).coeff (degree k e))^2)) * (h1' - h2')

/-- Closed form of the `(k,e)` coefficient of `(mX+qY)^k (qX+pY)^e`. -/
theorem coeff_UW (m q p : ℝ) (k e : ℕ) :
    ((m • X 0 + q • X 1)^k * (q • X 0 + p • X 1)^e : Poly).coeff (degree k e) =
      ∑ u ∈ Finset.range (k+1), (k.choose u : ℝ) * e.choose u * m^(k-u) * q^(2*u) * p^(e-u) := by
  rw [linear_power, linear_power, Finset.sum_mul_sum, coeff_sum]
  simp only [coeff_sum, monomial_mul_monomial, degree_add, coeff_monomial, degree_eq_iff]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hku : k + 1 - 1 - u = k - u := by omega
  rw [hku]
  rw [Finset.sum_congr rfl (g := fun j => if j = u then
      ((k.choose (k-u) : ℝ) * m^(k-u) * q^(k-(k-u))) * ((e.choose j : ℝ) * q^j * p^(e-j)) else 0)]
  · rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [Nat.choose_symm hu', Nat.sub_sub_self hu']
      ring
    · have he : e < u := by simp at h; omega
      rw [Nat.choose_eq_zero_of_lt he]
      simp
  · intro j hj
    have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exfalso; omega
    · exfalso; omega
    · rfl

/-- Negative-binomial series in the discarded photon number. -/
theorem hasSum_choose_geom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (u : ℕ) :
    HasSum (fun e : ℕ => (e.choose u : ℝ) * p^(e-u)) ((1-p)^(u+1))⁻¹ := by
  rw [← hasSum_nat_add_iff' u]
  have hz : ∑ i ∈ Finset.range u, ((i.choose u : ℝ) * p^(i-u)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [hz, sub_zero]
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) u
    (r := p) (by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith)
  simp only [one_div] at h
  convert h using 2 with n
  rw [Nat.add_sub_cancel]

theorem one_sub_p {η r N : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N) :
    1 - (r/(r+1)*(1-η) + N/(N+1)*η) = (1 + (η*r+(1-η)*N)) / ((r+1)*(N+1)) := by
  have h1 : r + 1 ≠ 0 := by positivity
  have h2 : N + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem prefactor_eq {η r N : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hN : 0 ≤ N) :
    (r+1)⁻¹ * (N+1)⁻¹ * (1 - (r/(r+1)*(1-η) + N/(N+1)*η))⁻¹ = (η*r+(1-η)*N + 1)⁻¹ := by
  have h1 : r + 1 ≠ 0 := by positivity
  have h2 : N + 1 ≠ 0 := by positivity
  have hc : 0 ≤ η*r+(1-η)*N := by have := hη.1; have := hη.2; nlinarith
  have h3 : 1 + (η*r+(1-η)*N) ≠ 0 := by positivity
  rw [one_sub_p hr hN]
  field_simp
  ring

theorem ratio_eq {η r N : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hN : 0 ≤ N) :
    (N/(N+1) - r/(r+1))^2 * η * (1-η) / (1 - (r/(r+1)*(1-η) + N/(N+1)*η)) +
        (r/(r+1)*η + N/(N+1)*(1-η)) =
      (η*r+(1-η)*N) / (η*r+(1-η)*N + 1) := by
  have h1 : r + 1 ≠ 0 := by positivity
  have h2 : N + 1 ≠ 0 := by positivity
  have hc : 0 ≤ η*r+(1-η)*N := by have := hη.1; have := hη.2; nlinarith
  have h3 : 1 + (η*r+(1-η)*N) ≠ 0 := by positivity
  have h4 : η*r+(1-η)*N + 1 ≠ 0 := by positivity
  rw [one_sub_p hr hN, div_div_eq_mul_div, div_add' _ _ _ h3, div_eq_div_iff h3 h4]
  field_simp
  ring

/-- One-mode thermal law: the retained-port marginal of `τ_r ⊗ τ_N` through the beam splitter
of transmissivity `η` is `τ_{ηr+(1−η)N}`; valid for all `r, N ≥ 0`. -/
theorem hasSum_oneMode {η r N : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hN : 0 ≤ N)
    (k : ℕ) :
    HasSum (fun e : ℕ => ∑ a ∈ Finset.range (k+e+1),
        bs1 η k e a (k+e-a) ^ 2 * (thermal1 r a * thermal1 N (k+e-a)))
      (thermal1 (η*r+(1-η)*N) k) := by
  have hη0 := hη.1
  have hη1 := hη.2
  have hc : 0 ≤ η*r+(1-η)*N := by nlinarith
  set x := r/(r+1) with hx
  set y := N/(N+1) with hy
  have hx0 : 0 ≤ x := div_nonneg hr (by linarith)
  have hy0 : 0 ≤ y := div_nonneg hN (by linarith)
  have hx1 : x < 1 := ratio_lt_one hr
  have hy1 : y < 1 := ratio_lt_one hN
  set m := x*Real.sqrt η^2+y*Real.sqrt (1-η)^2 with hm
  set q := (y-x)*Real.sqrt η*Real.sqrt (1-η) with hq
  set p := x*Real.sqrt (1-η)^2+y*Real.sqrt η^2 with hp
  have hsη : Real.sqrt η^2 = η := Real.sq_sqrt hη0
  have hsη' : Real.sqrt (1-η)^2 = 1-η := Real.sq_sqrt (by linarith)
  have hm' : m = x*η + y*(1-η) := by rw [hm, hsη, hsη']
  have hp' : p = x*(1-η) + y*η := by rw [hp, hsη, hsη']
  have hq2 : q^2 = (y-x)^2*η*(1-η) := by
    rw [hq, mul_pow, mul_pow, hsη, hsη']
  have hp0 : 0 ≤ p := by rw [hp']; nlinarith
  have hp1 : p < 1 := by rw [hp']; nlinarith
  set A := (r+1)⁻¹ * (N+1)⁻¹ with hA
  -- termwise rewriting through the core identity and the closed form
  have hterm : ∀ e : ℕ, (∑ a ∈ Finset.range (k+e+1),
      bs1 η k e a (k+e-a) ^ 2 * (thermal1 r a * thermal1 N (k+e-a))) =
      A * ∑ u ∈ Finset.range (k+1),
        ((k.choose u : ℝ) * m^(k-u) * q^(2*u)) * ((e.choose u : ℝ) * p^(e-u)) := by
    intro e
    have hcore := core_identity η x y k e
    rw [coeff_UW] at hcore
    rw [Finset.sum_congr rfl (g := fun a => A * (bs1 η k e a (k+e-a) ^ 2 * x^a * y^(k+e-a)))
      (fun a _ => by rw [thermal1_eq hr, thermal1_eq hN, hA]; ring),
      ← Finset.mul_sum, hcore]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hseries : HasSum (fun e : ℕ => A * ∑ u ∈ Finset.range (k+1),
        ((k.choose u : ℝ) * m^(k-u) * q^(2*u)) * ((e.choose u : ℝ) * p^(e-u)))
      (A * ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * m^(k-u) * q^(2*u)) * ((1-p)^(u+1))⁻¹) :=
    (hasSum_sum fun u _ => (hasSum_choose_geom hp0 hp1 u).mul_left _).mul_left A
  have hval : A * ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * m^(k-u) * q^(2*u)) *
      ((1-p)^(u+1))⁻¹ = thermal1 (η*r+(1-η)*N) k := by
    have h1p : 1 - p ≠ 0 := by linarith
    have hsum : ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * m^(k-u) * q^(2*u)) *
        ((1-p)^(u+1))⁻¹ = (1-p)⁻¹ * (q^2/(1-p) + m)^k := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [div_pow, pow_mul, pow_succ]
      field_simp
      ring
    rw [hsum, ← mul_assoc, hA, hq2, hm', hp', hx, hy, prefactor_eq hη hr hN, ratio_eq hη hr hN,
      thermal1_eq hc]
  rw [← hval]
  convert hseries using 1
  exact funext hterm

/-- One-mode summand: output number `k`, discarded number `e`. -/
def G (η r N : ℝ) (k e : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (k+e+1), bs1 η k e a (k+e-a) ^ 2 * (thermal1 r a * thermal1 N (k+e-a))

theorem G_nonneg {η r N : ℝ} (hr : 0 ≤ r) (hN : 0 ≤ N) (k e : ℕ) : 0 ≤ G η r N k e :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (thermal1_nonneg hr _) (thermal1_nonneg hN _))

theorem mel_thermal {n : ℕ} {N : ℝ} {ρ : FState n} (h : IsThermal N ρ) (k l : Occ n) :
    mel ρ.op k l = if k = l then ((∏ j, thermal1 N (k j) : ℝ) : ℂ) else 0 := h k l

theorem Split.fst_injective {n : ℕ} {k e : Occ n} {s t : Split k e} (h : s.fst = t.fst) : s = t :=
  funext fun j => Fin.ext (congrFun h j)

/-- Off-diagonal blocks vanish for thermal inputs. -/
theorem outBlock_thermal_offdiag {n : ℕ} {η r N : ℝ} {ρ τ : FState n} (hρ : IsThermal r ρ)
    (hτ : IsThermal N τ) {k l : Occ n} (hkl : k ≠ l) (e : Occ n) :
    outBlock η ρ τ k l e = 0 := by
  unfold outBlock
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  rw [mel_thermal hρ, mel_thermal hτ]
  by_cases h1 : s.fst = t.fst
  · have h2 : s.snd ≠ t.snd := by
      intro h2
      apply hkl
      funext j
      have a1 := congrFun h1 j
      have a2 := congrFun h2 j
      have b1 := (s j).isLt
      have b2 := (t j).isLt
      simp only [Split.fst, Split.snd] at a1 a2
      omega
    simp [h2]
  · simp [h1]

/-- Diagonal blocks for thermal inputs factorise over modes. -/
theorem outBlock_thermal_diag {n : ℕ} {η r N : ℝ} {ρ τ : FState n} (hρ : IsThermal r ρ)
    (hτ : IsThermal N τ) (k e : Occ n) :
    outBlock η ρ τ k k e = ((∏ j, G η r N (k j) (e j) : ℝ) : ℂ) := by
  unfold outBlock
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_eq_single (f := fun t : Split k e =>
      (bs η k e s.fst s.snd : ℂ) * mel ρ.op s.fst t.fst * mel τ.op s.snd t.snd *
        (bs η k e t.fst t.snd : ℂ)) s
    (fun t _ hts => by
      have hne : s.fst ≠ t.fst := fun h => hts (Split.fst_injective h).symm
      simp [mel_thermal hρ, hne])
    (fun h => absurd (Finset.mem_univ s) h)]
  simp only [mel_thermal hρ, mel_thermal hτ, ↓reduceIte]
  simp only [G]
  rw [show (fun j => ∑ a ∈ Finset.range (k j + e j + 1),
      bs1 η (k j) (e j) a (k j + e j - a) ^ 2 * (thermal1 r a * thermal1 N (k j + e j - a))) =
      fun j => ∑ v : Fin (k j + e j + 1),
      bs1 η (k j) (e j) v (k j + e j - v) ^ 2 * (thermal1 r v * thermal1 N (k j + e j - v)) from
    funext fun j => (Fin.sum_univ_eq_sum_range (fun a =>
      bs1 η (k j) (e j) a (k j + e j - a) ^ 2 * (thermal1 r a * thermal1 N (k j + e j - a))) _).symm]
  rw [Fintype.prod_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro s _
  simp only [bs, Split.fst, Split.snd]
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- **Thermal beam-splitter law** (own work): thermal inputs `τ_r`, `τ_{N_B}` give the thermal
retained output `τ_{ηr+(1−η)N_B}`, for all `r, N_B ≥ 0` (including `r = 0` or `N_B = 0`). -/
theorem bsOutput_thermal (n : ℕ) (η : ℝ) (hη : η ∈ Set.Icc 0 1) {r NB : ℝ} (hr : 0 ≤ r)
    (hNB : 0 ≤ NB) (ρ τ ρC : FState n) (hρ : IsThermal r ρ) (hτ : IsThermal NB τ)
    (hC : IsBSOutput η ρ τ ρC) : IsThermal (η * r + (1 - η) * NB) ρC := by
  intro k l
  split_ifs with hkl
  · subst hkl
    have hR : HasSum (fun e : Occ n => ∏ j, G η r NB (k j) (e j))
        (∏ j, thermal1 (η * r + (1 - η) * NB) (k j)) :=
      hasSum_pi_prod (n := n) (fun j e => G η r NB (k j) e) _
        (fun _ _ => G_nonneg hr hNB _ _) (fun j => hasSum_oneMode hη hr hNB (k j))
    have hCc : HasSum (outBlock η ρ τ k k) (((∏ j, thermal1 (η * r + (1 - η) * NB) (k j) : ℝ)) : ℂ) := by
      rw [show outBlock η ρ τ k k = fun e => ((∏ j, G η r NB (k j) (e j) : ℝ) : ℂ) from
        funext (outBlock_thermal_diag hρ hτ k)]
      exact Complex.hasSum_ofReal.mpr hR
    rw [(hC k k).unique hCc]
    rfl
  · have h0 : HasSum (outBlock η ρ τ k l) 0 := by
      rw [show outBlock η ρ τ k l = fun _ => 0 from funext (outBlock_thermal_offdiag hρ hτ hkl)]
      exact hasSum_zero
    exact (hC k l).unique h0

end ThermalBeam

end

end Native.Fock
