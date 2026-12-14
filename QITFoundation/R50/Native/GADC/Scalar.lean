/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: scalar analysis: the qubit entropy profile `gdet`, the GADC
output-determinant floor `vfun`, and convexity of `p ↦ gdet (vfun γ ν p)` via the Wootters function
`s ↦ gdet (s²)` (convex, monotone on `[0, 1/2]`, second derivative `(2/r³)(log((1+r)/(1-r)) - 2r)`).
Literature: Wootters, PRL 80, 2245 (1998) (concurrence form of the entropy); Khatri–Sharma–Wilde,
PRA 102, 012401 (2020), §VI. Proof route follows the same lemma sequence as openai/math
`OAI.InformationTheory.AmplitudeDamping.OutputConvexity` (Apache-2.0, commit 1581d4cb; see NOTICE);
proofs written independently here. -/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# GADC one-shot χ: scalar analysis

* `gdet u = h₂((1 + √(1-4u))/2)`: entropy of a qubit state with determinant `u` (nats).
* `vfun γ ν p = γν(1-ν) + γ(1-γ)(p-ν)²`: the smallest output determinant of `𝒜_{γ,ν}` over inputs
  with excited population `p`.
* `convexOn_gdet_vfun`: `p ↦ gdet (vfun γ ν p)` is convex on `[0,1]`.
-/
open Real Set

noncomputable section

namespace Native.GADC

/-- Entropy of a qubit state as a function of its determinant `u ∈ [0, 1/4]`. -/
def gdet (u : ℝ) : ℝ := binEntropy ((1 + √(1 - 4 * u)) / 2)

/-- Minimal GADC output determinant at input excited population `p`. -/
def vfun (γ ν p : ℝ) : ℝ := γ * ν * (1 - ν) + γ * (1 - γ) * (p - ν) ^ 2

theorem gdet_mul_one_sub (x : ℝ) : gdet (x * (1 - x)) = binEntropy x := by
  unfold gdet
  rw [show 1 - 4 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (1 - 2 * x) with h | h
  · rw [abs_of_nonneg h, show (1 + (1 - 2 * x)) / 2 = 1 - x by ring, binEntropy_one_sub]
  · rw [abs_of_nonpos h, show (1 + -(1 - 2 * x)) / 2 = x by ring]

theorem sqrt_one_sub_four_mul_le_one {u : ℝ} (hu : 0 ≤ u) : √(1 - 4 * u) ≤ 1 :=
  (Real.sqrt_le_sqrt (by linarith : 1 - 4 * u ≤ 1)).trans_eq Real.sqrt_one

theorem gdet_monotoneOn : MonotoneOn gdet (Icc 0 (1 / 4)) := by
  intro u hu w hw huw
  have hs : √(1 - 4 * w) ≤ √(1 - 4 * u) := Real.sqrt_le_sqrt (by linarith)
  have h1 := sqrt_one_sub_four_mul_le_one hu.1
  have h2 := sqrt_one_sub_four_mul_le_one hw.1
  have h3 := Real.sqrt_nonneg (1 - 4 * u)
  have h4 := Real.sqrt_nonneg (1 - 4 * w)
  exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)

theorem gdet_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gdet u := by
  have h1 := sqrt_one_sub_four_mul_le_one hu
  have h3 := Real.sqrt_nonneg (1 - 4 * u)
  exact binEntropy_nonneg (by linarith) (by linarith)

theorem continuous_gdet : Continuous gdet := by
  unfold gdet; exact binEntropy_continuous.comp (by fun_prop)

theorem vfun_eq (γ ν p : ℝ) :
    vfun γ ν p = ((1 - γ) * p + γ * ν) * (1 - ((1 - γ) * p + γ * ν)) - (1 - γ) * (p * (1 - p)) := by
  unfold vfun; ring

theorem vfun_nonneg {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (p : ℝ) :
    0 ≤ vfun γ ν p := by
  unfold vfun
  have : 0 ≤ 1 - ν := by linarith
  have : 0 ≤ 1 - γ := by linarith
  positivity

theorem vfun_le_quarter {γ ν : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (_hν0 : 0 ≤ ν) (_hν1 : ν ≤ 1) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : vfun γ ν p ≤ 1 / 4 := by
  rw [vfun_eq]
  have : 0 ≤ (1 - γ) * (p * (1 - p)) := mul_nonneg (by linarith) (mul_nonneg hp0 (by linarith))
  nlinarith [sq_nonneg (2 * ((1 - γ) * p + γ * ν) - 1)]

theorem convexOn_sqrt_vfun {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ConvexOn ℝ univ (fun p => √(vfun γ ν p)) := by
  set A := γ * ν * (1 - ν) with hAdef
  set B := γ * (1 - γ) with hBdef
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hγ0 hν0) (by linarith)
  have hB : 0 ≤ B := mul_nonneg hγ0 (by linarith)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  set u := x - ν
  set w := y - ν
  have hX : vfun γ ν x = A + B * u ^ 2 := rfl
  have hY : vfun γ ν y = A + B * w ^ 2 := rfl
  have hX0 : 0 ≤ A + B * u ^ 2 := by positivity
  have hY0 : 0 ≤ A + B * w ^ 2 := by positivity
  rw [hX, hY]
  have key : A + B * u * w ≤ √(A + B * u ^ 2) * √(A + B * w ^ 2) := by
    rw [← Real.sqrt_mul hX0]
    calc A + B * u * w ≤ |A + B * u * w| := le_abs_self _
      _ = √((A + B * u * w) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((A + B * u ^ 2) * (A + B * w ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (u - w))])
  have key2 := mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hb)
  have hpos : 0 ≤ a * √(A + B * u ^ 2) + (1 - a) * √(A + B * w ^ 2) := by positivity
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  have e : (a * √(A + B * u ^ 2) + (1 - a) * √(A + B * w ^ 2)) ^ 2 =
      a ^ 2 * (A + B * u ^ 2) + (1 - a) ^ 2 * (A + B * w ^ 2) +
        2 * a * (1 - a) * (√(A + B * u ^ 2) * √(A + B * w ^ 2)) := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hX0, Real.sq_sqrt hY0]; ring
  have e2 : vfun γ ν (a * x + (1 - a) * y) =
      a ^ 2 * (A + B * u ^ 2) + (1 - a) ^ 2 * (A + B * w ^ 2) + 2 * a * (1 - a) * (A + B * u * w) := by
    simp only [vfun, hAdef, hBdef, u, w]; ring
  rw [e, e2]
  linarith

/-! ### The Wootters function `s ↦ gdet (s²)` -/

/-- `√(1 - 4s²)`. -/
def radius (s : ℝ) : ℝ := √(1 - 4 * s ^ 2)

/-- `log((1+t)/(1-t)) = 2 artanh t`. -/
def logRatio (t : ℝ) : ℝ := Real.log (1 + t) - Real.log (1 - t)

/-- The Wootters function `s ↦ gdet (s²)` (entropy as a function of concurrence-like `s`). -/
def wootters (s : ℝ) : ℝ := gdet (s ^ 2)

/-- The derivative of `wootters` on `(0, 1/2)`. -/
def wSlope (s : ℝ) : ℝ := 2 * s / radius s * logRatio (radius s)

theorem radius_pos_lt_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < radius s ∧ radius s < 1 := by
  obtain ⟨h0, h1⟩ := hs
  constructor
  · exact Real.sqrt_pos.2 (by nlinarith)
  · exact (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : 1 - 4 * s ^ 2 < 1)).trans_eq Real.sqrt_one

theorem radius_sq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) : radius s ^ 2 = 1 - 4 * s ^ 2 := by
  obtain ⟨h0, h1⟩ := hs
  exact Real.sq_sqrt (by nlinarith)

theorem two_mul_le_logRatio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 2 * t ≤ logRatio t := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rw [abs_of_nonneg ht0]; exact ht1)
  have := le_hasSum h 0 (fun j _ => by positivity)
  simpa [logRatio] using this

theorem hasDerivAt_radius {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt radius (-4 * s / radius s) s := by
  have hpos := (radius_pos_lt_one hs).1
  have h1 : HasDerivAt (fun x : ℝ => 1 - 4 * x ^ 2) (-(4 * (2 * s))) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul 4).const_sub 1
  have hpos' : 0 < 1 - 4 * s ^ 2 := Real.sqrt_pos.1 hpos
  have h2 := h1.sqrt hpos'.ne'
  have e : radius s = √(1 - 4 * s ^ 2) := rfl
  convert h2 using 1
  all_goals first | rfl | (rw [e]; field_simp)

theorem hasDerivAt_logRatio {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt logRatio (2 / (1 - t ^ 2)) t := by
  show HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) _ t
  have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log (by simp; linarith)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).log (by simp; linarith)
  convert h1.sub h2 using 1
  have : (1 + t) ≠ 0 := by linarith
  have : (1 - t) ≠ 0 := by linarith
  have : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

theorem hasDerivAt_wootters {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt wootters (wSlope s) s := by
  obtain ⟨hr0, hr1⟩ := radius_pos_lt_one hs
  have hw : wootters = binEntropy ∘ (fun x => (1 + radius x) / 2) := rfl
  have hx := ((hasDerivAt_radius hs).const_add 1).div_const 2
  have hb := hasDerivAt_binEntropy (p := (1 + radius s) / 2) (by linarith) (by linarith)
  rw [hw]
  convert hb.comp s hx using 1
  have e1 : 1 - (1 + radius s) / 2 = (1 - radius s) / 2 := by ring
  rw [e1, Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
  unfold wSlope logRatio
  field_simp
  ring

theorem hasDerivAt_wSlope {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt wSlope (2 / radius s ^ 3 * (logRatio (radius s) - 2 * radius s)) s := by
  obtain ⟨hr0, hr1⟩ := radius_pos_lt_one hs
  have hr2 := radius_sq hs
  have hs0 := hs.1
  have hR := hasDerivAt_radius hs
  have hL := (hasDerivAt_logRatio (t := radius s) (by linarith) hr1).comp s hR
  have hq := ((hasDerivAt_id s).const_mul 2).div hR hr0.ne'
  have h4 : 1 - radius s ^ 2 = 4 * s ^ 2 := by rw [hr2]; ring
  convert hq.mul hL using 1
  all_goals try rfl
  simp only [id, Function.comp_apply, h4, Pi.div_apply]
  field_simp
  linear_combination (-logRatio (radius s)) * hr2

theorem monotoneOn_wSlope : MonotoneOn wSlope (Ioo 0 (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2))
  · intro x hx; exact (hasDerivAt_wSlope hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; intro x hx
    exact (hasDerivAt_wSlope hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]; intro x hx
    rw [(hasDerivAt_wSlope hx).deriv]
    obtain ⟨hr0, hr1⟩ := radius_pos_lt_one hx
    have := two_mul_le_logRatio hr0.le hr1
    have : 0 < radius x ^ 3 := by positivity
    exact mul_nonneg (by positivity) (by linarith)

theorem continuous_wootters : Continuous wootters := continuous_gdet.comp (continuous_pow 2)

theorem convexOn_wootters : ConvexOn ℝ (Icc 0 (1 / 2)) wootters := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 (1 / 2)) continuous_wootters.continuousOn
  · rw [interior_Icc]; intro x hx
    exact (hasDerivAt_wootters hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_wootters ha).deriv, (hasDerivAt_wootters hb).deriv]
    exact monotoneOn_wSlope ha hb hab

theorem monotoneOn_wootters : MonotoneOn wootters (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  exact gdet_monotoneOn ⟨sq_nonneg a, by nlinarith [ha.1, ha.2]⟩
    ⟨sq_nonneg b, by nlinarith [hb.1, hb.2]⟩ (by nlinarith [ha.1])

theorem wootters_sqrt {u : ℝ} (hu : 0 ≤ u) : wootters (√u) = gdet u := by
  unfold wootters; rw [Real.sq_sqrt hu]

theorem sqrt_vfun_mem {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : √(vfun γ ν p) ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by have := vfun_le_quarter hγ0 hγ1 hν0 hν1 hp0 hp1; norm_num at this ⊢; linarith)

/-- Convexity of the minimum output entropy profile `p ↦ g(v(p))` on `[0,1]`. -/
theorem convexOn_gdet_vfun {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ConvexOn ℝ (Icc 0 1) (fun p => gdet (vfun γ ν p)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hmem : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hmem ⊢
  rw [← wootters_sqrt (vfun_nonneg hγ0 hγ1 hν0 hν1 _), ← wootters_sqrt (vfun_nonneg hγ0 hγ1 hν0 hν1 _),
    ← wootters_sqrt (vfun_nonneg hγ0 hγ1 hν0 hν1 _)]
  have hc := (convexOn_sqrt_vfun hγ0 hγ1 hν0 hν1).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc
  have hX := sqrt_vfun_mem hγ0 hγ1 hν0 hν1 hx.1 hx.2
  have hY := sqrt_vfun_mem hγ0 hγ1 hν0 hν1 hy.1 hy.2
  have hZ := sqrt_vfun_mem hγ0 hγ1 hν0 hν1 hmem.1 hmem.2
  have hm : a * √(vfun γ ν x) + b * √(vfun γ ν y) ∈ Icc (0 : ℝ) (1 / 2) := by
    simpa [smul_eq_mul] using convex_Icc (0 : ℝ) (1 / 2) hX hY ha hb hab
  calc wootters (√(vfun γ ν (a * x + b * y)))
      ≤ wootters (a * √(vfun γ ν x) + b * √(vfun γ ν y)) := monotoneOn_wootters hZ hm hc
    _ ≤ a * wootters (√(vfun γ ν x)) + b * wootters (√(vfun γ ν y)) := by
        simpa [smul_eq_mul] using convexOn_wootters.2 hX hY ha hb hab

end Native.GADC
