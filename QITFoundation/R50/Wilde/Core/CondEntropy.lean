/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import ToMathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Conditional entropy

Wilde's conditional entropy is the marginal-weighted average of the entropies
of the conditional distributions, in nats. The chain rule holds for every
nonnegative joint mass function, without a normalization hypothesis.
See Wilde, Quantum Information Theory, §2.2; Nielsen & Chuang, §11.1.
-/

namespace Wilde

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The second marginal `p_Y(y) = ∑_x p(x,y)`. -/
noncomputable def marginalSnd (p : ι × κ → ℝ) : κ → ℝ := fun y => ∑ x : ι, p (x, y)

/-- Conditional entropy as the weighted average of conditional-distribution entropies. -/
noncomputable def condEntropy (p : ι × κ → ℝ) : ℝ :=
  ∑ y : κ, marginalSnd p y * Real.entropy fun x => p (x, y) / marginalSnd p y

/-- Scaling `negMulLog` by a nonzero denominator. -/
private theorem mul_negMulLog_div (a m : ℝ) (hm : m ≠ 0) :
    m * Real.negMulLog (a / m) = Real.negMulLog a + a * Real.log m := by
  rw [div_eq_mul_inv, Real.negMulLog_mul, Real.negMulLog_inv]
  have h : m * (m⁻¹ * Real.negMulLog a + a * (m⁻¹ * Real.log m))
      = (m * m⁻¹) * (Real.negMulLog a + a * Real.log m) := by ring
  rw [h, mul_inv_cancel₀ hm, one_mul]

omit [DecidableEq ι] in
/-- The chain-rule identity on one nonnegative fibre, including zero mass. -/
private theorem mul_entropy_div_sum (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x, f x) * Real.entropy (fun x => f x / ∑ x, f x)
      = Real.entropy f - Real.negMulLog (∑ x, f x) := by
  by_cases h : (∑ x, f x) = 0
  · have hz : ∀ x : ι, f x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf i).mp h x (Finset.mem_univ x)
    simp [Real.entropy_eq, hz]
  · rw [Real.entropy_eq, Real.entropy_eq, Finset.mul_sum]
    have hterm : ∀ x : ι, (∑ i, f i) * Real.negMulLog (f x / ∑ i, f i)
        = Real.negMulLog (f x) + f x * Real.log (∑ i, f i) :=
      fun x => mul_negMulLog_div _ _ h
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
      ← Finset.sum_mul, Real.negMulLog]
    ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- Chain rule: `H(X|Y) = H(X,Y) - H(Y)`. -/
theorem condEntropy_eq_sub (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) :
    condEntropy p = Real.entropy p - Real.entropy (marginalSnd p) := by
  have hswap : Real.entropy p = ∑ y : κ, ∑ x : ι, Real.negMulLog (p (x, y)) := by
    simp only [Real.entropy_eq, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hswap]
  simp only [Real.entropy_eq]
  rw [← Finset.sum_sub_distrib]
  simp only [condEntropy]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := mul_entropy_div_sum (fun x : ι => p (x, y)) fun x => hp (x, y)
  simpa [marginalSnd, Real.entropy_eq] using h

end Wilde
