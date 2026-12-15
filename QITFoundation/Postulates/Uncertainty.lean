/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Postulates.Observable
import QITFoundation.Postulates.Dynamics
import AxQM.Postulates.API.Variance
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantum Uncertainty Relations (Heisenberg–Robertson and Robertson–Schrödinger)

For any finite-dimensional quantum system `S : QSystem`, observables `A B : Observable S`, and pure
state `ψ : PureState S`, we prove the full Robertson–Schrödinger uncertainty relation directly on
`AxQM.PureState.variance`, `AxQM.PureState.stdDev`, and `AxQM.Observable.icomm`:

`ψ.variance A * ψ.variance B ≥ (covariance ψ A B) ^ 2 + ((1 / 2) * ψ.expectation (A.icomm B)) ^ 2`

together with the Heisenberg–Robertson corollary `|(1 / 2) ⟨i[A, B]⟩_ψ| ≤ ψ.stdDev A * ψ.stdDev B`,
nonnegativity of `PureState.variance`, and exact eigenstate variance characterization
`ψ.variance A = 0 ↔ A.op ψ.vec = ⟨A⟩_ψ • ψ.vec`.

## Main definitions

* `QITFoundation.Uncertainty.Observable.anticomm` (`{A, B}`)
* `QITFoundation.Uncertainty.Observable.centered` (`A - ⟨A⟩ I`)
* `QITFoundation.Uncertainty.covariance` (`(1 / 2) ⟨{A, B}⟩ - ⟨A⟩ ⟨B⟩`)

## Main theorems

* `QITFoundation.Uncertainty.variance_eq_norm_sq`
* `QITFoundation.Uncertainty.variance_nonneg`
* `QITFoundation.Uncertainty.variance_eq_zero_iff_eigen`
* `QITFoundation.Uncertainty.robertson_schrodinger`
* `QITFoundation.Uncertainty.robertson_uncertainty`
* `QITFoundation.Uncertainty.heisenberg_stdDev`
-/

open scoped InnerProductSpace ComplexConjugate
open AxQM Complex ContinuousLinearMap

noncomputable section

namespace QITFoundation.Uncertainty

variable {S : QSystem}

/-! ## Observable algebraic combinators -/

/-- The anticommutator observable `{A, B} = A B + B A` of two observables. -/
def Observable.anticomm (A B : Observable S) : Observable S where
  op := A.op * B.op + B.op * A.op
  selfAdjoint := by
    rw [IsSelfAdjoint, star_add, star_mul, star_mul, A.selfAdjoint.star_eq,
      B.selfAdjoint.star_eq, add_comm]

@[simp]
theorem Observable.anticomm_op (A B : Observable S) :
    (Observable.anticomm A B).op = A.op * B.op + B.op * A.op := rfl

/-- The centered observable `A₀ = A - ⟨A⟩_ψ I`. -/
def Observable.centered (ψ : PureState S) (A : Observable S) : Observable S where
  op := A.op - (ψ.expectation A : ℂ) • (1 : S →L[ℂ] S)
  selfAdjoint := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, A.selfAdjoint.star_eq,
      RCLike.star_def, Complex.conj_ofReal]

@[simp]
theorem Observable.centered_op (ψ : PureState S) (A : Observable S) :
    (Observable.centered ψ A).op = A.op - (ψ.expectation A : ℂ) • (1 : S →L[ℂ] S) := rfl

/-- The symmetrized quantum covariance `Cov_ψ(A, B) = (1/2) ⟨{A, B}⟩_ψ - ⟨A⟩_ψ ⟨B⟩_ψ`. -/
def covariance (ψ : PureState S) (A B : Observable S) : ℝ :=
  (1 / 2 : ℝ) * ψ.expectation (Observable.anticomm A B) - ψ.expectation A * ψ.expectation B

/-! ## Inner-product calculus on self-adjoint operators -/

private theorem inner_unit_self (ψ : PureState S) : ⟪ψ.vec, ψ.vec⟫_ℂ = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ψ.normalized]
  simp

private theorem inner_selfAdjoint_mul_right (A : Observable S) (x y : S) :
    ⟪A.op x, y⟫_ℂ = ⟪x, A.op y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    A.selfAdjoint.star_eq]

/-- For a self-adjoint observable `X`, `⟪ψ, X ψ⟫_ℂ` is real and equals `(ψ.expectation X : ℂ)`. -/
theorem inner_observable_eq_ofReal (ψ : PureState S) (X : Observable S) :
    ⟪ψ.vec, X.op ψ.vec⟫_ℂ = (ψ.expectation X : ℂ) := by
  have hconj : starRingEnd ℂ ⟪ψ.vec, X.op ψ.vec⟫_ℂ = ⟪ψ.vec, X.op ψ.vec⟫_ℂ := by
    rw [inner_conj_symm, inner_selfAdjoint_mul_right]
  have him : (⟪ψ.vec, X.op ψ.vec⟫_ℂ).im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext
  · rfl
  · exact him

private theorem centered_commutator (ψ : PureState S) (A B : Observable S) :
    (Observable.centered ψ A).op * (Observable.centered ψ B).op -
      (Observable.centered ψ B).op * (Observable.centered ψ A).op =
      A.op * B.op - B.op * A.op := by
  simp only [Observable.centered_op, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, smul_sub]
  module

private theorem centered_mul_decomp (ψ : PureState S) (A B : Observable S) :
    (Observable.centered ψ A).op * (Observable.centered ψ B).op =
      (1 / 2 : ℂ) • (Observable.anticomm (Observable.centered ψ A) (Observable.centered ψ B)).op +
        ((-I) / 2 : ℂ) • (A.icomm B).op := by
  rw [Observable.anticomm_op, Observable.icomm]
  dsimp only
  rw [smul_smul]
  have hcoeff : ((-I / 2 : ℂ) * I) = (1 / 2 : ℂ) := by
    calc
      (-I / 2 : ℂ) * I = -(I * I) / 2 := by ring
      _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
  rw [hcoeff, ← centered_commutator ψ A B, ← smul_add]
  have h2 : (Observable.centered ψ A).op * (Observable.centered ψ B).op +
      (Observable.centered ψ B).op * (Observable.centered ψ A).op +
      ((Observable.centered ψ A).op * (Observable.centered ψ B).op -
        (Observable.centered ψ B).op * (Observable.centered ψ A).op) =
      (2 : ℂ) • ((Observable.centered ψ A).op * (Observable.centered ψ B).op) := by
    rw [two_smul]
    abel
  rw [h2, smul_smul]
  norm_num

/-- Expectation of `{A₀, B₀}` equals `2 * covariance ψ A B`. -/
theorem expectation_anticomm_centered (ψ : PureState S) (A B : Observable S) :
    ψ.expectation (Observable.anticomm (Observable.centered ψ A) (Observable.centered ψ B)) =
      2 * covariance ψ A B := by
  have h_inner :
      ⟪ψ.vec, (Observable.anticomm (Observable.centered ψ A) (Observable.centered ψ B)).op ψ.vec⟫_ℂ =
        ((2 * covariance ψ A B : ℝ) : ℂ) := by
    simp only [Observable.anticomm_op, Observable.centered_op]
    have hexpand :
        (A.op - (ψ.expectation A : ℂ) • (1 : S →L[ℂ] S)) *
            (B.op - (ψ.expectation B : ℂ) • (1 : S →L[ℂ] S)) +
          (B.op - (ψ.expectation B : ℂ) • (1 : S →L[ℂ] S)) *
            (A.op - (ψ.expectation A : ℂ) • (1 : S →L[ℂ] S)) =
          (Observable.anticomm A B).op -
            (2 * (ψ.expectation B : ℂ)) • A.op -
            (2 * (ψ.expectation A : ℂ)) • B.op +
            (2 * (ψ.expectation A : ℂ) * (ψ.expectation B : ℂ)) • (1 : S →L[ℂ] S) := by
      rw [Observable.anticomm_op]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub]
      module
    rw [hexpand]
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self,
      inner_add_right, inner_sub_right, inner_smul_right,
      inner_observable_eq_ofReal, inner_unit_self]
    rw [covariance]
    push_cast
    ring
  have hre := congrArg Complex.re h_inner
  rw [inner_observable_eq_ofReal] at hre
  simpa using hre

/-- Complex inner product of centered action vectors encodes covariance (real part) and
expectation of `i[A, B]` (imaginary part). -/
theorem inner_centered (ψ : PureState S) (A B : Observable S) :
    ⟪(Observable.centered ψ A).op ψ.vec, (Observable.centered ψ B).op ψ.vec⟫_ℂ =
      (covariance ψ A B : ℂ) - (((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) : ℂ) * I := by
  rw [inner_selfAdjoint_mul_right, ← mul_apply_eq_comp]
  rw [centered_mul_decomp]
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_observable_eq_ofReal, expectation_anticomm_centered]
  push_cast
  ring

/-- `covariance ψ A A = ψ.variance A`. -/
theorem covariance_self (ψ : PureState S) (A : Observable S) :
    covariance ψ A A = ψ.variance A := by
  rw [covariance, PureState.variance]
  have hsq : ψ.expectation (Observable.anticomm A A) = 2 * ψ.expectation A.sq := by
    have h_inner : ⟪ψ.vec, (Observable.anticomm A A).op ψ.vec⟫_ℂ =
        ((2 * ψ.expectation A.sq : ℝ) : ℂ) := by
      have hop : (Observable.anticomm A A).op = (2 : ℂ) • A.sq.op := by
        rw [Observable.anticomm_op, Observable.sq_op, pow_two, two_smul]
      rw [hop, smul_apply, inner_smul_right, inner_observable_eq_ofReal]
      push_cast
      ring
    have hre := congrArg Complex.re h_inner
    rw [inner_observable_eq_ofReal] at hre
    simpa using hre
  rw [hsq]
  ring

/-- `ψ.variance A = ‖(A - ⟨A⟩_ψ I) ψ‖²`. -/
theorem variance_eq_norm_sq (ψ : PureState S) (A : Observable S) :
    ψ.variance A = ‖(Observable.centered ψ A).op ψ.vec‖ ^ 2 := by
  have h := inner_centered ψ A A
  have hicomm : ψ.expectation (A.icomm A) = 0 := by
    have hop : (A.icomm A).op = 0 := by simp [Observable.icomm]
    have hre := congrArg Complex.re (inner_observable_eq_ofReal ψ (A.icomm A))
    rw [hop, zero_apply, inner_zero_right] at hre
    simpa using hre.symm
  simp only [covariance_self, hicomm, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [sq] using congrArg Complex.re h.symm

/-- Variance is always non-negative. -/
theorem variance_nonneg (ψ : PureState S) (A : Observable S) : 0 ≤ ψ.variance A := by
  rw [variance_eq_norm_sq]
  positivity

/-- Standard deviation squared equals variance. -/
@[simp]
theorem sq_stdDev (ψ : PureState S) (A : Observable S) :
    (ψ.stdDev A) ^ 2 = ψ.variance A :=
  Real.sq_sqrt (variance_nonneg ψ A)

/-- Standard deviation is always non-negative. -/
theorem stdDev_nonneg (ψ : PureState S) (A : Observable S) : 0 ≤ ψ.stdDev A :=
  Real.sqrt_nonneg _

/-- Zero variance characterizes eigenstates with eigenvalue `⟨A⟩_ψ`. -/
theorem variance_eq_zero_iff_eigen (ψ : PureState S) (A : Observable S) :
    ψ.variance A = 0 ↔ A.op ψ.vec = (ψ.expectation A : ℂ) • ψ.vec := by
  rw [variance_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, Observable.centered_op,
    sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]

/-! ## Robertson–Schrödinger & Heisenberg–Robertson Uncertainty Inequalities -/

/-- **Robertson–Schrödinger uncertainty relation**: for any observables `A`, `B` and pure state `ψ`,
`Cov_ψ(A, B)² + ((1/2) ⟨i[A, B]⟩_ψ)² ≤ ψ.variance A * ψ.variance B`. -/
theorem robertson_schrodinger (ψ : PureState S) (A B : Observable S) :
    (covariance ψ A B) ^ 2 + ((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) ^ 2 ≤
      ψ.variance A * ψ.variance B := by
  set u : S := (Observable.centered ψ A).op ψ.vec
  set v : S := (Observable.centered ψ B).op ψ.vec
  have hcs : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
  have hcs_sq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hnormsq : ‖⟪u, v⟫_ℂ‖ ^ 2 =
      (covariance ψ A B) ^ 2 + ((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, inner_centered ψ A B]
    have hre : ((covariance ψ A B : ℂ) -
        ((1 / 2 : ℝ) * ψ.expectation (A.icomm B) : ℂ) * I).re = covariance ψ A B := by
      simp
    have him : ((covariance ψ A B : ℂ) -
        ((1 / 2 : ℝ) * ψ.expectation (A.icomm B) : ℂ) * I).im =
        -((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) := by
      simp
    rw [Complex.normSq_apply, hre, him]
    ring
  have huv : (‖u‖ * ‖v‖) ^ 2 = ψ.variance A * ψ.variance B := by
    rw [mul_pow]
    change ‖(Observable.centered ψ A).op ψ.vec‖ ^ 2 *
        ‖(Observable.centered ψ B).op ψ.vec‖ ^ 2 = ψ.variance A * ψ.variance B
    rw [← variance_eq_norm_sq ψ A, ← variance_eq_norm_sq ψ B]
  rw [hnormsq] at hcs_sq
  linarith [hcs_sq, huv]

/-- **Robertson uncertainty relation** (variance form):
`((1/2) ⟨i[A, B]⟩_ψ)² ≤ ψ.variance A * ψ.variance B`. -/
theorem robertson_uncertainty (ψ : PureState S) (A B : Observable S) :
    ((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) ^ 2 ≤ ψ.variance A * ψ.variance B := by
  have hrs := robertson_schrodinger ψ A B
  have hcov : 0 ≤ (covariance ψ A B) ^ 2 := sq_nonneg _
  linarith

/-- **Heisenberg–Robertson uncertainty relation** (standard deviation form):
`(1/2) |⟨i[A, B]⟩_ψ| ≤ ψ.stdDev A * ψ.stdDev B`. -/
theorem heisenberg_stdDev (ψ : PureState S) (A B : Observable S) :
    (1 / 2 : ℝ) * |ψ.expectation (A.icomm B)| ≤ ψ.stdDev A * ψ.stdDev B := by
  have hsqrt := Real.sqrt_le_sqrt (robertson_uncertainty ψ A B)
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.sqrt_mul (variance_nonneg ψ A)] at hsqrt
  exact hsqrt

end QITFoundation.Uncertainty
