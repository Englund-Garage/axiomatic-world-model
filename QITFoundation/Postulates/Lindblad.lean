/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Postulates.Observable
import QITFoundation.Postulates.Dynamics
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampMatrix
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.API.TraceDistance
import ToMathlib.Analysis.InnerProductSpace.Positive
import ToMathlib.Analysis.InnerProductSpace.Trace
import ToMathlib.Analysis.InnerProductSpace.TraceNorm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Open-System GKSL / Lindblad Master Equation & Semigroup Dynamics

Finite-dimensional Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) Markovian generators on a
quantum system `S : QSystem`:

`ℒ(X) = -i [H, X] + ∑ k, (L_k X L_k† - (1/2) (L_k† L_k X + X L_k† L_k))`

with Schrödinger-picture dynamical semigroup `T_t = exp(t • ℒ)` and Heisenberg adjoint generator
`ℒ†(Y) = i [H, Y] + ∑ k, (L_k† Y L_k - (1/2) (L_k† L_k Y + Y L_k† L_k))`.

## Main results

* `QITFoundation.Lindblad.Lindbladian.trace_generator`: `tr(ℒ(X)) = 0` (infinitesimal trace preservation).
* `QITFoundation.Lindblad.Lindbladian.dualGenerator_one`: `ℒ†(I) = 0` (Heisenberg unitality).
* `QITFoundation.Lindblad.Lindbladian.star_generator`, `star_dualGenerator`: Hermiticity preservation.
* `QITFoundation.Lindblad.Lindbladian.trace_dualGenerator_eq`: `tr(ℒ(X) Y) = tr(X ℒ†(Y))`.
* `QITFoundation.Lindblad.Lindbladian.trace_semigroup`: `tr(exp(t ℒ) X) = tr X`.
* `QITFoundation.Lindblad.Lindbladian.open_ehrenfest`: `d/dt ⟨A⟩_t = tr(ρ(t) ℒ†(A))`.
* `QITFoundation.Lindblad.Lindbladian.ofHamiltonian_dualObs`: closed-system limit recovers `H.icomm A`.
* `QITFoundation.Lindblad.qubitAD_semigroup_eq_adMat`: qubit amplitude-damping GKSL semigroup equals
  `adMat (1 - exp (-(γ * t)))` for `0 ≤ γ`, `0 ≤ t`.
-/

open scoped InnerProductSpace Matrix ComplexOrder Topology
open AxQM Complex ContinuousLinearMap

noncomputable section

namespace QITFoundation.Lindblad

/-- A finite-dimensional GKSL (Lindblad) Markovian generator on `S : QSystem`, specified by a
Hamiltonian `H : Observable S` and finitely many jump operators `jump k : S →L[ℂ] S`. -/
structure Lindbladian (S : QSystem) where
  H : Observable S
  nJ : ℕ
  jump : Fin nJ → (S →L[ℂ] S)

variable {S : QSystem}

namespace Lindbladian

/-- The Schrödinger-picture GKSL generator superoperator `ℒ : (S →L[ℂ] S) →ₗ[ℂ] (S →L[ℂ] S)`. -/
def generator (ℒ : Lindbladian S) : (S →L[ℂ] S) →ₗ[ℂ] (S →L[ℂ] S) where
  toFun X :=
    (-I) • (ℒ.H.op * X - X * ℒ.H.op) +
      ∑ k : Fin ℒ.nJ,
        (ℒ.jump k * X * star (ℒ.jump k) -
          (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * X + X * (star (ℒ.jump k) * ℒ.jump k)))
  map_add' X Y := by
    simp only [mul_add, add_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, smul_add, smul_sub, smul_smul, mul_smul_comm, smul_mul_assoc,
      Finset.smul_sum, mul_comm (-I) c, mul_comm (1 / 2 : ℂ) c]

/-- The Heisenberg-picture (trace-adjoint) GKSL generator `ℒ† : (S →L[ℂ] S) →ₗ[ℂ] (S →L[ℂ] S)`. -/
def dualGenerator (ℒ : Lindbladian S) : (S →L[ℂ] S) →ₗ[ℂ] (S →L[ℂ] S) where
  toFun Y :=
    I • (ℒ.H.op * Y - Y * ℒ.H.op) +
      ∑ k : Fin ℒ.nJ,
        (star (ℒ.jump k) * Y * ℒ.jump k -
          (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * Y + Y * (star (ℒ.jump k) * ℒ.jump k)))
  map_add' X Y := by
    simp only [mul_add, add_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, smul_add, smul_sub, smul_smul, mul_smul_comm, smul_mul_assoc,
      Finset.smul_sum, mul_comm I c, mul_comm (1 / 2 : ℂ) c]

private theorem trace_clm_mul_comm (A B : S →L[ℂ] S) :
    LinearMap.trace ℂ S ((A * B : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      LinearMap.trace ℂ S ((B * A : S →L[ℂ] S) : S →ₗ[ℂ] S) :=
  LinearMap.trace_mul_comm ℂ (A : S →ₗ[ℂ] S) (B : S →ₗ[ℂ] S)

/-- Every GKSL generator is traceless: `tr(ℒ(X)) = 0`. -/
theorem trace_generator (ℒ : Lindbladian S) (X : S →L[ℂ] S) :
    LinearMap.trace ℂ S ((ℒ.generator X : S →L[ℂ] S) : S →ₗ[ℂ] S) = 0 := by
  change LinearMap.trace ℂ S (((-I) • (ℒ.H.op * X - X * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ, (ℒ.jump k * X * star (ℒ.jump k) -
      (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * X + X * (star (ℒ.jump k) * ℒ.jump k))) :
      S →L[ℂ] S) : S →ₗ[ℂ] S) = 0
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sum,
    map_add, map_sub, map_smul, map_sum, smul_eq_mul]
  have hham : LinearMap.trace ℂ S ((ℒ.H.op * X : S →L[ℂ] S) : S →ₗ[ℂ] S) -
      LinearMap.trace ℂ S ((X * ℒ.H.op : S →L[ℂ] S) : S →ₗ[ℂ] S) = 0 := by
    rw [trace_clm_mul_comm ℒ.H.op X, sub_self]
  have hdiss : ∀ k : Fin ℒ.nJ,
      LinearMap.trace ℂ S ((ℒ.jump k * X * star (ℒ.jump k) : S →L[ℂ] S) : S →ₗ[ℂ] S) -
        (1 / 2 : ℂ) *
          (LinearMap.trace ℂ S ((star (ℒ.jump k) * ℒ.jump k * X : S →L[ℂ] S) : S →ₗ[ℂ] S) +
           LinearMap.trace ℂ S ((X * (star (ℒ.jump k) * ℒ.jump k) : S →L[ℂ] S) : S →ₗ[ℂ] S)) = 0 := by
    intro k
    have h1 : LinearMap.trace ℂ S ((ℒ.jump k * X * star (ℒ.jump k) : S →L[ℂ] S) : S →ₗ[ℂ] S) =
        LinearMap.trace ℂ S ((star (ℒ.jump k) * ℒ.jump k * X : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
      rw [trace_clm_mul_comm (ℒ.jump k * X) (star (ℒ.jump k)), mul_assoc]
    have h2 : LinearMap.trace ℂ S ((X * (star (ℒ.jump k) * ℒ.jump k) : S →L[ℂ] S) : S →ₗ[ℂ] S) =
        LinearMap.trace ℂ S ((star (ℒ.jump k) * ℒ.jump k * X : S →L[ℂ] S) : S →ₗ[ℂ] S) :=
      trace_clm_mul_comm X (star (ℒ.jump k) * ℒ.jump k)
    rw [h1, h2]
    ring
  rw [hham, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun k _ => hdiss k

/-- The Heisenberg GKSL generator is unital (`ℒ†(1) = 0`), dual to trace preservation. -/
theorem dualGenerator_one (ℒ : Lindbladian S) : ℒ.dualGenerator 1 = 0 := by
  change I • (ℒ.H.op * 1 - 1 * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ,
      (star (ℒ.jump k) * 1 * ℒ.jump k -
        (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * 1 + 1 * (star (ℒ.jump k) * ℒ.jump k))) = 0
  simp only [mul_one, one_mul, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← two_smul ℂ (star (ℒ.jump k) * ℒ.jump k), smul_smul]
  norm_num

/-- `ℒ` commutes with `star` (preserves Hermiticity). -/
theorem star_generator (ℒ : Lindbladian S) (X : S →L[ℂ] S) :
    star (ℒ.generator X) = ℒ.generator (star X) := by
  change star ((-I) • (ℒ.H.op * X - X * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ, (ℒ.jump k * X * star (ℒ.jump k) -
      (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * X + X * (star (ℒ.jump k) * ℒ.jump k)))) =
    (-I) • (ℒ.H.op * star X - star X * ℒ.H.op) +
      ∑ k : Fin ℒ.nJ, (ℒ.jump k * star X * star (ℒ.jump k) -
        (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * star X + star X * (star (ℒ.jump k) * ℒ.jump k)))
  simp only [star_add, star_sum, star_sub, star_smul, star_mul, star_star, ℒ.H.selfAdjoint.star_eq,
    RCLike.star_def, map_neg, conj_I, map_div₀, map_one, map_ofNat]
  congr 1
  · calc I • (star X * ℒ.H.op - ℒ.H.op * star X)
        = I • (-(ℒ.H.op * star X - star X * ℒ.H.op)) := by rw [neg_sub]
      _ = -I • (ℒ.H.op * star X - star X * ℒ.H.op) := by rw [smul_neg, neg_smul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_assoc, add_comm]

/-- `ℒ†` commutes with `star` (maps observables to observables). -/
theorem star_dualGenerator (ℒ : Lindbladian S) (Y : S →L[ℂ] S) :
    star (ℒ.dualGenerator Y) = ℒ.dualGenerator (star Y) := by
  change star (I • (ℒ.H.op * Y - Y * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ, (star (ℒ.jump k) * Y * ℒ.jump k -
      (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * Y + Y * (star (ℒ.jump k) * ℒ.jump k)))) =
    I • (ℒ.H.op * star Y - star Y * ℒ.H.op) +
      ∑ k : Fin ℒ.nJ, (star (ℒ.jump k) * star Y * ℒ.jump k -
        (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * star Y + star Y * (star (ℒ.jump k) * ℒ.jump k)))
  simp only [star_add, star_sum, star_sub, star_smul, star_mul, star_star, ℒ.H.selfAdjoint.star_eq,
    RCLike.star_def, conj_I, map_div₀, map_one, map_ofNat]
  congr 1
  · rw [neg_smul, ← smul_neg, neg_sub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_assoc, add_comm]

/-- Heisenberg image of an observable under `ℒ†`. -/
def dualObs (ℒ : Lindbladian S) (A : Observable S) : Observable S where
  op := ℒ.dualGenerator A.op
  selfAdjoint := by
    rw [IsSelfAdjoint, ℒ.star_dualGenerator, A.selfAdjoint.star_eq]

@[simp]
theorem dualObs_op (ℒ : Lindbladian S) (A : Observable S) :
    (ℒ.dualObs A).op = ℒ.dualGenerator A.op := rfl

/-- **Schrödinger–Heisenberg trace duality**: `tr(ℒ(X) Y) = tr(X ℒ†(Y))`. -/
theorem trace_dualGenerator_eq (ℒ : Lindbladian S) (X Y : S →L[ℂ] S) :
    LinearMap.trace ℂ S (((ℒ.generator X) * Y : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      LinearMap.trace ℂ S ((X * (ℒ.dualGenerator Y) : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
  change LinearMap.trace ℂ S ((((-I) • (ℒ.H.op * X - X * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ, (ℒ.jump k * X * star (ℒ.jump k) -
      (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * X + X * (star (ℒ.jump k) * ℒ.jump k)))) * Y :
      S →L[ℂ] S) : S →ₗ[ℂ] S) =
    LinearMap.trace ℂ S ((X * (I • (ℒ.H.op * Y - Y * ℒ.H.op) +
      ∑ k : Fin ℒ.nJ, (star (ℒ.jump k) * Y * ℒ.jump k -
        (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * Y + Y * (star (ℒ.jump k) * ℒ.jump k)))) :
      S →L[ℂ] S) : S →ₗ[ℂ] S)
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sum, map_add, map_sub, map_smul, map_sum, smul_eq_mul]
  congr 1
  · rw [trace_clm_mul_comm (ℒ.H.op * X) Y, ← mul_assoc Y ℒ.H.op X,
      trace_clm_mul_comm (Y * ℒ.H.op) X, mul_assoc X ℒ.H.op Y]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    set L := ℒ.jump k
    have ht1 : LinearMap.trace ℂ S ((L * X * star L * Y : S →L[ℂ] S) : S →ₗ[ℂ] S) =
        LinearMap.trace ℂ S ((X * (star L * Y * L) : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
      rw [mul_assoc L X (star L), mul_assoc L (X * star L) Y,
        trace_clm_mul_comm L (X * star L * Y), mul_assoc (X * star L) Y L,
        mul_assoc X (star L) (Y * L), ← mul_assoc (star L) Y L]
    have ht2 : LinearMap.trace ℂ S ((star L * L * X * Y : S →L[ℂ] S) : S →ₗ[ℂ] S) =
        LinearMap.trace ℂ S ((X * (Y * (star L * L)) : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
      rw [mul_assoc (star L * L) X Y, trace_clm_mul_comm (star L * L) (X * Y), mul_assoc X Y (star L * L)]
    have ht3 : LinearMap.trace ℂ S ((X * (star L * L) * Y : S →L[ℂ] S) : S →ₗ[ℂ] S) =
        LinearMap.trace ℂ S ((X * (star L * L * Y) : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
      rw [mul_assoc X (star L * L) Y]
    rw [ht1, ht2, ht3]
    ring

/-- The GKSL generator bundled as a continuous superoperator on the finite-dimensional operator space. -/
def generatorCLM (ℒ : Lindbladian S) : (S →L[ℂ] S) →L[ℂ] (S →L[ℂ] S) :=
  ⟨ℒ.generator, LinearMap.continuous_of_finiteDimensional ℒ.generator⟩

@[simp]
theorem generatorCLM_apply (ℒ : Lindbladian S) (X : S →L[ℂ] S) :
    ℒ.generatorCLM X = ℒ.generator X := rfl

private noncomputable def expSuper (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :
    (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space) :=
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  NormedSpace.exp T

private theorem expSuper_zero :
    expSuper (0 : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) = 1 := by
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_zero

private theorem expSuper_add_of_commute
    {A B : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)} (h : Commute A B) :
    expSuper (A + B) = expSuper A * expSuper B := by
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute h

private theorem hasDerivAt_expSuper_smul
    (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) (z : ℂ) :
    HasDerivAt (fun w : ℂ => expSuper (w • T)) (expSuper (z • T) * T) z := by
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  exact hasDerivAt_exp_smul_const T z

private theorem commute_expSuper_smul_right
    (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) (z : ℂ) :
    Commute (expSuper (z • T)) T := by
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  have hcomm : Commute (z • T) T := by
    ext x
    simp [mul_apply_eq_comp]
  exact hcomm.exp_left

private theorem expSuper_continuous :
    Continuous (expSuper (S := S)) := by
  let +nondep : NormedAlgebra ℚ ((S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space)) :=
    .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

private theorem hasDerivAt_expSuper_apply
    (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space))
    (X : S.space →L[ℂ] S.space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => expSuper ((s : ℂ) • T) X) (T (expSuper ((t : ℂ) • T) X)) t := by
  have hE := hasDerivAt_expSuper_smul T
  have hCX : HasDerivAt (fun w : ℂ => expSuper (w • T) X)
      ((expSuper ((t : ℂ) • T) * T) X) (t : ℂ) := by
    simpa using HasDerivAt.clm_apply (hE t) (hasDerivAt_const (t : ℂ) X)
  have hRX : HasDerivAt (fun s : ℝ => expSuper ((s : ℂ) • T) X)
      ((expSuper ((t : ℂ) • T) * T) X) t := by
    simpa [Function.comp_def] using HasDerivAt.scomp t hCX (Complex.ofRealCLM.hasDerivAt (x := t))
  rw [(commute_expSuper_smul_right T (t : ℂ)).eq, mul_apply_eq_comp] at hRX
  exact hRX

private theorem eq_expSuper_of_hasDerivAt
    (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space))
    (y : ℝ → (S.space →L[ℂ] S.space))
    (hy : ∀ s : ℝ, HasDerivAt y (T (y s)) s) (t : ℝ) :
    y t = expSuper ((t : ℂ) • T) (y 0) := by
  let z' : ℝ → (S.space →L[ℂ] S.space) := fun s => expSuper (((-s : ℝ) : ℂ) • T) (y s)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z' 0 s := by
    intro s
    have hE := hasDerivAt_expSuper_smul T ((-s : ℝ) : ℂ)
    have hc := (hE.hasFDerivAt).comp (((-s : ℝ) : ℂ), y s)
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := S.space →L[ℂ] S.space))
    have hu := hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := S.space →L[ℂ] S.space)
      (p := (((-s : ℝ) : ℂ), y s))
    have hB := (hc.clm_apply hu).restrictScalars ℝ
    have hneg : HasDerivAt (fun r : ℝ => ((-r : ℝ) : ℂ)) (-1 : ℂ) s := by
      have h1 : HasDerivAt (fun r : ℝ => -r) (-1 : ℝ) s := (hasDerivAt_id s).neg
      exact ((Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt s h1).congr_deriv (by
        change ((-1 : ℝ) : ℂ) = (-1 : ℂ); simp)
    have hpath : HasDerivAt (fun r : ℝ => (((-r : ℝ) : ℂ), y r)) ((-1 : ℂ), T (y s)) s :=
      hneg.prodMk (hy s)
    refine (hB.comp_hasDerivAt s hpath).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply]
    rw [neg_one_smul, neg_apply, mul_apply_eq_comp, add_neg_cancel]
  have hz_const := is_const_of_deriv_eq_zero (fun s => (hz_deriv s).differentiableAt)
    (fun s => (hz_deriv s).deriv) t 0
  have hcomm : Commute ((t : ℂ) • T) (((-t : ℝ) : ℂ) • T) := by
    rw [Commute, SemiconjBy]
    ext x
    simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm (t : ℂ)]
  have hzero_sum : (t : ℂ) • T + (((-t : ℝ) : ℂ) • T) = 0 := by
    ext x; simp
  have hneg_add : expSuper ((t : ℂ) • T) (z' t) = y t := by
    change (expSuper ((t : ℂ) • T) * expSuper (((-t : ℝ) : ℂ) • T)) (y t) = y t
    rw [← expSuper_add_of_commute hcomm, hzero_sum, expSuper_zero, one_apply_eq_self]
  have hz0 : z' 0 = y 0 := by
    change expSuper (((-(0 : ℝ) : ℝ) : ℂ) • T) (y 0) = y 0
    have h0 : ((-(0 : ℝ) : ℝ) : ℂ) • T = 0 := by ext x; simp
    rw [h0, expSuper_zero, one_apply_eq_self]
  rw [← hneg_add, hz_const, hz0]

private theorem star_expSuper_of_commute
    (T : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space))
    (hT : ∀ Y, star (T Y) = T (star Y))
    (X : S.space →L[ℂ] S.space) (t : ℝ) :
    star (expSuper ((t : ℂ) • T) X) = expSuper ((t : ℂ) • T) (star X) := by
  let starCLM : (S.space →L[ℂ] S.space) →L[ℝ] (S.space →L[ℂ] S.space) :=
    ⟨{ toFun := star
       map_add' := star_add
       map_smul' := fun r A => by simp },
     ContinuousLinearMap.adjoint.isometry.continuous⟩
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => star (expSuper ((u : ℂ) • T) X))
        (T (star (expSuper ((s : ℂ) • T) X))) s := by
    intro s
    have h := (starCLM.hasFDerivAt).comp_hasDerivAt s (hasDerivAt_expSuper_apply T X s)
    refine h.congr_deriv ?_
    change star (T (expSuper ((s : ℂ) • T) X)) = T (star (expSuper ((s : ℂ) • T) X))
    exact hT _
  have heq := eq_expSuper_of_hasDerivAt T (fun s => star (expSuper ((s : ℂ) • T) X)) hderiv t
  have hy0 : star (expSuper (((0 : ℝ) : ℂ) • T) X) = star X := by
    have h0 : ((0 : ℝ) : ℂ) • T = 0 := by ext x; simp
    rw [h0, expSuper_zero, one_apply_eq_self]
  rw [hy0] at heq
  exact heq

/-- The Lindblad dynamical semigroup `exp(t ℒ)` on `S →L[ℂ] S`. -/
def semigroup (ℒ : Lindbladian S) (t : ℝ) : (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space) :=
  expSuper ((t : ℂ) • ℒ.generatorCLM)

theorem semigroup_zero (ℒ : Lindbladian S) : ℒ.semigroup 0 = 1 := by
  unfold semigroup
  have h0 : ((0 : ℝ) : ℂ) • ℒ.generatorCLM = 0 := by
    ext x; simp
  rw [h0, expSuper_zero]

theorem semigroup_add (ℒ : Lindbladian S) (t s : ℝ) :
    ℒ.semigroup (t + s) = ℒ.semigroup t * ℒ.semigroup s := by
  unfold semigroup
  have hcomm : Commute ((t : ℂ) • ℒ.generatorCLM) ((s : ℂ) • ℒ.generatorCLM) := by
    rw [Commute, SemiconjBy]
    ext x
    simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm (t : ℂ)]
  have hsum : (((t + s : ℝ) : ℂ) • ℒ.generatorCLM) =
      (t : ℂ) • ℒ.generatorCLM + (s : ℂ) • ℒ.generatorCLM := by
    ext x
    simp only [Complex.ofReal_add, add_smul, add_apply, smul_apply]
  rw [hsum, expSuper_add_of_commute hcomm]

/-- `exp(t ℒ)` preserves Hermiticity for all `t : ℝ`. -/
theorem semigroup_isSelfAdjoint (ℒ : Lindbladian S) {X : S.space →L[ℂ] S.space}
    (hX : IsSelfAdjoint X) (t : ℝ) : IsSelfAdjoint (ℒ.semigroup t X) := by
  rw [IsSelfAdjoint, semigroup, star_expSuper_of_commute ℒ.generatorCLM ℒ.star_generator X t,
    hX.star_eq]

/-- **Quantum Markov master equation**: `d/dt (exp(t ℒ) X) = ℒ(exp(t ℒ) X)`. -/
theorem hasDerivAt_semigroup (ℒ : Lindbladian S) (X : S.space →L[ℂ] S.space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ℒ.semigroup s X) (ℒ.generator (ℒ.semigroup t X)) t :=
  hasDerivAt_expSuper_apply ℒ.generatorCLM X t

/-- ODE uniqueness along the Lindblad semigroup: any differentiable solution to `y'(s) = ℒ(y(s))`
satisfies `y(t) = exp(t ℒ)(y(0))`. -/
theorem eq_semigroup_of_hasDerivAt {ℒ : Lindbladian S}
    (y : ℝ → (S.space →L[ℂ] S.space))
    (hy : ∀ s : ℝ, HasDerivAt y (ℒ.generator (y s)) s) (t : ℝ) :
    y t = ℒ.semigroup t (y 0) :=
  eq_expSuper_of_hasDerivAt ℒ.generatorCLM y hy t

/-- **Exact trace preservation** of the Lindblad dynamical semigroup: `tr(exp(t ℒ) X) = tr X`. -/
theorem trace_semigroup (ℒ : Lindbladian S) (X : S.space →L[ℂ] S.space) (t : ℝ) :
    LinearMap.trace ℂ S.space ((ℒ.semigroup t X : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) =
      LinearMap.trace ℂ S.space (X : S.space →ₗ[ℂ] S.space) := by
  let trLin : (S.space →L[ℂ] S.space) →ₗ[ℂ] ℂ :=
    { toFun := fun Z => LinearMap.trace ℂ S.space (Z : S.space →ₗ[ℂ] S.space)
      map_add' := fun A B => map_add _ _ _
      map_smul' := fun c A => map_smul _ _ _ }
  let trCLM : (S.space →L[ℂ] S.space) →L[ℂ] ℂ := ⟨trLin, LinearMap.continuous_of_finiteDimensional trLin⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => trCLM (ℒ.semigroup u X)) 0 s := by
    intro s
    have h := ((trCLM.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s (ℒ.hasDerivAt_semigroup X s)
    simpa [Function.comp_def] using h.congr_deriv (by simpa [trCLM, trLin] using ℒ.trace_generator _)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  change trCLM (ℒ.semigroup t X) = LinearMap.trace ℂ S.space (X : S.space →ₗ[ℂ] S.space)
  rw [hconst, ℒ.semigroup_zero, one_apply_eq_self]
  rfl

private noncomputable def traceSuperCLM (S : QSystem) :
    (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space) :=
  let lin : (S.space →L[ℂ] S.space) →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
    { toFun := fun Y => LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space) • (1 : S.space →L[ℂ] S.space)
      map_add' := fun A B => by
        simp only [ContinuousLinearMap.toLinearMap_add, map_add, add_smul]
      map_smul' := fun c A => by
        simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
          RingHom.id_apply, smul_smul] }
  ⟨lin, LinearMap.continuous_of_finiteDimensional lin⟩

private theorem star_traceSuperCLM (S : QSystem) (Y : S.space →L[ℂ] S.space) :
    star (traceSuperCLM S Y) = traceSuperCLM S (star Y) := by
  change star (LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space) • (1 : S.space →L[ℂ] S.space)) =
    LinearMap.trace ℂ S.space ((star Y : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) •
      (1 : S.space →L[ℂ] S.space)
  rw [star_smul, star_one]
  congr 1
  exact LinearMap.trace_adjoint (Y : S.space →ₗ[ℂ] S.space)

private noncomputable def genEps (ℒ : Lindbladian S) (ε : ℝ) :
    (S.space →L[ℂ] S.space) →L[ℂ] (S.space →L[ℂ] S.space) :=
  ℒ.generatorCLM + (ε : ℂ) • traceSuperCLM S

private theorem star_genEps (ℒ : Lindbladian S) (ε : ℝ) (Y : S.space →L[ℂ] S.space) :
    star (genEps ℒ ε Y) = genEps ℒ ε (star Y) := by
  simp only [genEps, add_apply, smul_apply, star_add, star_smul, Complex.star_def,
    Complex.conj_ofReal, generatorCLM_apply, ℒ.star_generator, star_traceSuperCLM]

private theorem isPositive_apply_eq_zero_of_re_inner_le_zero
    {A : S.space →L[ℂ] S.space} (hA : A.IsPositive)
    {v : S.space} (hv : RCLike.re ⟪v, A v⟫_ℂ ≤ 0) : A v = 0 := by
  let w : S.space := A v
  have hre : ∀ u : S.space, 0 ≤ RCLike.re ⟪u, A u⟫_ℂ := fun u => by
    rw [inner_re_symm]
    exact ContinuousLinearMap.reApplyInnerSelf_apply A u ▸ hA.2 u
  have hv0 : RCLike.re ⟪v, A v⟫_ℂ = 0 := le_antisymm hv (hre v)
  let b : ℝ := RCLike.re ⟪w, A w⟫_ℂ
  let c : ℝ := -(‖w‖ ^ 2) / (b + 1)
  have hq : 0 ≤ RCLike.re ⟪v + (c : ℂ) • w, A (v + (c : ℂ) • w)⟫_ℂ := hre _
  have hvw : RCLike.re ⟪v, A w⟫_ℂ = ‖w‖ ^ 2 := by
    have hadj : ⟪v, A w⟫_ℂ = ⟪w, w⟫_ℂ := by
      calc ⟪v, A w⟫_ℂ = ⟪ContinuousLinearMap.adjoint A v, w⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left A w v).symm
        _ = ⟪A v, w⟫_ℂ := by rw [hA.isSelfAdjoint.adjoint_eq]
        _ = ⟪w, w⟫_ℂ := rfl
    rw [hadj, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hwv : RCLike.re ⟪w, A v⟫_ℂ = ‖w‖ ^ 2 := by
    change RCLike.re ⟪w, w⟫_ℂ = ‖w‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hexp : RCLike.re ⟪v + (c : ℂ) • w, A (v + (c : ℂ) • w)⟫_ℂ =
      2 * c * ‖w‖ ^ 2 + c ^ 2 * b := by
    simp only [map_add, ContinuousLinearMap.map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.add_re, Complex.re_ofReal_mul]
    simp only [RCLike.re_to_complex] at hv0 hvw hwv
    rw [hv0, hvw, hwv]
    dsimp [b]
    ring
  rw [hexp] at hq
  have hb0 : 0 ≤ b := hre w
  have hb1 : 0 < b + 1 := by linarith
  have hb2 : 0 < b + 2 := by linarith
  have hval : 2 * c * ‖w‖ ^ 2 + c ^ 2 * b = -((‖w‖ ^ 2) ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    dsimp [c]
    field_simp [hb1.ne']
    ring
  rw [hval] at hq
  have hden : 0 < (b + 1) ^ 2 := sq_pos_of_pos hb1
  have hnum : (‖w‖ ^ 2) ^ 2 * (b + 2) ≤ 0 := by
    have := mul_nonneg hq hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at this
    linarith
  have hsq : (‖w‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
  have hw_norm_sq : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm_sq)

private theorem generator_re_inner_nonneg_of_apply_eq_zero
    (ℒ : Lindbladian S) {Z : S.space →L[ℂ] S.space} (hZ : Z.IsPositive)
    {v : S.space} (hvZ : Z v = 0) :
    0 ≤ RCLike.re ⟪v, (ℒ.generator Z) v⟫_ℂ := by
  have hZv_left : ∀ y : S.space, ⟪v, Z y⟫_ℂ = 0 := fun y => by
    calc ⟪v, Z y⟫_ℂ = ⟪ContinuousLinearMap.adjoint Z v, y⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left Z y v).symm
      _ = ⟪Z v, y⟫_ℂ := by rw [hZ.isSelfAdjoint.adjoint_eq]
      _ = ⟪0, y⟫_ℂ := by rw [hvZ]
      _ = 0 := inner_zero_left y
  have hham : ⟪v, ((-I) • (ℒ.H.op * Z - Z * ℒ.H.op)) v⟫_ℂ = 0 := by
    simp only [smul_apply, sub_apply, mul_apply_eq_comp, inner_smul_right, inner_sub_right,
      hvZ, ContinuousLinearMap.map_zero, inner_zero_right, hZv_left, sub_self, mul_zero]
  have hdiss : ∀ k : Fin ℒ.nJ,
      RCLike.re ⟪v, ((ℒ.jump k * Z * star (ℒ.jump k) -
        (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * Z + Z * (star (ℒ.jump k) * ℒ.jump k))) v)⟫_ℂ =
      RCLike.re ⟪(star (ℒ.jump k)) v, Z ((star (ℒ.jump k)) v)⟫_ℂ := by
    intro k
    have h1 : ⟪v, (ℒ.jump k * Z * star (ℒ.jump k)) v⟫_ℂ =
        ⟪(star (ℒ.jump k)) v, Z ((star (ℒ.jump k)) v)⟫_ℂ := by
      simp only [mul_apply_eq_comp]
      calc ⟪v, (ℒ.jump k) (Z ((star (ℒ.jump k)) v))⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (ℒ.jump k) v, Z ((star (ℒ.jump k)) v)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left (ℒ.jump k) _ _).symm
        _ = ⟪(star (ℒ.jump k)) v, Z ((star (ℒ.jump k)) v)⟫_ℂ := rfl
    have h2 : ⟪v, ((star (ℒ.jump k) * ℒ.jump k * Z + Z * (star (ℒ.jump k) * ℒ.jump k)) v)⟫_ℂ = 0 := by
      simp only [add_apply, mul_apply_eq_comp, inner_add_right, hvZ, ContinuousLinearMap.map_zero,
        inner_zero_right, hZv_left, add_zero]
    simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right, h1, h2, mul_zero,
      sub_zero]
  change 0 ≤ RCLike.re ⟪v, (((-I) • (ℒ.H.op * Z - Z * ℒ.H.op) +
    ∑ k : Fin ℒ.nJ, (ℒ.jump k * Z * star (ℒ.jump k) -
      (1 / 2 : ℂ) • (star (ℒ.jump k) * ℒ.jump k * Z + Z * (star (ℒ.jump k) * ℒ.jump k)))) v)⟫_ℂ
  simp only [add_apply, sum_apply, inner_add_right, inner_sum, map_sum, hham, zero_add]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [hdiss k, inner_re_symm]
  exact ContinuousLinearMap.reApplyInnerSelf_apply Z ((star (ℒ.jump k)) v) ▸ hZ.2 _

private theorem trace_pos_of_isPositive_add_eps
    [Nontrivial S.space] {X : S.space →L[ℂ] S.space} (hX : X.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    0 < RCLike.re (LinearMap.trace ℂ S.space ((X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space) :
      S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)) := by
  have hXtr : 0 ≤ RCLike.re (LinearMap.trace ℂ S.space (X : S.space →ₗ[ℂ] S.space)) := by
    rw [← ContinuousLinearMap.traceNorm_eq_re_trace_of_isPositive hX]
    exact ContinuousLinearMap.traceNorm_nonneg X
  have hid : RCLike.re (LinearMap.trace ℂ S.space
      (((ε : ℂ) • (1 : S.space →L[ℂ] S.space) : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)) =
      ε * (Module.finrank ℂ S.space : ℝ) := by
    change RCLike.re (LinearMap.trace ℂ S.space ((ε : ℂ) • (LinearMap.id : S.space →ₗ[ℂ] S.space))) = _
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
    simp
  have hdim : (0 : ℝ) < (Module.finrank ℂ S.space : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  rw [ContinuousLinearMap.toLinearMap_add, map_add, map_add, hid]
  linarith [mul_pos hε hdim]

private theorem trace_genEps (ℒ : Lindbladian S) (ε : ℝ) (Y : S.space →L[ℂ] S.space) :
    LinearMap.trace ℂ S.space ((genEps ℒ ε Y : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) =
      ((ε : ℂ) * (Module.finrank ℂ S.space : ℂ)) *
        LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space) := by
  change LinearMap.trace ℂ S.space
      (((ℒ.generator Y : S.space →L[ℂ] S.space) +
        (ε : ℂ) • (LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space) •
          (1 : S.space →L[ℂ] S.space)) : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) = _
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, map_add, ℒ.trace_generator, zero_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change (ε : ℂ) * (LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space) *
      LinearMap.trace ℂ S.space (LinearMap.id : S.space →ₗ[ℂ] S.space)) = _
  rw [LinearMap.trace_id]
  ring

private theorem trace_genEps_exp_pos
    [Nontrivial S.space] (ℒ : Lindbladian S) {X : S.space →L[ℂ] S.space} (hX : X.IsPositive)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < RCLike.re (LinearMap.trace ℂ S.space
      ((expSuper ((s : ℂ) • genEps ℒ ε) (X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space)) :
        S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)) := by
  let d : ℝ := (Module.finrank ℂ S.space : ℝ)
  let trCLM : (S.space →L[ℂ] S.space) →L[ℂ] ℂ :=
    ⟨{ toFun := fun Y => LinearMap.trace ℂ S.space (Y : S.space →ₗ[ℂ] S.space)
       map_add' := fun A B => map_add _ _ _
       map_smul' := fun c A => map_smul _ _ _ },
     LinearMap.continuous_of_finiteDimensional _⟩
  let f : ℝ → ℂ := fun u => trCLM (expSuper ((u : ℂ) • genEps ℒ ε) (X + (ε : ℂ) • 1))
  have hf_deriv : ∀ u : ℝ, HasDerivAt f ((ε * d : ℂ) * f u) u := by
    intro u
    have hZ := hasDerivAt_expSuper_apply (genEps ℒ ε) (X + (ε : ℂ) • 1) u
    have hC := ((trCLM.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt u hZ
    refine hC.congr_deriv ?_
    change trCLM (genEps ℒ ε (expSuper ((u : ℂ) • genEps ℒ ε) (X + (ε : ℂ) • 1))) = _
    exact trace_genEps ℒ ε _
  let g : ℝ → ℂ := fun u => Complex.exp (-((ε * d : ℝ) : ℂ) * (u : ℂ)) * f u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hlin : HasDerivAt (fun r : ℝ => -((ε * d : ℝ) : ℂ) * (r : ℂ))
        (-((ε * d : ℝ) : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-((ε * d : ℝ) : ℂ))
    have hexp := (Complex.hasDerivAt_exp _).comp u hlin
    refine (hexp.mul (hf_deriv u)).congr_deriv ?_
    simp only [Function.comp_apply, Complex.ofReal_mul]
    ring
  have hg_const := is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
    (fun u => (hg_deriv u).deriv) s 0
  have hf_eq : f s = Complex.exp (((ε * d : ℝ) : ℂ) * (s : ℂ)) * f 0 := by
    have h0 : g 0 = f 0 := by simp [g]
    have hs : g s = Complex.exp (-((ε * d : ℝ) : ℂ) * (s : ℂ)) * f s := rfl
    rw [hs, h0] at hg_const
    calc f s = Complex.exp (((ε * d : ℝ) : ℂ) * (s : ℂ)) *
          (Complex.exp (-((ε * d : ℝ) : ℂ) * (s : ℂ)) * f s) := by
            rw [← mul_assoc, ← Complex.exp_add]
            simp
      _ = Complex.exp (((ε * d : ℝ) : ℂ) * (s : ℂ)) * f 0 := by rw [hg_const]
  have hf_re : RCLike.re (f s) = Real.exp (ε * d * s) * RCLike.re (f 0) := by
    rw [hf_eq, show ((ε * d : ℝ) : ℂ) * (s : ℂ) = ((ε * d * s : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  have hf0 : f 0 = LinearMap.trace ℂ S.space
      ((X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space) : S.space →L[ℂ] S.space) :
        S.space →ₗ[ℂ] S.space) := by
    dsimp only [f, trCLM]
    have h0 : ((0 : ℝ) : ℂ) • genEps ℒ ε = 0 := by ext Y; simp
    rw [h0, expSuper_zero, one_apply_eq_self]
    rfl
  change 0 < RCLike.re (f s)
  rw [hf_re, hf0]
  exact mul_pos (Real.exp_pos _) (trace_pos_of_isPositive_add_eps hX hε)

private theorem semigroup_eps_isPositive
    [Nontrivial S.space] (ℒ : Lindbladian S) {X : S.space →L[ℂ] S.space} (hX : X.IsPositive)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    (expSuper ((t : ℂ) • genEps ℒ ε) (X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space))).IsPositive := by
  let Xε : S.space →L[ℂ] S.space := X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space)
  let Z : ℝ → (S.space →L[ℂ] S.space) := fun s => expSuper ((s : ℂ) • genEps ℒ ε) Xε
  have hε1 : ((ε : ℂ) • (1 : S.space →L[ℂ] S.space)).IsPositive :=
    ContinuousLinearMap.isPositive_one.smul_of_nonneg (Complex.zero_le_real.mpr hε.le)
  have hXε_pos : Xε.IsPositive := hX.add hε1
  have hZ_sa : ∀ s : ℝ, IsSelfAdjoint (Z s) := fun s => by
    rw [IsSelfAdjoint, star_expSuper_of_commute (genEps ℒ ε) (star_genEps ℒ ε) Xε s,
      hXε_pos.isSelfAdjoint.star_eq]
  have hZ0 : Z 0 = Xε := by
    dsimp only [Z]
    have h0 : ((0 : ℝ) : ℂ) • genEps ℒ ε = 0 := by ext Y; simp
    rw [h0, expSuper_zero, one_apply_eq_self]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · change (Z 0).IsPositive
    rw [hZ0]
    exact hXε_pos
  · by_contra hnot
    have hnot_re : ∃ v₁ : S.space, ¬ (0 ≤ RCLike.re ⟪v₁, Z t v₁⟫_ℂ) := by
      by_contra hall
      push Not at hall
      exact hnot ((ContinuousLinearMap.isPositive_def').mpr ⟨hZ_sa t, fun v => by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
        exact hall v⟩)
    obtain ⟨v₁, hv₁⟩ := hnot_re
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      rw [h0, ContinuousLinearMap.map_zero, inner_zero_left] at hv₁
      exact hv₁ (by simp)
    let v₁' : S.space := (‖v₁‖⁻¹ : ℝ) • v₁
    have hv₁'_sphere : v₁' ∈ Metric.sphere (0 : S.space) 1 := by
      simp [v₁', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁_ne)]
    have hv₁'_neg : RCLike.re ⟪v₁', Z t v₁'⟫_ℂ ≤ 0 := by
      have hlt : RCLike.re ⟪v₁, Z t v₁⟫_ℂ < 0 := lt_of_not_ge hv₁
      have hscale : RCLike.re ⟪v₁', Z t v₁'⟫_ℂ = (‖v₁‖⁻¹) ^ 2 * RCLike.re ⟪v₁, Z t v₁⟫_ℂ := by
        dsimp [v₁']
        simp only [← Complex.coe_smul, ContinuousLinearMap.map_smul, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul]
        ring
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlt.le
    have hZ_cont : Continuous Z :=
      (expSuper_continuous.comp ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)).clm_apply
        continuous_const
    let evalFun : ℝ × S.space → ℝ := fun p => RCLike.re ⟪p.2, Z p.1 p.2⟫_ℂ
    have heval_cont : Continuous evalFun :=
      Complex.continuous_re.comp <| Continuous.inner continuous_snd <|
        (hZ_cont.comp continuous_fst).clm_apply continuous_snd
    let K : Set (ℝ × S.space) :=
      {p ∈ Set.Icc (0 : ℝ) t ×ˢ Metric.sphere (0 : S.space) 1 | evalFun p ≤ 0}
    have hK_compact : IsCompact K := by
      have hbox : IsCompact (Set.Icc (0 : ℝ) t ×ˢ Metric.sphere (0 : S.space) 1) :=
        isCompact_Icc.prod (isCompact_sphere 0 1)
      exact hbox.of_isClosed_subset
        ((isClosed_Icc.prod Metric.isClosed_sphere).inter (isClosed_le heval_cont continuous_const))
        (fun _ hp => hp.1)
    let S₀ : Set ℝ := Prod.fst '' K
    have hS₀_compact : IsCompact S₀ := hK_compact.image continuous_fst
    have hS₀_nonempty : S₀.Nonempty := ⟨t, (t, v₁'), ⟨⟨Set.right_mem_Icc.mpr ht_pos.le, hv₁'_sphere⟩, hv₁'_neg⟩, rfl⟩
    let t₀ : ℝ := sInf S₀
    have ht₀_mem : t₀ ∈ S₀ :=
      hS₀_compact.isClosed.csInf_mem hS₀_nonempty hS₀_compact.bddBelow
    obtain ⟨p₀, hp₀K, hp₀_fst⟩ := ht₀_mem
    let v₀ : S.space := p₀.2
    have ht₀_le : t₀ ≤ t := by
      have h := hp₀K.1.1
      rw [hp₀_fst] at h
      exact h.2
    have ht₀_ge : 0 ≤ t₀ := by
      have h := hp₀K.1.1
      rw [hp₀_fst] at h
      exact h.1
    have hv₀_sphere : v₀ ∈ Metric.sphere (0 : S.space) 1 := hp₀K.1.2
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_sphere
    have hv₀_le : RCLike.re ⟪v₀, Z t₀ v₀⟫_ℂ ≤ 0 := by
      simpa [evalFun, hp₀_fst, v₀] using hp₀K.2
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_ge (Ne.symm fun h0 => ?_)
      have hpos0 : 0 < RCLike.re ⟪v₀, Z 0 v₀⟫_ℂ := by
        rw [hZ0]
        change 0 < RCLike.re ⟪v₀, (X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space)) v₀⟫_ℂ
        simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv₀_norm]
        have hXv : 0 ≤ (⟪v₀, X v₀⟫_ℂ).re := by
          change 0 ≤ RCLike.re ⟪v₀, X v₀⟫_ℂ
          rw [inner_re_symm]
          exact ContinuousLinearMap.reApplyInnerSelf_apply X v₀ ▸ hX.2 v₀
        change 0 < (⟪v₀, X v₀⟫_ℂ).re + (RCLike.re ((ε : ℂ) * ((1 : ℝ) : ℂ) ^ 2))
        simp only [Complex.ofReal_one, one_pow, mul_one, RCLike.re_to_complex, Complex.ofReal_re]
        linarith
      rw [h0] at hv₀_le
      linarith
    have hpos_before : ∀ s ∈ Set.Ico (0 : ℝ) t₀, (Z s).IsPositive := by
      intro s hs
      refine (ContinuousLinearMap.isPositive_def').mpr ⟨hZ_sa s, fun w => ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
      by_cases hw : w = 0
      · simp [hw]
      · by_contra hneg
        have hw_lt : RCLike.re ⟪w, Z s w⟫_ℂ < 0 := lt_of_not_ge hneg
        let w' : S.space := (‖w‖⁻¹ : ℝ) • w
        have hw'_sphere : w' ∈ Metric.sphere (0 : S.space) 1 := by
          simp [w', norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
        have hw'_le : RCLike.re ⟪w', Z s w'⟫_ℂ ≤ 0 := by
          have hscale : RCLike.re ⟪w', Z s w'⟫_ℂ = (‖w‖⁻¹) ^ 2 * RCLike.re ⟪w, Z s w⟫_ℂ := by
            dsimp [w']
            simp only [← Complex.coe_smul, ContinuousLinearMap.map_smul, inner_smul_left,
              inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul]
            ring
          rw [hscale]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw_lt.le
        have hs_mem : s ∈ S₀ :=
          ⟨(s, w'), ⟨⟨⟨hs.1, hs.2.le.trans ht₀_le⟩, hw'_sphere⟩, hw'_le⟩, rfl⟩
        have hle := csInf_le hS₀_compact.bddBelow hs_mem
        exact (not_le_of_gt hs.2) hle
    have hZ_t₀_pos : (Z t₀).IsPositive := by
      let seq : ℕ → ℝ := fun k => max 0 (t₀ - 1 / ((k : ℝ) + 1))
      have hseq_mem : ∀ k : ℕ, Z (seq k) ∈ {T : S.space →L[ℂ] S.space | T.IsPositive} := fun k => by
        apply hpos_before
        constructor
        · exact le_max_left _ _
        · exact max_lt ht₀_pos (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 t₀) := by
        have hsub : Filter.Tendsto (fun k : ℕ => t₀ - 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 (t₀ - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at hsub
        simpa [seq, max_eq_right ht₀_pos.le] using
          (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      exact ContinuousLinearMap.isClosed_setOf_isPositive.mem_of_tendsto
        (hZ_cont.continuousAt.tendsto.comp hseq_tendsto)
        (Filter.Eventually.of_forall hseq_mem)
    have hZv₀ : Z t₀ v₀ = 0 := isPositive_apply_eq_zero_of_re_inner_le_zero hZ_t₀_pos hv₀_le
    have hv₀_zero : RCLike.re ⟪v₀, Z t₀ v₀⟫_ℂ = 0 := by rw [hZv₀, inner_zero_right, map_zero]
    let g : ℝ → ℝ := fun s => RCLike.re ⟪v₀, Z s v₀⟫_ℂ
    have hg_deriv : HasDerivAt g (RCLike.re ⟪v₀, (genEps ℒ ε (Z t₀)) v₀⟫_ℂ) t₀ := by
      let innerLin : (S.space →L[ℂ] S.space) →L[ℂ] ℂ :=
        ⟨{ toFun := fun A => ⟪v₀, A v₀⟫_ℂ
           map_add' := fun A B => by simp [inner_add_right]
           map_smul' := fun c A => by simp [inner_smul_right] },
         LinearMap.continuous_of_finiteDimensional _⟩
      have hC := ((innerLin.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t₀
        (hasDerivAt_expSuper_apply (genEps ℒ ε) Xε t₀)
      exact (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t₀ hC
    have hslope_le : RCLike.re ⟪v₀, (genEps ℒ ε (Z t₀)) v₀⟫_ℂ ≤ 0 := by
      have htend := hg_deriv.tendsto_slope_zero_left
      have hev : ∀ᶠ u in 𝓝[<] (0 : ℝ), u⁻¹ • (g (t₀ + u) - g t₀) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht₀_pos)] with u hu
        have hu_mem : t₀ + u ∈ Set.Ico 0 t₀ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hpos_u : 0 ≤ g (t₀ + u) := by
          change 0 ≤ RCLike.re ⟪v₀, Z (t₀ + u) v₀⟫_ℂ
          rw [inner_re_symm]
          exact ContinuousLinearMap.reApplyInnerSelf_apply (Z (t₀ + u)) v₀ ▸
            (hpos_before (t₀ + u) hu_mem).2 v₀
        rw [smul_eq_mul]
        have hgt : g (t₀ + u) - g t₀ ≥ 0 := by
          change RCLike.re ⟪v₀, Z (t₀ + u) v₀⟫_ℂ - RCLike.re ⟪v₀, Z t₀ v₀⟫_ℂ ≥ 0
          rw [hv₀_zero, sub_zero]
          exact hpos_u
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.2.le) hgt
      exact le_of_tendsto htend hev
    have hslope_pos : 0 < RCLike.re ⟪v₀, (genEps ℒ ε (Z t₀)) v₀⟫_ℂ := by
      have hL := generator_re_inner_nonneg_of_apply_eq_zero ℒ hZ_t₀_pos hZv₀
      have htr := trace_genEps_exp_pos ℒ hX hε t₀
      have htr_eq : RCLike.re ⟪v₀, ((ε : ℂ) • traceSuperCLM S (Z t₀)) v₀⟫_ℂ =
          ε * RCLike.re (LinearMap.trace ℂ S.space ((Z t₀ : S.space →L[ℂ] S.space) :
            S.space →ₗ[ℂ] S.space)) := by
        change RCLike.re ⟪v₀, ((ε : ℂ) • (LinearMap.trace ℂ S.space ((Z t₀ : S.space →L[ℂ] S.space) :
            S.space →ₗ[ℂ] S.space) • (1 : S.space →L[ℂ] S.space))) v₀⟫_ℂ = _
        rw [smul_apply, smul_apply, one_apply_eq_self, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv₀_norm]
        simp
      change 0 < RCLike.re ⟪v₀, (ℒ.generator (Z t₀) + (ε : ℂ) • traceSuperCLM S (Z t₀)) v₀⟫_ℂ
      simp only [add_apply, inner_add_right, map_add, htr_eq]
      have := mul_pos hε htr
      linarith
    linarith

/-- **Forward-time positivity preservation** for an arbitrary GKSL semigroup: if `X.IsPositive`
and `0 ≤ t`, then `(ℒ.semigroup t X).IsPositive`. -/
theorem semigroup_isPositive (ℒ : Lindbladian S) {X : S.space →L[ℂ] S.space}
    (hX : X.IsPositive) {t : ℝ} (ht : 0 ≤ t) : (ℒ.semigroup t X).IsPositive := by
  by_cases hsub : Subsingleton S.space
  · have hzero : ℒ.semigroup t X = 0 :=
      ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
    rw [hzero]
    exact ContinuousLinearMap.isPositive_zero
  · have : Nontrivial S.space := not_subsingleton_iff_nontrivial.mp hsub
    let approxFn : ℝ → (S.space →L[ℂ] S.space) := fun ε =>
      expSuper ((t : ℂ) • genEps ℒ ε) (X + (ε : ℂ) • (1 : S.space →L[ℂ] S.space))
    have hmem : ∀ k : ℕ, approxFn (1 / ((k : ℝ) + 1)) ∈
        {T : S.space →L[ℂ] S.space | T.IsPositive} := fun k =>
      semigroup_eps_isPositive ℒ hX (by positivity) ht
    have hgen_cont : Continuous (fun ε : ℝ => genEps ℒ ε) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hB_cont : Continuous (fun ε : ℝ => expSuper ((t : ℂ) • genEps ℒ ε)) :=
      expSuper_continuous.comp ((continuous_const : Continuous fun _ : ℝ => (t : ℂ)).smul hgen_cont)
    have hcont : Continuous (fun ε : ℝ =>
        expSuper ((t : ℂ) • genEps ℒ ε) X +
          (ε : ℂ) • expSuper ((t : ℂ) • genEps ℒ ε) (1 : S.space →L[ℂ] S.space)) :=
      (hB_cont.clm_apply continuous_const).add
        (Complex.continuous_ofReal.smul (hB_cont.clm_apply continuous_const))
    have hsplit : approxFn = fun ε : ℝ =>
        expSuper ((t : ℂ) • genEps ℒ ε) X +
          (ε : ℂ) • expSuper ((t : ℂ) • genEps ℒ ε) (1 : S.space →L[ℂ] S.space) := by
      funext ε
      simp [approxFn]
    have h0 : approxFn 0 = ℒ.semigroup t X := by
      have hgen0 : genEps ℒ 0 = ℒ.generatorCLM := by
        ext Y
        simp [genEps]
      dsimp [approxFn, semigroup]
      rw [hgen0]
      simp
    have htend : Filter.Tendsto (fun k : ℕ => approxFn (1 / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 (ℒ.semigroup t X)) := by
      rw [← h0, hsplit]
      exact hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact ContinuousLinearMap.isClosed_setOf_isPositive.mem_of_tendsto
      htend (Filter.Eventually.of_forall hmem)

/-- Forward-time (`t ≥ 0`) **evolved quantum state** `ℒ.evolveState ht ρ` under an arbitrary
GKSL dynamical semigroup `exp(t ℒ)`. -/
def evolveState (ℒ : Lindbladian S) {t : ℝ} (ht : 0 ≤ t) (ρ : State S) : State S where
  op := ℒ.semigroup t ρ.op
  isDensity := ⟨ℒ.semigroup_isPositive ρ.isDensity.isPositive ht, by
    rw [ℒ.trace_semigroup ρ.op t, ρ.isDensity.trace_eq_one]⟩

@[simp]
theorem evolveState_op (ℒ : Lindbladian S) {t : ℝ} (ht : 0 ≤ t) (ρ : State S) :
    (ℒ.evolveState ht ρ).op = ℒ.semigroup t ρ.op := rfl

/-- **GKSL trace-distance contraction (data processing / contractivity)**: for arbitrary states
`ρ σ : State S` and `t ≥ 0`, `D(exp(t ℒ) ρ, exp(t ℒ) σ) ≤ D(ρ, σ)`. -/
theorem traceDistance_evolveState_le (ℒ : Lindbladian S) {t : ℝ} (ht : 0 ≤ t)
    (ρ σ : State S) :
    (ℒ.evolveState ht ρ).traceDistance (ℒ.evolveState ht σ) ≤ ρ.traceDistance σ := by
  rw [State.traceDistance_eq, State.traceDistance_eq, evolveState_op, evolveState_op, ← map_sub]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hsa : IsSelfAdjoint (ρ.op - σ.op) :=
    ρ.isDensity.isPositive.isSelfAdjoint.sub σ.isDensity.isPositive.isSelfAdjoint
  exact ContinuousLinearMap.traceNorm_map_le_of_isPositive_of_trace_eq (ℒ.semigroup t).toLinearMap
    (fun A hA => ℒ.semigroup_isPositive hA ht) (fun A => ℒ.trace_semigroup A t) hsa

/-- **Algebraic open-system Ehrenfest / adjoint Heisenberg identity**:
for every linear operator `X` and all real times `t : ℝ`,
`d/dt Re tr(exp(t ℒ)(X) A) = Re tr(exp(t ℒ)(X) ℒ†(A))`. See `open_ehrenfest_of_state` for
forward-time (`t ≥ 0`) normalized quantum state evolution. -/
theorem open_ehrenfest (ℒ : Lindbladian S) (X : S.space →L[ℂ] S.space) (A : Observable S) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => (LinearMap.trace ℂ S.space (((ℒ.semigroup s X) * A.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)).re)
      (LinearMap.trace ℂ S.space (((ℒ.semigroup t X) * (ℒ.dualObs A).op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)).re t := by
  let expLin : (S.space →L[ℂ] S.space) →ₗ[ℂ] ℂ :=
    { toFun := fun Z => LinearMap.trace ℂ S.space ((Z * A.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)
      map_add' := fun U V => by
        change LinearMap.trace ℂ S.space (((U + V) * A.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) = _
        simp only [add_mul, ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c U => by
        change LinearMap.trace ℂ S.space (((c • U) * A.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) = _
        simp only [smul_mul_assoc, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]; rfl }
  let expCLM : (S.space →L[ℂ] S.space) →L[ℂ] ℂ := ⟨expLin, LinearMap.continuous_of_finiteDimensional expLin⟩
  have hC := ((expCLM.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t (ℒ.hasDerivAt_semigroup X t)
  have hR := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t hC
  have hdual : expCLM (ℒ.generator (ℒ.semigroup t X)) =
      LinearMap.trace ℂ S.space (((ℒ.semigroup t X) * (ℒ.dualObs A).op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) :=
    ℒ.trace_dualGenerator_eq (ℒ.semigroup t X) A.op
  have hR' : HasDerivAt (fun s => (expCLM (ℒ.semigroup s X)).re)
      (expCLM (ℒ.generator (ℒ.semigroup t X))).re t := hR
  rw [hdual] at hR'
  exact hR'

/-- Forward-time (`t ≥ 0`) **open-system Ehrenfest theorem** along a normalized physical quantum
state `ρ`, whose derivative equals the expectation value in the evolved physical state
`ℒ.evolveState ht ρ`. -/
theorem open_ehrenfest_of_state (ℒ : Lindbladian S) (ρ : State S) (A : Observable S)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s : ℝ => (LinearMap.trace ℂ S.space (((ℒ.semigroup s ρ.op) * A.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)).re)
      ((ℒ.evolveState ht ρ).expectation (ℒ.dualObs A)) t := by
  simpa [State.expectation, evolveState_op, ContinuousLinearMap.mul_def] using
    ℒ.open_ehrenfest ρ.op A t

/-! ## Closed-system limit and Qubit Amplitude-Damping Bridge -/

/-- Closed-system Hamiltonian dynamics embedded as a noiseless `Lindbladian` (`nJ = 0`). -/
def ofHamiltonian (H : Observable S) : Lindbladian S where
  H := H
  nJ := 0
  jump := Fin.elim0

/-- In the closed-system limit (`nJ = 0`), `ℒ†(A)` reduces identically to `H.icomm A = i[H, A]`. -/
theorem ofHamiltonian_dualObs (H A : Observable S) :
    (ofHamiltonian H).dualObs A = H.icomm A := by
  have hop : ((ofHamiltonian H).dualObs A).op = (H.icomm A).op := by
    simp [dualObs, dualGenerator, ofHamiltonian, Observable.icomm]
    erw [Fin.sum_univ_zero]
    rw [sub_self]
  cases h1 : (ofHamiltonian H).dualObs A
  cases h2 : H.icomm A
  simp only [h1, h2] at hop
  subst hop
  rfl

/-- The single-qubit amplitude damping Lindbladian with non-negative decay rate `γ ≥ 0`:
Hamiltonian `H = 0` and single jump operator `L₀ = √γ |0⟩⟨1| = √γ σ₋`. -/
def qubitAD (γ : ℝ) (_hγ : 0 ≤ γ) : Lindbladian qubit where
  H := ⟨0, by simp⟩
  nJ := 1
  jump _ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, (Real.sqrt γ : ℂ); 0, 0]

/-- Closed-form analytical solution of the qubit amplitude-damping master equation at rate `γ`
and time `t`. -/
def dampedRho (γ t : ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ρ₀ 0 0 + (1 - (Real.exp (-(γ * t)) : ℂ)) * ρ₀ 1 1,
     (Real.exp (-(γ * t) / 2) : ℂ) * ρ₀ 0 1;
     (Real.exp (-(γ * t) / 2) : ℂ) * ρ₀ 1 0,
     (Real.exp (-(γ * t)) : ℂ) * ρ₀ 1 1]

/-- For `0 ≤ γ` and `0 ≤ t`, `dampedRho γ t ρ₀` agrees identically with Wilde's Kraus map
`adMat (1 - exp(-(γ * t))) ρ₀`. -/
theorem dampedRho_eq_adMat {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    dampedRho γ t ρ₀ = Wilde.Applications.QOptics.adMat (1 - Real.exp (-(γ * t))) ρ₀ := by
  have harg : -(γ * t) ≤ 0 := neg_nonpos.mpr (mul_nonneg hγ ht)
  have hexp_le : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr harg
  have hg_nonneg : 0 ≤ 1 - Real.exp (-(γ * t)) := sub_nonneg.mpr hexp_le
  have h1m : 1 - (1 - Real.exp (-(γ * t))) = Real.exp (-(γ * t)) := by ring
  have hsqrt_p : Real.sqrt (1 - Real.exp (-(γ * t))) * Real.sqrt (1 - Real.exp (-(γ * t))) =
      1 - Real.exp (-(γ * t)) := Real.mul_self_sqrt hg_nonneg
  have hsqrt_e : Real.sqrt (Real.exp (-(γ * t))) = Real.exp (-(γ * t) / 2) := by
    rw [← Real.sqrt_sq (Real.exp_nonneg (-(γ * t) / 2)), sq, ← Real.exp_add]
    ring_nf
  have hp_sq : (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ) *
      (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ) = ((1 - Real.exp (-(γ * t)) : ℝ) : ℂ) := by
    exact_mod_cast hsqrt_p
  set a := ρ₀ 0 0
  set b := ρ₀ 0 1
  set c := ρ₀ 1 0
  set d := ρ₀ 1 1
  have hρ : ρ₀ = !![a, b; c, d] := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  rw [hρ]
  have hp2 : (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ) *
      (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ) =
      1 - Complex.exp (-((γ : ℂ) * (t : ℂ))) := by
    simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp] using hp_sq
  have hconj_e : (starRingEnd ℂ) (Complex.exp (-((γ : ℂ) * (t : ℂ)) / 2)) =
      Complex.exp (-((γ : ℂ) * (t : ℂ)) / 2) := by
    rw [← Complex.exp_conj]
    exact congrArg Complex.exp (by simp [Complex.conj_ofReal, map_ofNat])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dampedRho, Wilde.Applications.QOptics.adMat,
      Wilde.Applications.QOptics.adK0, Wilde.Applications.QOptics.adK1,
      h1m, hsqrt_e, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · linear_combination -d * hp2
  · rw [hconj_e]; ring
  · have hexp_half : Complex.exp (-((γ : ℂ) * (t : ℂ)) / 2) *
        Complex.exp (-((γ : ℂ) * (t : ℂ)) / 2) =
        Complex.exp (-((γ : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_add]
      exact congrArg Complex.exp (by ring)
    rw [hconj_e]
    linear_combination -d * hexp_half

/-- Explicit matrix entries of `(qubitAD γ hγ).generator (toEuclideanCLM ρ)` for `0 ≤ γ`. -/
theorem qubitAD_generator_matrix {γ : ℝ} (hγ : 0 ≤ γ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitAD γ hγ).generator (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
        !![(γ : ℂ) * ρ 1 1, -((γ : ℂ) / 2) * ρ 0 1;
           -((γ : ℂ) / 2) * ρ 1 0, -(γ : ℂ) * ρ 1 1] := by
  have hsqrt_sq : (Real.sqrt γ : ℂ) ^ 2 = (γ : ℂ) := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt hγ
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt γ : ℂ); 0, 0]
  have hstar : star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) Lᴴ :=
    (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) L).symm
  change (-I) • ((0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ * 0) +
    ∑ _k : Fin 1, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ *
      star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L) -
      (1 / 2 : ℂ) • (star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ *
          (star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L) *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) L))) = _
  rw [zero_mul, mul_zero, sub_zero, smul_zero, zero_add, Fin.sum_univ_one, hstar]
  simp only [← map_mul, ← map_add, ← map_sub, ← map_smul]
  have hLL : Lᴴ * L = !![0, 0; 0, (γ : ℂ)] := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← sq, hsqrt_sq]
  set a := ρ 0 0
  set b := ρ 0 1
  set c := ρ 1 0
  set d := ρ 1 1
  have hρ : ρ = !![a, b; c, d] := by
    ext r s; fin_cases r <;> fin_cases s <;> rfl
  rw [hLL, hρ]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · linear_combination d * hsqrt_sq
  · ring
  · ring
  · ring

/-- **Qubit Amplitude-Damping GKSL Solution Theorem**:
for `0 ≤ γ` and `0 ≤ t`, `(qubitAD γ hγ).semigroup t (toEuclideanCLM ρ₀)` equals
`toEuclideanCLM (adMat (1 - exp (-(γ * t))) ρ₀)`. -/
theorem qubitAD_semigroup_eq_adMat {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitAD γ hγ).semigroup t (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
        (Wilde.Applications.QOptics.adMat (1 - Real.exp (-(γ * t))) ρ₀) := by
  rw [← dampedRho_eq_adMat hγ ht ρ₀]
  let E00 : qubit.space →L[ℂ] qubit.space :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![1, 0; 0, 0]
  let E01 : qubit.space →L[ℂ] qubit.space :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 1; 0, 0]
  let E10 : qubit.space →L[ℂ] qubit.space :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 1, 0]
  let E11 : qubit.space →L[ℂ] qubit.space :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]
  have hbasis : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) M =
        M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
    intro M
    have hM : M = M 0 0 • !![(1 : ℂ), 0; 0, 0] + M 0 1 • !![0, 1; 0, 0] +
        M 1 0 • !![0, 0; 1, 0] + M 1 1 • !![0, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    conv_lhs => rw [hM]
    simp only [map_add, map_smul, E00, E01, E10, E11]
    rfl
  let y : ℝ → (qubit.space →L[ℂ] qubit.space) := fun s =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (dampedRho γ s ρ₀)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y ((qubitAD γ hγ).generator (y s)) s := by
    intro s
    have hexp1 : HasDerivAt (fun u : ℝ => (Real.exp (-(γ * u)) : ℂ))
        (-(γ : ℂ) * Real.exp (-(γ * s))) s := by
      have hlin : HasDerivAt (fun u : ℝ => -(γ * u)) (-γ) s := by
        simpa [neg_mul] using (hasDerivAt_id s).const_mul (-γ)
      have hre := (Real.hasDerivAt_exp (-(γ * s))).comp s hlin
      have hc := (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt s hre
      have hval : (Complex.ofRealCLM (Real.exp (-(γ * s)) * -γ) : ℂ) =
          -(γ : ℂ) * Real.exp (-(γ * s)) := by
        change ((Real.exp (-(γ * s)) * -γ : ℝ) : ℂ) = -(γ : ℂ) * Real.exp (-(γ * s))
        push_cast; ring
      exact hval ▸ hc
    have hexp2 : HasDerivAt (fun u : ℝ => (Real.exp (-(γ * u) / 2) : ℂ))
        (-((γ : ℂ) / 2) * Real.exp (-(γ * s) / 2)) s := by
      have hlin : HasDerivAt (fun u : ℝ => (-γ / 2) * u) (-γ / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (-γ / 2)
      have hre := (Real.hasDerivAt_exp ((-γ / 2) * s)).comp s hlin
      have hc := ((Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt s hre).congr_deriv (by
        change ((Real.exp ((-γ / 2) * s) * (-γ / 2) : ℝ) : ℂ) =
          -((γ : ℂ) / 2) * Real.exp (-(γ * s) / 2)
        rw [show (-γ / 2) * s = -(γ * s) / 2 by ring]
        push_cast; ring)
      rw [show (fun u : ℝ => (Real.exp (-(γ * u) / 2) : ℂ)) =
          fun u : ℝ => Complex.ofRealCLM (Real.exp ((-γ / 2) * u)) from
        funext fun u => congrArg (fun x => (Real.exp x : ℂ)) (by ring)]
      exact hc
    have h00 : HasDerivAt (fun u : ℝ => dampedRho γ u ρ₀ 0 0)
        ((γ : ℂ) * dampedRho γ s ρ₀ 1 1) s := by
      rw [show (fun u : ℝ => dampedRho γ u ρ₀ 0 0) =
          fun u : ℝ => ρ₀ 0 0 + (1 - (Real.exp (-(γ * u)) : ℂ)) * ρ₀ 1 1 from
        funext fun u => by simp [dampedRho]]
      exact ((hasDerivAt_const s (ρ₀ 0 0)).add
        (((hasDerivAt_const s (1 : ℂ)).sub hexp1).mul_const (ρ₀ 1 1))).congr_deriv (by
        simp [dampedRho]; ring)
    have h01 : HasDerivAt (fun u : ℝ => dampedRho γ u ρ₀ 0 1)
        (-((γ : ℂ) / 2) * dampedRho γ s ρ₀ 0 1) s := by
      rw [show (fun u : ℝ => dampedRho γ u ρ₀ 0 1) =
          fun u : ℝ => (Real.exp (-(γ * u) / 2) : ℂ) * ρ₀ 0 1 from
        funext fun u => by simp [dampedRho]]
      exact (hexp2.mul_const (ρ₀ 0 1)).congr_deriv (by simp [dampedRho]; ring)
    have h10 : HasDerivAt (fun u : ℝ => dampedRho γ u ρ₀ 1 0)
        (-((γ : ℂ) / 2) * dampedRho γ s ρ₀ 1 0) s := by
      rw [show (fun u : ℝ => dampedRho γ u ρ₀ 1 0) =
          fun u : ℝ => (Real.exp (-(γ * u) / 2) : ℂ) * ρ₀ 1 0 from
        funext fun u => by simp [dampedRho]]
      exact (hexp2.mul_const (ρ₀ 1 0)).congr_deriv (by simp [dampedRho]; ring)
    have h11 : HasDerivAt (fun u : ℝ => dampedRho γ u ρ₀ 1 1)
        (-(γ : ℂ) * dampedRho γ s ρ₀ 1 1) s := by
      rw [show (fun u : ℝ => dampedRho γ u ρ₀ 1 1) =
          fun u : ℝ => (Real.exp (-(γ * u)) : ℂ) * ρ₀ 1 1 from
        funext fun u => by simp [dampedRho]]
      exact (hexp1.mul_const (ρ₀ 1 1)).congr_deriv (by simp [dampedRho]; ring)
    have hy_eq : y = fun u => dampedRho γ u ρ₀ 0 0 • E00 + dampedRho γ u ρ₀ 0 1 • E01 +
        dampedRho γ u ρ₀ 1 0 • E10 + dampedRho γ u ρ₀ 1 1 • E11 := by
      funext u; exact hbasis (dampedRho γ u ρ₀)
    have hsum_deriv := (((h00.smul_const E00).add (h01.smul_const E01)).add
      (h10.smul_const E10)).add (h11.smul_const E11)
    change HasDerivAt (fun u => dampedRho γ u ρ₀ 0 0 • E00 + dampedRho γ u ρ₀ 0 1 • E01 +
      dampedRho γ u ρ₀ 1 0 • E10 + dampedRho γ u ρ₀ 1 1 • E11) _ s at hsum_deriv
    rw [← hy_eq] at hsum_deriv
    have hgen : ((γ : ℂ) * dampedRho γ s ρ₀ 1 1) • E00 +
        (-((γ : ℂ) / 2) * dampedRho γ s ρ₀ 0 1) • E01 +
        (-((γ : ℂ) / 2) * dampedRho γ s ρ₀ 1 0) • E10 +
        (-(γ : ℂ) * dampedRho γ s ρ₀ 1 1) • E11 = (qubitAD γ hγ).generator (y s) := by
      rw [qubitAD_generator_matrix hγ (dampedRho γ s ρ₀), hbasis]
      rfl
    exact hgen ▸ hsum_deriv
  have hy_sol := (eq_semigroup_of_hasDerivAt y hy_deriv t).symm
  have hy0 : y 0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀ := by
    simp [y, dampedRho]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hy0] at hy_sol
  exact hy_sol

/-- **Forward-time positivity and trace preservation for qubit amplitude damping**:
for `0 ≤ γ`, `0 ≤ t`, and any `ρ₀.PosSemidef`, `(qubitAD γ hγ).semigroup t (toEuclideanCLM ρ₀)`
equals `toEuclideanCLM ρₜ` for a positive-semidefinite matrix `ρₜ` with `ρₜ.trace = ρ₀.trace`. -/
theorem qubitAD_semigroup_posSemidef {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    {ρ₀ : Matrix (Fin 2) (Fin 2) ℂ} (hρ₀ : ρ₀.PosSemidef) :
    ∃ ρₜ : Matrix (Fin 2) (Fin 2) ℂ,
      ρₜ.PosSemidef ∧ ρₜ.trace = ρ₀.trace ∧
        (qubitAD γ hγ).semigroup t (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρₜ := by
  let p : ℝ := 1 - Real.exp (-(γ * t))
  let ρₜ : Matrix (Fin 2) (Fin 2) ℂ := Wilde.Applications.QOptics.adMat p ρ₀
  refine ⟨ρₜ, ?_, ?_, qubitAD_semigroup_eq_adMat hγ ht ρ₀⟩
  · exact (hρ₀.mul_mul_conjTranspose_same (Wilde.Applications.QOptics.adK0 p)).add
      (hρ₀.mul_mul_conjTranspose_same (Wilde.Applications.QOptics.adK1 p))
  · have htr_clm : LinearMap.trace ℂ qubit.space
        (((qubitAD γ hγ).semigroup t
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀)).toLinearMap) =
        LinearMap.trace ℂ qubit.space
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀ :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).toLinearMap) :=
      (qubitAD γ hγ).trace_semigroup (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀) t
    calc
      ρₜ.trace = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρₜ).toLinearMap :=
        (Matrix.trace_toEuclideanCLM ρₜ).symm
      _ = LinearMap.trace ℂ qubit.space
          (((qubitAD γ hγ).semigroup t
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀)).toLinearMap) := by
        rw [qubitAD_semigroup_eq_adMat hγ ht ρ₀]; rfl
      _ = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ρ₀).toLinearMap := htr_clm
      _ = ρ₀.trace := Matrix.trace_toEuclideanCLM ρ₀

end Lindbladian

end QITFoundation.Lindblad
