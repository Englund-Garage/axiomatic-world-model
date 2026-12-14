/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written on upstream Mathlib only. Statement shapes of `Observable.propagator` follow the public
Axiomatic-AI/AxQM library (Apache-2.0, `AxQM/Basic/API/Evolution.lean` @ 233d4116; see NOTICE); no AxQM code is copied. The generator / complex-mean / Ehrenfest route
follows downstream `QPPhotonics.Heisenberg` (same author), so that module can import this one.
-/
import QITFoundation.Postulates.Observable
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import AxQM.Postulates.API.Evolution

/-!
# Hamiltonian dynamics (Postulate 2, Schrödinger and Heisenberg pictures)

The time evolution of a closed system with Hamiltonian `H` (a self-adjoint observable) is the unitary
`U(t₁, t₂) = exp(−i H (t₂ − t₁)/ℏ)` (Nielsen & Chuang §2.2.2, eqs. (2.86) and (2.91); Wilde §3.3).
All statements are finite-dimensional: `QSystem` has a finite-dimensional state space, so the
exponential is the norm-convergent operator exponential `NormedSpace.exp`.

## Main definitions

* `Observable.generator H = −i H`, the (skew-adjoint) generator.
* `Observable.propagator H ℏ t₁ t₂ : Evolution S`, the propagator `exp(−i (t₂ − t₁) H / ℏ)`, with the
  signature of public AxQM's `AxQM.Observable.propagator`.
* `Observable.hamEvolution H t = exp(−i t H)` (units with `ℏ = 1`, start time `0`).
* `Observable.heisenberg A U = U† A U`, the Heisenberg-picture observable.
* `Observable.icomm H A = i [H, A]`, an observable when `H` and `A` are.
* `PureState.cmean ψ X = ⟨ψ|X|ψ⟩`, the complex mean of any operator.

## Main results

* `Observable.propagator_comp` (group law), `propagator_self`, `propagator_op_eq_axqm`.
* `State.expectation_evolve`, `PureState.expectation_evolvePure`: Schrödinger picture = Heisenberg
  picture.
* `Observable.heisenberg_mean`, `Observable.heisenberg_expectation`: `d⟨A⟩/dt = ⟨i[H, A]⟩`
  (Ehrenfest form of the Heisenberg equation, `ℏ = 1`).
-/

open scoped InnerProductSpace
open Complex ContinuousLinearMap

noncomputable section

namespace AxQM

variable {S : QSystem}

namespace Observable

-- provenance: N&C §2.2.2 eq. (2.86) (iℏ d|ψ⟩/dt = H|ψ⟩ has generator −iH/ℏ); new.
/-- The generator `−iH` of the time evolution of the Hamiltonian `H`. -/
def generator (H : Observable S) : S →L[ℂ] S := (-I) • H.op

-- provenance: `−iH` is skew-adjoint because `H` is self-adjoint (N&C §2.2.2); new.
/-- Every real multiple of the generator is skew-adjoint. -/
theorem generator_mem_skewAdjoint (H : Observable S) (z : ℝ) :
    ((z : ℂ) • H.generator) ∈ skewAdjoint (S →L[ℂ] S) := by
  rw [skewAdjoint.mem_iff, generator, star_smul, star_smul, H.selfAdjoint.star_eq]
  simp [smul_smul]

-- provenance: algebra of the exponent; matches the body of public AxQM `AxQM.Observable.propagator`
-- (exponent `(−i (t₂ − t₁)/ℏ) • H`) for the conformance map; new.
/-- The propagator in public AxQM's form: `exp((−i (t₂ − t₁) / ℏ) • H)`. -/
theorem propagator_op_eq_axqm (H : Observable S) (ℏ t₁ t₂ : ℝ) :
    (H.propagator ℏ t₁ t₂).op =
      NormedSpace.exp (((-I) * ((t₂ - t₁ : ℝ) : ℂ) / (ℏ : ℂ)) • H.op) :=
  propagator_op H ℏ t₁ t₂

/-- The propagator as the exponential of a real multiple of the generator `−iH`. -/
theorem propagator_op_generator (H : Observable S) (ℏ t₁ t₂ : ℝ) :
    (H.propagator ℏ t₁ t₂).op = NormedSpace.exp ((((t₂ - t₁) / ℏ : ℝ) : ℂ) • H.generator) := by
  rw [propagator_op, generator, smul_smul]
  congr 2
  push_cast
  ring

-- provenance: exp 0 = 1 (Mathlib `NormedSpace.exp_zero`); new.
/-- No time elapsed: the propagator is the identity. -/
theorem propagator_self (H : Observable S) (ℏ t : ℝ) : H.propagator ℏ t t = Evolution.id := by
  ext1
  simp [Evolution.id]

-- provenance: N&C §2.2.2 (U(t₁,t₂) U(t₀,t₁) = U(t₀,t₂)); exp of commuting summands (Mathlib
-- `NormedSpace.exp_add_of_commute`); new.
/-- **Group law**: evolving from `t₀` to `t₁` and then from `t₁` to `t₂` is evolving from `t₀` to
`t₂`. -/
theorem propagator_comp (H : Observable S) (ℏ t₀ t₁ t₂ : ℝ) :
    (H.propagator ℏ t₁ t₂).comp (H.propagator ℏ t₀ t₁) = H.propagator ℏ t₀ t₂ := by
  let : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℂ _
  ext1
  rw [Evolution.comp_op, propagator_op_generator, propagator_op_generator, propagator_op_generator, ← ContinuousLinearMap.mul_def,
    ← NormedSpace.exp_add_of_commute (((Commute.refl H.generator).smul_left _).smul_right _),
    ← add_smul]
  congr 2
  push_cast
  ring

-- provenance: N&C §2.2.2 eq. (2.86) with ℏ = 1; matches downstream `QPPhotonics.hamEvolution`; new.
/-- The evolution `exp(−i t H)` for time `t` (units with `ℏ = 1`). -/
def hamEvolution (H : Observable S) (t : ℝ) : Evolution S where
  op := NormedSpace.exp ((t : ℂ) • H.generator)
  unitary :=
    let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℂ _
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (H.generator_mem_skewAdjoint t)

-- provenance: unfolds both definitions; new.
/-- `exp(−i t H)` is the propagator from `0` to `t` with `ℏ = 1`. -/
theorem hamEvolution_eq_propagator (H : Observable S) (t : ℝ) :
    H.hamEvolution t = H.propagator 1 0 t := by
  ext1
  change NormedSpace.exp ((t : ℂ) • H.generator) = _
  rw [propagator_op_generator]
  congr 2
  simp

-- provenance: N&C §2.2.2 (Heisenberg picture A ↦ U†AU); new. `IsSelfAdjoint.conjugate'` (Mathlib).
/-- The Heisenberg-picture observable `U† A U`. -/
def heisenberg (A : Observable S) (U : Evolution S) : Observable S where
  op := star U.op * A.op * U.op
  selfAdjoint := A.selfAdjoint.conjugate' U.op

-- provenance: `star = adjoint` on operators (Mathlib `ContinuousLinearMap.star_eq_adjoint`); new.
/-- The Heisenberg-picture operator is `U† ∘ A ∘ U`. -/
theorem heisenberg_op (A : Observable S) (U : Evolution S) :
    (A.heisenberg U).op = (adjoint U.op).comp (A.op.comp U.op) := by
  change star U.op * A.op * U.op = _
  rw [star_eq_adjoint, mul_assoc]
  rfl

-- provenance: `i[H, A]` is self-adjoint for self-adjoint `H`, `A` (N&C Exercise 2.47); new.
/-- The observable `i [H, A] = i (H A − A H)`. -/
def icomm (H A : Observable S) : Observable S where
  op := I • (H.op * A.op - A.op * H.op)
  selfAdjoint := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_mul, star_mul, H.selfAdjoint.star_eq,
      A.selfAdjoint.star_eq]
    simp only [RCLike.star_def, conj_I]
    rw [neg_smul, ← smul_neg, neg_sub]

end Observable

namespace State

-- provenance: trace cyclicity with U†U = UU† = 1 (N&C §2.4.1; Wilde §4.1.3); new.
/-- `tr(U X U†) = tr X` for an evolution `U`. -/
theorem trace_conj_evolution (U : Evolution S) (X : S →L[ℂ] S) :
    LinearMap.trace ℂ S ((U.op * X * star U.op : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      LinearMap.trace ℂ S (X : S →ₗ[ℂ] S) := by
  have h : ((U.op * X * star U.op : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      ((U.op * X : S →L[ℂ] S) : S →ₗ[ℂ] S) * ((star U.op : S →L[ℂ] S) : S →ₗ[ℂ] S) := rfl
  rw [h, LinearMap.trace_mul_comm]
  have h2 : ((star U.op : S →L[ℂ] S) : S →ₗ[ℂ] S) * ((U.op * X : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      ((star U.op * U.op * X : S →L[ℂ] S) : S →ₗ[ℂ] S) := by
    rw [mul_assoc]; rfl
  rw [h2, Unitary.star_mul_self_of_mem U.unitary, one_mul]

-- provenance: Schrödinger = Heisenberg picture, tr((UρU†)A) = tr(ρ U†AU) (N&C §2.2.2, §2.4.1); new.
/-- **Schrödinger and Heisenberg pictures agree**: `tr((U ρ U†) A) = tr(ρ (U† A U))`. -/
theorem expectation_evolve (U : Evolution S) (ρ : State S) (A : Observable S) :
    (U.evolve ρ).expectation A = ρ.expectation (A.heisenberg U) := by
  have key : (U.op.comp (ρ.op.comp (adjoint U.op))).comp A.op =
      U.op * (ρ.op * (star U.op * A.op * U.op)) * star U.op := by
    rw [← star_eq_adjoint]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc]
    rw [Unitary.mul_star_self_of_mem U.unitary, mul_one]
  simp only [expectation, Evolution.evolve_op]
  rw [key, trace_conj_evolution]
  rfl

end State

namespace PureState

-- provenance: ⟨Uψ|A|Uψ⟩ = ⟨ψ|U†AU|ψ⟩ (N&C §2.2.2, Heisenberg picture); new.
/-- **Schrödinger and Heisenberg pictures agree** for a pure state. -/
theorem expectation_evolvePure (U : Evolution S) (ψ : PureState S) (A : Observable S) :
    (U.evolvePure ψ).expectation A = ψ.expectation (A.heisenberg U) := by
  rw [expectation_eq_re_inner, expectation_eq_re_inner, Observable.heisenberg_op,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply]
  rfl

-- provenance: N&C §2.2.5 (⟨ψ|X|ψ⟩), for an arbitrary operator; matches downstream
-- `QPPhotonics.cmean`; new.
/-- The complex mean `⟨ψ|X|ψ⟩` of an arbitrary (not necessarily self-adjoint) operator `X`. -/
def cmean (ψ : PureState S) (X : S →L[ℂ] S) : ℂ := ⟪ψ.vec, X ψ.vec⟫_ℂ

-- provenance: `expectation_eq_re_inner`; new.
/-- The expectation of an observable is the real part of its complex mean. -/
theorem expectation_eq_re_cmean (ψ : PureState S) (A : Observable S) :
    ψ.expectation A = (ψ.cmean A.op).re := by
  rw [expectation_eq_re_inner]; rfl

end PureState

namespace Observable

-- provenance: chain rule for `ℂ`-differentiable maps restricted to real time (Mathlib
-- `HasDerivAt.scomp`, `Complex.ofRealCLM`); new.
/-- Restricting a complex-time derivative to real time. -/
theorem hasDerivAt_real_of_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {e : ℂ → F} {e' : F} {z : ℝ} (hf : HasDerivAt e e' (z : ℂ)) :
    HasDerivAt (fun y : ℝ => e (y : ℂ)) e' z := by
  have := HasDerivAt.scomp z hf (Complex.ofRealCLM.hasDerivAt (x := z))
  simpa [Function.comp_def] using this

-- provenance: N&C §2.2.2 (Schrödinger equation) differentiated in the Heisenberg picture: the
-- Ehrenfest form d⟨X⟩/dt = ⟨i[H, X]⟩ (ℏ = 1); Mathlib `hasDerivAt_exp_smul_const`, `HasDerivAt.inner`.
/-- **Heisenberg / Ehrenfest equation from Postulate 2.** For `ψ(t) = exp(−i t H) ψ`,
`d/dt ⟨ψ(t)|X|ψ(t)⟩ = ⟨ψ(t)| i[H, X] |ψ(t)⟩`, for any operator `X` (units with `ℏ = 1`). -/
theorem heisenberg_mean (H : Observable S) (X : S →L[ℂ] S) (ψ : PureState S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((H.hamEvolution s).evolvePure ψ).cmean X)
      (((H.hamEvolution t).evolvePure ψ).cmean (I • (H.op * X - X * H.op))) t := by
  set A := H.generator with hA
  have hU : ∀ z : ℂ, HasDerivAt (fun w : ℂ => NormedSpace.exp (w • A))
      (NormedSpace.exp (z • A) * A) z := fun z => hasDerivAt_exp_smul_const A z
  have hvC : HasDerivAt (fun w : ℂ => NormedSpace.exp (w • A) ψ.vec)
      ((NormedSpace.exp ((t : ℂ) • A) * A) ψ.vec) (t : ℂ) := by
    simpa using HasDerivAt.clm_apply (hU t) (hasDerivAt_const (t : ℂ) ψ.vec)
  have hwC : HasDerivAt (fun w : ℂ => X (NormedSpace.exp (w • A) ψ.vec))
      (X ((NormedSpace.exp ((t : ℂ) • A) * A) ψ.vec)) (t : ℂ) :=
    HasFDerivAt.comp_hasDerivAt _ X.hasFDerivAt hvC
  have hv := hasDerivAt_real_of_complex hvC
  have hw := hasDerivAt_real_of_complex hwC
  have hin := HasDerivAt.inner ℂ hv hw
  set φ := NormedSpace.exp ((t : ℂ) • A) ψ.vec with hφ
  have hcomm : NormedSpace.exp ((t : ℂ) • A) * A = A * NormedSpace.exp ((t : ℂ) • A) :=
    (((Commute.refl A).smul_left (t : ℂ)).exp_left).eq
  have hsa : ∀ x y : S, ⟪H.op x, y⟫_ℂ = ⟪x, H.op y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← star_eq_adjoint, H.selfAdjoint.star_eq]
  have key : ⟪φ, X ((NormedSpace.exp ((t : ℂ) • A) * A) ψ.vec)⟫_ℂ +
      ⟪(NormedSpace.exp ((t : ℂ) • A) * A) ψ.vec, X φ⟫_ℂ =
      ⟪φ, (I • (H.op * X - X * H.op)) φ⟫_ℂ := by
    rw [hcomm, mul_apply_eq_comp, ← hφ]
    simp only [hA, generator, smul_apply, sub_apply,
      map_smul, inner_smul_left, inner_smul_right, inner_sub_right, hsa]
    simp only [conj_neg_I, mul_apply_eq_comp]
    ring
  unfold PureState.cmean
  simp only [Evolution.evolvePure, hamEvolution]
  convert hin using 1
  rw [key]

-- provenance: real part of `heisenberg_mean` for an observable (Mathlib `Complex.reCLM`); new.
/-- **Heisenberg equation for an observable**: `d⟨A⟩/dt = ⟨i[H, A]⟩` along `ψ(t) = exp(−i t H) ψ`
(units with `ℏ = 1`). -/
theorem heisenberg_expectation (H A : Observable S) (ψ : PureState S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((H.hamEvolution s).evolvePure ψ).expectation A)
      (((H.hamEvolution t).evolvePure ψ).expectation (H.icomm A)) t := by
  have h := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (H.heisenberg_mean A.op ψ t)
  simp only [PureState.expectation_eq_re_cmean]
  exact h

end Observable

end AxQM
