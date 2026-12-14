/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.Postulates.API.Mixture
import QITFoundation.R50.Wilde.Ch04.Definition4_3_2
import QITFoundation.R50.Wilde.Ch11.Theorem11_9_2

/-! # Wilde Exercise 11.9.5: nonnegative conditional entropy of separable states

Concavity bounds the conditional entropy of a separable state below by the
average conditional entropy of its product pure states, each of which is zero.
-/

open AxQM

namespace Wilde.Ch11

variable {A B : QSystem}

/-- A separable state is the finite mixture of its product pure states. -/
theorem IsSeparableState.eq_mix {σ : State (A ⊗ B)} (h : Wilde.Ch04.IsSeparableState σ) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
      (ψ : ι → PureState A) (φ : ι → PureState B),
      σ = State.mix p hp hsum fun x => (ψ x).toState.tmul (φ x).toState := by
  obtain ⟨ι, hι, p, ψ, φ, hp, hsum, hop⟩ := h
  let := hι
  refine ⟨ι, hι, p, hp, hsum, ψ, φ, ?_⟩
  apply State.ext
  rw [State.mix_op, hop]
  rfl

/-- Conditional entropy is nonnegative on separable states (Wilde Exercise 11.9.5). -/
theorem condEntropy_nonneg_of_isSeparableState {σ : State (A ⊗ B)}
    (h : Wilde.Ch04.IsSeparableState σ) : 0 ≤ σ.condVonNeumannEntropy := by
  obtain ⟨ι, _, p, hp, hsum, ψ, φ, rfl⟩ := IsSeparableState.eq_mix h
  have hc := condVonNeumannEntropy_concave p hp hsum fun x =>
    (ψ x).toState.tmul (φ x).toState
  simpa only [State.condVonNeumannEntropy_tmul,
    PureState.vonNeumannEntropy_toState_eq_zero, mul_zero, Finset.sum_const_zero] using hc

end Wilde.Ch11
