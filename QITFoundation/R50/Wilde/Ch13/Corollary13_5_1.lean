import QITFoundation.R50.Wilde.Ch13.IsDegradableTensor
import QITFoundation.R50.Wilde.Ch13.Theorem13_5_1

/-! # Wilde Corollary 13.5.1
The regularized coherent information of a degradable quantum channel equals its coherent
information: `Q_reg(N) = Q(N)`.
Ported from the Apache-2.0 formalization of Wilde's text by the same author; Wilde, second edition, §13.5.

Both halves iterate Theorem 13.5.1 along a presented tensor-power tower. The `≥` half
(superadditivity) holds for arbitrary channels and carries no `IsDegradable`; degradability
enters only in the `≤` half, which is the corollary's actual content (the regularization is
unnecessary).
-/

namespace Wilde.Ch13

open AxQM

universe u

variable {A : QSystem.{u}}

/-- **Corollary 13.5.1 (Wilde), the `≥` half**: iterating Theorem 13.5.1's superadditivity gives
`(n+1)·Q(N) ≤ Q(N^{⊗(n+1)})` for every `n`, hence `Q_reg(N) ≥ Q(N)`.

`Nn n` is the `n`-fold tensor power of `N` on `iterSystem A n` and `NnR n` its reference extension; the
hypotheses are the book's presentation of both families, carried verbatim. **No `IsDegradable`** — the
superadditive direction holds for arbitrary channels, and degradability belongs to the `≤` half alone.

The `Nonempty (PureState _)` family is carried explicitly rather than as an instance because the
induction needs it at every level of the tower. -/
theorem corollary13_5_1_ge {N : State A → State A}
    (Nn : ∀ n : ℕ, State (iterSystem.{u} A n) → State (iterSystem.{u} A n)) (hN0 : Nn 0 = N)
    (hNn : ∀ n, IsTensorChannel N (Nn n) (Nn (n + 1)))
    (NnR : ∀ n : ℕ,
      State (iterSystem.{u} A n ⊗ iterSystem.{u} A n) →
        State (iterSystem.{u} A n ⊗ iterSystem.{u} A n))
    (hNnR : ∀ n, IsTensorChannel id (Nn n) (NnR n))
    (hne : ∀ n, Nonempty (PureState (iterSystem.{u} A n ⊗ iterSystem.{u} A n))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * channelCoherentInfo (NnR 0) ≤ channelCoherentInfo (NnR n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have := hne 0
      have := hne n
      have hNA : IsTensorChannel id N (NnR 0) := hN0 ▸ hNnR 0
      have hstep :
          channelCoherentInfo (NnR 0) + channelCoherentInfo (NnR n)
            ≤ channelCoherentInfo (NnR (n + 1)) :=
        theorem13_5_1_ge hNA (hNnR n) (hNn n) (hNnR (n + 1))
      push_cast
      linarith

/-- **Corollary 13.5.1 (Wilde), the `≤` half**: iterating Theorem 13.5.1's SUBadditivity gives
`Q(N^{⊗(n+1)}) ≤ (n+1)·Q(N)` for every `n`, hence `Q_reg(N) ≤ Q(N)` — the direction that says the
regularization is unnecessary, which is the corollary's actual content.

This half is where `IsDegradable` enters, exactly as in Theorem 13.5.1: the `≥` half above needs
none. The induction needs every level of the tower to be a degradable channel, which is
`Wilde.Ch13.isDegradable_iterTensor` with `Wilde.Ch13.isChannel_iterTensor` — Wilde's own words
"a tensor power of a degradable channel is degradable", supplied rather than assumed. -/
theorem corollary13_5_1_le {N : State A → State A} (hN : IsChannel N) (hNd : IsDegradable N)
    (Nn : ∀ n : ℕ, State (iterSystem.{u} A n) → State (iterSystem.{u} A n)) (hN0 : Nn 0 = N)
    (hNn : ∀ n, IsTensorChannel N (Nn n) (Nn (n + 1)))
    (NnR : ∀ n : ℕ,
      State (iterSystem.{u} A n ⊗ iterSystem.{u} A n) →
        State (iterSystem.{u} A n ⊗ iterSystem.{u} A n))
    (hNnR : ∀ n, IsTensorChannel id (Nn n) (NnR n))
    (hne : ∀ n, Nonempty (PureState (iterSystem.{u} A n ⊗ iterSystem.{u} A n))) :
    ∀ n : ℕ, channelCoherentInfo (NnR n) ≤ ((n : ℝ) + 1) * channelCoherentInfo (NnR 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have : Nonempty (PureState
          ((A ⊗ iterSystem.{u} A n) ⊗ (A ⊗ iterSystem.{u} A n))) := hne (n + 1)
      have hNA : IsTensorChannel id N (NnR 0) := hN0 ▸ hNnR 0
      have hstep :
          channelCoherentInfo (NnR (n + 1))
            ≤ channelCoherentInfo (NnR 0) + channelCoherentInfo (NnR n) :=
        theorem13_5_1_le hN hNd (isChannel_iterTensor hN Nn hN0 hNn n)
          (isDegradable_iterTensor hNd Nn hN0 hNn n) hNA (hNnR n) (hNn n) (hNnR (n + 1))
      push_cast
      linarith

/-- **Corollary 13.5.1 (Wilde)**: `Q(N^{⊗(n+1)}) = (n+1)·Q(N)` for every `n`, i.e.
`Q_reg(N) = Q(N)` for a degradable quantum channel — the book's statement.

`le_antisymm` of the two halves. Wilde proves it by "the same induction argument as in
Corollary 13.4.1 … and the additivity property in Theorem 13.5.1"; both inductions are here, one
per direction, each applying its own half of that theorem. -/
theorem corollary13_5_1 {N : State A → State A} (hN : IsChannel N) (hNd : IsDegradable N)
    (Nn : ∀ n : ℕ, State (iterSystem.{u} A n) → State (iterSystem.{u} A n)) (hN0 : Nn 0 = N)
    (hNn : ∀ n, IsTensorChannel N (Nn n) (Nn (n + 1)))
    (NnR : ∀ n : ℕ,
      State (iterSystem.{u} A n ⊗ iterSystem.{u} A n) →
        State (iterSystem.{u} A n ⊗ iterSystem.{u} A n))
    (hNnR : ∀ n, IsTensorChannel id (Nn n) (NnR n))
    (hne : ∀ n, Nonempty (PureState (iterSystem.{u} A n ⊗ iterSystem.{u} A n))) :
    ∀ n : ℕ, channelCoherentInfo (NnR n) = ((n : ℝ) + 1) * channelCoherentInfo (NnR 0) := fun n =>
  le_antisymm (corollary13_5_1_le hN hNd Nn hN0 hNn NnR hNnR hne n)
    (corollary13_5_1_ge Nn hN0 hNn NnR hNnR hne n)

end Wilde.Ch13
