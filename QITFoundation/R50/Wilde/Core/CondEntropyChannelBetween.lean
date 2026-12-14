import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Coding.Code
import QITFoundation.R50.Wilde.Core.TensorChannelOf
import QITFoundation.R50.Wilde.Core.TensorChannelOfMarginal

/-!
# Processing the conditioning system by a channel between systems

Ported from the Apache-2.0 formalization of Wilde's text by the same author.
The left marginal is preserved by `id ⊗ g`, while mutual information decreases.
Thus conditional entropy increases (Wilde §§11.4, 11.6, 11.9).
-/

namespace Wilde.Core

open AxQM Wilde.Core.Coding

variable {A B D : QSystem}

/-- States on both systems force the between-systems Kraus index to be nonempty. -/
theorem kraus_nonempty_of_states {S T : QSystem} (ρ : State S) (σ : State T) :
    Nonempty (Wilde.Core.Coding.krausIdxBetween S T) := by
  have := ρ.nontrivial_space
  have := σ.nontrivial_space
  refine ⟨⟨0, ?_⟩⟩
  have h1 : 0 < Module.finrank ℂ S.space := Module.finrank_pos
  have h2 : 0 < Module.finrank ℂ T.space := Module.finrank_pos
  simpa [Module.finrank_tensorProduct] using Nat.mul_pos h1 h2

/-- The channel `id_A ⊗ g`, processing only the conditioning system. -/
noncomputable def channelOnConditioner (g : State B → State D) (hg : IsChannelTo g) :
    State (A ⊗ B) → State (A ⊗ D) :=
  tensorChannelOf (id : State A → State A) (isChannelTo_of_isChannel isChannel_id) g hg

/-- Processing the conditioner leaves the conditioned system's marginal unchanged. -/
theorem reducedLeft_channelOnConditioner (g : State B → State D) (hg : IsChannelTo g)
    (χ : State (A ⊗ B)) :
    (channelOnConditioner g hg χ).reducedLeft = χ.reducedLeft := by
  rw [channelOnConditioner, tensorChannelOf_reducedLeft]
  rfl

/-- Processing the conditioner cannot lower conditional entropy, even between different systems. -/
theorem condEntropy_le_channelOnConditioner
    (g : State B → State D) (hg : IsChannelTo g) (χ : State (A ⊗ B)) :
    χ.condVonNeumannEntropy ≤ (channelOnConditioner g hg χ).condVonNeumannEntropy := by
  have := kraus_nonempty_of_states χ (channelOnConditioner g hg χ)
  have hI := vonNeumannMutualInfo_tensorChannelOf_le
    (id : State A → State A) (isChannelTo_of_isChannel isChannel_id) g hg χ
  have hL := reducedLeft_channelOnConditioner g hg χ
  rw [State.vonNeumannMutualInfo_def, State.vonNeumannMutualInfo_def] at hI
  rw [channelOnConditioner, State.condVonNeumannEntropy_def, State.condVonNeumannEntropy_def]
  rw [channelOnConditioner] at hL
  rw [hL] at hI
  linarith

end Wilde.Core
