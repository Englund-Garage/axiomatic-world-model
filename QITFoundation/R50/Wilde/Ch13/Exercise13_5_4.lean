import QITFoundation.R50.QA.NC.Ch12.Exercise12_15
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Definition13_5_2
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.PurificationRotation
import QITFoundation.R50.Wilde.Core.TensorChannelDilation
import QITFoundation.R50.Wilde.Core.TensorChannelOfMarginal
import QITFoundation.R50.Wilde.Core.TensorComplementary

/-! Wilde, Quantum Information Theory (2nd ed.), Exercise 13.5.4.
Ported from the Apache-2.0 Wilde formalization.
Degradability bounds environment mutual information by output mutual information.
-/
namespace Wilde.Ch13
open AxQM
universe u
variable {A B : QSystem.{u}}

/-- Coherent information is subadditive for two degradable channels (Wilde 13.5.4). -/
theorem exercise13_5_4 [Nonempty (PureState ((A ⊗ B) ⊗ (A ⊗ B)))]
    {N : State A → State A} (hN : IsChannel N) (hNd : IsDegradable N)
    {M : State B → State B} (hM : IsChannel M) (hMd : IsDegradable M)
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA)
    {MB : State (B ⊗ B) → State (B ⊗ B)} (hMB : IsTensorChannel id M MB)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM)
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hNMR : IsTensorChannel id NM NMR) :
    channelCoherentInfo NMR ≤ channelCoherentInfo NA + channelCoherentInfo MB := by
  obtain ⟨EA, Nc, DN, ⟨UN, ωN, hUN, hNcN⟩, hDN, hdegN⟩ := hNd
  obtain ⟨EB, Mc, DM, ⟨UM, ωM, hUM, hMcM⟩, hDM, hdegM⟩ := hMd
  have hUNM : ∀ τ : State (A ⊗ B),
      τ.dilatedChannel (Wilde.Core.jointDilation UN UM) (ωN.tmul ωM) = NM τ := fun τ =>
    Wilde.Core.dilatedChannel_jointDilation_eq hNM.1 hNM.2 UN ωN hUN UM ωM hUM τ
  have hdilR : ∀ σ : State ((A ⊗ B) ⊗ (A ⊗ B)),
      NMR σ = σ.dilatedChannelOnRight (Wilde.Core.jointDilation UN UM) (ωN.tmul ωM) := fun σ =>
    Wilde.Core.eq_dilatedChannelOnRight_of_forall_tmul hNMR.1 hNMR.2 _ _ hUNM σ
  have hdilA : ∀ σ : State (A ⊗ A), NA σ = σ.dilatedChannelOnRight UN ωN := fun σ =>
    Wilde.Core.eq_dilatedChannelOnRight_of_forall_tmul hNA.1 hNA.2 UN ωN hUN σ
  have hdilB : ∀ σ : State (B ⊗ B), MB σ = σ.dilatedChannelOnRight UM ωM := fun σ =>
    Wilde.Core.eq_dilatedChannelOnRight_of_forall_tmul hMB.1 hMB.2 UM ωM hUM σ
  have henv : ∀ τ : State (A ⊗ B), Wilde.Core.tensorComplement UN UM ωN ωM τ
      = Wilde.Core.tensorChannelOf DN hDN DM hDM (NM τ) := fun τ =>
    Wilde.Core.tensorComplement_eq_of_forall_tmul hNM.1
      (Wilde.Core.isChannelTo_tensorChannelOf DN hDN DM hDM) UN ωN UM ωM
      (fun ρ σ => by
        rw [Wilde.Core.tensorComplement_tmul, hNcN, hMcM, hNM.2,
          Wilde.Core.tensorChannelOf_tmul, hdegN, hdegM]) τ
  have hNMeq : ∀ τ : State (A ⊗ B), NM τ
      = Wilde.Core.tensorChannelOf N (Wilde.Core.isChannelTo_of_isChannel hN)
          M (Wilde.Core.isChannelTo_of_isChannel hM) τ := fun τ =>
    Wilde.Core.eq_tensorChannelOf_of_forall_tmul _ _
      (Wilde.Core.isChannelTo_of_isChannel hNM.1) hNM.2 τ
  have hNMl : ∀ τ : State (A ⊗ B), (NM τ).reducedLeft = N τ.reducedLeft := fun τ => by
    rw [hNMeq, Wilde.Core.tensorChannelOf_reducedLeft]
  have hNMr : ∀ τ : State (A ⊗ B), (NM τ).reducedRight = M τ.reducedRight := fun τ => by
    rw [hNMeq, Wilde.Core.tensorChannelOf_reducedRight]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro x ⟨φ, rfl⟩
  show (NMR φ.toState).coherentInfoOfState ≤ channelCoherentInfo NA + channelCoherentInfo MB
  obtain ⟨τ, hτ⟩ : ∃ τ : State (A ⊗ B), φ.toState.reducedRight = τ := ⟨_, rfl⟩
  have hval : (NMR φ.toState).coherentInfoOfState
      = (NM τ).vonNeumannEntropy
        - (Wilde.Core.tensorComplement UN UM ωN ωM τ).vonNeumannEntropy := by
    rw [hdilR,
      Wilde.Core.coherentInfoOfState_dilatedChannelOnRight_eq_coherentInfo_of_reducedRight_eq
        φ τ hτ]
    unfold State.coherentInfo
    rw [State.entropyExchange_eq_vonNeumannEntropy_dilationEnv, hUNM]
    rfl
  have hA : (N τ.reducedLeft).vonNeumannEntropy - (Nc τ.reducedLeft).vonNeumannEntropy
      ≤ channelCoherentInfo NA := by
    have h := le_channelCoherentInfo NA (Wilde.Core.refPurifyOn τ.reducedLeft)
    rw [hdilA,
      Wilde.Core.coherentInfoOfState_dilatedChannelOnRight_eq_coherentInfo_of_reducedRight_eq
        _ _ (Wilde.Core.refPurifyOn_reducedRight _)] at h
    unfold State.coherentInfo at h
    rw [State.entropyExchange_eq_vonNeumannEntropy_dilationEnv, hUN,
      show τ.reducedLeft.dilationEnv UN ωN = Nc τ.reducedLeft from hNcN _] at h
    exact h
  have hB : (M τ.reducedRight).vonNeumannEntropy - (Mc τ.reducedRight).vonNeumannEntropy
      ≤ channelCoherentInfo MB := by
    have h := le_channelCoherentInfo MB (Wilde.Core.refPurifyOn τ.reducedRight)
    rw [hdilB,
      Wilde.Core.coherentInfoOfState_dilatedChannelOnRight_eq_coherentInfo_of_reducedRight_eq
        _ _ (Wilde.Core.refPurifyOn_reducedRight _)] at h
    unfold State.coherentInfo at h
    rw [State.entropyExchange_eq_vonNeumannEntropy_dilationEnv, hUM,
      show τ.reducedRight.dilationEnv UM ωM = Mc τ.reducedRight from hMcM _] at h
    exact h
  have : Nonempty (Wilde.Core.Coding.krausIdxBetween (A ⊗ B) (EA ⊗ EB)) := by
    have := τ.nontrivial_space
    have := (ωN.tmul ωM).toState.nontrivial_space
    refine ⟨⟨0, ?_⟩⟩
    have h1 : 0 < Module.finrank ℂ (A ⊗ B).space := Module.finrank_pos
    have h2 : 0 < Module.finrank ℂ (EA ⊗ EB).space := Module.finrank_pos
    simpa [Module.finrank_tensorProduct] using Nat.mul_pos h1 h2
  have hdpi := Wilde.Core.vonNeumannMutualInfo_tensorChannelOf_le DN hDN DM hDM (NM τ)
  rw [State.vonNeumannMutualInfo_def, State.vonNeumannMutualInfo_def,
    Wilde.Core.tensorChannelOf_reducedLeft, Wilde.Core.tensorChannelOf_reducedRight,
    ← henv, hNMl, hNMr, ← hdegN, ← hdegM] at hdpi
  rw [hval]
  linarith
end Wilde.Ch13
