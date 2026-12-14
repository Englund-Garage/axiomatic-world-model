/-
Ported from the Wilde formalization (Apache-2.0), Wilde, Quantum Information Theory,
2nd ed., Chapters 13 and 24. Single-letter converse for degradable channels.
The capacity uses the maximally-mixed-state fidelity criterion of the coding API.
This proves only the converse, not the direct coding theorem or capacity equality.
-/
import QITFoundation.R50.Wilde.Ch13.IsDegradableTensor
import QITFoundation.R50.Wilde.Ch13.TensorChannelTransport
import QITFoundation.R50.Wilde.Ch24.SelfComplementaryBlock
import QITFoundation.R50.Wilde.Core.Coding.CongrChannel
import QITFoundation.R50.Wilde.Ch13.Theorem13_5_1
import QITFoundation.R50.Wilde.Ch13.InfoTransport
import QITFoundation.R50.Wilde.Ch24.RegularizedCoherentInfo
import QITFoundation.R50.Wilde.Ch24.Theorem24_3_1Le
import QITFoundation.R50.Wilde.Core.TensorChannelOfMarginal
import QITFoundation.R50.Wilde.Ch13.ReferenceExtension

namespace Wilde.Ch24
open AxQM Filter Topology Wilde.Core Wilde.Core.Coding Wilde.Ch13
universe u

/-- Complementarity transports while leaving the environment unchanged. -/
theorem isComplementary_transportMap {S T Ev : QSystem.{u}} (e : S ≃ₛ T)
    {N : State S → State S} {Nc : State S → State Ev} (h : Wilde.Core.IsComplementary N Nc) :
    Wilde.Core.IsComplementary (transportMap e N) (fun ρ : State T => Nc (ρ.congr e.symm)) := by
  obtain ⟨U, ω, hU, hUc⟩ := h
  have key : ∀ ρ : State T,
      ρ.tmul (ω.congr (QSystem.Iso.refl Ev)).toState
        = ((ρ.congr e.symm).tmul ω.toState).congr (QSystem.Iso.tmul e (QSystem.Iso.refl Ev)) := by
    intro ρ
    rw [State.congr_tmul, State.congr_congr_symm, PureState.congr_toState]
  refine ⟨U.congr (QSystem.Iso.tmul e (QSystem.Iso.refl Ev)), ω.congr (QSystem.Iso.refl Ev),
    fun ρ => ?_, fun ρ => ?_⟩
  · show ((U.congr (QSystem.Iso.tmul e (QSystem.Iso.refl Ev))).evolve
      (ρ.tmul (ω.congr (QSystem.Iso.refl Ev)).toState)).reducedLeft = _
    rw [key, Evolution.congr_evolve_congr, State.reducedLeft_congr_tmul, transportMap_apply,
      ← hU (ρ.congr e.symm)]
    rfl
  · rw [key, Evolution.congr_evolve_congr, State.reducedRight_congr_tmul,
      State.congr_refl, hUc (ρ.congr e.symm)]

/-- Degradability is invariant under a system isomorphism. -/
theorem isDegradable_transportMap {S T : QSystem.{u}} (e : S ≃ₛ T)
    {N : State S → State S} (h : Wilde.Ch13.IsDegradable N) :
    Wilde.Ch13.IsDegradable (transportMap e N) := by
  obtain ⟨Ev, Nc, D, hcomp, hD, hdeg⟩ := h
  refine ⟨Ev, fun ρ : State T => Nc (ρ.congr e.symm), fun ρ : State T => D (ρ.congr e.symm),
    isComplementary_transportMap e hcomp, (isChannelTo_congr e.symm).comp hD, fun ρ => ?_⟩
  simp only [transportMap_apply, State.congr_symm_congr]
  exact hdeg _

/-- Every positive block power of a degradable channel is degradable. -/
theorem isDegradable_blockChannel {S : QSystem.{u}} {E : State S → State S}
    (hE : IsChannel E) (hEd : Wilde.Ch13.IsDegradable E) :
    ∀ k : ℕ, 1 ≤ k → Wilde.Ch13.IsDegradable (blockChannel E hE k) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by norm_num)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [blockChannel_one]
      exact isDegradable_transportMap _ hEd
    · have h1 : Wilde.Ch13.IsDegradable (blockChannel E hE 1) := by
        rw [blockChannel_one]; exact isDegradable_transportMap _ hEd
      have hT := Wilde.Ch13.isDegradable_tensor (ih hk') h1 (Wilde.Ch13.blockSplits E hE k 1)
      have := isDegradable_transportMap (QSystem.tensorPowAdd S k 1).symm hT
      rwa [transportMap_symm_transportMap] at this

/-- Coherent information is additive along a degradable channel's positive block tower. -/
theorem channelCoherentInfo_block_additive {S : QSystem.{0}} [Nontrivial S.space]
    {E : State S → State S} {hE : IsChannel E} (hEd : Wilde.Ch13.IsDegradable E)
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k))
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Wilde.Ch13.channelCoherentInfo (NA (m + n))
      = Wilde.Ch13.channelCoherentInfo (NA m) + Wilde.Ch13.channelCoherentInfo (NA n) := by
  have : ∀ k : ℕ, Nontrivial ((S ^⊗ₛ k).space) := fun k => nontrivial_tensorPow_space k
  obtain ⟨φm⟩ := R50Aux.nonempty_pureState_of_nontrivial (S ^⊗ₛ m)
  obtain ⟨φn⟩ := R50Aux.nonempty_pureState_of_nontrivial (S ^⊗ₛ n)
  have : Nonempty (PureState ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ m))) := ⟨φm.tmul φm⟩
  have : Nonempty (PureState ((S ^⊗ₛ n) ⊗ (S ^⊗ₛ n))) := ⟨φn.tmul φn⟩
  have : Nonempty (PureState (((S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)) ⊗ ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)))) :=
    ⟨(φm.tmul φn).tmul (φm.tmul φn)⟩
  have h := Wilde.Ch13.theorem13_5_1
    (isChannel_blockChannel hE m) (isDegradable_blockChannel hE hEd m hm)
    (isChannel_blockChannel hE n) (isDegradable_blockChannel hE hEd n hn)
    (hNA m) (hNA n) (Wilde.Ch13.blockSplits E hE m n)
    (Wilde.Ch13.isTensorChannel_id_transportMap (QSystem.tensorPowAdd S m n) (hNA (m + n)))
  rwa [Wilde.Ch13.channelCoherentInfo_transportMap] at h

/-- Iterated block additivity gives linear growth. -/
theorem channelCoherentInfo_block_eq_nsmul {S : QSystem.{0}} [Nontrivial S.space]
    {E : State S → State S} {hE : IsChannel E} (hEd : Wilde.Ch13.IsDegradable E)
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k)) :
    ∀ k : ℕ, 1 ≤ k →
      Wilde.Ch13.channelCoherentInfo (NA k) = k * Wilde.Ch13.channelCoherentInfo (NA 1) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by norm_num)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · norm_num
    · rw [channelCoherentInfo_block_additive hEd NA hNA hk' le_rfl, ih hk']
      push_cast
      ring

/-- The normalized block coherent information converges to its single-letter value. -/
theorem tendsto_channelCoherentInfo_block_div {S : QSystem.{0}} [Nontrivial S.space]
    {E : State S → State S} {hE : IsChannel E} (hEd : Wilde.Ch13.IsDegradable E)
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k)) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA k)) atTop
      (𝓝 (Wilde.Ch13.channelCoherentInfo (NA 1))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [channelCoherentInfo_block_eq_nsmul hEd NA hNA k hk, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hk), one_mul]

/-- The regularized converse collapses to the one-block coherent information. -/
theorem quantumCapacity_le_channelCoherentInfo_block_one {S : QSystem.{0}} [Nontrivial S.space]
    (E : State S → State S) (hE : IsChannel E) (hEd : Wilde.Ch13.IsDegradable E)
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k)) :
    quantumCapacity E hE ≤ Wilde.Ch13.channelCoherentInfo (NA 1) := by
  obtain ⟨Qreg, hT, hle⟩ := exists_tendsto_and_quantumCapacity_le E hE NA hNA
  rwa [tendsto_nhds_unique hT (tendsto_channelCoherentInfo_block_div hEd NA hNA)] at hle

/-- A channel's reference extension is unique. -/
theorem isTensorChannel_id_unique {A : QSystem.{u}} {N : State A → State A} (hN : IsChannelTo N)
    {NA NA' : State (A ⊗ A) → State (A ⊗ A)}
    (h : Wilde.Ch13.IsTensorChannel id N NA) (h' : Wilde.Ch13.IsTensorChannel id N NA') :
    NA = NA' := by
  funext χ
  rw [eq_tensorChannelOf_of_forall_tmul (isChannelTo_of_isChannel isChannel_id) hN
        (isChannelTo_of_isChannel h.1) h.2 χ,
    ← eq_tensorChannelOf_of_forall_tmul (isChannelTo_of_isChannel isChannel_id) hN
        (isChannelTo_of_isChannel h'.1) h'.2 χ]

/-- Single-letter converse at the channel's own system, given a reference-extension tower. -/
theorem quantumCapacity_le_channelCoherentInfo_of_isDegradable {S : QSystem.{0}}
    [Nontrivial S.space] (E : State S → State S) (hE : IsChannel E)
    (hEd : Wilde.Ch13.IsDegradable E)
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k))
    {NAs : State (S ⊗ S) → State (S ⊗ S)}
    (hNAs : Wilde.Ch13.IsTensorChannel id E NAs) :
    quantumCapacity E hE ≤ Wilde.Ch13.channelCoherentInfo NAs := by
  have hb : Wilde.Ch13.IsTensorChannel id (blockChannel E hE 1)
      (transportMap (QSystem.Iso.tmul (QSystem.tensorPowOne S) (QSystem.tensorPowOne S)) NAs) := by
    rw [blockChannel_one]
    exact Wilde.Ch13.isTensorChannel_id_transportMap (QSystem.tensorPowOne S) hNAs
  have hEq := isTensorChannel_id_unique
    (isChannelTo_of_isChannel (isChannel_blockChannel hE 1)) (hNA 1) hb
  have := quantumCapacity_le_channelCoherentInfo_block_one E hE hEd NA hNA
  rw [hEq, Wilde.Ch13.channelCoherentInfo_transportMap] at this
  exact this

/-- Single-letter converse with the reference-extension tower chosen internally. -/
theorem quantumCapacity_le_channelCoherentInfo_of_isDegradable' {S : QSystem.{0}}
    [Nontrivial S.space] (E : State S → State S) (hE : IsChannel E)
    (hEd : Wilde.Ch13.IsDegradable E)
    {NAs : State (S ⊗ S) → State (S ⊗ S)}
    (hNAs : Wilde.Ch13.IsTensorChannel id E NAs) :
    quantumCapacity E hE ≤ Wilde.Ch13.channelCoherentInfo NAs := by
  have hex : ∀ k : ℕ, ∃ NA : State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)),
      Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) NA :=
    fun k => Wilde.Ch13.exists_isTensorChannel_of_isChannel _ (isChannel_blockChannel hE k)
  choose NA hNA using hex
  exact quantumCapacity_le_channelCoherentInfo_of_isDegradable E hE hEd NA hNA hNAs
end Wilde.Ch24
