/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native statement layer: channel Holevo information and the operational
unassisted classical capacity on QITFoundation's own `State` / `IsChannel` / `blockChannel`.
Definitions are sorry-free; the HSW direct part (`Native.channelHolevo_le_classicalCapacity`)
is structured below as a 17-lemma bottom-up DAG (`Native.HSWDirect.*` →
`Native.channelHolevo_le_classicalCapacity`) bridging `QITFoundation`'s unrestricted
`ClassicalCode` / `blockChannel` layer to `AxQMLib`'s already-proved sorry-free HSW
product-state direct coding theorem (`AxQM.isProductStateAvgAchievableRate_of_lt_channelHolevoChi`,
N&C Thm 12.8 / Box 12.5) and distinguishability bound (`AxQM.Measurement.sum_bornProb_self_le_finrank`).
Literature: Holevo 1998, Schumacher–Westmoreland 1997 (HSW); Wilde, QIT 2nd ed., Ch. 20;
Nielsen & Chuang, Thm 12.8 & Box 12.5. -/
import AxQM.Core.HolevoChi
import AxQM.Core.ChannelHolevoChi
import AxQM.Core.ProductStateCode
import AxQM.Core.ProductStateAvgAchievable
import AxQM.Postulates.PiTensorState
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import AxQM.Postulates.API.Distinguishability
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.SquareRootMeasurement
import AxQM.Postulates.API.TensorPowDim
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.EntropyJointTheorem
import ToMathlib.Analysis.InnerProductSpace.RankOneProjector
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import ToMathlib.Analysis.InnerProductSpace.POVM
import ToMathlib.Analysis.InnerProductSpace.POVMMap
import ToMathlib.Analysis.InnerProductSpace.PiTensorProductMap
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Holevo information of a channel and classical capacity (native statements)

* `Native.channelHolevoSet F` : the Holevo χ values of all finite input ensembles pushed through `F`.
* `Native.channelHolevo F`    : their supremum (nats).
* `Native.ClassicalCode`      : an unrestricted `n`-use code: `M` encoded states (entangled across
  the block allowed) and one collective POVM decoder.
* `Native.classicalCapacity`  : supremum of achievable rates (nats per use), average error → 0.

All logarithms are natural (`Real.log`), as in `State.vonNeumannEntropy`.

## HSW Direct Coding Bridge (`Native.HSWDirect`)

Proves `Native.channelHolevo_le_classicalCapacity` in-place (no file moves and no import of
`Native/Coding/Converse.lean`) by bridging `AxQM.isProductStateAvgAchievableRate_of_lt_channelHolevoChi`
to `Native.IsClassicalAchievableRate` and proving `BddAbove` directly via
`AxQM.Measurement.sum_bornProb_self_le_finrank` and `AxQM.QSystem.finrank_tensorPow_space`.
-/

noncomputable section

namespace Native

open AxQM Wilde.Core.Coding Filter Topology

universe u

variable {S : QSystem.{u}} {T : QSystem}

/-- Holevo χ values `χ({pᵢ, F ρᵢ})` over all finite ensembles `{pᵢ, ρᵢ}` of input states. -/
def channelHolevoSet (F : State T → State T) : Set ℝ :=
  {x | ∃ (k : ℕ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : Fin k → State T),
    x = State.holevoChi p hp hs (fun i => F (ρ i))}

/-- **Holevo information of a channel**, `χ(F) = sup_{ensembles} χ` (Wilde Def. 13.3.x / §20). -/
def channelHolevo (F : State T → State T) : ℝ := sSup (channelHolevoSet F)

/-- An unrestricted classical code of block length `n` with `M` messages for the channel `E`:
encoded states on `S^{⊗n}` (no product restriction) and a collective POVM decoder. -/
structure ClassicalCode (S : QSystem.{u}) (n M : ℕ) where
  /-- Encoded state of each message. -/
  encoder : Fin M → State (S.tensorPow n)
  /-- Collective decoding POVM on the `n`-use output. -/
  decoder : POVM (Fin M) ℂ (S.tensorPow n).space

/-- Average success probability `(1/M) ∑ₘ Tr(Λₘ E^{⊗n}(ρₘ))`. -/
def ClassicalCode.avgSuccess (E : State S → State S) (hE : IsChannel E) {n M : ℕ}
    (c : ClassicalCode S n M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m, (LinearMap.trace ℂ _
    ((c.decoder.elements m).comp (blockChannel E hE n (c.encoder m)).op).toLinearMap).re

/-- Average error probability. -/
def ClassicalCode.avgError (E : State S → State S) (hE : IsChannel E) {n M : ℕ}
    (c : ClassicalCode S n M) : ℝ := 1 - c.avgSuccess E hE

/-- A rate `R` (nats/use) is achievable: codes with average error → 0 whose rate
`log M(n) / n` is eventually at least `R - ε` for every `ε > 0` (liminf form). -/
def IsClassicalAchievableRate (E : State S → State S) (hE : IsChannel E) (R : ℝ) : Prop :=
  ∃ (M : ℕ → ℕ) (c : (n : ℕ) → ClassicalCode S n (M n)),
    Tendsto (fun n => (c n).avgError E hE) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, R - ε ≤ Real.log (M n : ℝ) / (n : ℝ)

/-- **Operational unassisted classical capacity** (not a regularized-χ definition). -/
def classicalCapacity (E : State S → State S) (hE : IsChannel E) : ℝ :=
  sSup {R | IsClassicalAchievableRate E hE R}

/-! ## HSW Direct Coding Bridge (`Native.HSWDirect`) -/

namespace HSWDirect

/-- Promote an `AxQM.ProductStateCode E n K` (with `K > 0` messages and `Option (Fin K)` decoder)
to an unrestricted `Native.ClassicalCode S n K` by encoding each message as the product state
`State.piTensor (c.encoder m)` and coarse-graining the decoder POVM via `POVM.map` to fold the
inconclusive `none` effect into outcome `⟨0, hK⟩`. -/
def classicalCodeOfProductStateCode {S : QSystem.{u}} {E : State S → State S} {n K : ℕ}
    (hK : 0 < K) (c : ProductStateCode E n K) : ClassicalCode S n K where
  encoder m := State.piTensor (fun i => c.encoder m i)
  decoder := c.decoder.toPOVM.map (fun o => o.getD ⟨0, hK⟩)

/-! ### Layer 1: Action of `blockChannel` on indexed product states (`State.piTensor`) -/

/-- Operator-level distribution of the `n`-fold Kraus sum over an `n`-fold tensor product
of operators: `(∑_k (⨂ᵢ A_{kᵢ}) (⨂ᵢ Tᵢ) (⨂ᵢ A_{kᵢ})†) = ⨂ᵢ (∑_a A_a Tᵢ A_a†)`. -/
theorem krausSumₗ_krausPow_mapCLM {S : QSystem.{u}} {κ : Type*} [Fintype κ]
    (A : κ → S.space →L[ℂ] S.space) (n : ℕ) (T : Fin n → S.space →L[ℂ] S.space) :
    ContinuousLinearMap.krausSumₗ (Wilde.Core.Coding.krausPow A n) (PiTensorProduct.mapCLM T) =
      PiTensorProduct.mapCLM (fun i => ContinuousLinearMap.krausSumₗ A (T i)) := by
  change ContinuousLinearMap.krausSumₗ
      (fun k : Fin n → κ => PiTensorProduct.mapCLM (fun i => A (k i)))
      (PiTensorProduct.mapCLM T) = _
  rw [ContinuousLinearMap.krausSumₗ_apply]
  simp_rw [PiTensorProduct.mapCLM_adjoint]
  conv_lhs => enter [2, x]; rw [← PiTensorProduct.mapCLM_comp]
  conv_lhs => enter [2, x]; rw [← PiTensorProduct.mapCLM_comp]
  simp_rw [ContinuousLinearMap.krausSumₗ_apply]
  rw [Wilde.Core.Coding.mapCLM_sum_pi
    (fun i a => A a ∘SL T i ∘SL ContinuousLinearMap.adjoint (A a))]

/-- The memoryless `n`-use channel `blockChannel E hE n` acts factorwise on any product
state `State.piTensor ρ`, matching `AxQM.ProductStateCode.outputCodeword`. -/
theorem blockChannel_piTensor {S : QSystem.{u}} {E : State S → State S} (hE : IsChannel E)
    (n : ℕ) (ρ : Fin n → State S) :
    blockChannel E hE n (State.piTensor ρ) = State.piTensor (fun i => E (ρ i)) := by
  apply State.ext
  rw [blockChannel_eq_krausState]
  change ContinuousLinearMap.krausSumₗ
    (Wilde.Core.Coding.krausPow (Classical.choose (exists_kraus_of_isChannel hE)) n)
    (State.piTensor ρ).op = _
  rw [State.piTensor_op, krausSumₗ_krausPow_mapCLM]
  rw [State.piTensor_op]
  congr 1
  funext i
  exact ((Classical.choose_spec (exists_kraus_of_isChannel hE)).2 (ρ i)).symm

/-! ### Layer 2: Operational code bridge (`AxQM.ProductStateCode` → `Native.ClassicalCode`) -/

/-- Folding the `none` outcome of an `Option (Fin K)` POVM into `⟨0, hK⟩` via `POVM.map`
only increases the Born probability of every genuine outcome `some m` on any positive operator `ρ`. -/
theorem toPMF_map_getD_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {K : ℕ} (hK : 0 < K) (P : POVM (Option (Fin K)) ℂ E)
    {ρ : E →L[ℂ] E} (hρ : ρ.IsPositive) (m : Fin K) :
    P.toPMF ρ (some m) ≤ (P.map (fun o => o.getD ⟨0, hK⟩)).toPMF ρ m := by
  rw [POVM.map_toPMF]
  apply Finset.single_le_sum
  · intro i hi
    exact POVM.toPMF_nonneg P hρ i
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Option.getD_some

/-- Rewrite `ClassicalCode.avgSuccess` directly in terms of `POVM.toPMF`. -/
theorem avgSuccess_eq_sum_toPMF {S : QSystem.{u}} (E : State S → State S) (hE : IsChannel E)
    {n M : ℕ} (c : ClassicalCode S n M) :
    c.avgSuccess E hE =
      (M : ℝ)⁻¹ * ∑ m : Fin M, c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m := by
  simp only [ClassicalCode.avgSuccess, POVM.toPMF_eq]
  rfl

/-- Average error of any `ClassicalCode` is nonnegative (for all `M : ℕ`, including `M = 0`). -/
theorem avgError_nonneg {S : QSystem.{u}} (E : State S → State S) (hE : IsChannel E)
    {n M : ℕ} (c : ClassicalCode S n M) :
    0 ≤ c.avgError E hE := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Native.ClassicalCode.avgError, Native.ClassicalCode.avgSuccess]
  · rw [show c.avgError E hE = 1 - c.avgSuccess E hE from rfl, avgSuccess_eq_sum_toPMF]
    have hle (m : Fin M) :
        c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m ≤ 1 := by
      have hsum := c.decoder.sum_toPMF_eq_one (blockChannel E hE n (c.encoder m)).isDensity
      have hsingle := Finset.single_le_sum
        (fun i (_ : i ∈ Finset.univ) =>
          c.decoder.toPMF_nonneg (blockChannel E hE n (c.encoder m)).isPositive_op i)
        (Finset.mem_univ m)
      rwa [hsum] at hsingle
    have hsum_le :
        (∑ m : Fin M, c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m) ≤ M := by
      calc
        (∑ m : Fin M, c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m)
            ≤ ∑ _m : Fin M, (1 : ℝ) :=
              Finset.sum_le_sum (fun m _ => hle m)
        _ = M := by simp
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hprod :
        (M : ℝ)⁻¹ *
          (∑ m : Fin M, c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m) ≤ 1 := by
      calc
        (M : ℝ)⁻¹ *
            (∑ m : Fin M, c.decoder.toPMF (blockChannel E hE n (c.encoder m)).op m)
            ≤ (M : ℝ)⁻¹ * M :=
              mul_le_mul_of_nonneg_left hsum_le (le_of_lt (inv_pos.mpr hMpos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hMpos)
    linarith

/-- For `K > 0`, rewrite `AxQM.ProductStateCode.avgError` in `1 - K⁻¹ * ∑ toPMF` form,
matching `Native.ClassicalCode.avgError`. -/
theorem productStateCode_avgError_eq {S : QSystem.{u}} {E : State S → State S} {n K : ℕ}
    (hK : 0 < K) (c : ProductStateCode E n K) :
    c.avgError =
      1 - (K : ℝ)⁻¹ * ∑ m : Fin K, c.decoder.toPOVM.toPMF (c.outputCodeword m).op (some m) := by
  simp only [AxQM.ProductStateCode.avgError, AxQM.ProductStateCode.errorProb,
    AxQM.ProductStateCode.successProb, AxQM.Measurement.bornProb]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  field_simp

/-- Promoting a `ProductStateCode` (with `K > 0`) to a `ClassicalCode` does not increase
average error: `(classicalCodeOfProductStateCode hK c).avgError E hE ≤ c.avgError`. -/
theorem avgError_classicalCodeOfProductStateCode_le {S : QSystem.{u}} {E : State S → State S}
    (hE : IsChannel E) {n K : ℕ} (hK : 0 < K) (c : ProductStateCode E n K) :
    (classicalCodeOfProductStateCode hK c).avgError E hE ≤ c.avgError := by
  have hsum :
      (∑ m : Fin K, c.decoder.toPOVM.toPMF (c.outputCodeword m).op (some m)) ≤
        ∑ m : Fin K,
          (c.decoder.toPOVM.map (fun o => o.getD ⟨0, hK⟩)).toPMF
            (blockChannel E hE n (State.piTensor (fun i => c.encoder m i))).op m := by
    apply Finset.sum_le_sum
    intro m hm
    rw [blockChannel_piTensor hE]
    exact toPMF_map_getD_ge hK c.decoder.toPOVM (c.outputCodeword m).isPositive_op m
  rw [productStateCode_avgError_eq hK c]
  rw [show (classicalCodeOfProductStateCode hK c).avgError E hE =
      1 - (classicalCodeOfProductStateCode hK c).avgSuccess E hE from rfl]
  rw [avgSuccess_eq_sum_toPMF]
  change 1 - (K : ℝ)⁻¹ * (∑ m : Fin K,
      (c.decoder.toPOVM.map (fun o => o.getD ⟨0, hK⟩)).toPMF
        (blockChannel E hE n (State.piTensor (fun i => c.encoder m i))).op m) ≤ _
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg K)
  linarith [mul_le_mul_of_nonneg_left hsum hKnonneg]

/-- Any `AxQM` average-achievable product-state rate is achievable in `Native`'s operational
classical-capacity sense (`IsClassicalAchievableRate E hE R`). -/
theorem isClassicalAchievableRate_of_isProductStateAvgAchievableRate {S : QSystem.{u}}
    {E : State S → State S} (hE : IsChannel E) {R : ℝ}
    (hR : IsProductStateAvgAchievableRate E R) :
    IsClassicalAchievableRate E hE R := by
  unfold IsClassicalAchievableRate
  unfold IsProductStateAvgAchievableRate at hR
  rcases hR with ⟨code, hcode⟩
  have hMpos : ∀ n : ℕ, 0 < ⌈Real.exp ((n : ℝ) * R)⌉₊ :=
    fun n => Nat.ceil_pos.mpr (Real.exp_pos _)
  refine ⟨fun n => ⌈Real.exp ((n : ℝ) * R)⌉₊,
    fun n => classicalCodeOfProductStateCode (hMpos n) (code n), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcode
    · exact Filter.Eventually.of_forall (fun n => avgError_nonneg E hE _)
    · exact Filter.Eventually.of_forall (fun n =>
        avgError_classicalCodeOfProductStateCode_le hE (hMpos n) (code n))
  · intro ε hε
    have hbound : ∀ n : ℕ, 1 ≤ n →
        R ≤ Real.log (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) / (n : ℝ) := by
      intro n hn
      have hMn : Real.exp ((n : ℝ) * R) ≤ (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hMposR : (0 : ℝ) < (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) := by
        exact_mod_cast hMpos n
      have hlog : (n : ℝ) * R ≤ Real.log (⌈Real.exp ((n : ℝ) * R)⌉₊ : ℝ) :=
        (Real.le_log_iff_exp_le hMposR).mpr hMn
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hnR]
      simpa [mul_comm] using hlog
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_trans (by linarith) (hbound n hn)

/-! ### Layer 3: Upper bound (`BddAbove`) via distinguishability & degenerate `IsEmpty` edge case -/

/-- Distinguishability bound for an unrestricted (possibly entangled) `ClassicalCode`:
`M * (1 - avgError) ≤ (finrank ℂ S.space) ^ n`. -/
theorem mul_one_sub_avgError_le_finrank {S : QSystem.{u}} (E : State S → State S)
    (hE : IsChannel E) {n M : ℕ} (c : ClassicalCode S n M) :
    (M : ℝ) * (1 - c.avgError E hE) ≤ (Module.finrank ℂ S.space : ℝ) ^ n := by
  have h_nonneg : 0 ≤ (Module.finrank ℂ S.space : ℝ) ^ n := by positivity
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have h_avg : 1 - c.avgError E hE = c.avgSuccess E hE := by
      unfold Native.ClassicalCode.avgError
      ring
    rw [h_avg, avgSuccess_eq_sum_toPMF E hE c]
    have hMreal : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [← mul_assoc, mul_inv_cancel₀ hMreal, one_mul]
    have hbound := Measurement.sum_bornProb_self_le_finrank
      (Measurement.ofPOVM c.decoder)
      (fun m => blockChannel E hE n (c.encoder m))
    simpa only [Measurement.ofPOVM_bornProb, QSystem.finrank_tensorPow_space,
      Nat.cast_pow] using hbound

/-- Every operationally achievable classical rate is bounded above by `log (dim S)`
when `S` has at least one state (`[Nonempty (State S)]`, forcing `dim S ≥ 1`). -/
theorem isClassicalAchievableRate_le_log_finrank {S : QSystem.{u}} [Nonempty (State S)]
    {E : State S → State S} (hE : IsChannel E) {R : ℝ}
    (hR : IsClassicalAchievableRate E hE R) :
    R ≤ Real.log (Module.finrank ℂ S.space : ℝ) := by
  let ρ : State S := Classical.choice inferInstance
  have : Nontrivial S.space := AxQM.State.nontrivial_space ρ
  have hd : 0 < (Module.finrank ℂ S.space : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := S.space))
  unfold IsClassicalAchievableRate at hR
  rcases hR with ⟨M, c, herr, hrate⟩
  by_contra h
  have hRlog : Real.log (Module.finrank ℂ S.space : ℝ) < R := lt_of_not_ge h
  have hε : 0 < (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2 := by linarith
  have hR' : Real.log (Module.finrank ℂ S.space : ℝ) <
      R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2 := by linarith
  have hdexp : (Module.finrank ℂ S.space : ℝ) <
      Real.exp (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2) :=
    Real.lt_exp_of_log_lt hR'
  let q : ℝ := (Module.finrank ℂ S.space : ℝ) /
    Real.exp (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2)
  have hq0 : 0 ≤ q := div_nonneg hd.le (Real.exp_pos _).le
  have hq1 : q < 1 := (div_lt_one (Real.exp_pos _)).mpr hdexp
  have herr_half : ∀ᶠ n in atTop, (c n).avgError E hE < 1 / 2 :=
    (tendsto_order.1 herr).2 (1 / 2) (by norm_num)
  have hrate' := hrate ((R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2) hε
  have hev : ∀ᶠ n in atTop,
      1 ≤ n ∧ (c n).avgError E hE < 1 / 2 ∧
        R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2 ≤
          Real.log (M n) / (n : ℝ) :=
    (eventually_ge_atTop 1).and (herr_half.and hrate')
  have hbound : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ q ^ n := by
    refine hev.mono ?_
    intro n hn
    rcases hn with ⟨hn1, hnhalf, hnrate⟩
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hMpos : 0 < M n := by
      by_contra hM
      have hz : M n = 0 := Nat.eq_zero_of_not_pos hM
      have havg : (c n).avgError E hE = 1 := by
        simp [ClassicalCode.avgError, ClassicalCode.avgSuccess, hz]
      linarith
    have hMposR : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast hMpos
    have hmul : (n : ℝ) *
        (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2) ≤
        Real.log (M n) := by
      calc
        (n : ℝ) * (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2) =
            (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2) * (n : ℝ) :=
          mul_comm _ _
        _ ≤ Real.log (M n) := (le_div_iff₀ hnposR).mp hnrate
    have hexp : Real.exp ((n : ℝ) *
        (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2)) ≤ (M n : ℝ) := by
      calc
        Real.exp ((n : ℝ) *
            (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2)) ≤
            Real.exp (Real.log (M n)) := Real.exp_le_exp.mpr hmul
        _ = (M n : ℝ) := Real.exp_log hMposR
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (c n).avgError E hE := by linarith
    have hL := mul_one_sub_avgError_le_finrank E hE (c n)
    have hMhalf : (M n : ℝ) * (1 / 2 : ℝ) ≤
        (M n : ℝ) * (1 - (c n).avgError E hE) :=
      mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
    have hexpHalf : Real.exp ((n : ℝ) *
        (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2)) * (1 / 2 : ℝ) ≤
        (M n : ℝ) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hexp (by norm_num)
    have hfinal : Real.exp ((n : ℝ) *
        (R - (R - Real.log (Module.finrank ℂ S.space : ℝ)) / 2)) * (1 / 2 : ℝ) ≤
        (Module.finrank ℂ S.space : ℝ) ^ n :=
      hexpHalf.trans (hMhalf.trans hL)
    dsimp [q]
    rw [div_pow, ← Real.exp_natCast_mul]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa [mul_comm] using hfinal
  have hq_lim : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hneg_lim : Tendsto (fun n : ℕ => -q ^ n) atTop (𝓝 0) := by
    simpa using hq_lim.neg
  have hle : (0 : ℝ) ≤ -1 / 2 :=
    le_of_tendsto hneg_lim (hbound.mono fun n hn => by linarith)
  norm_num at hle

/-- The set of operationally achievable classical rates is bounded above whenever
`State S` is nonempty, ensuring `classicalCapacity E hE = sSup ...` obeys `le_csSup`. -/
theorem bddAbove_isClassicalAchievableRate {S : QSystem.{u}} [Nonempty (State S)]
    (E : State S → State S) (hE : IsChannel E) :
    BddAbove {R | IsClassicalAchievableRate E hE R} := by
  refine ⟨Real.log (Module.finrank ℂ S.space : ℝ), ?_⟩
  rintro R hR
  exact isClassicalAchievableRate_le_log_finrank hE hR

/-- If `State S` is empty (0-dimensional Hilbert space), then `State (S.tensorPow n)` is
also empty for every block length `n ≥ 1`. -/
theorem isEmpty_state_tensorPow_of_isEmpty {S : QSystem.{u}} (h : IsEmpty (State S))
    {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (State (S.tensorPow n)) := by
  apply IsEmpty.mk
  intro τ
  have : Nontrivial (S.tensorPow n).space := τ.nontrivial_space
  have hpos : 0 < Module.finrank ℂ (S.tensorPow n).space := Module.finrank_pos
  rw [QSystem.finrank_tensorPow_space] at hpos
  have hbase : 0 < Module.finrank ℂ S.space := by
    by_contra hnot
    have hz : Module.finrank ℂ S.space = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hz, zero_pow (Nat.ne_of_gt hn)] at hpos
    exact (lt_irrefl 0) hpos
  have : Nontrivial S.space := Module.nontrivial_of_finrank_pos hbase
  exact h.false (AxQM.maximallyMixedState S)

/-- On an empty state space, `channelHolevoSet F = ∅`, so `channelHolevo F = 0`. -/
theorem channelHolevo_eq_zero_of_isEmpty {S : QSystem.{u}} (h : IsEmpty (State S))
    (F : State S → State S) :
    channelHolevo F = 0 := by
  have hset : channelHolevoSet F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    unfold channelHolevoSet at hx
    rcases hx with ⟨k, p, hp, hs, ρ, rfl⟩
    have hk : 0 < k := by
      by_contra hknot
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hknot
      subst k
      simp at hs
    exact h.false (ρ ⟨0, hk⟩)
  rw [channelHolevo, hset]
  exact Real.sSup_empty

/-- On an empty state space, no rate is operationally achievable, so `classicalCapacity = 0`. -/
theorem classicalCapacity_eq_zero_of_isEmpty {S : QSystem.{u}} (h : IsEmpty (State S))
    (E : State S → State S) (hE : IsChannel E) :
    classicalCapacity E hE = 0 := by
  have hset : {R | IsClassicalAchievableRate E hE R} = ∅ := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨M, c, herr, hrate⟩
    have hM : ∀ n, 1 ≤ n → M n = 0 := by
      intro n hn
      have : IsEmpty (State (S.tensorPow n)) := isEmpty_state_tensorPow_of_isEmpty h hn
      by_contra hMn
      have hpos : 0 < M n := Nat.pos_of_ne_zero hMn
      exact IsEmpty.false ((c n).encoder ⟨0, hpos⟩)
    have havg : ∀ n, 1 ≤ n → (c n).avgError E hE = 1 := by
      intro n hn
      have hz : ∀ (m : ℕ) (c0 : ClassicalCode S n m), m = 0 → c0.avgError E hE = 1 := by
        intro m c0 hm
        cases hm
        simp [ClassicalCode.avgError, ClassicalCode.avgSuccess]
      exact hz (M n) (c n) (hM n hn)
    have hev : (fun n => (c n).avgError E hE) =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact havg n hn
    have herr1 : Tendsto (fun n => (c n).avgError E hE) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' hev.symm
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique herr herr1
    norm_num at h01
  rw [classicalCapacity, hset, Real.sSup_empty]

/-! ### Layer 4: HSW Direct Coding Assembly -/

/-- `Native.channelHolevo` and `AxQM.channelHolevoChi` coincide definitionally (`rfl`). -/
theorem channelHolevo_eq_channelHolevoChi {S : QSystem.{u}} (F : State S → State S) :
    channelHolevo F = AxQM.channelHolevoChi F := by
  rfl

/-- HSW direct coding inequality on any system with nonempty state space (`dim S ≥ 1`):
`channelHolevo E ≤ classicalCapacity E hE`. -/
theorem channelHolevo_le_classicalCapacity_of_nonempty {S : QSystem.{u}} [Nonempty (State S)]
    (E : State S → State S) (hE : IsChannel E) :
    channelHolevo E ≤ classicalCapacity E hE := by
  unfold classicalCapacity
  apply le_of_forall_lt_imp_le_of_dense
  intro R hR
  rw [channelHolevo_eq_channelHolevoChi] at hR
  exact le_csSup (bddAbove_isClassicalAchievableRate E hE)
    (isClassicalAchievableRate_of_isProductStateAvgAchievableRate hE
      (AxQM.isProductStateAvgAchievableRate_of_lt_channelHolevoChi hR))

end HSWDirect

open HSWDirect

/-! ## Generic coding theorems -/

/-- HSW direct part: the one-shot Holevo information is achievable (Wilde Thm 20.3.1, `≥`). -/
theorem channelHolevo_le_classicalCapacity (E : State S → State S) (hE : IsChannel E) :
    channelHolevo E ≤ classicalCapacity E hE := by
  rcases isEmpty_or_nonempty (State S) with h | h
  · rw [channelHolevo_eq_zero_of_isEmpty h E,
      classicalCapacity_eq_zero_of_isEmpty h E hE]
  · exact channelHolevo_le_classicalCapacity_of_nonempty E hE

-- `classicalCapacity_le_channelHolevo_of_additive` (HSW converse under additivity) is proved
-- in `Native/Coding/Converse.lean`.

end Native
