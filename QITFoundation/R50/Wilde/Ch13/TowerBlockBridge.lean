import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.SystemIsoCongrTmul
import QITFoundation.R50.QA.Postulates.API.TensorPowSplit
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import QITFoundation.R50.Wilde.Core.Coding.TensorPowerSplit
import QITFoundation.R50.Wilde.Core.TensorComplementCorrelation

/-! # Tower-to-block bridge
Ported from the Apache-2.0 formalization of Wilde's text by the same author.
Wilde, Quantum Information Theory, Chapter 13, §13.4: identify the iterated
register with the symmetric block and transport its memoryless channel.
-/

namespace Wilde.Ch13
open AxQM Wilde.Core.Coding
open scoped TensorProduct
noncomputable section
universe u
variable {S : QSystem.{u}}

/-- Identify the tower with the `(n+1)`-fold block, placing the head on the last wire. -/
noncomputable def towerIso (S : QSystem.{u}) :
    (n : ℕ) → (iterSystem.{u} S n ≃ₛ S ^⊗ₛ (n + 1))
  | 0 => QSystem.tensorPowOne S
  | n + 1 =>
      (((QSystem.Iso.refl S).tmul (towerIso S n)).trans
        ((QSystem.Iso.comm S (S ^⊗ₛ (n + 1))).trans
          (((QSystem.Iso.refl (S ^⊗ₛ (n + 1))).tmul (QSystem.tensorPowOne S)).trans
            (QSystem.tensorPowAdd S (n + 1) 1).symm)))

/-- The memoryless block channel read on the tower register. -/
noncomputable def towerBlockChannel (E : State S → State S) (hE : IsChannel E) (n : ℕ) :
    State (iterSystem.{u} S n) → State (iterSystem.{u} S n) :=
  fun ρ => (blockChannel E hE (n + 1) (ρ.congr (towerIso S n))).congr (towerIso S n).symm

/-- Transport preserves the channel property at every tower level. -/
theorem isChannel_towerBlockChannel {E : State S → State S} (hE : IsChannel E) (n : ℕ) :
    IsChannel (towerBlockChannel E hE n) :=
  isChannel_congrTransport (towerIso S n).symm
    (by simpa using isChannel_blockChannel hE (n + 1))

/-- At level zero the transported channel is the original channel. -/
theorem towerBlockChannel_zero {E : State S → State S} (hE : IsChannel E) :
    towerBlockChannel E hE 0 = E := by
  change (fun ρ : State S => _) = E
  funext ρ
  show (blockChannel E hE 1 (ρ.congr (QSystem.tensorPowOne S))).congr
      (QSystem.tensorPowOne S).symm = E ρ
  rw [blockChannel_tensorPowOne_congr, State.congr_symm_congr]

/-- Each successive level tensors the original channel with the preceding level. -/
theorem isTensorChannel_towerBlockChannel {E : State S → State S} (hE : IsChannel E) (n : ℕ) :
    IsTensorChannel E (towerBlockChannel E hE n) (towerBlockChannel E hE (n + 1)) := by
  refine ⟨isChannel_towerBlockChannel hE (n + 1), fun ρ σ => ?_⟩
  have hinj : ∀ x y : State (iterSystem.{u} S (n + 1)),
      State.congr (towerIso S (n + 1)) x = State.congr (towerIso S (n + 1)) y → x = y := by
    intro x y h
    have h2 := congrArg (fun z => State.congr (towerIso S (n + 1)).symm z) h
    simpa only [State.congr_symm_congr] using h2
  refine hinj _ _ ?_
  show ((blockChannel E hE (n + 1 + 1)
      ((ρ.tmul σ).congr (towerIso S (n + 1)))).congr
        (towerIso S (n + 1)).symm).congr (towerIso S (n + 1))
    = ((E ρ).tmul ((blockChannel E hE (n + 1)
        (σ.congr (towerIso S n))).congr (towerIso S n).symm)).congr
          (towerIso S (n + 1))
  rw [State.congr_congr_symm]
  -- Fix the tensor spelling before applying the transport dictionary.
  show blockChannel E hE (n + 1 + 1) ((ρ.tmul σ).congr
      ((((QSystem.Iso.refl S).tmul (towerIso S n)).trans
        ((QSystem.Iso.comm S (S ^⊗ₛ (n + 1))).trans
          (((QSystem.Iso.refl (S ^⊗ₛ (n + 1))).tmul (QSystem.tensorPowOne S)).trans
            (QSystem.tensorPowAdd S (n + 1) 1).symm)))))
    = ((E ρ).tmul ((blockChannel E hE (n + 1)
        (σ.congr (towerIso S n))).congr (towerIso S n).symm)).congr
      ((((QSystem.Iso.refl S).tmul (towerIso S n)).trans
        ((QSystem.Iso.comm S (S ^⊗ₛ (n + 1))).trans
          (((QSystem.Iso.refl (S ^⊗ₛ (n + 1))).tmul (QSystem.tensorPowOne S)).trans
            (QSystem.tensorPowAdd S (n + 1) 1).symm))))
  rw [State.congr_trans, State.congr_trans, State.congr_trans, State.congr_tmul,
    State.congr_refl, Wilde.Core.congr_comm_tmul, State.congr_tmul, State.congr_refl,
    State.congr_trans, State.congr_trans, State.congr_trans, State.congr_tmul,
    State.congr_refl, Wilde.Core.congr_comm_tmul, State.congr_tmul, State.congr_refl,
    State.congr_congr_symm]
  rw [← blockChannel_tensorPowOne_congr hE ρ,
    ← blockChannel_tensorPowAdd_congr hE (n + 1) 1
      (State.congr (towerIso S n) σ) (State.congr (QSystem.tensorPowOne S) ρ),
    State.congr_symm_congr]

end
end Wilde.Ch13
