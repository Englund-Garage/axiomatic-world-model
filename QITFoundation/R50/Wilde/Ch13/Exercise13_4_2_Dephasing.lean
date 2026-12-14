/- Wilde, Exercise 13.4.2: dephasing and its reference extension.
Port of the Apache-2.0 formalization of Wilde's text by the same author. -/
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.Concrete.Pauli
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import AxQM.Concrete.Rotation
import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import AxQM.NC.Ch8.Problem8_3
import QITFoundation.R50.QA.Postulates.API.BlochRotationGate
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.BellBasis
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.BellReducedState
import AxQM.Postulates.API.CnotPauliPropagation
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.API.CompositeStateEvolution
import AxQM.Postulates.SystemIso
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.API.EvolutionTensorHom
import AxQM.Postulates.API.MeasurementOperation
import QITFoundation.R50.QA.Postulates.Measurement
import QITFoundation.R50.QA.Postulates.StateSpace
import AxQM.Postulates.API.Mixture
import AxQM.Postulates.API.OneBitTeleportation
import QITFoundation.R50.QA.Postulates.API.Teleportation
import AxQM.Postulates.API.ProjectorPinching
import Mathlib.Tactic.Module
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.API.Swap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import AxQM.Postulates.API.UnreadMeasurement
import QITFoundation.R50.Wilde.Ch04.Exercise4_7_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.CQEntropy
import QITFoundation.R50.Wilde.Core.TensorChannelExt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace Wilde.Ch13
open Wilde.Core AxQM

noncomputable def dephasingChannelBook (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State qubit → State qubit :=
  (pauliChannel (Wilde.Ch04.dephasingProb p) (Wilde.Ch04.dephasingProb_nonneg hp0 hp1)
    (Wilde.Ch04.dephasingProb_sum p)).apply

def dephasingWeights (p : ℝ) : Fin 2 → ℝ := ![1 - p, p]

theorem dephasingWeights_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ i, 0 ≤ dephasingWeights p i := by
  intro i; fin_cases i <;> simp [dephasingWeights] <;> linarith

theorem dephasingWeights_sum (p : ℝ) : ∑ i, dephasingWeights p i = 1 := by
  simp [dephasingWeights, Fin.sum_univ_two]

theorem entropy_dephasingWeights (p : ℝ) : Real.entropy (dephasingWeights p) = Real.binEntropy p := by
  rw [Real.entropy_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Fin.sum_univ_two]
  simp [dephasingWeights, add_comm]

noncomputable def dephasingUnitary : Evolution qubit := pauliChannelUnitary 3
noncomputable def dephasingTensor : Evolution (qubit ⊗ qubit) := Evolution.tmul Evolution.id dephasingUnitary

theorem rotAxisGate_zero_evolve (n : Fin 3 → ℝ) (ρ : State qubit) : (rotAxisGate n 0).evolve ρ = ρ := by
  have h : rotAxisGate n 0 = Evolution.id := by
    apply Evolution.ext
    rw [rotAxisGate_op, Concrete.rotAxis_zero, map_one, Evolution.id_op]; rfl
  rw [h, Evolution.evolve_id]

theorem pauliChannel_apply_op (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (σ : State qubit) :
    ((pauliChannel w hw hs).apply σ).op =
      ∑ i : Fin 4, (w i : ℂ) • ((pauliChannelUnitary i).evolve σ).op := by
  rw [RandomUnitaryChannel.apply_eq_mix, State.mix_op]
  rfl

theorem pauliChannelUnitary_zero_evolve (σ : State qubit) :
    (pauliChannelUnitary 0).evolve σ = σ := by
  rw [show pauliChannelUnitary 0 = rotAxisGate ![1, 0, 0] 0 from rfl, rotAxisGate_zero_evolve]

theorem sum_fin_four_eq_zero_add_three {M : Type*} [AddCommMonoid M] (f : Fin 4 → M)
    (h1 : f 1 = 0) (h2 : f 2 = 0) : ∑ i : Fin 4, f i = f 0 + f 3 := by
  rw [Fin.sum_univ_four, h1, h2, add_zero, add_zero]

theorem dephasingChannelBook_eq_mix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : State qubit) :
    dephasingChannelBook p hp0 hp1 σ
      = State.mix (dephasingWeights p) (dephasingWeights_nonneg hp0 hp1) (dephasingWeights_sum p)
          ![σ, dephasingUnitary.evolve σ] := by
  apply State.ext
  rw [dephasingChannelBook, pauliChannel_apply_op, State.mix_op, Fin.sum_univ_two]
  rw [sum_fin_four_eq_zero_add_three _
    (by simp [Wilde.Ch04.dephasingProb])
    (by simp [Wilde.Ch04.dephasingProb])]
  simp only [Wilde.Ch04.dephasingProb, dephasingWeights, dephasingUnitary,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_three, pauliChannelUnitary_zero_evolve]

noncomputable def dephasingMix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    State (qubit ⊗ qubit) :=
  State.mix (dephasingWeights p) (dephasingWeights_nonneg hp0 hp1) (dephasingWeights_sum p)
    ![ρ, dephasingTensor.evolve ρ]

noncomputable def dephasingSuperop (p : ℝ) :
    ((qubit ⊗ qubit).space →L[ℂ] (qubit ⊗ qubit).space) →ₗ[ℂ] ((qubit ⊗ qubit).space →L[ℂ] (qubit ⊗ qubit).space) where
  toFun X := ((1 - p : ℝ) : ℂ) • X
    + (p : ℂ) • dephasingTensor.op.comp (X.comp (ContinuousLinearMap.adjoint dephasingTensor.op))
  map_add' X Y := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add]
    abel
  map_smul' c X := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_add, smul_smul, RingHom.id_apply,
      mul_comm c]

theorem dephasingMix_op (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    (dephasingMix p hp0 hp1 ρ).op = dephasingSuperop p ρ.op := by
  rw [dephasingMix, State.mix_op, Fin.sum_univ_two]
  simp only [dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one, dephasingSuperop, LinearMap.coe_mk,
    AddHom.coe_mk, Evolution.evolve_op]

theorem isTensorChannel_dephasing_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (NR : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNR : IsTensorChannel id (dephasingChannelBook p hp0 hp1) NR) (ρ : State (qubit ⊗ qubit)) :
    NR ρ = dephasingMix p hp0 hp1 ρ := by
  obtain ⟨⟨Φ, -, -, hΦ⟩, hprod⟩ := hNR
  have hext : Φ = dephasingSuperop p := by
    apply superoperator_ext_of_forall_tmul
    intro σ τ
    rw [← State.tmul_op, ← hΦ, hprod, State.tmul_op, id, dephasingChannelBook_eq_mix, ← State.tmul_op,
      ← dephasingMix_op p hp0 hp1, State.tmul_mix, dephasingMix]
    have hf : (fun i => σ.tmul (![τ, dephasingUnitary.evolve τ] i))
        = ![σ.tmul τ, dephasingTensor.evolve (σ.tmul τ)] := by
      funext i
      fin_cases i
      · rfl
      · show σ.tmul (dephasingUnitary.evolve τ) = dephasingTensor.evolve (σ.tmul τ)
        rw [dephasingTensor, Evolution.tmul_evolve, Evolution.evolve_id]
    rw [hf]
  apply State.ext
  rw [hΦ, hext, dephasingMix_op]

noncomputable def bellPhiFamily : Fin 2 → PureState (qubit ⊗ qubit) := ![bellState 0 0, bellState 1 0]

theorem rotAxis_axisZ_pi : Concrete.rotAxis ![0, 0, 1] Real.pi = (-Complex.I) • Concrete.pauliZ := by
  rw [Concrete.rotAxis_eq_of_unit (by simp), Concrete.pauliDot_axisZ]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem dephasingUnitary_op : dephasingUnitary.op = (-Complex.I) • pauliZGate.op := by
  rw [dephasingUnitary, show pauliChannelUnitary 3 = rotAxisGate ![0, 0, 1] Real.pi from rfl,
    rotAxisGate_op, pauliZGate_op, rotAxis_axisZ_pi, map_smul]
  rfl

theorem dephasingUnitary_evolve (ρ : State qubit) : dephasingUnitary.evolve ρ = pauliZGate.evolve ρ :=
  Evolution.evolve_eq_of_op_eq_phase_smul _ _ (by simp) dephasingUnitary_op ρ

theorem dephasingTensor_evolve (ρ : State (qubit ⊗ qubit)) :
    dephasingTensor.evolve ρ = (Evolution.tmul Evolution.id pauliZGate).evolve ρ := by
  refine Evolution.evolve_eq_of_op_eq_phase_smul _ _ (c := -Complex.I) (by simp) ?_ ρ
  rw [dephasingTensor, Evolution.tmul_op, Evolution.tmul_op, dephasingUnitary_op,
    TensorProduct.mapL_smul_right]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem tmul_id_pauliZ_evolvePure_bellState :
    (Evolution.tmul Evolution.id pauliZGate).evolvePure (bellState 0 0) = bellState 1 0 := by
  apply PureState.ext
  change (Evolution.tmul Evolution.id pauliZGate).op (bellBasisVec 0 0) = bellBasisVec 1 0
  dsimp only [bellBasisVec, PureState.tmul]
  simp only [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
    Evolution.tmul_op_tmul, Evolution.id_op, one_apply_eq_self, pauliZGate_op_apply_qubitBasis,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, Fin.zero_add,
    TensorProduct.tmul_neg]

theorem dephasingTensor_evolve_bellState :
    dephasingTensor.evolve (bellState 0 0).toState = (bellState 1 0).toState := by
  rw [dephasingTensor_evolve, ← toState_evolvePure, tmul_id_pauliZ_evolvePure_bellState]

theorem dephasing_tensor_bellState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (NR : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNR : IsTensorChannel id (dephasingChannelBook p hp0 hp1) NR) :
    NR (bellState 0 0).toState
      = State.mix (dephasingWeights p) (dephasingWeights_nonneg hp0 hp1) (dephasingWeights_sum p)
          (fun i => (bellPhiFamily i).toState) := by
  rw [isTensorChannel_dephasing_apply p hp0 hp1 NR hNR, dephasingMix, dephasingTensor_evolve_bellState]
  congr 1
  funext i
  fin_cases i <;> rfl

noncomputable def dephasingTwirl (ρ : State (qubit ⊗ qubit)) : State (qubit ⊗ qubit) :=
  dephasingMix (1 / 2) (by norm_num) (by norm_num) ρ

noncomputable def qubitONB : OrthonormalBasis (Fin 2) ℂ qubit.space := EuclideanSpace.basisFun (Fin 2) ℂ

theorem qubitONB_apply (i : Fin 2) : qubitONB i = (qubitBasis i).vec :=
  EuclideanSpace.basisFun_apply (Fin 2) ℂ i

noncomputable abbrev rightProj (i : Fin 2) : (qubit ⊗ qubit).space →L[ℂ] (qubit ⊗ qubit).space :=
  TensorProduct.mapL (1 : qubit.space →L[ℂ] qubit.space)
    (InnerProductSpace.rankOne ℂ (qubitBasis i).vec (qubitBasis i).vec)

theorem rightProj_zero_add_one : rightProj 0 + rightProj 1 = 1 := by
  have h := sum_rankOne_qubitBasis_eq_one
  rw [Fin.sum_univ_two] at h
  change TensorProduct.mapL (1 : qubit.space →L[ℂ] qubit.space)
      (InnerProductSpace.rankOne ℂ (qubitBasis 0).vec (qubitBasis 0).vec) +
    TensorProduct.mapL (1 : qubit.space →L[ℂ] qubit.space)
      (InnerProductSpace.rankOne ℂ (qubitBasis 1).vec (qubitBasis 1).vec) = 1
  rw [← TensorProduct.mapL_add_right, h, TensorProduct.mapL_one]

theorem tmul_id_pauliZ_op : (Evolution.tmul Evolution.id pauliZGate).op = rightProj 0 - rightProj 1 := by
  rw [Evolution.tmul_op, Evolution.id_op, pauliZGate_op_eq_rankOne_sub]
  exact TensorProduct.mapL_sub_right _ _ _

theorem adjoint_rightProj (i : Fin 2) : ContinuousLinearMap.adjoint (rightProj i) = rightProj i := by
  refine (TensorProduct.mapL_adjoint _ _).trans ?_
  rw [InnerProductSpace.adjoint_rankOne, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  rfl

theorem dephasingTwirl_op (ρ : State (qubit ⊗ qubit)) :
    (dephasingTwirl ρ).op = (1 / 2 : ℂ) • ρ.op + (1 / 2 : ℂ) • ((rightProj 0 - rightProj 1) * ρ.op * (rightProj 0 - rightProj 1)) := by
  rw [dephasingTwirl, dephasingMix, State.mix_op, Fin.sum_univ_two]
  simp only [dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one, dephasingTensor_evolve, Evolution.evolve_op,
    tmul_id_pauliZ_op, map_sub, adjoint_rightProj]
  push_cast
  rw [show ((1 : ℂ) - 1 / 2) = 1 / 2 by norm_num]
  rfl

theorem unreadState_basisMeasRight_qubitONB_op (ρ : State (qubit ⊗ qubit)) :
    ((basisMeasRight qubitONB qubit).unreadState ρ).op
      = rightProj 0 * ρ.op * rightProj 0 + rightProj 1 * ρ.op * rightProj 1 := by
  rw [Measurement.unreadState_op_eq_sum_opElement, Fin.sum_univ_two]
  simp only [Measurement.opElement, ContinuousLinearMap.postOp, basisMeasRight, Measurement.onRight,
    Measurement.ofOrthonormalBasis_op, qubitONB_apply]
  rw [← rightProj, ← rightProj, adjoint_rightProj, adjoint_rightProj]
  rfl

theorem dephasingTwirl_eq_unreadState (ρ : State (qubit ⊗ qubit)) :
    dephasingTwirl ρ = (basisMeasRight qubitONB qubit).unreadState ρ := by
  apply State.ext
  rw [dephasingTwirl_op, unreadState_basisMeasRight_qubitONB_op]
  have key := projPinching_two_eq_reflection_mix (rightProj 1) ρ.op
  have h0 : (1 : (qubit ⊗ qubit).space →L[ℂ] (qubit ⊗ qubit).space) - rightProj 1 = rightProj 0 := by
    rw [← rightProj_zero_add_one]; abel
  have hZ : (1 : (qubit ⊗ qubit).space →L[ℂ] (qubit ⊗ qubit).space) - (2 : ℂ) • rightProj 1
      = rightProj 0 - rightProj 1 := by
    rw [← rightProj_zero_add_one, two_smul]; abel
  rw [h0, hZ] at key
  rw [← key, add_comm]

theorem dephasingTensor_evolve_evolve (ρ : State (qubit ⊗ qubit)) :
    dephasingTensor.evolve (dephasingTensor.evolve ρ) = ρ := by
  rw [dephasingTensor_evolve, dephasingTensor_evolve, ← Evolution.evolve_comp, Evolution.tmul_comp,
    Evolution.id_comp, pauliZGate_comp_pauliZGate, Evolution.id_tmul_id, Evolution.evolve_id]

end Wilde.Ch13
