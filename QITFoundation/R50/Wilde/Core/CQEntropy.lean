import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.QA.NC.Ch11.Subadditivity
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Wilde.Core.TensorChannelExt
import AxQM.Postulates.API.MeasurementOperation
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Measurement
import QITFoundation.R50.QA.Postulates.StateSpace
import AxQM.Postulates.API.UnreadMeasurement
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import AxQM.Postulates.API.MeasurementTransportBornProb
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.API.ProjectiveMeasurement
import ToMathlib.Analysis.InnerProductSpace.RankOneTrace
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Purity

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap (adjoint)
noncomputable section

namespace AxQM.Measurement

theorem opElement_eq_zero_of_bornProb_eq_zero {S : QSystem} {ι : Type*} [Fintype ι]
    (m : Measurement ι S) (ρ : State S) (i : ι) (h : m.bornProb ρ i = 0) :
    m.opElement ρ i = 0 := by
  refine Wilde.Core.ContinuousLinearMap.IsPositive.eq_zero_of_re_trace_eq_zero' (m.opElement_isPositive ρ i) ?_
  rw [← Measurement.bornProb_eq_trace_opElement, h]
  simp only [Complex.ofReal_zero, RCLike.re_to_complex, Complex.zero_re]

end AxQM.Measurement

namespace Wilde.Core
open AxQM
variable {S T : QSystem} {ι : Type*} [Fintype ι]

def basisPure (b : OrthonormalBasis ι ℂ T.space) (i : ι) : PureState T :=
  ⟨b i, b.orthonormal.1 i⟩

@[simp] theorem basisPure_vec (b : OrthonormalBasis ι ℂ T.space) (i : ι) :
    (basisPure b i).vec = b i := rfl

def basisMeasRight (b : OrthonormalBasis ι ℂ T.space) (S : QSystem) : Measurement ι (S ⊗ T) :=
  (Measurement.ofOrthonormalBasis b).onRight S

def cqCond (b : OrthonormalBasis ι ℂ T.space) (ρ : State (S ⊗ T)) (i : ι) : State S :=
  if h : (basisMeasRight b S).bornProb ρ i ≠ 0 then
    ((basisMeasRight b S).postMeasurement ρ i h).reducedLeft else ρ.reducedLeft

set_option backward.isDefEq.respectTransparency false in
theorem postMeasurement_onRight_op_toLinearMap (m : Measurement ι T) (ρ : State (S ⊗ T)) (j : ι)
    (h : (m.onRight S).bornProb ρ j ≠ 0) :
    ((m.onRight S).postMeasurement ρ j h).op.toLinearMap
      = (((m.onRight S).bornProb ρ j : ℝ) : ℂ)⁻¹ •
          (TensorProduct.map LinearMap.id (↑(m.op j) : T.space →ₗ[ℂ] T.space) ∘ₗ
            ρ.op.toLinearMap ∘ₗ TensorProduct.map LinearMap.id
              (LinearMap.adjoint (↑(m.op j) : T.space →ₗ[ℂ] T.space))) := by
  rw [Measurement.postMeasurement_op_eq_bornProb_smul_opElement]
  let f : S.space ⊗[ℂ] T.space →L[ℂ] S.space ⊗[ℂ] T.space := ρ.op
  change (((m.onRight S).bornProb ρ j : ℂ)⁻¹ •
    ((TensorProduct.mapL (1 : S.space →L[ℂ] S.space) (m.op j)).comp
      (f.comp (adjoint (TensorProduct.mapL (1 : S.space →L[ℂ] S.space) (m.op j)))))).toLinearMap =
    (((m.onRight S).bornProb ρ j : ℂ)⁻¹ •
      (TensorProduct.map LinearMap.id (m.op j).toLinearMap ∘ₗ f.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (LinearMap.adjoint (m.op j).toLinearMap)))
  rw [TensorProduct.adjoint_mapL, ContinuousLinearMap.adjoint_one]
  simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_comp,
    TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
    Module.End.one_eq_id, ContinuousLinearMap.adjoint_toLinearMap]

theorem reducedRight_postMeasurement_onRight_op (m : Measurement ι T) (ρ : State (S ⊗ T)) (j : ι)
    (h : (m.onRight S).bornProb ρ j ≠ 0) :
    ((m.onRight S).postMeasurement ρ j h).reducedRight.op
      = (((m.onRight S).bornProb ρ j : ℝ) : ℂ)⁻¹ •
          ((m.op j).comp (ρ.reducedRight.op.comp (adjoint (m.op j)))) := by
  rw [State.reducedRight_op, postMeasurement_onRight_op_toLinearMap, LinearMap.partialTraceLeft_smul,
    LinearMap.partialTraceLeft_tensorMap_id_comp]
  apply ContinuousLinearMap.coe_injective
  rw [LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.adjoint_toLinearMap, State.reducedRight_op,
    LinearMap.coe_toContinuousLinearMap]
  congr 2
  exact LinearMap.partialTraceLeft_comp_tensorMap_id (stdOrthonormalBasis ℂ S.space)
    (LinearMap.adjoint (↑(m.op j) : T.space →ₗ[ℂ] T.space)) ρ.op.toLinearMap

theorem reducedRight_postMeasurement_basisMeasRight (b : OrthonormalBasis ι ℂ T.space)
    (ρ : State (S ⊗ T)) (i : ι) (h : (basisMeasRight b S).bornProb ρ i ≠ 0) :
    ((basisMeasRight b S).postMeasurement ρ i h).reducedRight = (basisPure b i).toState := by
  have hq : ((Measurement.ofOrthonormalBasis b).onRight S).bornProb ρ i
      = (⟪b i, ρ.reducedRight.op (b i)⟫_ℂ).re := by
    rw [Measurement.bornProb_onRight_reducedRight, Measurement.bornProb_ofOrthonormalBasis]
  have hre : (((⟪b i, ρ.reducedRight.op (b i)⟫_ℂ).re : ℝ) : ℂ) =
      ⟪b i, ρ.reducedRight.op (b i)⟫_ℂ :=
    (Complex.eq_re_of_ofReal_le (r := 0)
      (by simpa using ρ.reducedRight.isPositive_op.inner_nonneg_right (b i))).symm
  apply State.ext
  rw [PureState.toState_op, basisPure_vec]
  unfold basisMeasRight at h ⊢
  rw [reducedRight_postMeasurement_onRight_op, Measurement.ofOrthonormalBasis_op,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp_rankOne, smul_smul, hq, hre,
    inv_mul_cancel₀ (by rw [← hre, ← hq]; exact_mod_cast h), one_smul]

theorem postMeasurement_basisMeasRight_eq_tmul (b : OrthonormalBasis ι ℂ T.space)
    (ρ : State (S ⊗ T)) (i : ι) (h : (basisMeasRight b S).bornProb ρ i ≠ 0) :
    (basisMeasRight b S).postMeasurement ρ i h =
      (cqCond b ρ i).tmul (basisPure b i).toState := by
  rw [cqCond, dite_eq_left h, ← reducedRight_postMeasurement_basisMeasRight b ρ i h]
  exact State.eq_tmul_of_isPure_reducedRight _
    (by rw [reducedRight_postMeasurement_basisMeasRight b ρ i h]; exact ⟨_, rfl⟩)

theorem unreadState_basisMeasRight_eq_mix (b : OrthonormalBasis ι ℂ T.space) (ρ : State (S ⊗ T)) :
    (basisMeasRight b S).unreadState ρ =
      State.mix ((basisMeasRight b S).bornProb ρ) ((basisMeasRight b S).bornProb_nonneg ρ)
        ((basisMeasRight b S).sum_bornProb_eq_one ρ)
        (fun i => (cqCond b ρ i).tmul (basisPure b i).toState) := by
  apply State.ext
  rw [Measurement.unreadState_op_eq_sum_opElement, State.mix_op]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (basisMeasRight b S).bornProb ρ i = 0
  · rw [h, Complex.ofReal_zero, zero_smul, Measurement.opElement_eq_zero_of_bornProb_eq_zero _ ρ i h]
  · rw [← postMeasurement_basisMeasRight_eq_tmul b ρ i h,
      Measurement.postMeasurement_op_eq_bornProb_smul_opElement, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

theorem cqCond_tmul_op_mul_eq_zero (b : OrthonormalBasis ι ℂ T.space) (ρ : State (S ⊗ T)) :
    Pairwise fun i j => ((cqCond b ρ i).tmul (basisPure b i).toState).op *
      ((cqCond b ρ j).tmul (basisPure b j).toState).op = 0 := by
  intro i j hij
  rw [State.tmul_op, State.tmul_op, PureState.toState_op, PureState.toState_op, basisPure_vec, basisPure_vec]
  change (TensorProduct.mapL _ _).comp (TensorProduct.mapL _ _) = 0
  rw [← TensorProduct.mapL_comp, InnerProductSpace.rankOne_comp_rankOne, b.orthonormal.2 hij,
    zero_smul, TensorProduct.mapL_zero_right]

theorem vonNeumannEntropy_unreadState_basisMeasRight (b : OrthonormalBasis ι ℂ T.space)
    (ρ : State (S ⊗ T)) :
    ((basisMeasRight b S).unreadState ρ).vonNeumannEntropy =
      Real.entropy ((basisMeasRight b S).bornProb ρ) +
        ∑ i, (basisMeasRight b S).bornProb ρ i * (cqCond b ρ i).vonNeumannEntropy := by
  rw [unreadState_basisMeasRight_eq_mix,
    State.vonNeumannEntropy_mix_eq_of_pairwise_op_mul_eq_zero _ _ _ _ (cqCond_tmul_op_mul_eq_zero b ρ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [State.vonNeumannEntropy_tmul, PureState.vonNeumannEntropy_toState_eq_zero, add_zero]

end Wilde.Core
