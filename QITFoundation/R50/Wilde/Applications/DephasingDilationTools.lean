import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.OperatorSumDilation
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Wilde.Core.ChannelDilationBetween
import QITFoundation.R50.Wilde.Core.LeftDilation
import QITFoundation.R50.Wilde.Core.PTraceQ

/-! Diagonal Kraus dilations, ported from the Wilde formalization (Apache-2.0).
The environment prepares the Kraus coefficient vector for each measured system basis state.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct

namespace Wilde.Applications
noncomputable section

variable {S E : QSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Regroup a diagonal Kraus isometry by its system basis. -/
theorem stinespringIsometryOf_eq_leftDilation_of_diagonal
    (bS : OrthonormalBasis ι ℂ S.space) (bE : OrthonormalBasis κ ℂ E.space)
    (A : κ → S.space →L[ℂ] S.space) (a : κ → ι → ℂ)
    (hA : ∀ k i, A k (bS i) = a k i • bS i) :
    Wilde.Core.stinespringIsometryOf bE A =
      (LinearMap.leftDilation bS (fun i =>
        (rankOne ℂ (∑ k, a k i • bE k) (bS i)).toLinearMap)).toContinuousLinearMap := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply bS.toBasis.ext
  intro i
  change LinearMap.krausDilation bE (fun k => (A k).toLinearMap) (bS i) =
    LinearMap.leftDilation bS (fun j =>
      (rankOne ℂ (∑ k, a k j • bE k) (bS j)).toLinearMap) (bS i)
  simp only [LinearMap.krausDilation_apply, ContinuousLinearMap.coe_coe, hA,
    LinearMap.leftDilation, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.embedLeft, TensorProduct.mk_apply, rankOne_apply]
  rw [Finset.sum_eq_single i]
  · simp only [bS.inner_eq_ite, ↓reduceIte, one_smul]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · intro j _ hji
    simp [bS.inner_eq_ite, hji]
  · simp

/-- The environment of a diagonal Kraus family measures the input basis and prepares a vector. -/
theorem partialTraceLeftQ_stinespringIsometryOf_conj_of_diagonal
    (bS : OrthonormalBasis ι ℂ S.space) (bE : OrthonormalBasis κ ℂ E.space)
    (A : κ → S.space →L[ℂ] S.space) (a : κ → ι → ℂ)
    (hA : ∀ k i, A k (bS i) = a k i • bS i)
    (ρ : S.space →L[ℂ] S.space) :
    Wilde.Core.partialTraceLeftQ bS
      (Wilde.Core.stinespringIsometryOf bE A ∘L ρ ∘L
        adjoint (Wilde.Core.stinespringIsometryOf bE A)) =
      ∑ i, (inner ℂ (bS i) (ρ (bS i))) •
        rankOne ℂ (∑ k, a k i • bE k) (∑ k, a k i • bE k) := by
  classical
  rw [stinespringIsometryOf_eq_leftDilation_of_diagonal bS bE A a hA]
  apply ContinuousLinearMap.coe_injective
  rw [Wilde.Core.partialTraceLeftQ_coe]
  refine (LinearMap.partialTraceLeft_conj_leftDilation bS
    (fun i => (rankOne ℂ (∑ k, a k i • bE k) (bS i)).toLinearMap)
    ρ.toLinearMap).trans ?_
  rw [ContinuousLinearMap.toLinearMap_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (rankOne ℂ (∑ k, a k i • bE k) (bS i)) ∘L ρ ∘L
      adjoint (rankOne ℂ (∑ k, a k i • bE k) (bS i)) =
      (inner ℂ (bS i) (ρ (bS i))) •
        rankOne ℂ (∑ k, a k i • bE k) (∑ k, a k i • bE k) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, adjoint_rankOne, rankOne_apply,
      map_smul, smul_apply, smul_smul]
    congr 1
    ring
  exact (congrArg ContinuousLinearMap.toLinearMap h).trans (by rfl)

end
end Wilde.Applications
