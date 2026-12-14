/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.OperatorSumDilation
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.IsometricExtension
import QITFoundation.R50.Wilde.Core.PTraceQ

/-! Stinespring dilations between systems, ported from the Apache-2.0 formalization of Wilde's text by the same author.
The environment has one dimension per Choi Kraus index (N&C §8.2).
-/

namespace Wilde.Core
open AxQM ContinuousLinearMap Coding
open scoped TensorProduct
universe u v
variable {S T : QSystem.{u}}

/-- One environment dimension per cross-system Kraus index. -/
abbrev envSpaceBetween (S T : QSystem.{u}) : Type := EuclideanSpace ℂ (krausIdxBetween S T)

/-- The Kraus environment as a quantum system. -/
noncomputable def envSystemBetween (S T : QSystem.{u}) : QSystem.{0} :=
  QSystem.ofModel (envSpaceBetween S T)

/-- The computational basis of the Kraus environment. -/
noncomputable def envBasisBetween (S T : QSystem.{u}) :
    OrthonormalBasis (krausIdxBetween S T) ℂ (envSystemBetween S T).space :=
  EuclideanSpace.basisFun (krausIdxBetween S T) ℂ

variable {Env : QSystem.{v}} {κ : Type*} [Fintype κ]

/-- The Stinespring map at an arbitrary environment basis (N&C Eq. 8.37). -/
noncomputable def stinespringIsometryOf (b : OrthonormalBasis κ ℂ Env.space)
    (A : κ → S.space →L[ℂ] T.space) : S.space →L[ℂ] (T ⊗ Env).space :=
  LinearMap.toContinuousLinearMap (LinearMap.krausDilation b fun i => (A i).toLinearMap)

/-- A complete family gives an isometry. -/
theorem adjoint_stinespringIsometryOf_comp_self (b : OrthonormalBasis κ ℂ Env.space)
    {A : κ → S.space →L[ℂ] T.space} (hA : ∑ i, adjoint (A i) ∘L A i = 1) :
    adjoint (stinespringIsometryOf b A) ∘L stinespringIsometryOf b A = 1 := by
  apply ContinuousLinearMap.coe_injective
  simp only [ContinuousLinearMap.toLinearMap_comp, stinespringIsometryOf]
  refine (LinearMap.adjoint_krausDilation_comp_self_eq_id _ _
    (ContinuousLinearMap.sum_adjoint_comp_toLinearMap_eq_id A hA)).trans ?_
  rfl

/-- Discarding the environment recovers the Kraus sum (N&C Eq. 8.39). -/
theorem partialTraceRightQ_stinespringIsometryOf_conj (b : OrthonormalBasis κ ℂ Env.space)
    (A : κ → S.space →L[ℂ] T.space) (ρ : S.space →L[ℂ] S.space) :
    partialTraceRightQ b
        (stinespringIsometryOf b A ∘L ρ ∘L adjoint (stinespringIsometryOf b A))
      = krausSumₗ A ρ := by
  apply ContinuousLinearMap.coe_injective
  rw [partialTraceRightQ_coe]
  show LinearMap.partialTraceRight b
      ((stinespringIsometryOf b A ∘L ρ ∘L adjoint (stinespringIsometryOf b A)).toLinearMap) = _
  have hV : ((stinespringIsometryOf b A ∘L ρ ∘L adjoint (stinespringIsometryOf b A)).toLinearMap)
      = LinearMap.krausDilation b (fun i => (A i).toLinearMap)
          ∘ₗ ρ.toLinearMap
          ∘ₗ LinearMap.adjoint (LinearMap.krausDilation b fun i => (A i).toLinearMap) := by
    change (LinearMap.toContinuousLinearMap (LinearMap.krausDilation b
      (fun i => (A i).toLinearMap)) ∘L ρ ∘L
      adjoint (LinearMap.toContinuousLinearMap (LinearMap.krausDilation b
        (fun i => (A i).toLinearMap)))).toLinearMap = _
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      ← ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  rw [hV]
  refine (LinearMap.partialTraceRight_krausDilation_conj b
    (fun i => (A i).toLinearMap) ρ.toLinearMap).trans ?_
  show _ = (∑ i, (A i) ∘L ρ ∘L adjoint (A i)).toLinearMap
  rw [ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.adjoint_toLinearMap]

/-- The Stinespring map at the Choi-indexed environment. -/
noncomputable def stinespringIsometry (A : krausIdxBetween S T → S.space →L[ℂ] T.space) :
    S.space →L[ℂ] (T ⊗ envSystemBetween S T).space :=
  stinespringIsometryOf (envBasisBetween S T) A

/-- Completeness gives an isometry at the fixed environment. -/
theorem adjoint_stinespringIsometry_comp_self
    {A : krausIdxBetween S T → S.space →L[ℂ] T.space}
    (hA : ∑ i, adjoint (A i) ∘L A i = 1) :
    adjoint (stinespringIsometry A) ∘L stinespringIsometry A = 1 :=
  adjoint_stinespringIsometryOf_comp_self (envBasisBetween S T) hA

/-- Discarding the fixed environment recovers the Kraus sum. -/
theorem partialTraceRightQ_stinespringIsometry_conj
    (A : krausIdxBetween S T → S.space →L[ℂ] T.space) (ρ : S.space →L[ℂ] S.space) :
    partialTraceRightQ (envBasisBetween S T)
        (stinespringIsometry A ∘L ρ ∘L adjoint (stinespringIsometry A))
      = krausSumₗ A ρ :=
  partialTraceRightQ_stinespringIsometryOf_conj (envBasisBetween S T) A ρ

/-- A channel between systems admits a complete operator-level Kraus presentation. -/
theorem exists_kraus_of_isChannelBetween
    {N : (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space)} (hN : IsChannelBetween N) :
    ∃ A : krausIdxBetween S T → S.space →L[ℂ] T.space,
      (∑ i, adjoint (A i) ∘L A i = 1) ∧ N = krausSumₗ A := by
  obtain ⟨hCP, hTP⟩ := hN
  have hTNI : ContinuousLinearMap.IsTraceNonIncreasing N := by intro ρ _; rw [hTP ρ]
  obtain ⟨A, hA1, _⟩ := ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hCP, hTNI⟩
  refine ⟨A, ?_, ?_⟩
  · exact ContinuousLinearMap.sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq A
      (fun ρ => by rw [← hA1]; exact hTP ρ)
  · exact hA1

/-- Every state-level channel between systems has a Stinespring form. -/
theorem exists_isometricExtension_of_isChannelTo {E : State S → State T} (h : IsChannelTo E) :
    ∃ (Env : QSystem.{0}) (b : OrthonormalBasis (krausIdxBetween S T) ℂ Env.space)
      (U : S.space →L[ℂ] (T ⊗ Env).space),
      adjoint U ∘L U = 1 ∧
        ∀ ρ : State S, (E ρ).op = partialTraceRightQ b (U ∘L ρ.op ∘L adjoint U) := by
  obtain ⟨A, hA, hEq⟩ := exists_kraus_of_isChannelTo h
  exact ⟨envSystemBetween S T, envBasisBetween S T, stinespringIsometry A,
    adjoint_stinespringIsometry_comp_self hA,
    fun ρ => by rw [hEq ρ, partialTraceRightQ_stinespringIsometry_conj]⟩

/-- Stinespring existence for an endomorphic channel. -/
theorem exists_stinespring {E : State S → State S} (h : IsChannel E) :
    ∃ (Env : QSystem.{0}) (b : OrthonormalBasis (krausIdxBetween S S) ℂ Env.space)
      (U : S.space →L[ℂ] (S ⊗ Env).space),
      adjoint U ∘L U = 1 ∧
        ∀ ρ : State S, (E ρ).op = partialTraceRightQ b (U ∘L ρ.op ∘L adjoint U) :=
  exists_isometricExtension_of_isChannelTo (isChannelTo_of_isChannel h)

end Wilde.Core
