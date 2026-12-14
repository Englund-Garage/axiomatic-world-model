/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumReverse
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import ToMathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Map
import QITFoundation.R50.Wilde.Core.IsometricExtension

/-! # Reference ampliation of quantum channels on states
Ported from the Apache-2.0 Wilde.Core.ChannelAmpliation source.
-/
open AxQM InnerProductSpace ContinuousLinearMap
open scoped TensorProduct
noncomputable section
namespace Wilde.Core
universe u

section transport
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Reference naturality of ampliation under an isometric equivalence. -/
theorem superopAmpliationₗ_conj_rTensor_ref {R R' : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] [NormedAddCommGroup R'] [InnerProductSpace ℂ R'] [FiniteDimensional ℂ R']
    (e : R ≃ₗᵢ[ℂ] R') (Φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (G →ₗ[ℂ] G)) (A : R ⊗[ℂ] H →ₗ[ℂ] R ⊗[ℂ] H) :
    superopAmpliationₗ R' Φ
        ((↑(LinearIsometryEquiv.rTensor H e).toLinearEquiv : R ⊗[ℂ] H →ₗ[ℂ] R' ⊗[ℂ] H) ∘ₗ A ∘ₗ
          (↑(LinearIsometryEquiv.rTensor H e).symm.toLinearEquiv : R' ⊗[ℂ] H →ₗ[ℂ] R ⊗[ℂ] H))
      = (↑(LinearIsometryEquiv.rTensor G e).toLinearEquiv : R ⊗[ℂ] G →ₗ[ℂ] R' ⊗[ℂ] G) ∘ₗ
          superopAmpliationₗ R Φ A ∘ₗ
          (↑(LinearIsometryEquiv.rTensor G e).symm.toLinearEquiv : R' ⊗[ℂ] G →ₗ[ℂ] R ⊗[ℂ] G) := by
  obtain ⟨X, rfl⟩ := (homTensorHomEquiv ℂ R H R H).surjective A
  induction X using TensorProduct.inductionOn with
  | tmul B C =>
      rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply]
      simp only [LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.toLinearEquiv_rTensor]
      rw [LinearEquiv.rTensor_comp_map_comp_symm, superopAmpliationₗ_map, superopAmpliationₗ_map,
        LinearEquiv.rTensor_comp_map_comp_symm]
  | add X Y ihX ihY =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ihX, ihY]

/-- Complete positivity gives positive ampliations for references in every universe. -/
theorem IsCompletelyPositive.superopAmpliationₗ_isPositive_ref [CompleteSpace H] [CompleteSpace G]
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] (G →L[ℂ] G)} (hΦ : IsCompletelyPositive Φ)
    {A : R ⊗[ℂ] H →ₗ[ℂ] R ⊗[ℂ] H} (hA : A.IsPositive) :
    (superopAmpliationₗ R (toLMSuperop Φ) A).IsPositive := by
  set e : R ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ R)) := (stdOrthonormalBasis ℂ R).repr
  have hA' : ((↑(LinearIsometryEquiv.rTensor H e).toLinearEquiv :
        R ⊗[ℂ] H →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ R)) ⊗[ℂ] H) ∘ₗ A ∘ₗ
        (↑(LinearIsometryEquiv.rTensor H e).symm.toLinearEquiv :
          EuclideanSpace ℂ (Fin (Module.finrank ℂ R)) ⊗[ℂ] H →ₗ[ℂ] R ⊗[ℂ] H)).IsPositive :=
    (LinearMap.isPositive_linearIsometryEquiv_conj_iff (LinearIsometryEquiv.rTensor H e)).mpr hA
  have hCP := hΦ (EuclideanSpace ℂ (Fin (Module.finrank ℂ R))) _ hA'
  rw [superopAmpliationₗ_conj_rTensor_ref] at hCP
  exact (LinearMap.isPositive_linearIsometryEquiv_conj_iff (LinearIsometryEquiv.rTensor G e)).mp hCP
end transport

/-- Ampliating a Kraus sum tensors each Kraus operator with the reference identity. -/
theorem superopAmpliationₗ_krausSumₗ_coe {R A B : QSystem} {κ : Type*} [Fintype κ] (E : κ → A.space →L[ℂ] B.space)
    (X : (QSystem.compose R A).space →L[ℂ] (QSystem.compose R A).space) :
    superopAmpliationₗ R.space (toLMSuperop (krausSumₗ E)) (X : (QSystem.compose R A).space →ₗ[ℂ] (QSystem.compose R A).space)
      = ((krausSumₗ (fun z => TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E z))
          (X : R.space ⊗[ℂ] A.space →L[ℂ] R.space ⊗[ℂ] A.space) : R.space ⊗[ℂ] B.space →L[ℂ] R.space ⊗[ℂ] B.space)
          : R.space ⊗[ℂ] B.space →ₗ[ℂ] R.space ⊗[ℂ] B.space) := by
  unfold QSystem.compose at *
  rw [superopAmpliationₗ_krausSumₗ, krausSumₗ_apply, ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hadj : adjoint (1 : R.space →L[ℂ] R.space) = 1 := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have hcoe : ((1 : R.space →L[ℂ] R.space) : R.space →ₗ[ℂ] R.space) = LinearMap.id := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, TensorProduct.mapL_adjoint, hadj,
    TensorProduct.mapL_toLinearMap, TensorProduct.mapL_toLinearMap, hcoe]

/-- A trace-preserving Kraus sum stays trace preserving after ampliation. -/
theorem trace_krausSumₗ_mapL_one {R A B : QSystem} {κ : Type*} [Fintype κ] (E : κ → A.space →L[ℂ] B.space)
    (hE : ∑ z, adjoint (E z) ∘L E z = 1) (X : R.space ⊗[ℂ] A.space →L[ℂ] R.space ⊗[ℂ] A.space) :
    LinearMap.trace ℂ (R.space ⊗[ℂ] B.space)
        ((krausSumₗ (fun z => TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E z)) X
          : R.space ⊗[ℂ] B.space →L[ℂ] R.space ⊗[ℂ] B.space) : R.space ⊗[ℂ] B.space →ₗ[ℂ] R.space ⊗[ℂ] B.space)
      = LinearMap.trace ℂ (R.space ⊗[ℂ] A.space) (X : R.space ⊗[ℂ] A.space →ₗ[ℂ] R.space ⊗[ℂ] A.space) := by
  rw [trace_krausSumₗ]
  have hadj : adjoint (1 : R.space →L[ℂ] R.space) = 1 := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have h1 : ∀ z, adjoint (TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E z))
      ∘L TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E z)
      = TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (adjoint (E z) ∘L E z) := by
    intro z
    rw [TensorProduct.mapL_adjoint, hadj, ← TensorProduct.mapL_comp, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  let φ : (A.space →L[ℂ] A.space) →+ (R.space ⊗[ℂ] A.space →L[ℂ] R.space ⊗[ℂ] A.space) :=
    { toFun := fun g => TensorProduct.mapL (1 : R.space →L[ℂ] R.space) g
      map_zero' := TensorProduct.mapL_zero_right _
      map_add' := fun g g' => TensorProduct.mapL_add_right _ _ _ }
  have hsum : ∑ z, TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (adjoint (E z) ∘L E z)
      = TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (∑ z, adjoint (E z) ∘L E z) :=
    (map_sum φ (fun z => adjoint (E z) ∘L E z) Finset.univ).symm
  simp only [h1]
  rw [hsum, hE, TensorProduct.mapL_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- The channel ampliation `id_R ⊗ N`, acting on density states. -/
def ampliationState {A B : QSystem.{u}} (N : (A.space →L[ℂ] A.space) →ₗ[ℂ] (B.space →L[ℂ] B.space))
    (hN : IsChannelBetween N) (R : QSystem.{u}) (ρ : State (R ⊗ A)) : State (R ⊗ B) where
  op := LinearMap.toContinuousLinearMap (superopAmpliationₗ R.space (toLMSuperop N)
    (ρ.op : (QSystem.compose R A).space →ₗ[ℂ] (QSystem.compose R A).space))
  isDensity := by
    unfold QSystem.compose at *
    refine ⟨?_, ?_⟩
    · rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, LinearMap.coe_toContinuousLinearMap]
      exact IsCompletelyPositive.superopAmpliationₗ_isPositive_ref hN.1
        ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mp ρ.isDensity.1)
    · rw [LinearMap.coe_toContinuousLinearMap]
      have hTNI : ContinuousLinearMap.IsTraceNonIncreasing N := by
        intro ρ _
        rw [hN.2 ρ]
      obtain ⟨E, hE, _⟩ :=
        ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hN.1, hTNI⟩
      have hTP : ∑ z, adjoint (E z) ∘L E z = 1 :=
        sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq E (fun X => by have := hN.2 X; rwa [hE] at this)
      rw [hE, superopAmpliationₗ_krausSumₗ_coe (R := R) (A := A) (B := B) E ρ.op]
      exact (trace_krausSumₗ_mapL_one E hTP ρ.op).trans ρ.isDensity.2

/-- The underlying linear operator of the ampliated state. -/
theorem ampliationState_op {A B : QSystem.{u}} (N : (A.space →L[ℂ] A.space) →ₗ[ℂ] (B.space →L[ℂ] B.space))
    (hN : IsChannelBetween N) (R : QSystem.{u}) (ρ : State (R ⊗ A)) :
    ((ampliationState N hN R ρ).op : (QSystem.compose R B).space →ₗ[ℂ] (QSystem.compose R B).space)
      = superopAmpliationₗ R.space (toLMSuperop N)
          (ρ.op : (QSystem.compose R A).space →ₗ[ℂ] (QSystem.compose R A).space) :=
  LinearMap.coe_toContinuousLinearMap _
end Wilde.Core
end
