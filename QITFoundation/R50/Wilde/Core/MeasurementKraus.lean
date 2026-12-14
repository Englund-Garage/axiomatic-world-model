import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Measurement channels as Kraus families

Ported from the Apache-2.0 formalization of Wilde's text by the same author.
The operators write the measurement outcome into the first tensor factor,
leaving the second factor untouched; see Wilde §11.9.3 and Theorem 11.8.1.
-/

open ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace

namespace LinearMap

variable {𝕜 Z E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Inserting and contracting one basis vector gives a rank-one tensor operator. -/
theorem embedLeft_comp_comp_restrictLeft (b : OrthonormalBasis ι 𝕜 Z) (k : ι)
    (T : F →ₗ[𝕜] F) :
    embedLeft b k ∘ₗ T ∘ₗ restrictLeft b k
      = TensorProduct.map (rankOne 𝕜 (b k) (b k) : Z →ₗ[𝕜] Z) T := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [embedLeft, restrictLeft, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]

/-- Summing basis contractions computes the partial trace. -/
theorem sum_embedLeft_restrictLeft_conj (e : OrthonormalBasis ι 𝕜 Z)
    (a : OrthonormalBasis κ 𝕜 E) (W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) (x : ι) :
    ∑ i, (embedLeft e x ∘ₗ restrictLeft a i) ∘ₗ W ∘ₗ (embedLeft a i ∘ₗ restrictLeft e x)
      = TensorProduct.map (rankOne 𝕜 (e x) (e x) : Z →ₗ[𝕜] Z) (partialTraceLeft a W) := by
  rw [← embedLeft_comp_comp_restrictLeft, partialTraceLeft_eq_sum]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]

/-- The basis change operators form a complete family. -/
theorem sum_embedLeft_restrictLeft_comp_embedLeft_restrictLeft
    (e : OrthonormalBasis ι 𝕜 Z) (a : OrthonormalBasis κ 𝕜 E) (x : ι) :
    ∑ i, (embedLeft a i ∘ₗ restrictLeft e x) ∘ₗ ((embedLeft e x ∘ₗ restrictLeft a i :
      E ⊗[𝕜] F →ₗ[𝕜] Z ⊗[𝕜] F)) = LinearMap.id := by
  classical
  have h : ∀ i, (embedLeft a i ∘ₗ restrictLeft e x) ∘ₗ ((embedLeft e x ∘ₗ restrictLeft a i :
      E ⊗[𝕜] F →ₗ[𝕜] Z ⊗[𝕜] F)) = embedLeft a i ∘ₗ restrictLeft a i := by
    intro i
    have he := restrictLeft_comp_embedLeft (F := F) e x x
    rw [ite_eq_left rfl] at he
    calc (embedLeft a i ∘ₗ restrictLeft e x) ∘ₗ (embedLeft e x ∘ₗ restrictLeft a i)
        = embedLeft a i ∘ₗ (restrictLeft e x ∘ₗ embedLeft e x) ∘ₗ restrictLeft a i := by
          simp only [LinearMap.comp_assoc]
      _ = _ := by rw [he, LinearMap.id_comp]
  simp_rw [h]
  exact sum_embedLeft_comp_restrictLeft a

end LinearMap

namespace Wilde.Core

local instance r50MeasurementComplete {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H

variable {Z E F : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ F] in
/-- Tensoring with the zero operator gives zero. -/
theorem mapL_zero_right (f : Z →L[ℂ] Z) : TensorProduct.mapL f (0 : F →L[ℂ] F) = 0 :=
  TensorProduct.mapL_zero_right f

/-- Kraus operators that record the outcome in `Z`. -/
noncomputable def measKraus (e : OrthonormalBasis ι ℂ Z) (a : OrthonormalBasis κ ℂ E)
    (M : ι → E →L[ℂ] E) : ι × κ → E ⊗[ℂ] F →L[ℂ] Z ⊗[ℂ] F :=
  fun xi => LinearMap.toContinuousLinearMap
      (LinearMap.embedLeft e xi.1 ∘ₗ LinearMap.restrictLeft a xi.2)
    ∘L TensorProduct.mapL (M xi.1) (1 : F →L[ℂ] F)

theorem adjoint_measKraus (e : OrthonormalBasis ι ℂ Z) (a : OrthonormalBasis κ ℂ E)
    (M : ι → E →L[ℂ] E) (xi : ι × κ) :
    adjoint (measKraus (F := F) e a M xi)
      = adjoint (TensorProduct.mapL (M xi.1) (1 : F →L[ℂ] F)) ∘L LinearMap.toContinuousLinearMap
          (LinearMap.embedLeft a xi.2 ∘ₗ LinearMap.restrictLeft e xi.1) := by
  rw [measKraus, ContinuousLinearMap.adjoint_comp, ← LinearMap.adjoint_toContinuousLinearMap,
    LinearMap.adjoint_comp, LinearMap.adjoint_embedLeft, LinearMap.adjoint_restrictLeft]

/-- Explicit partial-trace action of the measurement channel. -/
theorem krausSumₗ_measKraus (e : OrthonormalBasis ι ℂ Z) (a : OrthonormalBasis κ ℂ E)
    (M : ι → E →L[ℂ] E) (Y : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :
    krausSumₗ (measKraus (F := F) e a M) Y
      = ∑ x, TensorProduct.mapL (rankOne ℂ (e x) (e x))
          (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft a
            ((TensorProduct.mapL (M x) (1 : F →L[ℂ] F) ∘L Y
              ∘L adjoint (TensorProduct.mapL (M x) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)
              : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))) := by
  apply ContinuousLinearMap.coe_injective
  rw [krausSumₗ_apply, Fintype.sum_prod_type, ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ContinuousLinearMap.toLinearMap_sum, TensorProduct.mapL_toLinearMap, LinearMap.coe_toContinuousLinearMap,
    ← LinearMap.sum_embedLeft_restrictLeft_conj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_measKraus]
  simp only [measKraus, ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply]

/-- Completeness of the measurement Kraus family. -/
theorem sum_adjoint_measKraus_comp (e : OrthonormalBasis ι ℂ Z) (a : OrthonormalBasis κ ℂ E)
    (M : ι → E →L[ℂ] E) (hM : ∑ x, adjoint (M x) ∘L M x = 1) :
    ∑ xi, adjoint (measKraus (F := F) e a M xi) ∘L measKraus e a M xi = 1 := by
  have hx : ∀ x, ∑ i, adjoint (measKraus (F := F) e a M (x, i)) ∘L measKraus e a M (x, i)
      = adjoint (TensorProduct.mapL (M x) (1 : F →L[ℂ] F)) ∘L TensorProduct.mapL (M x) (1 : F →L[ℂ] F) := by
    intro x
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_sum]
    have hmid := LinearMap.sum_embedLeft_restrictLeft_comp_embedLeft_restrictLeft (F := F) e a x
    calc ∑ i, ((adjoint (measKraus (F := F) e a M (x, i)) ∘L measKraus e a M (x, i)
            : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
        = (adjoint (TensorProduct.mapL (M x) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
            ∘ₗ (∑ i, (LinearMap.embedLeft a i ∘ₗ LinearMap.restrictLeft e x)
              ∘ₗ ((LinearMap.embedLeft e x ∘ₗ LinearMap.restrictLeft a i :
                E ⊗[ℂ] F →ₗ[ℂ] Z ⊗[ℂ] F)))
            ∘ₗ (TensorProduct.mapL (M x) (1 : F →L[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) := by
          refine LinearMap.ext fun v ↦ ?_
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.toLinearMap_comp, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [adjoint_measKraus]
          simp only [measKraus, ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap,
            LinearMap.comp_apply]
      _ = _ := by rw [hmid, LinearMap.id_comp, ContinuousLinearMap.toLinearMap_comp]
  have h1 : ∀ x, adjoint (TensorProduct.mapL (M x) (1 : F →L[ℂ] F))
        ∘L TensorProduct.mapL (M x) (1 : F →L[ℂ] F)
      = TensorProduct.mapL (adjoint (M x) ∘L M x) (1 : F →L[ℂ] F) := by
    intro x
    rw [TensorProduct.mapL_adjoint, ← ContinuousLinearMap.star_eq_adjoint (1 : F →L[ℂ] F), star_one,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← TensorProduct.mapL_mul, one_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [hx, h1]
  rw [← TensorProduct.mapL_sum_left, hM, TensorProduct.mapL_one]

end Wilde.Core
