/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Core
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchange
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchangePartialTrace
import AxQM.Postulates.API.Interchange
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import Mathlib.LinearAlgebra.Contraction

/-! # The right interchange marginal of a product state

Tracing out the new left factor after interchange gives the tensor product of
right marginals. This supplies the marginal identity used in Wilde Exercise 11.6.8.
-/

open TensorProduct LinearMap AxQM
open scoped TensorProduct

noncomputable section

namespace Wilde.Core

section Carrier

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  {ι ιE ιG : Type*} [Fintype ι] [Fintype ιE] [Fintype ιG]

/-- Tracing out the new left factor of an interchanged product operator. -/
theorem partialTraceLeft_tensorTensorTensorComm_conj_map
    (bt : OrthonormalBasis ι 𝕜 (E ⊗[𝕜] G)) (bE : OrthonormalBasis ιE 𝕜 E)
    (bG : OrthonormalBasis ιG 𝕜 G) (Pl : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
    (Ql : G ⊗[𝕜] H →ₗ[𝕜] G ⊗[𝕜] H) :
    LinearMap.partialTraceLeft bt
        ((tensorTensorTensorComm 𝕜 E F G H).conj (TensorProduct.map Pl Ql))
      = TensorProduct.map (LinearMap.partialTraceLeft bE Pl)
          (LinearMap.partialTraceLeft bG Ql) := by
  obtain ⟨X, rfl⟩ := (homTensorHomEquiv 𝕜 E F E F).surjective Pl
  induction X using TensorProduct.inductionOn with
  | add X₁ X₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.map_add_left, ← LinearMap.partialTraceLeftLM_apply] at *
      rw [h₁, h₂]
  | tmul a b =>
      obtain ⟨Y, rfl⟩ := (homTensorHomEquiv 𝕜 G H G H).surjective Ql
      induction Y using TensorProduct.inductionOn with
      | add Y₁ Y₂ h₁ h₂ =>
          simp only [map_add, TensorProduct.map_add_right, ← LinearMap.partialTraceLeftLM_apply]
            at *
          rw [h₁, h₂]
      | tmul c d =>
          rw [homTensorHomEquiv_apply, homTensorHomEquiv_apply, homTensorHomMap_apply,
            homTensorHomMap_apply, tensorTensorTensorComm_conj_map,
            LinearMap.partialTraceLeft_tensorMap, LinearMap.partialTraceLeft_tensorMap,
            LinearMap.partialTraceLeft_tensorMap, LinearMap.trace_tensorProduct',
            TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]

/-- The continuous-operator reading of the left partial-trace identity. -/
theorem partialTraceLeft_tensorTensorTensorCommIsometry_conjStarAlgEquiv_mapL
    (bt : OrthonormalBasis ι 𝕜 (E ⊗[𝕜] G)) (bE : OrthonormalBasis ιE 𝕜 E)
    (bG : OrthonormalBasis ιG 𝕜 G)
    (P : E ⊗[𝕜] F →L[𝕜] E ⊗[𝕜] F) (Q : G ⊗[𝕜] H →L[𝕜] G ⊗[𝕜] H) :
    LinearMap.partialTraceLeft bt
        ((tensorTensorTensorCommIsometry 𝕜 E F G H).conjStarAlgEquiv (mapL P Q)).toLinearMap
      = TensorProduct.map (LinearMap.partialTraceLeft bE P.toLinearMap)
          (LinearMap.partialTraceLeft bG Q.toLinearMap) := by
  rw [tensorTensorTensorCommIsometry_conjStarAlgEquiv_toLinearMap, mapL_toLinearMap]
  exact partialTraceLeft_tensorTensorTensorComm_conj_map bt bE bG P.toLinearMap Q.toLinearMap

end Carrier

/-- The right marginal of an interchanged product is the product of right marginals. -/
theorem State.reducedRight_congr_interchange_tmul {E F G H : QSystem}
    (ρ : AxQM.State (E.compose F)) (σ : AxQM.State (G.compose H)) :
    (AxQM.State.congr (QSystem.Iso.interchange E F G H) (ρ.tmul σ)).reducedRight
      = ρ.reducedRight.tmul σ.reducedRight := by
  apply AxQM.State.ext
  apply ContinuousLinearMap.coe_injective
  simp only [AxQM.State.reducedRight_op, AxQM.State.congr_op,
    AxQM.State.tmul_op, QSystem.Iso.interchange_toIsometry,
    LinearMap.coe_toContinuousLinearMap, mapL_toLinearMap]
  exact partialTraceLeft_tensorTensorTensorCommIsometry_conjStarAlgEquiv_mapL
    (stdOrthonormalBasis ℂ (E.compose G).space) (stdOrthonormalBasis ℂ E.space)
    (stdOrthonormalBasis ℂ G.space) ρ.op σ.op

end Wilde.Core
