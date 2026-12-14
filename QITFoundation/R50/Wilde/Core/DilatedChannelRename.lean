/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Core.AssocNaturality
import QITFoundation.R50.Wilde.Core.RefPurifyTransport
import QITFoundation.R50.QA.Postulates.API.SystemIsoCongrTmul
import AxQM.Postulates.API.CompositeStateEvolution
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.NC.Ch11.Theorem11_15
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.Associator
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.API.Entropy

/-! # Dilation commutes with renaming the reference

Ported from an Apache-2.0 formalization of Wilde's text by the same author.
The state-level transport identity implies entropy invariance for reference purification.
-/

open AxQM
open scoped TensorProduct

namespace Wilde.Core

variable {A A' B C : QSystem}

/-- Re-bracketing back commutes with renaming the leftmost factor. -/
theorem assoc_symm_naturality_left (g : A ≃ₛ A') :
    (QSystem.Iso.tmul (QSystem.Iso.tmul g (QSystem.Iso.refl B)) (QSystem.Iso.refl C)).trans
        (QSystem.assoc A' B C).symm
      = (QSystem.assoc A B C).symm.trans (QSystem.Iso.tmul g (QSystem.Iso.refl (B ⊗ C))) := by
  refine congrArg QSystem.Iso.mk (LinearIsometryEquiv.ext fun x => ?_)
  simp only [LinearIsometryEquiv.trans_apply]
  induction x using TensorProduct.inductionOn with
  | tmul ab c =>
      induction ab using TensorProduct.inductionOn with
      | tmul a b =>
          simp only [QSystem.Iso.refl, QSystem.assoc_symm_toIsometry]
          rfl
      | add u v hu hv =>
          repeat first
            | erw [TensorProduct.add_tmul]
            | erw [map_add]
          erw [hu, hv]
          rfl
  | add u v hu hv =>
      repeat erw [map_add]
      erw [hu, hv]

/-- Dilation on the right commutes with renaming the left factor. -/
theorem dilatedChannelOnRight_congr_tmul_left (g : A ≃ₛ A') (ρ : State (A ⊗ B))
    (U : Evolution (B ⊗ C)) (ω : PureState C) :
    (ρ.congr (QSystem.Iso.tmul g (QSystem.Iso.refl B))).dilatedChannelOnRight U ω
      = (ρ.dilatedChannelOnRight U ω).congr (QSystem.Iso.tmul g (QSystem.Iso.refl B)) := by
  unfold State.dilatedChannelOnRight
  have h1 : (ρ.congr (QSystem.Iso.tmul g (QSystem.Iso.refl B))).tmul ω.toState
      = (ρ.tmul ω.toState).congr (QSystem.Iso.tmul
          (QSystem.Iso.tmul g (QSystem.Iso.refl B)) (QSystem.Iso.refl C)) := by
    rw [State.congr_tmul, State.congr_refl]
  rw [h1]
  rw [← State.congr_trans, assoc_symm_naturality_left, State.congr_trans]
  have h2 : (Evolution.id (S := A')).tmul U
      = ((Evolution.id (S := A)).tmul U).congr
          (QSystem.Iso.tmul g (QSystem.Iso.refl (B ⊗ C))) := by
    rw [Evolution.congr_tmul, Evolution.congr_id, Evolution.congr_refl]
  rw [h2, Evolution.congr_evolve_congr]
  rw [← State.congr_trans, assoc_naturality_left, State.congr_trans,
    State.reducedLeft_congr_tmul_left]

/-- The dilated-state entropy is invariant under renaming the purification reference. -/
theorem vonNeumannEntropy_dilatedChannelOnRight_refPurifyOn {S E : QSystem}
    (ρ : State S) (U : Evolution (S ⊗ E)) (ω : PureState E) :
    ((refPurifyOn ρ).toState.dilatedChannelOnRight U ω).vonNeumannEntropy
      = ((State.refPurify ρ).toState.dilatedChannelOnRight U ω).vonNeumannEntropy := by
  rw [refPurifyOn, PureState.congr_toState, dilatedChannelOnRight_congr_tmul_left,
    State.vonNeumannEntropy_congr]

end Wilde.Core
