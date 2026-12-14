/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Naturality of the associator in the left factor

Re-bracketing commutes with an isomorphism of the leftmost system.
Ported from an Apache-2.0 formalization of Wilde's text by the same author.
-/

open AxQM
open scoped TensorProduct

namespace Wilde.Core

variable {A A' B C : QSystem}

/-- Re-bracketing commutes with a system isomorphism on the leftmost factor. -/
theorem assoc_naturality_left (g : A ≃ₛ A') :
    (QSystem.Iso.tmul g (QSystem.Iso.refl (B ⊗ C))).trans (QSystem.assoc A' B C)
      = (QSystem.assoc A B C).trans
          (QSystem.Iso.tmul (QSystem.Iso.tmul g (QSystem.Iso.refl B)) (QSystem.Iso.refl C)) := by
  refine congrArg QSystem.Iso.mk (LinearIsometryEquiv.ext fun x => ?_)
  simp only [LinearIsometryEquiv.trans_apply]
  induction x using TensorProduct.inductionOn with
  | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c =>
          simp only [QSystem.Iso.refl, assoc_toIsometry_tmul_tmul]
          rfl
      | add u v hu hv =>
          repeat first
            | erw [TensorProduct.tmul_add]
            | erw [map_add]
          erw [hu, hv]
          rfl
  | add u v hu hv =>
      repeat erw [map_add]
      erw [hu, hv]

end Wilde.Core
