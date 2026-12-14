import QITFoundation.R50.Wilde.Core.TensorChannelDilation
import QITFoundation.R50.Wilde.Core.TensorChannelExt
import AxQM.Postulates.API.Interchange
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchange
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchangePartialTrace
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tensor channel regrouping

Ported from the Apache-2.0 formalization of Wilde's text by the same author. Separate linearity extends the
four-factor product calculation to arbitrary states in two stages (Wilde, §13.4).
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

variable {S T A B : QSystem}

/-- Tensoring a fixed operator on the left is linear in the right slot. -/
noncomputable def mapLLeftHom (X : S.space →L[ℂ] S.space) :
    (T.space →L[ℂ] T.space) →ₗ[ℂ] ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) where
  toFun Y := TensorProduct.mapL X Y
  map_add' _ _ := TensorProduct.mapL_add_right _ _ _
  map_smul' _ _ := TensorProduct.mapL_smul_right _ _ _

/-- Transport along a system isomorphism as a complex-linear map on operators. -/
noncomputable def congrHomOf (e : S ≃ₛ T) :
    (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space) where
  toFun X := e.toIsometry.conjStarAlgEquiv X
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

/-- Operator transport agrees with state transport. -/
theorem congrHomOf_op (e : S ≃ₛ T) (ρ : State S) :
    congrHomOf e ρ.op = (State.congr e ρ).op := (State.congr_op e ρ).symm

/-- Interchange exchanges the middle factors of a four-factor product state. -/
theorem State.congr_interchange_tmul_tmul {E F G H : QSystem}
    (ρ : State E) (σ : State F) (τ : State G) (υ : State H) :
    State.congr (QSystem.Iso.interchange E F G H) ((ρ.tmul σ).tmul (τ.tmul υ))
      = (ρ.tmul τ).tmul (σ.tmul υ) := by
  apply State.ext
  rw [State.congr_op, State.tmul_op, State.tmul_op, State.tmul_op, State.tmul_op,
    State.tmul_op, State.tmul_op, QSystem.Iso.interchange_toIsometry]
  exact TensorProduct.tensorTensorTensorCommIsometry_conjStarAlgEquiv_mapL_mapL ρ.op σ.op τ.op υ.op

/-- Product channel actions determine regrouping on arbitrary, possibly entangled states. -/
theorem eq_congr_interchange_of_forall_tmul {N : State A → State A} {M : State B → State B}
    {NM : State (A ⊗ B) → State (A ⊗ B)}
    {NA : State (A ⊗ A) → State (A ⊗ A)} {MB : State (B ⊗ B) → State (B ⊗ B)}
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hNA : IsChannel NA) (hMB : IsChannel MB) (hNMR : IsChannel NMR)
    (hNAprod : ∀ ρ₁ ρ₂ : State A, NA (ρ₁.tmul ρ₂) = ρ₁.tmul (N ρ₂))
    (hMBprod : ∀ σ₁ σ₂ : State B, MB (σ₁.tmul σ₂) = σ₁.tmul (M σ₂))
    (hNMRprod : ∀ x y : State (A ⊗ B), NMR (x.tmul y) = x.tmul (NM y))
    (hNMprod : ∀ (ρ : State A) (σ : State B), NM (ρ.tmul σ) = (N ρ).tmul (M σ))
    (φ : State (A ⊗ A)) (ψ : State (B ⊗ B)) :
    NMR (State.congr (QSystem.Iso.interchange A A B B) (φ.tmul ψ))
      = State.congr (QSystem.Iso.interchange A A B B) ((NA φ).tmul (MB ψ)) := by
  obtain ⟨ΦNA, -, -, hΦNA⟩ := hNA
  obtain ⟨ΦMB, -, -, hΦMB⟩ := hMB
  obtain ⟨ΦNMR, -, -, hΦNMR⟩ := hNMR
  have bridge : ∀ (x : State (A ⊗ A)) (y : State (B ⊗ B)),
      (ΦNMR (congrHomOf (QSystem.Iso.interchange A A B B) (TensorProduct.mapL x.op y.op))
          = congrHomOf (QSystem.Iso.interchange A A B B)
              (TensorProduct.mapL (ΦNA x.op) (ΦMB y.op)))
        ↔ (NMR (State.congr (QSystem.Iso.interchange A A B B) (x.tmul y))
            = State.congr (QSystem.Iso.interchange A A B B) ((NA x).tmul (MB y))) := by
    intro x y
    rw [← State.tmul_op, congrHomOf_op, ← hΦNMR, ← hΦNA, ← hΦMB,
      ← State.tmul_op, congrHomOf_op]
    exact ⟨fun h => State.ext h, fun h => congrArg State.op h⟩
  -- Stage 1: fix a product state on B, then extend over all A states.
  have stage1 : ∀ (σ₁ σ₂ : State B) (x : State (A ⊗ A)),
      NMR (State.congr (QSystem.Iso.interchange A A B B) (x.tmul (σ₁.tmul σ₂)))
        = State.congr (QSystem.Iso.interchange A A B B) ((NA x).tmul (MB (σ₁.tmul σ₂))) := by
    intro σ₁ σ₂ x
    refine (bridge x (σ₁.tmul σ₂)).mp ?_
    have key : (ΦNMR ∘ₗ congrHomOf (QSystem.Iso.interchange A A B B)
          ∘ₗ mapLRightHom (σ₁.tmul σ₂).op)
        = (congrHomOf (QSystem.Iso.interchange A A B B)
          ∘ₗ mapLRightHom (ΦMB (σ₁.tmul σ₂).op) ∘ₗ ΦNA) := by
      refine superoperator_ext_of_forall_tmul' (fun ρ₁ ρ₂ => ?_)
      simp only [LinearMap.coe_comp, mapLRightHom]
      refine (bridge (ρ₁.tmul ρ₂) (σ₁.tmul σ₂)).mpr ?_
      rw [State.congr_interchange_tmul_tmul, hNMRprod, hNMprod, hNAprod, hMBprod,
        State.congr_interchange_tmul_tmul]
    have h := congrArg (fun L => L x.op) key
    exact h
  -- Stage 2: fix an arbitrary A state, then extend over all B states.
  refine (bridge φ ψ).mp ?_
  have key2 : (ΦNMR ∘ₗ congrHomOf (QSystem.Iso.interchange A A B B) ∘ₗ mapLLeftHom φ.op)
      = (congrHomOf (QSystem.Iso.interchange A A B B) ∘ₗ mapLLeftHom (NA φ).op ∘ₗ ΦMB) := by
    refine superoperator_ext_of_forall_tmul' (fun σ₁ σ₂ => ?_)
    simp only [LinearMap.coe_comp, mapLLeftHom]
    rw [hΦNA]
    refine (bridge φ (σ₁.tmul σ₂)).mpr (stage1 σ₁ σ₂ φ)
  have h := congrArg (fun L => L ψ.op) key2
  simp only [LinearMap.coe_comp, Function.comp_apply, mapLLeftHom] at h
  rw [hΦNA] at h
  exact h

end Wilde.Core
