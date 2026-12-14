/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.EntanglementFidelity
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Wilde.Ch09.Theorem9_5_1
import QITFoundation.R50.Wilde.Core.DensitySpan

/-!
# Wilde Exercise 9.5.2 — independence of the Kraus representation

Ported from the Apache-2.0 formalization of Wilde's text by the same author.
Unitary freedom of Kraus operators preserves the squared trace sum. Agreement on density
operators determines the operator-sum map, so Theorem 9.5.1 applies to any Kraus family.
-/

namespace Wilde.Ch09

open AxQM Wilde.Core ContinuousLinearMap
open scoped TensorProduct

variable {S : QSystem}

/-- Equal operator-sum maps give equal squared trace sums for every operator. -/
theorem sum_normSq_trace_eq_of_krausSum_eq
    (ρ : S.space →L[ℂ] S.space)
    (K L : Wilde.Core.Coding.krausIdxBetween S S → S.space →L[ℂ] S.space)
    (h : krausSumₗ K = krausSumₗ L) :
    (∑ i, ‖LinearMap.trace ℂ S.space (ρ.toLinearMap ∘ₗ (K i).toLinearMap)‖ ^ 2)
      = ∑ j, ‖LinearMap.trace ℂ S.space (ρ.toLinearMap ∘ₗ (L j).toLinearMap)‖ ^ 2 := by
  classical
  obtain ⟨u, hu, hKL⟩ := ContinuousLinearMap.krausSumₗ_eq_iff_exists_mem_unitaryGroup.mp h
  have hrow : ∀ i, LinearMap.trace ℂ S.space (ρ.toLinearMap ∘ₗ (K i).toLinearMap)
      = ∑ j, u i j * LinearMap.trace ℂ S.space (ρ.toLinearMap ∘ₗ (L j).toLinearMap) := by
    intro i
    rw [hKL i]
    simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      ← Module.End.mul_eq_comp, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => by rw [hrow i]]
  exact Matrix.sum_normSq_mulVec_eq_of_mem_unitaryGroup hu _

/-- Kraus presentations of the same channel agree on all operators, since states span. -/
theorem krausSum_eq_of_isKrausFamily [Nontrivial S.space]
    {N : State S → State S}
    (K L : Wilde.Core.Coding.krausIdxBetween S S → S.space →L[ℂ] S.space)
    (hK : ∀ ρ : State S, (N ρ).op = krausSumₗ K ρ.op)
    (hL : ∀ ρ : State S, (N ρ).op = krausSumₗ L ρ.op) :
    krausSumₗ K = krausSumₗ L :=
  Wilde.Core.linearMap_eq_of_eq_on_isDensityOp fun T hT =>
    (hK ⟨T, hT⟩).symm.trans (hL ⟨T, hT⟩)

/-- Wilde Exercise 9.5.2: the entanglement-fidelity trace formula holds for any Kraus family. -/
theorem entanglementFidelityAt_eq_sum_normSq_trace_of_kraus [Nontrivial S.space] {R : QSystem}
    (N : State S → State S) (hN : IsChannelTo N)
    (L : Wilde.Core.Coding.krausIdxBetween S S → S.space →L[ℂ] S.space)
    (hL : ∀ ρ : State S, (N ρ).op = krausSumₗ L ρ.op)
    (ψ : PureState (S ⊗ R)) :
    entanglementFidelityAt N hN ψ
      = ∑ j, ‖LinearMap.trace ℂ S.space
          ((ψ.toState.reducedLeft.op : S.space →L[ℂ] S.space).toLinearMap
            ∘ₗ (L j).toLinearMap)‖ ^ 2 :=
  (entanglementFidelityAt_eq_sum_normSq_trace N hN ψ).trans
    (sum_normSq_trace_eq_of_krausSum_eq _ _ L
      (krausSum_eq_of_isKrausFamily _ L
        (Classical.choose_spec (Wilde.Core.Coding.exists_kraus_of_isChannelTo hN)).2 hL))

end Wilde.Ch09
