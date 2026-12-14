/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Core.ChannelDilation
import QITFoundation.R50.Wilde.Core.ChannelDilationBetween
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone

/-! Monotonicity of quantum relative entropy under channels between systems.
The Stinespring isometry preserves relative entropy, and discarding its environment
decreases it (Wilde, Theorem 11.8.1).
-/

set_option autoImplicit false

namespace Wilde.Core

open AxQM ContinuousLinearMap Coding
open scoped TensorProduct

universe u

variable {S T : QSystem.{u}}

/-- Wilde Theorem 11.8.1 for an arbitrary channel between systems and positive
operators satisfying the support condition. -/
theorem quantumRelativeEntropy_le_of_isChannelBetween [Nonempty (krausIdxBetween S T)]
    {N : (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space)} (hN : IsChannelBetween N)
    {ρ σ : S.space →L[ℂ] S.space} (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hsupp : ρ.HasSupportLE σ) :
    (N ρ).quantumRelativeEntropy (N σ) ≤ ρ.quantumRelativeEntropy σ := by
  classical
  have : NormedSpace ℝ (S.space →L[ℂ] S.space) := NormedSpace.complexToReal
  have : IsScalarTower ℝ ℂ (S.space →L[ℂ] S.space) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : NormedSpace ℝ ((T ⊗ envSystemBetween S T).space →L[ℂ]
      (T ⊗ envSystemBetween S T).space) := NormedSpace.complexToReal
  have : IsScalarTower ℝ ℂ ((T ⊗ envSystemBetween S T).space →L[ℂ]
      (T ⊗ envSystemBetween S T).space) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨A, hA, hEq⟩ := exists_kraus_of_isChannelBetween hN
  subst hEq
  set V := stinespringIsometry A
  have hViso : adjoint V ∘L V = 1 := adjoint_stinespringIsometry_comp_self hA
  have hρ' : (V ∘L ρ ∘L adjoint V).IsPositive := hρ.conj_adjoint V
  have hσ' : (V ∘L σ ∘L adjoint V).IsPositive := hσ.conj_adjoint V
  have hsupp' : (V ∘L ρ ∘L adjoint V).HasSupportLE (V ∘L σ ∘L adjoint V) :=
    hasSupportLE_conj_isometry hViso hsupp
  have hdrop := quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE
    (envBasisBetween S T) hρ' hσ' hsupp'
  rw [← partialTraceRightQ_stinespringIsometry_conj A ρ,
    ← partialTraceRightQ_stinespringIsometry_conj A σ]
  exact hdrop.trans
    (le_of_eq (quantumRelativeEntropy_conj_isometry hViso hρ.isSelfAdjoint hσ.isSelfAdjoint))

end Wilde.Core
