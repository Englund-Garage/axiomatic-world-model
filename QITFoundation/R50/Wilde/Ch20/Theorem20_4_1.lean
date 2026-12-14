/-
Hadamard presentations and degradability, ported from the Wilde formalization (Apache-2.0).
Wilde, Quantum Information Theory, §5.2 and §20.4.1.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Wilde.Ch13.Definition13_5_2
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

namespace Wilde.Ch20
open AxQM Finset InnerProductSpace

/-- A Hadamard presentation: an output basis, normalized environment vectors,
and the complementary-channel and output-diagonal identities. -/
structure HadamardPresentation {A E : QSystem} (N : State A → State A)
    (Nc : State A → State E) where
  idx : Type
  [fin : Fintype idx]
  b : OrthonormalBasis idx ℂ A.space
  ξ : idx → E.space
  ζ : idx → A.space
  unit : ∀ i, ‖ξ i‖ = 1
  hNc : ∀ ρ : State A, (Nc ρ).op =
    ∑ i, (inner ℂ (ζ i) (ρ.op (ζ i))) •
      (rankOne ℂ (ξ i) (ξ i) : E.space →L[ℂ] E.space)
  hdiag : ∀ (ρ : State A) (i : idx),
    inner ℂ (b i) ((N ρ).op (b i)) = inner ℂ (ζ i) (ρ.op (ζ i))

attribute [instance] HadamardPresentation.fin

namespace HadamardPresentation
variable {A E : QSystem} {N : State A → State A} {Nc : State A → State E}

/-- Measure in Bob's basis and prepare the corresponding environment vector. -/
noncomputable def kraus (H : HadamardPresentation N Nc) (i : H.idx) :
    A.space →L[ℂ] E.space := rankOne ℂ (H.ξ i) (H.b i)

/-- Normalized preparation vectors give a complete Kraus family. -/
theorem kraus_completeness (H : HadamardPresentation N Nc) :
    ∑ i, (ContinuousLinearMap.adjoint (H.kraus i)).comp (H.kraus i) = 1 := by
  classical
  have hstep : ∀ i : H.idx, (ContinuousLinearMap.adjoint (H.kraus i)).comp (H.kraus i)
      = (rankOne ℂ (H.b i) (H.b i) : A.space →L[ℂ] A.space) := by
    intro i
    rw [kraus, InnerProductSpace.adjoint_rankOne]
    ext z
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, H.unit]
    simp
  rw [Finset.sum_congr rfl fun i _ => hstep i]
  exact H.b.sum_rankOne_eq_id

/-- The degrading state map associated with the complete Kraus family. -/
noncomputable def degrader (H : HadamardPresentation N Nc) (σ : State A) : State E where
  op := ContinuousLinearMap.krausSumₗ H.kraus σ.op
  isDensity := Wilde.Core.Coding.isDensityOp_krausSum_between
    H.kraus H.kraus_completeness σ.isDensity

/-- The degrading state map is a channel between systems. -/
theorem degrader_isChannelTo (H : HadamardPresentation N Nc) :
    Wilde.Core.IsChannelTo H.degrader :=
  Wilde.Core.Coding.isChannelTo_of_kraus H.kraus H.kraus_completeness fun _ => rfl

/-- Measuring the output diagonal reproduces the complementary channel. -/
theorem degrader_comp (H : HadamardPresentation N Nc) (ρ : State A) :
    H.degrader (N ρ) = Nc ρ := by
  classical
  apply State.ext
  change ContinuousLinearMap.krausSumₗ H.kraus (N ρ).op = (Nc ρ).op
  rw [H.hNc ρ]
  simp only [ContinuousLinearMap.krausSumₗ, LinearMap.coe_mk, AddHom.coe_mk, kraus]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [InnerProductSpace.adjoint_rankOne]
  ext z
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    smul_apply, map_smul, smul_smul]
  rw [H.hdiag ρ i]
  ring_nf

/-- A channel with a Hadamard presentation is degradable. -/
theorem isDegradable (H : HadamardPresentation N Nc)
    (hc : Wilde.Ch13.IsComplementary N Nc) : Wilde.Ch13.IsDegradable N :=
  ⟨E, Nc, H.degrader, hc, H.degrader_isChannelTo, fun ρ => (H.degrader_comp ρ).symm⟩

end HadamardPresentation
end Wilde.Ch20
