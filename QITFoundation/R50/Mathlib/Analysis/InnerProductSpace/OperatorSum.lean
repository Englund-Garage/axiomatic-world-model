import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.LinearMap
import ToMathlib.Analysis.InnerProductSpace.OperatorSum

open scoped InnerProductSpace TensorProduct

namespace ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [CompleteSpace G]
  {ι : Type*} [Fintype ι]

end ContinuousLinearMap

namespace LinearMap
section KrausFromDilation
variable {𝕜 Hin E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hin] [InnerProductSpace 𝕜 Hin] [FiniteDimensional 𝕜 Hin]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {ι : Type*} [Fintype ι]

end KrausFromDilation

section AncillaDilation
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

end AncillaDilation
end LinearMap

namespace ContinuousLinearMap.R50Aux

variable {X V : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
theorem gram_extension (f g : X →ₗ[ℂ] V) (h : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪g x, g y⟫_ℂ) :
    ∃ U : V →ₗᵢ[ℂ] V, ∀ x, U (f x) = g x := by
  classical
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have fr (z : LinearMap.range f) : f (r z) = z := by
    exact congrArg Subtype.val (LinearMap.congr_fun hr z)
  have hz (x : X) (hx : f x = 0) : g x = 0 := by
    apply (@inner_self_eq_zero ℂ V _ _ _).mp
    rw [← h, hx, inner_zero_left]
  have gr (x : X) : g (r (f.rangeRestrict x)) = g x := by
    have hh := hz (r (f.rangeRestrict x) - x) (by simp [fr])
    simpa only [map_sub, sub_eq_zero] using hh
  let L : LinearMap.range f →ₗ[ℂ] V := g.comp r
  have hi : ∀ x y, ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    change ⟪g (r x), g (r y)⟫_ℂ = _
    rw [← h, fr, fr]
    rfl
  let I := L.isometryOfInner hi
  refine ⟨I.extend, fun x => ?_⟩
  change I.extend (f.rangeRestrict x : V) = _
  rw [LinearIsometry.extend_apply]
  exact gr x

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem family_gram_extension (e f : α → EuclideanSpace ℂ ι)
    (h : ∀ a b, ⟪e a, e b⟫_ℂ = ⟪f a, f b⟫_ℂ) :
    ∃ U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι, ∀ a, U (f a) = e a := by
  classical
  let ef := Fintype.linearCombination ℂ e
  let ff := Fintype.linearCombination ℂ f
  have hh : ∀ x y, ⟪ff x, ff y⟫_ℂ = ⟪ef x, ef y⟫_ℂ := by
    intro x y
    simp only [ff, ef, Fintype.linearCombination_apply, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right]
    simp_rw [h]
  obtain ⟨U, hu⟩ := gram_extension ff ef hh
  refine ⟨U, fun a => ?_⟩
  simpa [ff, ef] using hu (Pi.single a 1)

theorem unitary_of_gram (e f : α → EuclideanSpace ℂ ι)
    (h : ∀ a b, ⟪e a, e b⟫_ℂ = ⟪f a, f b⟫_ℂ) :
    ∃ u ∈ Matrix.unitaryGroup ι ℂ, ∀ a i, e a i = ∑ j, u i j * f a j := by
  classical
  obtain ⟨U, hu⟩ := family_gram_extension e f h
  let W := LinearIsometryEquiv.ofSurjective U
    (LinearMap.surjective_of_injective U.injective)
  let b := EuclideanSpace.basisFun ι ℂ
  let u := LinearMap.toMatrix b.toBasis b.toBasis W.toLinearEquiv.toLinearMap
  refine ⟨u, W.toMatrix_mem_unitaryGroup b b, fun a i => ?_⟩
  have hh := congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
    W.toLinearEquiv.toLinearMap (f a)) i
  change (∑ j, u i j * f a j) = W (f a) i at hh
  rw [hh]
  exact congrArg (fun x : EuclideanSpace ℂ ι => x i) (hu a).symm

end ContinuousLinearMap.R50Aux

namespace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι]

end ContinuousLinearMap
