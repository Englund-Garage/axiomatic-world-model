/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Basic
import AxQM.Postulates.API.PseudoInverse
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import Mathlib.Analysis.InnerProductSpace.Spectrum
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor

/-! A bipartite state is supported inside the product of its marginals' supports.
The slice lemmas use positivity and the partial-trace quadratic-form identities;
the support theorem then expands in the tensor product of marginal eigenbases.
-/
open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap AxQM

namespace Wilde.Core

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
  {ιE ιF κE κF : Type*} [Fintype ιE] [Fintype ιF] [Fintype κE] [Fintype κF]

omit [CompleteSpace E] [CompleteSpace F] in
theorem apply_tmul_eq_zero_of_left
    (b : OrthonormalBasis ιF ℂ F) {ρ : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)} {ρE : E →L[ℂ] E}
    (hρ : 0 ≤ ρ)
    (hred : LinearMap.partialTraceRight b ρ.toLinearMap = ρE.toLinearMap)
    {x : E} (hx : ρE x = 0) (y : F) :
    ρ (x ⊗ₜ[ℂ] y) = 0 := by
  have hpos := (ContinuousLinearMap.isPositive_toLinearMap_iff ρ).mp
    ((ContinuousLinearMap.nonneg_iff_isPositive).mp hρ)
  have hsum : (∑ k, RCLike.re ⟪x ⊗ₜ[ℂ] b k, ρ.toLinearMap (x ⊗ₜ[ℂ] b k)⟫_ℂ) = 0 := by
    rw [← RCLike.re_sum, ← LinearMap.inner_partialTraceRight_self b ρ.toLinearMap x, hred]
    simp [hx]
  have hzero : ∀ k, ρ (x ⊗ₜ[ℂ] b k) = 0 := fun k =>
    ContinuousLinearMap.apply_eq_zero_of_re_inner_self_eq_zero hρ
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpos.re_inner_nonneg_right _).mp
        hsum k (Finset.mem_univ k))
  have hy : y = ∑ k, ⟪b k, y⟫_ℂ • b k := (b.sum_repr' y).symm
  rw [hy, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.tmul_smul, map_smul, hzero, smul_zero, Finset.sum_const_zero]

omit [CompleteSpace E] [CompleteSpace F] in
theorem apply_tmul_eq_zero_of_right
    (b : OrthonormalBasis ιE ℂ E) {ρ : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)} {ρF : F →L[ℂ] F}
    (hρ : 0 ≤ ρ)
    (hred : LinearMap.partialTraceLeft b ρ.toLinearMap = ρF.toLinearMap)
    (x : E) {y : F} (hy : ρF y = 0) :
    ρ (x ⊗ₜ[ℂ] y) = 0 := by
  have hpos := (ContinuousLinearMap.isPositive_toLinearMap_iff ρ).mp
    ((ContinuousLinearMap.nonneg_iff_isPositive).mp hρ)
  have hsum : (∑ k, RCLike.re ⟪b k ⊗ₜ[ℂ] y, ρ.toLinearMap (b k ⊗ₜ[ℂ] y)⟫_ℂ) = 0 := by
    rw [← RCLike.re_sum, ← LinearMap.inner_partialTraceLeft_self b ρ.toLinearMap y, hred]
    simp [hy]
  have hzero : ∀ k, ρ (b k ⊗ₜ[ℂ] y) = 0 := fun k =>
    ContinuousLinearMap.apply_eq_zero_of_re_inner_self_eq_zero hρ
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpos.re_inner_nonneg_right _).mp
        hsum k (Finset.mem_univ k))
  have hx : x = ∑ k, ⟪b k, x⟫_ℂ • b k := (b.sum_repr' x).symm
  rw [hx, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul, hzero k, smul_zero]

omit [CompleteSpace E] [CompleteSpace F] in
theorem hasSupportLE_mapL_of_eigenbases
    (bE : OrthonormalBasis ιE ℂ E) (bF : OrthonormalBasis ιF ℂ F)
    (cE : OrthonormalBasis κE ℂ E) (cF : OrthonormalBasis κF ℂ F)
    {ρ : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)} {ρE : E →L[ℂ] E} {ρF : F →L[ℂ] F}
    {lam : ιE → ℝ} {mu : ιF → ℝ}
    (hρ : 0 ≤ ρ)
    (hE : ∀ i, ρE (bE i) = (lam i : ℂ) • bE i)
    (hF : ∀ j, ρF (bF j) = (mu j : ℂ) • bF j)
    (hredE : LinearMap.partialTraceRight cF ρ.toLinearMap = ρE.toLinearMap)
    (hredF : LinearMap.partialTraceLeft cE ρ.toLinearMap = ρF.toLinearMap) :
    ρ.HasSupportLE (TensorProduct.mapL ρE ρF) := by
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  set b := bE.tensorProduct bF with hb
  have heig : ∀ p : ιE × ιF,
      (TensorProduct.mapL ρE ρF) (b p) = ((lam p.1 * mu p.2 : ℝ) : ℂ) • b p := by
    intro p
    rw [hb, OrthonormalBasis.tensorProduct_apply, TensorProduct.mapL_tmul, hE, hF,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
    push_cast
    rw [mul_comm]
  have hxe : x = ∑ p, ⟪b p, x⟫_ℂ • b p := (b.sum_repr' x).symm
  have hzero_sum : (∑ p, (((lam p.1 * mu p.2 : ℝ) : ℂ) * ⟪b p, x⟫_ℂ) • b p) = 0 := by
    rw [← hx]
    conv_rhs => rw [hxe]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, heig p, smul_smul, mul_comm]
  have hcoef : ∀ q : ιE × ιF, ((lam q.1 * mu q.2 : ℝ) : ℂ) * ⟪b q, x⟫_ℂ = 0 := by
    intro q
    have h : ⟪b q, (∑ p, (((lam p.1 * mu p.2 : ℝ) : ℂ) * ⟪b p, x⟫_ℂ) • b p)⟫_ℂ = 0 := by
      rw [hzero_sum, inner_zero_right]
    rwa [b.orthonormal.inner_right_fintype] at h
  have hb0 : ∀ p : ιE × ιF, lam p.1 * mu p.2 = 0 → ρ (b p) = 0 := by
    intro p hp
    rw [hb, OrthonormalBasis.tensorProduct_apply]
    rcases mul_eq_zero.mp hp with h | h
    · exact apply_tmul_eq_zero_of_left cF hρ hredE (by rw [hE, h]; simp) _
    · exact apply_tmul_eq_zero_of_right cE hρ hredF _ (by rw [hF, h]; simp)
  rw [hxe, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul]
  rcases eq_or_ne (⟪b p, x⟫_ℂ) 0 with h | h
  · rw [h, zero_smul]
  · have hnu : lam p.1 * mu p.2 = 0 := by
      have := hcoef p
      rcases mul_eq_zero.mp this with h1 | h2
      · exact_mod_cast h1
      · exact absurd h2 h
    rw [hb0 p hnu, smul_zero]

/-- A bipartite state is supported inside the product of its marginals' supports. -/
theorem hasSupportLE_op_tmul_reduced {A B : QSystem} (ρ : State (A ⊗ B)) :
    ρ.op.HasSupportLE (ρ.reducedLeft ⊗ ρ.reducedRight).op := by
  rw [State.tmul_op]
  refine hasSupportLE_mapL_of_eigenbases
    ρ.reducedLeft.eigenbasis ρ.reducedRight.eigenbasis
    (stdOrthonormalBasis ℂ A.space) (stdOrthonormalBasis ℂ B.space)
    ((ContinuousLinearMap.nonneg_iff_isPositive).mpr ρ.isDensity.isPositive)
    (fun i => ρ.reducedLeft.op_apply_eigenbasis i)
    (fun j => ρ.reducedRight.op_apply_eigenbasis j)
    ?_ ?_
  · rw [State.reducedLeft_op, LinearMap.coe_toContinuousLinearMap]
  · rw [State.reducedRight_op, LinearMap.coe_toContinuousLinearMap]

end Wilde.Core
