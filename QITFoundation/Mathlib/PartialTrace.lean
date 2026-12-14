/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract

/-!
# Partial traces on a binary tensor product

For an orthonormal basis `b` of `F`, the partial trace over the right factor of an operator
`f` on `E ⊗ F` is

  `Tr_F f = ∑ⱼ (I ⊗ ⟨bⱼ|) f (I ⊗ |bⱼ⟩)`

(Wilde, Definition 4.3.4 and eq. (4.145); Nielsen & Chuang §2.4.3, eq. (2.178), extended
linearly). The partial trace over the left factor is defined symmetrically. Both are defined for
a chosen orthonormal basis, as the restated headers take one; the value does not depend on the
basis (`partialTraceRight_congr_basis`, from AxQMLib's `partialTraceRight_eq_of_basis`).

## Main definitions

* `LinearMap.partialTraceRight b f : E →ₗ[𝕜] E` for `f : E ⊗ F →ₗ E ⊗ F`, `b` a basis of `F`.
* `LinearMap.partialTraceLeft b f : F →ₗ[𝕜] F` for `f : E ⊗ F →ₗ E ⊗ F`, `b` a basis of `E`.

## Main results

* `LinearMap.trace_partialTraceRight`, `LinearMap.trace_partialTraceLeft`: the partial trace
  preserves the trace.
* `LinearMap.IsPositive.partialTraceRight`, `LinearMap.IsPositive.partialTraceLeft`: the partial
  trace preserves positivity.
* `LinearMap.partialTraceRight_map`, `LinearMap.partialTraceLeft_map`:
  `Tr_F (f ⊗ g) = (tr g) • f` and `Tr_E (f ⊗ g) = (tr f) • g`.
* `LinearMap.partialTraceRight_congr_basis`, `LinearMap.partialTraceLeft_congr_basis`:
  independence of the basis.
* `ContinuousLinearMap.IsDensityOp.partialTraceRight` and `.partialTraceLeft`.
-/

open scoped TensorProduct InnerProductSpace

namespace LinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

section Def

end Def

section Basic

/-- `Tr_F (f ⊗ g) = (tr g) • f`. -/
theorem partialTraceRight_map [FiniteDimensional 𝕜 F] (b : OrthonormalBasis ι 𝕜 F)
    (f : E →ₗ[𝕜] E) (g : F →ₗ[𝕜] F) :
    partialTraceRight b (TensorProduct.map f g) = trace 𝕜 F g • f :=
  partialTraceRight_tensorMap b f g

/-- `Tr_E (f ⊗ g) = (tr f) • g`. -/
theorem partialTraceLeft_map [FiniteDimensional 𝕜 E] (b : OrthonormalBasis ι 𝕜 E)
    (f : E →ₗ[𝕜] E) (g : F →ₗ[𝕜] F) :
    partialTraceLeft b (TensorProduct.map f g) = trace 𝕜 E f • g :=
  partialTraceLeft_tensorMap b f g

/-- `restrictRight b k` is `rid ∘ (I ⊗ ⟨b k|)`. -/
theorem restrictRight_eq_rid_lTensor (b : OrthonormalBasis ι 𝕜 F) (k : ι) :
    (restrictRight b k : E ⊗[𝕜] F →ₗ[𝕜] E) =
      (TensorProduct.rid 𝕜 E).toLinearMap ∘ₗ (innerₛₗ 𝕜 (b k)).lTensor E := by
  apply TensorProduct.ext'
  intro x y
  simp

/-- `restrictLeft b k` is `lid ∘ (⟨b k| ⊗ I)`. -/
theorem restrictLeft_eq_lid_rTensor (b : OrthonormalBasis ι 𝕜 E) (k : ι) :
    (restrictLeft b k : E ⊗[𝕜] F →ₗ[𝕜] F) =
      (TensorProduct.lid 𝕜 F).toLinearMap ∘ₗ (innerₛₗ 𝕜 (b k)).rTensor F := by
  apply TensorProduct.ext'
  intro x y
  simp

/-- `partialTraceRight_apply` in the `rid ∘ (I ⊗ ⟨b k|)` form. -/
theorem partialTraceRight_apply_rid (b : OrthonormalBasis ι 𝕜 F) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
    (x : E) :
    partialTraceRight b f x =
      ∑ k, TensorProduct.rid 𝕜 E ((innerₛₗ 𝕜 (b k)).lTensor E (f (x ⊗ₜ[𝕜] b k))) := by
  rw [partialTraceRight_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [restrictRight_eq_rid_lTensor]
  rfl

/-- `partialTraceLeft_apply` in the `lid ∘ (⟨b k| ⊗ I)` form. -/
theorem partialTraceLeft_apply_lid (b : OrthonormalBasis ι 𝕜 E) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
    (y : F) :
    partialTraceLeft b f y =
      ∑ k, TensorProduct.lid 𝕜 F ((innerₛₗ 𝕜 (b k)).rTensor F (f (b k ⊗ₜ[𝕜] y))) := by
  rw [partialTraceLeft_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [restrictLeft_eq_lid_rTensor]
  rfl

end Basic

section Adjoint

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- `I ⊗ ⟨y|` is the adjoint of `I ⊗ |y⟩`. -/
theorem adjoint_flip_mk (y : F) :
    LinearMap.adjoint ((TensorProduct.mk 𝕜 E F).flip y) =
      (TensorProduct.rid 𝕜 E).toLinearMap ∘ₗ (innerₛₗ 𝕜 y).lTensor E := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro z x
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp [TensorProduct.inner_tmul, inner_smul_left, mul_comm]
  | add z w hz hw => simp_all [inner_add_left]

/-- `⟨y| ⊗ I` is the adjoint of `|y⟩ ⊗ I`. -/
theorem adjoint_mk (y : E) :
    LinearMap.adjoint (TensorProduct.mk 𝕜 E F y) =
      (TensorProduct.lid 𝕜 F).toLinearMap ∘ₗ (innerₛₗ 𝕜 y).rTensor F := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro z x
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp [TensorProduct.inner_tmul, inner_smul_left]
  | add z w hz hw => simp_all [inner_add_left]

theorem partialTraceRight_eq_sum_adjoint (b : OrthonormalBasis ι 𝕜 F)
    (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceRight b f =
      ∑ j, LinearMap.adjoint ((TensorProduct.mk 𝕜 E F).flip (b j)) ∘ₗ f ∘ₗ
        (TensorProduct.mk 𝕜 E F).flip (b j) := by
  simp only [adjoint_flip_mk, partialTraceRight_eq_sum, LinearMap.comp_assoc]; rfl

theorem partialTraceLeft_eq_sum_adjoint (b : OrthonormalBasis ι 𝕜 E)
    (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceLeft b f =
      ∑ j, LinearMap.adjoint (TensorProduct.mk 𝕜 E F (b j)) ∘ₗ f ∘ₗ
        TensorProduct.mk 𝕜 E F (b j) := by
  simp only [adjoint_mk, partialTraceLeft_eq_sum, LinearMap.comp_assoc]; rfl

/-- The partial trace over the right factor preserves positivity. -/
theorem IsPositive.partialTraceRight {f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hf : f.IsPositive)
    (b : OrthonormalBasis ι 𝕜 F) : (partialTraceRight b f).IsPositive := by
  rw [partialTraceRight_eq_sum_adjoint]
  exact isPositive_sum _ fun j _ => hf.adjoint_conj _

/-- The partial trace over the left factor preserves positivity. -/
theorem IsPositive.partialTraceLeft {f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hf : f.IsPositive)
    (b : OrthonormalBasis ι 𝕜 E) : (partialTraceLeft b f).IsPositive := by
  rw [partialTraceLeft_eq_sum_adjoint]
  exact isPositive_sum _ fun j _ => hf.adjoint_conj _

/-- **Basis-free form of the partial trace over the right factor**:
`⟪y, Tr_F f x⟫ = Tr ((⟨y| ⊗ I) ∘ f ∘ (|x⟩ ⊗ I))`, a full trace on `F`. -/
theorem inner_partialTraceRight (b : OrthonormalBasis ι 𝕜 F) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
    (x y : E) :
    ⟪y, partialTraceRight b f x⟫_𝕜 =
      trace 𝕜 F (adjoint (TensorProduct.mk 𝕜 E F y) ∘ₗ f ∘ₗ TensorProduct.mk 𝕜 E F x) := by
  rw [trace_eq_sum_inner _ b, partialTraceRight_eq_sum_adjoint]
  simp only [LinearMap.sum_apply, inner_sum, comp_apply, adjoint_inner_right,
    flip_apply]

/-- **Basis-free form of the partial trace over the left factor**. -/
theorem inner_partialTraceLeft (b : OrthonormalBasis ι 𝕜 E) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)
    (x y : F) :
    ⟪y, partialTraceLeft b f x⟫_𝕜 =
      trace 𝕜 E (adjoint ((TensorProduct.mk 𝕜 E F).flip y) ∘ₗ f ∘ₗ (TensorProduct.mk 𝕜 E F).flip x) := by
  rw [trace_eq_sum_inner _ b, partialTraceLeft_eq_sum_adjoint]
  simp only [LinearMap.sum_apply, inner_sum, comp_apply, adjoint_inner_right,
    flip_apply]

/-- The partial trace over the right factor does not depend on the orthonormal basis. -/
theorem partialTraceRight_congr_basis {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι 𝕜 F)
    (b' : OrthonormalBasis ι' 𝕜 F) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceRight b f = partialTraceRight b' f :=
  partialTraceRight_eq_of_basis b b' f

/-- The partial trace over the left factor does not depend on the orthonormal basis. -/
theorem partialTraceLeft_congr_basis {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι 𝕜 E)
    (b' : OrthonormalBasis ι' 𝕜 E) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceLeft b f = partialTraceLeft b' f :=
  partialTraceLeft_eq_of_basis b b' f

end Adjoint

section Trace

/-- Resolution of the identity on `E ⊗ F` through the right factor. -/
theorem sum_flip_mk_comp_rid (b : OrthonormalBasis ι 𝕜 F) :
    ∑ j, (TensorProduct.mk 𝕜 E F).flip (b j) ∘ₗ
        ((TensorProduct.rid 𝕜 E).toLinearMap ∘ₗ (innerₛₗ 𝕜 (b j)).lTensor E) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, innerₛₗ_apply_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, LinearMap.id_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
    b.sum_repr']

/-- Resolution of the identity on `E ⊗ F` through the left factor. -/
theorem sum_mk_comp_lid (b : OrthonormalBasis ι 𝕜 E) :
    ∑ j, TensorProduct.mk 𝕜 E F (b j) ∘ₗ
        ((TensorProduct.lid 𝕜 F).toLinearMap ∘ₗ (innerₛₗ 𝕜 (b j)).rTensor F) =
      LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, innerₛₗ_apply_apply, TensorProduct.mk_apply,
    LinearMap.id_apply, ← TensorProduct.smul_tmul]
  rw [← TensorProduct.sum_tmul, b.sum_repr']

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

end Trace

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The partial trace over the right factor of a density operator is a density operator
(Wilde §4.3.3, Exercise 4.3.8: the reduced state). -/
theorem IsDensityOp.partialTraceRight {A : E ⊗[𝕜] F →L[𝕜] E ⊗[𝕜] F} (hA : A.IsDensityOp)
    (b : OrthonormalBasis ι 𝕜 F) :
    (LinearMap.partialTraceRight b (A : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)).toContinuousLinearMap.IsDensityOp
    where
  left := (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    (hA.toLinearMap_isPositive.partialTraceRight b)
  right := by
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.trace_partialTraceRight, hA.trace_eq_one]

/-- The partial trace over the left factor of a density operator is a density operator. -/
theorem IsDensityOp.partialTraceLeft {A : E ⊗[𝕜] F →L[𝕜] E ⊗[𝕜] F} (hA : A.IsDensityOp)
    (b : OrthonormalBasis ι 𝕜 E) :
    (LinearMap.partialTraceLeft b (A : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)).toContinuousLinearMap.IsDensityOp
    where
  left := (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    (hA.toLinearMap_isPositive.partialTraceLeft b)
  right := by
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.trace_partialTraceLeft, hA.trace_eq_one]

end ContinuousLinearMap
