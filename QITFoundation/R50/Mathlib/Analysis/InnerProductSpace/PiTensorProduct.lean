import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.Data.Fintype.BigOperators
import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Basic
import QITFoundation.R50.Mathlib.Data.Set.Defs
import QITFoundation.R50.Mathlib.LinearAlgebra.Multilinear.Basic
import ToMathlib.LinearAlgebra.PiTensorProduct.Finiteness
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import ToMathlib.Analysis.InnerProductSpace.PiTensorProduct

open scoped TensorProduct ComplexConjugate
open Module

namespace PiTensorProduct
variable {ι : Type*} [Finite ι] {𝕜 : Type*} [RCLike 𝕜] {s : ι → Type*}
  [∀ i, NormedAddCommGroup (s i)] [∀ i, InnerProductSpace 𝕜 (s i)]

/-- Sesquilinearity extends an identity on pure tensors to the entire tensor product. -/
theorem R50Aux.inner_map_of_tprod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (f : (⨂[𝕜] i, s i) →ₗ[𝕜] E)
    (h : ∀ a b, inner 𝕜 (f (tprod 𝕜 a)) (f (tprod 𝕜 b)) =
      inner 𝕜 (tprod 𝕜 a) (tprod 𝕜 b)) (x y : ⨂[𝕜] i, s i) :
    inner 𝕜 (f x) (f y) = inner 𝕜 x y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod t b => simp only [map_smul, inner_smul_left, inner_smul_right, h]
    | add y z hy hz => simp only [map_add, inner_add_right, hy, hz]
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]

section Reindex
variable {ι₂ : Type*} [Finite ι₂]

end Reindex

section TmulEquivDep
variable {ι₂ : Type*} [Finite ι₂] (N : ι ⊕ ι₂ → Type*)
  [∀ i, NormedAddCommGroup (N i)] [∀ i, InnerProductSpace 𝕜 (N i)]

/-- The inverse splitting map preserves the inner product on spanning pure tensors. -/
theorem R50Aux.inner_tmulEquivDep_symm (x y : ⨂[𝕜] i, N i) :
    inner 𝕜 ((tmulEquivDep 𝕜 N).symm x) ((tmulEquivDep 𝕜 N).symm y) = inner 𝕜 x y := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ι₂
  apply R50Aux.inner_map_of_tprod (tmulEquivDep 𝕜 N).symm.toLinearMap _ x y
  intro a b
  simp only [LinearEquiv.coe_coe, tmulEquivDep_symm_apply, TensorProduct.inner_tmul,
    inner_tprod_tprod, Fintype.prod_sum_type]

end TmulEquivDep

section Subsingleton
variable [Subsingleton ι] (i₀ : ι)

end Subsingleton
end PiTensorProduct
