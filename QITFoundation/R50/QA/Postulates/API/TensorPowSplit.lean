import AxQM.Postulates.PiTensor
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.PiTensorProduct.InnerProduct
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.PiTensorProduct
import QITFoundation.R50.Mathlib.LinearAlgebra.Multilinear.Basic
import AxQM.Postulates.API.TensorPowSplit

/-!
# Splitting a tensor power: the one-factor collapse and the block split

`S ≃ₛ S ^⊗ₛ 1` (a single-factor tensor power is the system itself) and
`S ^⊗ₛ (a + b) ≃ₛ (S ^⊗ₛ a) ⊗ (S ^⊗ₛ b)` (group the first `a` and the last `b` factors), with their
action on (product) vectors. Nielsen & Chuang §2.1.7 (tensor products) and §2.2.8 (Postulate 4,
composite of `n` systems); Wilde §3.7.4 (`n` copies of a qudit).

Adaptation to ax-foundations: `S ^⊗ₛ n` lives on the Hilbert synonym
`PiTensorProduct.HilbertTensor ℂ (fun _ : Fin n => S.space)`, whose norm is not definitionally the
R50 norm on `⨂[ℂ] _ : Fin n, S.space` that carries the isometries `subsingletonEquivₗᵢ`,
`reindexₗᵢ` and `tmulEquivDepₗᵢ`. The two inner products agree on pure tensors, so the identity map
is an isometry (`HilbertTensor.R50Aux.ofTensorₗᵢ`). `tensorPowOne` and `tensorPowAdd` are the
original isometries composed with that identity isometry at the `S ^⊗ₛ n` ends
(`QSystem.R50Aux.tensorPowCarrier`); `blockSplit` and `tensorPowAddIsometry` are verbatim.
-/

open scoped TensorProduct

noncomputable section

namespace PiTensorProduct.HilbertTensor.R50Aux

variable {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜] (E : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]

variable (𝕜) in
/-- `HilbertTensor.ofTensor` (the identity map) as a linear isometric equivalence from
`⨂[𝕜] i, E i` with the R50 inner product: both inner products are `∏ i, ⟪x i, y i⟫` on pure
tensors. -/
def ofTensorₗᵢ : (⨂[𝕜] i, E i) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E :=
  (ofTensor 𝕜 E).isometryOfInner fun x y =>
    PiTensorProduct.R50Aux.inner_map_of_tprod (ofTensor 𝕜 E).toLinearMap
      (fun a b => (inner_tprod a b).trans (inner_tprod_tprod (𝕜 := 𝕜) (a := a) (b := b)).symm) x y

end PiTensorProduct.HilbertTensor.R50Aux

namespace AxQM

/-- The carrier isometry `(⨂[ℂ] _ : Fin n, S.space) ≃ₗᵢ (S ^⊗ₛ n).space`, the identity map.
Unifying the instances of `S ^⊗ₛ n` with those of `HilbertTensor` at default transparency unfolds
the induced Hilbert norm (`whnf` timeout, measured); after `delta` the goal's instances are
projections of the reducible `QSystem.ofModel`, which reducible unification closes directly. -/
def QSystem.R50Aux.tensorPowCarrier (S : QSystem) (n : ℕ) :
    (⨂[ℂ] _ : Fin n, S.space) ≃ₗᵢ[ℂ] (S ^⊗ₛ n).space := by
  exact LinearIsometryEquiv.refl ℂ _

end AxQM
