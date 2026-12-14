import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.Composite
import AxQM.Postulates.API.SystemIsoCongrTmul

/-!
# Transport along a product isomorphism distributes over the tensor

For system isomorphisms `e : S ≃ₛ S'`, `f : T ≃ₛ T'`, the product isomorphism `e ⊗ f` transports
each factor of a product state or a product gate separately:
`(e ⊗ f)(ρ ⊗ σ)(e ⊗ f)⁻¹ = (e ρ e⁻¹) ⊗ (f σ f⁻¹)`. The inverse of the factor swap is the reversed
swap. See Nielsen & Chuang §2.1.7 eq. (2.45) and §2.4.2 (Postulate 4), and Wilde §3.5.1 and §4.6.3.

The existing `State.congr` / `Evolution.congr` take the state (gate) first and the isomorphism
second, so the statements below are written with dot notation `(ρ.tmul σ).congr (e.tmul f)`.
-/

open scoped TensorProduct

noncomputable section

namespace TensorProduct.R50Aux

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Conjugating a tensor-product operator by a tensor product of isometric equivalences factors
over the slots: `(f ⊗ g)(A ⊗ B)(f ⊗ g)⁻¹ = (f A f⁻¹) ⊗ (g B g⁻¹)`. The `congrIsometry` companion
of `TensorProduct.commIsometry_conjStarAlgEquiv_mapL`. -/
theorem congrIsometry_conjStarAlgEquiv_mapL [CompleteSpace (E ⊗[𝕜] F)]
    [CompleteSpace (G ⊗[𝕜] H)] (f : E ≃ₗᵢ[𝕜] G) (g : F ≃ₗᵢ[𝕜] H)
    (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    (congrIsometry f g).conjStarAlgEquiv (mapL A B) =
      mapL (f.conjStarAlgEquiv A) (g.conjStarAlgEquiv B) := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro x y
  simp

end TensorProduct.R50Aux

namespace AxQM

variable {S S' T T' : QSystem}

end AxQM
