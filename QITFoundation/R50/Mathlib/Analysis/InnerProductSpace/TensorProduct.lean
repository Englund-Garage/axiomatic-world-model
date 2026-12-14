import Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct

/-! Tensor product operator identities and contraction of the first factor. -/

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

open scoped TensorProduct

namespace TensorProduct

@[simp]
theorem mapL_toLinearMap [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 H]
    (f : E →L[𝕜] F) (g : G →L[𝕜] H) :
    (mapL f g).toLinearMap = TensorProduct.map f.toLinearMap g.toLinearMap :=
  toLinearMap_mapL f g

local instance r50TensorComplete [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 G] :
    CompleteSpace (E ⊗[𝕜] G) :=
  FiniteDimensional.completeSpace 𝕜 _

/-- Taking adjoints commutes with the tensor product of operators. -/
@[simp]
theorem mapL_adjoint [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 H]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
    (f : E →L[𝕜] F) (g : G →L[𝕜] H) :
    (mapL f g).adjoint = mapL f.adjoint g.adjoint :=
  adjoint_mapL f g

end TensorProduct
