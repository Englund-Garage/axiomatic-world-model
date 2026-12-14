import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Concrete.Pauli
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import AxQM.Postulates.API.Qubit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import AxQM.Postulates.API.Teleportation

/-!
# The Pauli-`Z` gate on the qubit (teleportation API)

Nielsen & Chuang §1.3.1 and §1.3.7 (quantum teleportation: Bob's `Z^{M₁}` correction), §4.2:
the phase flip `Z = !![1, 0; 0, -1]` acts on the computational basis as `Z|i⟩ = (-1)ⁱ |i⟩`.
It is promoted from the concrete `2 × 2` matrix `Concrete.pauliZ` to a closed-system
`Evolution` of the `qubit` through the `⋆`-algebra isomorphism `Matrix.toEuclideanCLM`.

The original module took unitarity from `Concrete.pauliZ_mem_unitaryGroup`; the R50
`Concrete.Pauli` module does not provide it, so it is proved here as
`R50Aux.pauliZ_mem_unitaryGroup`.
-/

-- ctx7-exempt: lane rules forbid network use; Mathlib names checked by grep of the pinned checkout.

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap InnerProductSpace

noncomputable section

namespace AxQM

namespace R50Aux

/-- The Pauli `Z` matrix is unitary: it is Hermitian and squares to the identity
(Nielsen & Chuang §2.1.3 and Exercise 2.19). -/
theorem pauliZ_mem_unitaryGroup : Concrete.pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Concrete.pauliZ_isHermitian.eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Concrete.pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

end R50Aux

end AxQM
