import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Concrete.Rotation
import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Concrete.Pauli
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import AxQM.Postulates.API.Qubit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import AxQM.Postulates.API.BlochRotationGate

/-!
# The general-axis rotation gate `R_n̂(θ)` on the qubit

Nielsen & Chuang, eq. (4.8): `R_n̂(θ) = exp(−iθ n̂·σ/2)`, promoted from the concrete `2 × 2`
matrix `Concrete.rotAxis n θ` to a closed-system `Evolution` of the `qubit` through the
`⋆`-algebra isomorphism `Matrix.toEuclideanCLM`.

The original module took unitarity from `Concrete.rotAxis_mem_unitaryGroup`; the R50
`Concrete.Rotation` module does not provide it, so it is proved here as
`R50Aux.rotAxis_mem_unitaryGroup`.
-/

-- ctx7-exempt: lane rules forbid network use; Mathlib names checked by grep of the pinned checkout.

noncomputable section

namespace AxQM

namespace R50Aux

open Matrix

/-- `n · σ` is Hermitian for a real three-vector `n` (each Pauli matrix is Hermitian and the
coefficients are real). -/
theorem pauliDot_isHermitian (n : Fin 3 → ℝ) : (Concrete.pauliDot n).IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Concrete.pauliDot, Concrete.pauliX, Concrete.pauliY, Concrete.pauliZ,
      Matrix.conjTranspose_apply]

/-- The rotation `exp(−iθ n·σ/2)` is unitary for every axis `n` (not only unit axes): it is the
exponential of the anti-Hermitian matrix `−i(θ/2) n·σ` (Nielsen & Chuang, eq. (4.8) and
Exercise 2.19). -/
theorem rotAxis_mem_unitaryGroup (n : Fin 3 → ℝ) (θ : ℝ) :
    Concrete.rotAxis n θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    ((((-(θ / 2) : ℝ) : ℂ) * Complex.I) • Concrete.pauliDot n) with hA
  have hskew : star A = -A := by
    rw [hA, star_smul, (pauliDot_isHermitian n).star_eq, ← neg_smul]
    congr 1
    simp [Complex.conj_ofReal]
  have hrot : Concrete.rotAxis n θ = NormedSpace.exp A := rfl
  have hstar : star (NormedSpace.exp A) = NormedSpace.exp (star A) :=
    (Matrix.exp_conjTranspose A).symm
  rw [Matrix.mem_unitaryGroup_iff, hrot, hstar, hskew,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

end R50Aux

end AxQM
