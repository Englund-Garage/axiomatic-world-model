import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture

/-! Definitions for Wilde, Quantum Information Theory (2nd ed.), §13.3,
Theorem 13.3.1. Ported from the Wilde formalization (Apache-2.0). -/

namespace Wilde.Ch13

open AxQM
open scoped TensorProduct

variable {A B : QSystem}

/-- A presented tensor channel is a channel on the composite system whose action
on product states agrees with the product of the two given maps. -/
def IsTensorChannel (E : State A → State A) (M : State B → State B)
    (EM : State (A ⊗ B) → State (A ⊗ B)) : Prop :=
  IsChannel EM ∧ ∀ (ρ : State A) (σ : State B), EM (ρ.tmul σ) = (E ρ).tmul (M σ)

section
universe u

/-- The iterated system: `A^{(0)} = A` and `A^{(n+1)} = A ⊗ A^{(n)}`. -/
noncomputable def iterSystem (A : QSystem.{u}) : ℕ → QSystem.{u}
  | 0 => A
  | n + 1 => A ⊗ iterSystem A n

end

end Wilde.Ch13
