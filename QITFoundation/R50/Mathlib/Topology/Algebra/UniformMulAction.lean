import Mathlib.Topology.Algebra.UniformMulAction

universe u v

variable (M : Type u) (X : Type v) [UniformSpace X] [SMul M X]

/-- Name-compatibility alias: NOT an instance; upstream already provides
`UniformContinuousConstSMul.instContinuousConstSMul`, so adding a duplicate instance is avoided. -/
@[to_additive]
theorem UniformContinuousConstSMul.to_continuousConstSMul
    [UniformContinuousConstSMul M X] : ContinuousConstSMul M X :=
  UniformContinuousConstSMul.instContinuousConstSMul M X
