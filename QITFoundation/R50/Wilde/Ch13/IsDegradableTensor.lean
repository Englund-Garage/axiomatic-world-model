/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Ch13.Definition13_5_2
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.TensorChannelOf
import QITFoundation.R50.Wilde.Core.TensorComplementary

/-! Tensor products and tensor powers of degradable channels.
Ported from the Wilde formalization (Apache-2.0), following Wilde, Quantum Information
Theory (2nd ed.), Chapter 13, §13.5.
-/

namespace Wilde.Ch13

open AxQM

universe u

variable {A B : QSystem.{u}}

/-- A presented tensor product of degradable channels is degradable. -/
theorem isDegradable_tensor {N : State A → State A} (hNd : IsDegradable N)
    {M : State B → State B} (hMd : IsDegradable M)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM) :
    IsDegradable NM := by
  obtain ⟨EA, Nc, DN, ⟨UN, ωN, hUN, hNcN⟩, hDN, hdegN⟩ := hNd
  obtain ⟨EB, Mc, DM, ⟨UM, ωM, hUM, hMcM⟩, hDM, hdegM⟩ := hMd
  refine ⟨EA ⊗ EB, Wilde.Core.tensorComplement UN UM ωN ωM,
    Wilde.Core.tensorChannelOf DN hDN DM hDM,
    Wilde.Core.isComplementary_tensorComplement hNM.1 hNM.2 UN ωN hUN UM ωM hUM,
    Wilde.Core.isChannelTo_tensorChannelOf DN hDN DM hDM, ?_⟩
  refine Wilde.Core.tensorComplement_eq_of_forall_tmul hNM.1
    (Wilde.Core.isChannelTo_tensorChannelOf DN hDN DM hDM) UN ωN UM ωM (fun ρ σ => ?_)
  rw [Wilde.Core.tensorComplement_tmul, hNcN, hMcM, hNM.2,
    Wilde.Core.tensorChannelOf_tmul, hdegN, hdegM]

/-- Every presented tensor power of a degradable channel is degradable. -/
theorem isDegradable_iterTensor {A : QSystem.{u}} {N : State A → State A} (hNd : IsDegradable N)
    (Nn : ∀ n : ℕ, State (iterSystem.{u} A n) → State (iterSystem.{u} A n))
    (hN0 : Nn 0 = N) (hNn : ∀ n, IsTensorChannel N (Nn n) (Nn (n + 1))) (n : ℕ) :
    IsDegradable (Nn n) := by
  induction n with
  | zero => rw [hN0]; exact hNd
  | succ n ih => exact isDegradable_tensor hNd ih (hNn n)

/-- Every level of a presented tensor-power tower is a channel. -/
theorem isChannel_iterTensor {A : QSystem.{u}} {N : State A → State A} (hN : IsChannel N)
    (Nn : ∀ n : ℕ, State (iterSystem.{u} A n) → State (iterSystem.{u} A n))
    (hN0 : Nn 0 = N) (hNn : ∀ n, IsTensorChannel N (Nn n) (Nn (n + 1))) (n : ℕ) :
    IsChannel (Nn n) := by
  cases n with
  | zero => rw [hN0]; exact hN
  | succ n => exact (hNn n).1

end Wilde.Ch13
