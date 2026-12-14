/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.QSystem

/-!
# Quantum systems (Postulate 1, carrier; Postulate 4, composition)

A quantum system is described by a finite-dimensional complex Hilbert space, its state space
(Nielsen & Chuang §2.2.1, Postulate 1; Wilde §3.2 and §3.7.1). The state space of a composite
system is the tensor product of the component state spaces (Nielsen & Chuang §2.2.8, Postulate 4;
Wilde §3.5).

## Main definitions

* `AxQM.QSystem`: a finite-dimensional complex inner product space, bundled.
* `AxQM.QSystem.ofModel H`: the system with state space `H`.
* `AxQM.QSystem.dim S`: the dimension of the state space.
* `AxQM.QSystem.compose S T`, notation `S ⊗ T`: the composite system, with state space
  `S.space ⊗[ℂ] T.space` carrying Mathlib's inner product
  (`TensorProduct.instInnerProductSpace`).

The postulate structures themselves come from AxQMLib (`AxQM.Postulates.QSystem`).
-/

open scoped TensorProduct

namespace AxQM

universe u



namespace QSystem

/-- A finite-dimensional state space is complete (a Hilbert space). -/
instance instCompleteSpaceSpace (S : QSystem) : CompleteSpace S.space :=
  FiniteDimensional.completeSpace ℂ S.space

end QSystem


end AxQM
