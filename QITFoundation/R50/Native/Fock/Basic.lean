/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native infinite-dimensional bosonic layer.
`QSystem` is finite-dimensional by design, so this layer lives beside it: `ℓ²(ℕⁿ)` Fock space,
positive trace-one states (diagonal `HasSum` criterion), finite energy, cfc entropy, and the
passive beam splitter given by its Fock-basis matrix elements.
Design (states via `HasSum` of the number-basis diagonal; beam-splitter output as a `HasSum`
relation on matrix entries) follows OpenAI's `OAI.InformationTheory.PhotonNumber.Basic`
(github.com/openai/math @ 1581d4cb, Apache-2.0; see NOTICE); restated here
in our own names; the Fock-basis beam-splitter coefficient is the textbook expansion of
`(√η c† − √(1−η) d†)^a (√(1−η) c† + √η d†)^b |0⟩ / √(a! b!)`.
Definitions and theorems in this module are proved (`SORRY_BOUNTIES.md`). -/
import Mathlib

noncomputable section

namespace Native.Fock

open scoped BigOperators InnerProductSpace

/-- Occupation-number labels for `n` modes. -/
abbrev Occ (n : ℕ) := Fin n → ℕ

/-- Untruncated `n`-mode Fock space `ℓ²(ℕⁿ; ℂ)`. -/
abbrev FockSpace (n : ℕ) := lp (fun _ : Occ n => ℂ) 2

/-- Number-basis vector `|k⟩`. -/
def ket {n : ℕ} (k : Occ n) : FockSpace n := lp.single 2 k 1

/-- Number-basis matrix element `⟨k|T|l⟩`. -/
def mel {n : ℕ} (T : FockSpace n →L[ℂ] FockSpace n) (k l : Occ n) : ℂ := ⟪ket k, T (ket l)⟫_ℂ

/-- A density operator on `n` modes: positive, with number-basis diagonal summing to one
(for positive bounded operators this is exactly trace class with trace one). -/
structure FState (n : ℕ) where
  op : FockSpace n →L[ℂ] FockSpace n
  pos : op.IsPositive
  trace_one : HasSum (fun k => (mel op k k).re) 1

/-- Total photon number of a label. -/
def photons {n : ℕ} (k : Occ n) : ℕ := ∑ j, k j

/-- Finite mean total photon number `Tr(ρ ∑ⱼ aⱼ†aⱼ) < ∞`. -/
def FiniteEnergy {n : ℕ} (ρ : FState n) : Prop :=
  Summable (fun k => (photons k : ℝ) * (mel ρ.op k k).re)

/-- Von Neumann entropy `−Tr ρ log ρ` (nats) via the continuous functional calculus.
Junk value `0` if the diagonal series diverges; every theorem below is stated under
`FiniteEnergy`, where `entropy_summable_of_finiteEnergy` (RED) rules this out. -/
def entropy {n : ℕ} (ρ : FState n) : ℝ :=
  ∑' k, (mel (cfc (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) ρ.op) k k).re

/-- Thermal entropy per mode `g(t) = (t+1) log(t+1) − t log t`. -/
def g (t : ℝ) : ℝ := (t + 1) * Real.log (t + 1) - t * Real.log t

/-- Inverse of `g` on `[0,∞)` as a lower level cut. -/
def gInv (s : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ s ≤ g t}

/-- One-mode beam-splitter amplitude `⟨k,e| U_η |a,b⟩` (output modes `c = √η a + √(1−η) b`). -/
def bs1 (η : ℝ) (k e a b : ℕ) : ℝ :=
  if k + e = a + b then
    Real.sqrt ((k.factorial * e.factorial : ℝ) / (a.factorial * b.factorial)) *
      ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
        if p + q = k then
          (a.choose p : ℝ) * (b.choose q) * Real.sqrt η ^ p * (-Real.sqrt (1 - η)) ^ (a - p) *
            Real.sqrt (1 - η) ^ q * Real.sqrt η ^ (b - q)
        else 0
  else 0

/-- `n`-mode amplitude: the same beam splitter on each mode pair. -/
def bs {n : ℕ} (η : ℝ) (k e a b : Occ n) : ℝ := ∏ j, bs1 η (k j) (e j) (a j) (b j)

/-- Input splittings `(a, k+e−a)` compatible with output `(k, e)` (photon number conserved). -/
abbrev Split {n : ℕ} (k e : Occ n) := ∀ j, Fin (k j + e j + 1)

def Split.fst {n : ℕ} {k e : Occ n} (s : Split k e) : Occ n := fun j => s j
def Split.snd {n : ℕ} {k e : Occ n} (s : Split k e) : Occ n := fun j => k j + e j - s j

/-- Environment-label `e` block of `⟨k| Tr_d[U(ρA⊗ρB)U†] |l⟩`. -/
def outBlock {n : ℕ} (η : ℝ) (ρA ρB : FState n) (k l e : Occ n) : ℂ :=
  ∑ s : Split k e, ∑ t : Split l e,
    (bs η k e s.fst s.snd : ℂ) * mel ρA.op s.fst t.fst * mel ρB.op s.snd t.snd *
      (bs η l e t.fst t.snd : ℂ)

/-- `ρC` is the retained output `c = √η a + √(1−η) b` of independent inputs `ρA ⊗ ρB`. -/
def IsBSOutput {n : ℕ} (η : ℝ) (ρA ρB ρC : FState n) : Prop :=
  ∀ k l, HasSum (outBlock η ρA ρB k l) (mel ρC.op k l)

/-- `ρ` is the product thermal state `τ_N^{⊗n}` (mean photon number `N` per mode). -/
def IsThermal {n : ℕ} (N : ℝ) (ρ : FState n) : Prop :=
  ∀ k l, mel ρ.op k l = if k = l then ((∏ j, N ^ k j / (N + 1) ^ (k j + 1) : ℝ) : ℂ) else 0

end Native.Fock
