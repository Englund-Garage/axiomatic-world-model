/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Postulates.Dynamics
import Mathlib.Tactic.Linarith

/-!
# Quantum Charge Conservation, Control-Volume Continuity & Kirchhoff's Current Law
(`QITFoundation.Electromagnetism.ChargeContinuity`)

Derives time-domain Kirchhoff's Current Law (KCL) directly from Postulate 2 of quantum mechanics
(`QITFoundation.Postulates.Dynamics` ← `AxQM.Postulates.Evolution`), together with the algebraic
continuum divergence-continuity identity and dimensionally matched discrete control-volume balance,
with zero external non-`AxQMLib` physics dependencies:

* `ehrenfestCurrent`: Ehrenfest expectation current `d⟨X⟩/dt = ⟨i[H, X]⟩` along unitary evolution
  `ψ(t) = exp(-i t H) ψ` (`ℏ = 1`).
* `quantum_charge_conservation_from_heisenberg`: proves from `AxQM.Observable.heisenberg_expectation`
  that any `U(1)`-symmetric total charge observable `Q` (`H.op * Q.op = Q.op * H.op`) has zero time
  derivative (`HasDerivAt ... 0 t`) and zero Ehrenfest current at every `t : ℝ`.
* `quantum_kirchhoff_current_law_from_charge_conservation`: partitioning conserved total charge
  `Q.op = Q_node.op + ∑ b, (Q_branch b).op` proves exact time-domain Kirchhoff's Current Law:
  `ehrenfestCurrent H Q_node ψ t + ∑ b, ehrenfestCurrent H (Q_branch b) ψ t = 0`.
* `MaxwellDivergenceIdentities`: algebraic divergence form of Maxwell's equations
  (`∇·(∇×B) = 0`, Ampère–Maxwell divergence, and time-differentiated Gauss's law).
* `continuum_charge_continuity_from_maxwell`: derives local charge conservation `∂ₜ ρ + ∇·J = 0`
  and divergence-free total current `∇·J + ε₀ ∂ₜ(∇·E) = 0`.
* `control_volume_kcl_correspondence`: integrates pointwise continuity over a finite control-volume
  mesh `∑ k, vol k * (M k).d_dt_rho + ∑ k, vol k * (M k).divJ = 0` (exact current units: charge /
  time) and matches the integrated control-volume charge rate and net boundary flux directly to
  `quantum_kirchhoff_current_law_from_charge_conservation`.
-/

open scoped InnerProductSpace BigOperators

noncomputable section

namespace QITFoundation.Electromagnetism.ChargeContinuity

/-- Ehrenfest expectation current `d⟨X⟩/dt = ⟨i[H, X]⟩` of a charge observable `X` along the
unitary Schrödinger evolution `ψ(t) = exp(-i t H) ψ` (`QITFoundation.Postulates.Dynamics`,
units `ℏ = 1`). -/
def ehrenfestCurrent {S : AxQM.QSystem} (H X : AxQM.Observable S)
    (ψ : AxQM.PureState S) (t : ℝ) : ℝ :=
  ((H.hamEvolution t).evolvePure ψ).expectation (H.icomm X)

/-- **Theorem EM1 (Quantum Charge Conservation from Postulate 2 / Ehrenfest Equation):**
For any finite-dimensional quantum system `S`, Hamiltonian `H`, pure state `ψ`, and total charge
observable `Q` commuting with `H` (`U(1)` gauge symmetry `H.op * Q.op = Q.op * H.op`), the
expectation value `⟨Q⟩(t)` has identically zero time derivative at every `t : ℝ`, and its
Ehrenfest current vanishes (`ehrenfestCurrent H Q ψ t = 0`). -/
theorem quantum_charge_conservation_from_heisenberg {S : AxQM.QSystem}
    (H Q : AxQM.Observable S) (ψ : AxQM.PureState S) (t : ℝ)
    (hcomm : H.op * Q.op = Q.op * H.op) :
    HasDerivAt (fun s : ℝ => ((H.hamEvolution s).evolvePure ψ).expectation Q) 0 t ∧
    ehrenfestCurrent H Q ψ t = 0 := by
  have hzero : ehrenfestCurrent H Q ψ t = 0 := by
    unfold ehrenfestCurrent
    rw [AxQM.PureState.expectation_eq_re_cmean]
    have hicomm : (H.icomm Q).op = 0 := by
      change Complex.I • (H.op * Q.op - Q.op * H.op) = 0
      rw [hcomm, sub_self, smul_zero]
    rw [hicomm]
    simp [AxQM.PureState.cmean]
  have hderiv := H.heisenberg_expectation Q ψ t
  change HasDerivAt (fun s : ℝ => ((H.hamEvolution s).evolvePure ψ).expectation Q)
    (ehrenfestCurrent H Q ψ t) t at hderiv
  rw [hzero] at hderiv
  exact ⟨hderiv, hzero⟩

/-- **Theorem EM2 (Time-Domain Kirchhoff's Current Law Derived from Quantum Charge Conservation):**
Partitioning a conserved total charge observable `Q` (`H.op * Q.op = Q.op * H.op`) into a circuit
node charge `Q_node` plus `m` incident branch charges `Q_branch b` (`Q.op = Q_node.op + ∑ b,
(Q_branch b).op`) proves exact time-domain Kirchhoff's Current Law directly from
`QITFoundation.Postulates.Dynamics` (`AxQMLib`):
`ehrenfestCurrent H Q_node ψ t + ∑ b, ehrenfestCurrent H (Q_branch b) ψ t = 0`. -/
theorem quantum_kirchhoff_current_law_from_charge_conservation {S : AxQM.QSystem} {m : ℕ}
    (H Q Q_node : AxQM.Observable S) (Q_branch : Fin m → AxQM.Observable S)
    (ψ : AxQM.PureState S) (t : ℝ)
    (hcomm : H.op * Q.op = Q.op * H.op)
    (hpart : Q.op = Q_node.op + ∑ b : Fin m, (Q_branch b).op) :
    ehrenfestCurrent H Q_node ψ t + ∑ b : Fin m, ehrenfestCurrent H (Q_branch b) ψ t = 0 := by
  have hQ0 : ehrenfestCurrent H Q ψ t = 0 :=
    (quantum_charge_conservation_from_heisenberg H Q ψ t hcomm).2
  set φ : AxQM.PureState S := (H.hamEvolution t).evolvePure ψ
  have hlin_comm :
      (H.icomm Q).op =
        (H.icomm Q_node).op + ∑ b : Fin m, (H.icomm (Q_branch b)).op := by
    change Complex.I • (H.op * Q.op - Q.op * H.op) =
      Complex.I • (H.op * Q_node.op - Q_node.op * H.op) +
        ∑ b : Fin m, Complex.I • (H.op * (Q_branch b).op - (Q_branch b).op * H.op)
    rw [hpart, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.smul_sum, ← smul_add]
    congr 1
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hlin_exp :
      ehrenfestCurrent H Q ψ t =
        ehrenfestCurrent H Q_node ψ t + ∑ b : Fin m, ehrenfestCurrent H (Q_branch b) ψ t := by
    unfold ehrenfestCurrent
    change φ.expectation (H.icomm Q) =
      φ.expectation (H.icomm Q_node) + ∑ b : Fin m, φ.expectation (H.icomm (Q_branch b))
    simp only [AxQM.PureState.expectation_eq_re_cmean, AxQM.PureState.cmean]
    rw [hlin_comm, _root_.add_apply, _root_.sum_apply,
        inner_add_right, inner_sum, Complex.add_re, Complex.re_sum]
  linarith

/-- Pointwise algebraic divergence identities of 3D Maxwell's equations at a sample `(t, x)`:
`∇·(∇×B) = 0`, Ampère–Maxwell divergence `∇·(∇×B) = μ₀ (∇·J + ε₀ ∂ₜ(∇·E))`, and
time-differentiated Gauss's law `∂ₜ ρ = ε₀ ∂ₜ(∇·E)` with `ε₀ > 0`, `μ₀ > 0`. -/
structure MaxwellDivergenceIdentities where
  eps0 : ℝ
  mu0 : ℝ
  divCurlB : ℝ
  divJ : ℝ
  d_dt_divE : ℝ
  d_dt_rho : ℝ
  eps0_pos : 0 < eps0
  mu0_pos : 0 < mu0
  div_curl_zero : divCurlB = 0
  ampere_div : divCurlB = mu0 * (divJ + eps0 * d_dt_divE)
  gauss_time_deriv : d_dt_rho = eps0 * d_dt_divE

/-- **Theorem EM3 (Local Charge Continuity & Divergence-Free Total Current):**
From `MaxwellDivergenceIdentities`, proves pointwise local charge conservation
`∂ₜ ρ + ∇·J = 0` and divergence-free total Maxwell current `∇·J + ε₀ ∂ₜ(∇·E) = 0`. -/
theorem continuum_charge_continuity_from_maxwell (M : MaxwellDivergenceIdentities) :
    M.d_dt_rho + M.divJ = 0 ∧ M.divJ + M.eps0 * M.d_dt_divE = 0 := by
  have h0 : M.mu0 * (M.divJ + M.eps0 * M.d_dt_divE) = 0 := by
    rw [← M.ampere_div, M.div_curl_zero]
  have htot : M.divJ + M.eps0 * M.d_dt_divE = 0 := by
    rcases mul_eq_zero.mp h0 with hmu | hsum
    · linarith [M.mu0_pos]
    · exact hsum
  refine ⟨?_, htot⟩
  rw [M.gauss_time_deriv]
  linarith

/-- **Theorem EM4 (Dimensionally Matched Control-Volume Balance ↔ Quantum KCL):**
Summing `MaxwellDivergenceIdentities` weighted by cell volumes `vol : Fin n → ℝ` yields the
exact control-volume current balance `∑ k, vol k * (M k).d_dt_rho + ∑ k, vol k * (M k).divJ = 0`
(units: charge / time = current). When the integrated volume charge rate equals the quantum node
Ehrenfest current `ehrenfestCurrent H Q_node ψ t`, the net outward boundary current flux
`∑ k, vol k * (M k).divJ` equals the summed incident Ehrenfest branch currents. -/
theorem control_volume_kcl_correspondence {S : AxQM.QSystem} {m n : ℕ}
    (H Q Q_node : AxQM.Observable S) (Q_branch : Fin m → AxQM.Observable S)
    (ψ : AxQM.PureState S) (t : ℝ)
    (hcomm : H.op * Q.op = Q.op * H.op)
    (hpart : Q.op = Q_node.op + ∑ b : Fin m, (Q_branch b).op)
    (vol : Fin n → ℝ) (M : Fin n → MaxwellDivergenceIdentities)
    (hnode : (∑ k : Fin n, vol k * (M k).d_dt_rho) = ehrenfestCurrent H Q_node ψ t) :
    (∑ k : Fin n, vol k * (M k).d_dt_rho) + (∑ k : Fin n, vol k * (M k).divJ) = 0 ∧
    (∑ k : Fin n, vol k * (M k).divJ) = ∑ b : Fin m, ehrenfestCurrent H (Q_branch b) ψ t := by
  have hcv :
      (∑ k : Fin n, vol k * (M k).d_dt_rho) + (∑ k : Fin n, vol k * (M k).divJ) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    have hk := (continuum_charge_continuity_from_maxwell (M k)).1
    calc
      vol k * (M k).d_dt_rho + vol k * (M k).divJ = vol k * ((M k).d_dt_rho + (M k).divJ) := by
        ring
      _ = vol k * 0 := by rw [hk]
      _ = 0 := mul_zero _
  have hkcl := quantum_kirchhoff_current_law_from_charge_conservation
    H Q Q_node Q_branch ψ t hcomm hpart
  exact ⟨hcv, by linarith⟩

end QITFoundation.Electromagnetism.ChargeContinuity
