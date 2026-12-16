/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Concrete.BoltzmannTemperature
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Thermodynamics & Johnson–Nyquist Thermal Noise (`QITFoundation.Thermodynamics.Boltzmann`)

Grounds Gibbs/Boltzmann two-level thermal equilibrium and the classical equipartition
Johnson–Nyquist resistive current-noise formula inside `axiomatic-world-model` from
`AxQM.Concrete.BoltzmannTemperature` (`Axiomatic-AI/AxQMLib`):

* `gibbsTwoLevelDensity`: the diagonal two-level Gibbs density matrix `diag(p₀, p₁)` built from
  `AxQM.Concrete.boltzmannGround` and `AxQM.Concrete.boltzmannExcited`, proved unit-trace with
  strictly positive diagonal populations and matching the stationary GAD state `!![p, 0; 0, 1 - p]`
  at the unique `AxQM.Concrete.boltzmannTemperature`.
* `boltzmannThermalEnergy`: the `k_B T` thermal energy scale `(E₁ - E₀) / ln(p / (1 - p))`, proved
  equal to `kB * boltzmannTemperature E₀ E₁ kB p` and strictly positive in the non-inverted regime
  (`E₀ < E₁`, `1/2 < p < 1`).
* `johnsonNyquistCurrentPSD` & `johnsonNyquistCurrentNoiseSq`: classical Johnson–Nyquist formula
  `S_I = 4 k_B T / R` and bandwidth-integrated variance `⟨i_n²⟩ = (4 k_B T / R) · B` parameterized
  by the `AxQM` Boltzmann equilibrium temperature `T` (note: the prefactor `4 / R` is the classical
  Nyquist equipartition law; `AxQM` provides the unique equilibrium temperature `T` and Gibbs state).
* `johnsonNyquist_strict_anti_mono_R`: strictly decreasing in resistance `R₁ < R₂`.
-/

noncomputable section

namespace QITFoundation.Thermodynamics.Boltzmann

open AxQM.Concrete Matrix

/-- Diagonal two-level Gibbs equilibrium density matrix `diag(p₀, p₁)` defined from
`AxQM.Concrete.boltzmannGround` and `AxQM.Concrete.boltzmannExcited`. -/
def gibbsTwoLevelDensity (E₀ E₁ kB T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![boltzmannGround E₀ E₁ kB T, 0; 0, boltzmannExcited E₀ E₁ kB T]

/-- Thermal energy scale `k_B T = (E₁ - E₀) / ln(p / (1 - p))` of a two-level Gibbs equilibrium
with ground-state population `p`. -/
def boltzmannThermalEnergy (E₀ E₁ p : ℝ) : ℝ :=
  (E₁ - E₀) / Real.log (p / (1 - p))

/-- One-sided classical Johnson–Nyquist resistive thermal noise current power spectral density
`S_I = 4 k_B T / R` (in `A²/Hz` when `kB` is in `J/K`, `T` in `K`, `R` in `Ω`). -/
def johnsonNyquistCurrentPSD (kB T R : ℝ) : ℝ :=
  4 * kB * T / R

/-- Integrated classical Johnson–Nyquist thermal noise current variance
`⟨i_n²⟩ = (4 k_B T / R) · B` over noise bandwidth `B`. -/
def johnsonNyquistCurrentNoiseSq (kB T B R : ℝ) : ℝ :=
  johnsonNyquistCurrentPSD kB T R * B

/-- **Theorem T1 (Boltzmann Population Normalization):** Re-anchors `AxQM.Concrete`'s two-level
Gibbs normalization `p₀ + p₁ = 1` inside `QITFoundation.Thermodynamics.Boltzmann`. -/
theorem boltzmannEquilibrium_normalized (E₀ E₁ kB T : ℝ) :
    boltzmannGround E₀ E₁ kB T + boltzmannExcited E₀ E₁ kB T = 1 :=
  boltzmannGround_add_boltzmannExcited E₀ E₁ kB T

/-- **Theorem T2 (Unit-Trace Positive Gibbs Density Matrix Matching GAD Stationary State):**
For every `E₀, E₁, kB, T`, `gibbsTwoLevelDensity E₀ E₁ kB T` has unit trace and strictly positive
diagonal populations; at the unique `AxQM.Concrete.boltzmannTemperature`, it equals the stationary
two-level state `!![p, 0; 0, 1 - p]`. -/
theorem gibbsTwoLevelDensity_stationary (E₀ E₁ kB p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hph : p ≠ 1 / 2) (hE : E₀ ≠ E₁) (hkB : kB ≠ 0) :
    let T := boltzmannTemperature E₀ E₁ kB p
    Matrix.trace (gibbsTwoLevelDensity E₀ E₁ kB T) = 1 ∧
    0 < gibbsTwoLevelDensity E₀ E₁ kB T 0 0 ∧
    0 < gibbsTwoLevelDensity E₀ E₁ kB T 1 1 ∧
    gibbsTwoLevelDensity E₀ E₁ kB T = !![p, 0; 0, 1 - p] ∧
    (∀ T' : ℝ, T' ≠ 0 → boltzmannGround E₀ E₁ kB T' = p → T' = T) := by
  dsimp only
  set T := boltzmannTemperature E₀ E₁ kB p
  have hg : boltzmannGround E₀ E₁ kB T = p :=
    boltzmannGround_boltzmannTemperature E₀ E₁ kB p hp0 hp1 hph hE hkB
  have he : boltzmannExcited E₀ E₁ kB T = 1 - p :=
    boltzmannExcited_boltzmannTemperature E₀ E₁ kB p hp0 hp1 hph hE hkB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [gibbsTwoLevelDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      boltzmannGround_add_boltzmannExcited]
  · simp [gibbsTwoLevelDensity, hg, hp0]
  · simp [gibbsTwoLevelDensity, he]; linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gibbsTwoLevelDensity, hg, he]
  · intro T' hT' hEq
    exact boltzmannTemperature_unique E₀ E₁ kB T' p hp0 hp1 hph hkB hT' hEq

/-- **Theorem T3 (Positivity of Physical Boltzmann Temperature & Thermal Energy):**
In the non-inverted thermal regime (`E₀ < E₁`, `0 < kB`, `1/2 < p < 1`), the `AxQM` Boltzmann
temperature `T` is strictly positive and satisfies `kB * T = boltzmannThermalEnergy E₀ E₁ p`. -/
theorem boltzmannTemperature_pos (E₀ E₁ kB p : ℝ)
    (hE : E₀ < E₁) (hkB : 0 < kB) (hp_lo : (1 / 2 : ℝ) < p) (hp_hi : p < 1) :
    0 < boltzmannTemperature E₀ E₁ kB p ∧
    kB * boltzmannTemperature E₀ E₁ kB p = boltzmannThermalEnergy E₀ E₁ p := by
  have h1p : 0 < 1 - p := by linarith
  have hlog : 0 < Real.log (p / (1 - p)) := Real.log_pos ((one_lt_div h1p).mpr (by linarith))
  have hnum : 0 < E₁ - E₀ := by linarith
  have hkBne : kB ≠ 0 := ne_of_gt hkB
  have hlog_ne : Real.log (p / (1 - p)) ≠ 0 := ne_of_gt hlog
  refine ⟨div_pos hnum (mul_pos hkB hlog), ?_⟩
  unfold boltzmannTemperature boltzmannThermalEnergy
  field_simp [hkBne, hlog_ne]

/-- **Theorem T4 (Johnson–Nyquist Noise Evaluated at `AxQM` Boltzmann Equilibrium Temperature):**
Evaluating the classical Johnson–Nyquist resistive noise law at the unique `AxQM` Boltzmann
equilibrium temperature `T = boltzmannTemperature E₀ E₁ kB p` yields a strictly positive current
variance `⟨i_n²⟩ = 4 * boltzmannThermalEnergy E₀ E₁ p * B / R` independent of `kB`. -/
theorem johnsonNyquist_at_axqm_boltzmann (E₀ E₁ kB p B R : ℝ)
    (hE : E₀ < E₁) (hkB : 0 < kB) (hp_lo : (1 / 2 : ℝ) < p) (hp_hi : p < 1)
    (hB : 0 < B) (hR : 0 < R) :
    let T := boltzmannTemperature E₀ E₁ kB p
    0 < T ∧
    gibbsTwoLevelDensity E₀ E₁ kB T = !![p, 0; 0, 1 - p] ∧
    0 < johnsonNyquistCurrentNoiseSq kB T B R ∧
    johnsonNyquistCurrentNoiseSq kB T B R =
      4 * boltzmannThermalEnergy E₀ E₁ p * B / R := by
  dsimp only
  set T := boltzmannTemperature E₀ E₁ kB p
  have ⟨hT, hkBT⟩ := boltzmannTemperature_pos E₀ E₁ kB p hE hkB hp_lo hp_hi
  have hp0 : 0 < p := by linarith
  have hph : p ≠ 1 / 2 := ne_of_gt hp_lo
  have hEne : E₀ ≠ E₁ := ne_of_lt hE
  have hkBne : kB ≠ 0 := ne_of_gt hkB
  have hstat := (gibbsTwoLevelDensity_stationary E₀ E₁ kB p hp0 hp_hi hph hEne hkBne).2.2.2.1
  have hR_ne : R ≠ 0 := ne_of_gt hR
  refine ⟨hT, hstat, ?_, ?_⟩
  · unfold johnsonNyquistCurrentNoiseSq johnsonNyquistCurrentPSD
    positivity
  · unfold johnsonNyquistCurrentNoiseSq johnsonNyquistCurrentPSD
    have hmul : 4 * kB * T = 4 * (kB * T) := by ring
    rw [hmul, hkBT]
    field_simp [hR_ne]

/-- **Theorem T5 (Strict Resistance Anti-Monotonicity of Johnson–Nyquist Noise):**
Strictly higher feedback resistance (`0 < R₁ < R₂`) strictly reduces thermal noise current
variance at any `kB > 0, T > 0, B > 0`. -/
theorem johnsonNyquist_strict_anti_mono_R (kB T B R₁ R₂ : ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hB : 0 < B) (hR₁ : 0 < R₁) (hRlt : R₁ < R₂) :
    johnsonNyquistCurrentNoiseSq kB T B R₂ < johnsonNyquistCurrentNoiseSq kB T B R₁ := by
  unfold johnsonNyquistCurrentNoiseSq johnsonNyquistCurrentPSD
  have hnum : 0 < 4 * kB * T := by positivity
  have hdiv : 4 * kB * T / R₂ < 4 * kB * T / R₁ :=
    div_lt_div_of_pos_left hnum hR₁ hRlt
  exact mul_lt_mul_of_pos_right hdiv hB

end QITFoundation.Thermodynamics.Boltzmann
