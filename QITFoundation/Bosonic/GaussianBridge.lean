/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Bosonic.Gaussian
import QITFoundation.Bosonic.Truncated
import QITFoundation.Postulates.Uncertainty
import AxQM.Concrete.AmplitudeDampingMasterEquation

/-!
# Bridge: Bosonic Gaussian States & Lossy Channels ← `AxQM.Postulates`

Grounds `QITFoundation.Bosonic.Gaussian` in `AxQM` quantum postulates
(`QITFoundation.Postulates.Uncertainty`, `QITFoundation.Bosonic.Truncated`, and
`AxQM.Concrete.AmplitudeDampingMasterEquation`):

* `singleModeGaussianOfBounds`: constructs a bona-fide 1-mode `GaussianState 1` from any
  symmetric parameters `(σ_qq, σ_pp, σ_qp)` with `0 < σ_qq` and `1 ≤ σ_qq * σ_pp - σ_qp²`.
* `gaussianStateOfAxQMPureState`: given any `S : AxQM.QSystem`, pure state `ψ : AxQM.PureState S`,
  and observables `Q P : AxQM.Observable S` with canonical expectation commutator
  `2 ≤ |ψ.expectation (Q.icomm P)|`, constructs a genuine bona-fide `GaussianState 1` whose
  covariance satisfies `Σ + iΩ ≥ 0` directly via `QITFoundation.Uncertainty.robertson_schrodinger`.
* `gaussian_attenuator_shares_axqm_lindblad_transmittance`: proves that for any loss rate `lam ≥ 0`
  and time `t ≥ 0`, the survival transmittance `η = exp(-(lam * t)) ∈ (0, 1]` governs both
  `Gaussian.thermalAttenuator η` covariance contraction and `AxQM.Concrete.dampedRho` excited-state
  decay solving the Lindblad master equation with CPTP Kraus completeness.
* `finiteDim_no_ccr_vs_symplectic_squeezer`: contrasts `AxQM.Bosonic.no_ccr_finiteDim` (no finite
  matrix pair satisfies `[A, B] = 1`) with the nontrivial symplectic group action
  `singleModeSqueezer r` and exact Robertson–Schrödinger saturation of `squeezedSingleMode r`.
-/

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

noncomputable section

namespace QITFoundation.Bosonic.GaussianBridge

open QITFoundation.Bosonic.Gaussian
open QITFoundation.Uncertainty

/-- Construct a bona-fide 1-mode `GaussianState 1` from mean `(μ_q, μ_p)` and covariance entries
`σ_qq, σ_pp, σ_qp` satisfying `0 < σ_qq` and the Robertson–Schrödinger determinant bound
`1 ≤ σ_qq * σ_pp - σ_qp ^ 2`. -/
def singleModeGaussianOfBounds (μ_q μ_p σ_qq σ_pp σ_qp : ℝ)
    (hqq : 0 < σ_qq) (hdet : 1 ≤ σ_qq * σ_pp - σ_qp ^ 2) : GaussianState 1 where
  mean := Sum.elim (fun _ => μ_q) (fun _ => μ_p)
  cov := Matrix.fromBlocks
    (Matrix.diagonal fun _ => σ_qq)
    (Matrix.diagonal fun _ => σ_qp)
    (Matrix.diagonal fun _ => σ_qp)
    (Matrix.diagonal fun _ => σ_pp)
  cov_symm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]
    simp only [Matrix.diagonal_transpose]
  bonafide := by
    set covM : Matrix (ModeIdx 1) (ModeIdx 1) ℝ :=
      Matrix.fromBlocks
        (Matrix.diagonal fun _ => σ_qq)
        (Matrix.diagonal fun _ => σ_qp)
        (Matrix.diagonal fun _ => σ_qp)
        (Matrix.diagonal fun _ => σ_pp)
    have hSymm : covM.IsSymm := by
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]
      simp only [Matrix.diagonal_transpose]
      rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (uncertaintyMatrix_isHermitian hSymm)
      fun v => ?_
    set z : ℂ := v (Sum.inl 0)
    set w : ℂ := v (Sum.inr 0)
    have hquad :
        star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v =
          (σ_qq : ℂ) * (star z * z) + ((σ_qp : ℂ) + Complex.I) * (star z * w) +
            ((σ_qp : ℂ) - Complex.I) * (star w * z) + (σ_pp : ℂ) * (star w * w) := by
      simp only [covM, uncertaintyMatrix, iOmegaMatrix, omegaMatrix, dotProduct, Matrix.mulVec,
        Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq,
        Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply, smul_eq_mul, Pi.star_apply,
        z, w]
      push_cast
      ring
    have hHerm : (uncertaintyMatrix covM).IsHermitian := uncertaintyMatrix_isHermitian hSymm
    have him : (star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v).im = 0 := by
      have hconj := hHerm.star_dotProduct_mulVec_comm v v
      have hi := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at hi
      linarith
    set u : ℂ := (σ_qq : ℂ) * z + ((σ_qp : ℂ) + Complex.I) * w
    have hcomp :
        (σ_qq : ℂ) * (star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v) =
          star u * u + ((σ_qq * σ_pp - σ_qp ^ 2 - 1 : ℝ) : ℂ) * (star w * w) := by
      rw [hquad]
      simp only [u, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        (σ_qq : ℂ) * ((σ_qq : ℂ) * (starRingEnd ℂ z * z) +
            ((σ_qp : ℂ) + Complex.I) * (starRingEnd ℂ z * w) +
            ((σ_qp : ℂ) - Complex.I) * (starRingEnd ℂ w * z) +
            (σ_pp : ℂ) * (starRingEnd ℂ w * w))
          = ((σ_qq : ℂ) * starRingEnd ℂ z + ((σ_qp : ℂ) + -Complex.I) * starRingEnd ℂ w) *
              ((σ_qq : ℂ) * z + ((σ_qp : ℂ) + Complex.I) * w) +
            ((σ_qq : ℂ) * (σ_pp : ℂ) - (σ_qp : ℂ) ^ 2 + Complex.I ^ 2) *
              (starRingEnd ℂ w * w) := by ring
        _ = (starRingEnd ℂ z * (σ_qq : ℂ) + starRingEnd ℂ w * ((σ_qp : ℂ) + -Complex.I)) *
              ((σ_qq : ℂ) * z + ((σ_qp : ℂ) + Complex.I) * w) +
            ((σ_qq : ℂ) * (σ_pp : ℂ) - (σ_qp : ℂ) ^ 2 - 1) * (starRingEnd ℂ w * w) := by
          rw [hi2]; ring
    have hre_comp := congrArg Complex.re hcomp
    have hstar_u : (star u * u).re = Complex.normSq u := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hstar_w : (star w * w).re = Complex.normSq w := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hstar_w_im : (star w * w).im = 0 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    have hlhs_re : ((σ_qq : ℂ) * (star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v)).re =
        σ_qq * (star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v).re := by
      simp [Complex.mul_re]
    have hrhs_re :
        (star u * u + ((σ_qq * σ_pp - σ_qp ^ 2 - 1 : ℝ) : ℂ) * (star w * w)).re =
          Complex.normSq u + (σ_qq * σ_pp - σ_qp ^ 2 - 1) * Complex.normSq w := by
      rw [Complex.add_re, hstar_u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hstar_w, hstar_w_im]
      ring
    rw [hlhs_re, hrhs_re] at hre_comp
    have hnonneg_rhs : 0 ≤ Complex.normSq u + (σ_qq * σ_pp - σ_qp ^ 2 - 1) * Complex.normSq w := by
      have hu0 : 0 ≤ Complex.normSq u := Complex.normSq_nonneg u
      have hw0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
      have hd0 : 0 ≤ σ_qq * σ_pp - σ_qp ^ 2 - 1 := by linarith
      nlinarith
    have hre : 0 ≤ (star v ⬝ᵥ uncertaintyMatrix covM *ᵥ v).re := by nlinarith
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- **Bridge Theorem G1 (`AxQM.Postulates` → `QITFoundation.Bosonic.Gaussian.GaussianState`):**
Any finite-dimensional `AxQM` pure state `ψ` and pair of observables `Q, P` satisfying the
normalized canonical expectation commutator `2 ≤ |⟨i[Q, P]⟩_ψ|` induce a bona-fide 1-mode
`GaussianState 1` whose covariance satisfies `Σ + iΩ ≥ 0` directly via
`QITFoundation.Uncertainty.robertson_schrodinger`. -/
def gaussianStateOfAxQMPureState {S : AxQM.QSystem} (ψ : AxQM.PureState S)
    (Q P : AxQM.Observable S) (hccr : (2 : ℝ) ≤ |ψ.expectation (Q.icomm P)|) :
    GaussianState 1 :=
  singleModeGaussianOfBounds
    (ψ.expectation Q)
    (ψ.expectation P)
    (ψ.variance Q)
    (ψ.variance P)
    (covariance ψ Q P)
    (by
      have hrs := robertson_schrodinger ψ Q P
      have hcomm_sq : (1 : ℝ) ≤ ((1 / 2 : ℝ) * ψ.expectation (Q.icomm P)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(1 / 2 : ℝ) * ψ.expectation (Q.icomm P)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          linarith
        have h2 : (1 : ℝ) ^ 2 ≤ |(1 / 2 : ℝ) * ψ.expectation (Q.icomm P)| ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        simpa [sq_abs] using h2
      have hvarQ_nn : 0 ≤ ψ.variance Q := variance_nonneg ψ Q
      have hvarP_nn : 0 ≤ ψ.variance P := variance_nonneg ψ P
      have hcov_nn : 0 ≤ (covariance ψ Q P) ^ 2 := sq_nonneg _
      have hprod : (1 : ℝ) ≤ ψ.variance Q * ψ.variance P := by linarith
      rcases lt_or_eq_of_le hvarQ_nn with hpos | hzero
      · exact hpos
      · rw [← hzero, zero_mul] at hprod; linarith)
    (by
      have hrs := robertson_schrodinger ψ Q P
      have hcomm_sq : (1 : ℝ) ≤ ((1 / 2 : ℝ) * ψ.expectation (Q.icomm P)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(1 / 2 : ℝ) * ψ.expectation (Q.icomm P)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          linarith
        have h2 : (1 : ℝ) ^ 2 ≤ |(1 / 2 : ℝ) * ψ.expectation (Q.icomm P)| ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        simpa [sq_abs] using h2
      linarith)

/-- **Bridge Theorem G2 (Shared Survival Transmittance: Gaussian Attenuator ↔ `AxQM` Lindblad):**
For any nonnegative loss rate `lam ≥ 0` and propagation time `t ≥ 0`, the same exponential
survival transmittance `η = exp(-(lam * t)) ∈ (0, 1]` governs both the Gaussian thermal-attenuator
covariance contraction `Σ' = η Σ + (1 - η) Σ_env` and the `AxQM.Concrete.dampedRho` excited-state
population decay solving the Lindblad master equation with CPTP Kraus completeness. -/
theorem gaussian_attenuator_shares_axqm_lindblad_transmittance {n : ℕ}
    (lam t : ℝ) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (g gEnv : GaussianState n) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    let η : ℝ := Real.exp (-(lam * t))
    0 < η ∧ η ≤ 1 ∧
    (thermalAttenuator η (le_of_lt (Real.exp_pos _))
      (Real.exp_le_one_iff.mpr (by nlinarith)) g gEnv).cov =
      η • g.cov + (1 - η) • gEnv.cov ∧
    AxQM.Concrete.dampedRho lam t ρ₀ 1 1 = (η : ℂ) * ρ₀ 1 1 ∧
    (∀ i j, HasDerivAt (fun s => AxQM.Concrete.dampedRho lam s ρ₀ i j)
      (AxQM.Concrete.lindbladGenerator lam (AxQM.Concrete.dampedRho lam t ρ₀) i j) t) ∧
    (AxQM.Concrete.krausAmplitudeDampingZero lam t)ᴴ *
        AxQM.Concrete.krausAmplitudeDampingZero lam t +
      (AxQM.Concrete.krausAmplitudeDampingOne lam t)ᴴ *
        AxQM.Concrete.krausAmplitudeDampingOne lam t = 1 := by
  dsimp only
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith), rfl, ?_, ?_, ?_⟩
  · simp [AxQM.Concrete.dampedRho]
  · exact AxQM.Concrete.dampedRho_hasDerivAt lam t ρ₀
  · exact AxQM.Concrete.krausAmplitudeDamping_completeness lam t hlam ht

/-- **Bridge Theorem G3 (Finite-Dimensional CCR Obstruction vs. Symplectic Covariance Carrier):**
Contrasts `AxQM.Bosonic.no_ccr_finiteDim` (no pair of `(n+1)×(n+1)` matrices satisfies `[A, B] = 1`)
with the nontrivial symplectic covariance-matrix action `singleModeSqueezer r` and the exact
Robertson–Schrödinger uncertainty saturation of `squeezedSingleMode r`. -/
theorem finiteDim_no_ccr_vs_symplectic_squeezer {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (r : ℝ) :
    A * B - B * A ≠ 1 ∧
    IsSymplectic (singleModeSqueezer r) ∧
    (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inl 0) *
      (squeezedSingleMode r).cov (Sum.inr 0) (Sum.inr 0) -
      (squeezedSingleMode r).cov (Sum.inl 0) (Sum.inr 0) ^ 2 = 1 :=
  ⟨AxQM.Bosonic.no_ccr_finiteDim A B, isSymplectic_singleModeSqueezer r,
    squeezedSingleMode_saturates r⟩

end QITFoundation.Bosonic.GaussianBridge
