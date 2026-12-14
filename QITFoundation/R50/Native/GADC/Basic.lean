/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: Kraus form and CPTP property.
Literature: Khatri–Sharma–Wilde, PRA 102, 012401 (2020), arXiv:1903.07747 (GADC, eq. (78) Kraus);
Fang, arXiv:2609.14621; OpenAI, "Classical capacity and entropy inequalities for generalized
amplitude damping" — target
statement shape (`OAI.GAD.main`) consulted as a reference (see NOTICE); no proof text copied. -/
import QITFoundation.R50.Native.Coding.ClassicalCapacity
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel
import QITFoundation.R50.QA.Postulates.API.BlochRotationGate
import QITFoundation.R50.QA.Postulates.API.Mixture
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Generalized amplitude damping `𝒜_{γ,ν}` on `qubit` (native statements)

`gadcState γ ν = (1-ν)·AD_γ + ν·(X ∘ AD_γ ∘ X)`, built from the repo's own `ampDampState`, the
`x`-axis rotation by `π` (conjugation by `-iX`, i.e. by `X`), and `State.mix`; so the definition
carries no proof obligation beyond parameter bounds. `gadcState_op_eq_kraus` (RED) anchors it to the
standard four-Kraus form of Khatri–Sharma–Wilde (78).
-/

noncomputable section

namespace Native.GADC

open AxQM Wilde.Ch21 ContinuousLinearMap

/-- Bit flip on `qubit` as an evolution: `R_x(π) = -iX`, whose conjugation is `ρ ↦ XρX`. -/
def flipGate : Evolution qubit := rotAxisGate ![1, 0, 0] Real.pi

/-- Conjugation by `X`. -/
def flip (ρ : State qubit) : State qubit := flipGate.evolve ρ

/-- Mixing weights `(1-ν, ν)`. -/
def wts (ν : ℝ) : Fin 2 → ℝ := ![1 - ν, ν]

theorem wts_nonneg {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) : ∀ i, 0 ≤ wts ν i := by
  intro i; fin_cases i <;> simp [wts] <;> linarith

theorem wts_sum (ν : ℝ) : ∑ i, wts ν i = 1 := by
  simp [wts, Fin.sum_univ_two]

/-- **The generalized amplitude-damping channel** `𝒜_{γ,ν}` (damping `γ`, thermal population `ν`). -/
def gadcState (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ρ : State qubit) : State qubit :=
  State.mix (wts ν) (wts_nonneg hν0 hν1) (wts_sum ν)
    ![ampDampState γ hγ0 hγ1 ρ, flip (ampDampState γ hγ0 hγ1 (flip ρ))]

/-- Standard GADC Kraus matrices (Khatri–Sharma–Wilde eq. (78)), computational basis. -/
def krausMat (γ ν : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(Real.sqrt (1 - ν) : ℂ), 0; 0, (Real.sqrt (1 - ν) * Real.sqrt (1 - γ) : ℂ)],
    !![0, (Real.sqrt (γ * (1 - ν)) : ℂ); 0, 0],
    !![(Real.sqrt ν * Real.sqrt (1 - γ) : ℂ), 0; 0, (Real.sqrt ν : ℂ)],
    !![0, 0; (Real.sqrt (γ * ν) : ℂ), 0]]

/-- The Kraus matrices as operators on `qubit.space = EuclideanSpace ℂ (Fin 2)`. -/
def kraus (γ ν : ℝ) (i : Fin 4) : qubit.space →L[ℂ] qubit.space :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (krausMat γ ν i)

/-! ## matrix bridge and Kraus facts -/

/-- Amplitude-damping Kraus matrices (N&C eq. 8.108) in the computational basis. -/
def adMat (γ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)], !![0, (Real.sqrt γ : ℂ); 0, 0]]

/-- Bridge: an operator on `qubit` equals `toEuclideanCLM M` iff its `qb`-matrix is `M`. -/
theorem eq_toEuclideanCLM_of_toMatrix (T : qubit.space →L[ℂ] qubit.space)
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : LinearMap.toMatrix qb.toBasis qb.toBasis (T : qubit.space →ₗ[ℂ] qubit.space) = M) :
    T = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) M := by
  apply ContinuousLinearMap.coe_injective
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← h]
  exact (Matrix.toLin_toMatrix qb.toBasis qb.toBasis _).symm

-- `fin_cases` branches each use a different subset of the simp set below.
set_option linter.unusedSimpArgs false in
/-- The amplitude-damping Kraus operators in matrix form. -/
theorem adKraus_eq (γ : ℝ) (i : Fin 2) :
    adKraus γ i = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (adMat γ i) := by
  apply eq_toEuclideanCLM_of_toMatrix
  ext a c
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases a <;> fin_cases c <;>
  simp [adKraus, adMat, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_self, ← Complex.coe_smul, LinearIsometryEquiv.map_smul, PiLp.smul_apply,
    PiLp.single_apply]

/-- The matrix ⋆-algebra isomorphism, typed on `qubit` (definitionally `toEuclideanCLM`). -/
def toQ : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (qubit.space →L[ℂ] qubit.space) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)

theorem toQ_comp (A B : Matrix (Fin 2) (Fin 2) ℂ) : (toQ A).comp (toQ B) = toQ (A * B) :=
  (map_mul toQ A B).symm

theorem adjoint_toQ (A : Matrix (Fin 2) (Fin 2) ℂ) : adjoint (toQ A) = toQ (star A) :=
  ((map_star toQ A).trans (ContinuousLinearMap.star_eq_adjoint _)).symm

theorem kraus_eq_toQ (γ ν : ℝ) : kraus γ ν = fun i => toQ (krausMat γ ν i) := rfl

theorem adKraus_eq_toQ (γ : ℝ) : adKraus γ = fun i => toQ (adMat γ i) := funext (adKraus_eq γ)

/-- `R_x(π) = -iX`. -/
def flipMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]

theorem flipGate_op : flipGate.op = toQ flipMat := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (Concrete.rotAxis ![1, 0, 0] Real.pi) = _
  rw [Concrete.rotAxis_eq_of_unit (by simp)]
  show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) _
  congr 1
  have h1 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, flipMat, Concrete.pauliDot, Concrete.pauliX,
    Concrete.pauliY, Concrete.pauliZ]

/-- Completeness of the KSW Kraus family: `∑ Kᵢ† Kᵢ = 1`. -/
theorem kraus_completeness (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∑ i, (adjoint (kraus γ ν i)).comp (kraus γ ν i) = 1 := by
  simp only [kraus_eq_toQ, adjoint_toQ, toQ_comp, ← map_sum, ← map_one toQ]
  congr 1
  have hγ' : Real.sqrt (γ * (1 - ν)) = Real.sqrt γ * Real.sqrt (1 - ν) := Real.sqrt_mul hγ0 _
  have hγν : Real.sqrt (γ * ν) = Real.sqrt γ * Real.sqrt ν := Real.sqrt_mul hγ0 _
  have s1 : (Real.sqrt (1 - ν) : ℂ) ^ 2 = 1 - ν := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have s2 : (Real.sqrt ν : ℂ) ^ 2 = ν := by rw [← Complex.ofReal_pow, Real.sq_sqrt hν0]
  have s3 : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - γ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have s4 : (Real.sqrt γ : ℂ) ^ 2 = γ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
  simp only [Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      krausMat, Complex.star_def, Complex.conj_ofReal, hγ', hγν, Complex.ofReal_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, map_zero, map_mul, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true] <;>
    ring_nf <;> simp only [s1, s2, s3, s4] <;> ring

/-! ## channel structure -/

-- `fin_cases` branches each use a different subset of the simp set below.
set_option linter.unusedSimpArgs false in
/-- Statement fidelity: `gadcState` is the standard four-Kraus GADC. -/
theorem gadcState_op_eq_kraus (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ρ : State qubit) :
    (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ).op = krausSumₗ (kraus γ ν) ρ.op := by
  obtain ⟨M, hM⟩ : ∃ M, ρ.op = toQ M := ⟨toQ.symm ρ.op, (toQ.apply_symm_apply ρ.op).symm⟩
  have e1 : (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ).op =
      ((1 - ν : ℝ) : ℂ) • krausSumₗ (adKraus γ) ρ.op +
      ((ν : ℝ) : ℂ) • (flipGate.op.comp ((krausSumₗ (adKraus γ)
        (flipGate.op.comp (ρ.op.comp (adjoint flipGate.op)))).comp (adjoint flipGate.op))) := by
    simp only [gadcState, State.mix_op, Fin.sum_univ_two, wts, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rfl
  rw [e1, kraus_eq_toQ, adKraus_eq_toQ, hM, flipGate_op]
  simp only [krausSumₗ_apply, toQ_comp, adjoint_toQ, Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [toQ_comp, ← map_smul, ← map_add]
  refine congrArg _ ?_
  have hγ' : Real.sqrt (γ * (1 - ν)) = Real.sqrt γ * Real.sqrt (1 - ν) := Real.sqrt_mul hγ0 _
  have hγν : Real.sqrt (γ * ν) = Real.sqrt γ * Real.sqrt ν := Real.sqrt_mul hγ0 _
  have h1ν : (((1 - ν : ℝ)) : ℂ) = (Real.sqrt (1 - ν) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have hν : ((ν : ℝ) : ℂ) = (Real.sqrt ν : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hν0]
  rw [h1ν, hν]
  ext i j
  simp only [Matrix.star_eq_conjTranspose]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      krausMat, adMat, flipMat, smul_eq_mul, star_zero, star_one, star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, hγ', hγν, Complex.ofReal_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, map_zero, map_one, map_neg, map_mul, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, mul_one,
      add_zero, zero_add] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_four] <;> ring_nf


/-- `𝒜_{γ,ν}` is a channel (CPTP restriction). -/
theorem gadcState_isChannel (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsChannel (gadcState γ ν hγ0 hγ1 hν0 hν1) :=
  isChannel_of_kraus (kraus γ ν) (kraus_completeness γ ν hγ0 hγ1 hν0 hν1)
    (gadcState_op_eq_kraus γ ν hγ0 hγ1 hν0 hν1)

/-! ## Target 1 (classical capacity of the GADC, all `(γ,ν) ∈ [0,1]²`): objective and pointers -/

/-- The scalar objective (nats): `h₂((1-γ)p + γν) − h₂((1+√(1−4v))/2)`,
`v = γν(1−ν) + γ(1−γ)(p−ν)²` (Khatri–Sharma–Wilde §VI; one-shot χ of the GADC). -/
def objective (γ ν p : ℝ) : ℝ :=
  Real.binEntropy ((1 - γ) * p + γ * ν) -
    Real.binEntropy ((1 + Real.sqrt (1 - 4 * (γ * ν * (1 - ν) + γ * (1 - γ) * (p - ν) ^ 2))) / 2)

-- G1 `channelHolevo_gadc_eq_sSup_objective` is proved in `Native/GADC/OneShot.lean`.

-- Target 1a `channelHolevo_gadc_block` (`χ(𝒜^{⊗n}) = n χ(𝒜)`) is proved in
-- `Native/GADC/Additivity.lean`.

-- Target 1b `classicalCapacity_gadc_le` is proved in `Native/GADC/Additivity.lean` (via the generic
-- converse `classicalCapacity_le_channelHolevo_of_additive`).

-- Target 1 `classicalCapacity_gadc` (`C(𝒜) = χ(𝒜)`) is proved in `Native/GADC/Achievability.lean`
-- (converse from `Additivity.lean`, achievability via the phase-coding route).

end Native.GADC
