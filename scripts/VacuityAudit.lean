import QITFoundation
import Lean

/-!
# Non-Vacuity / Witness-Pair Gate (`scripts/VacuityAudit.lean`)

Enforces paired positive satisfiability witnesses and falsification / non-triviality counterexamples
for core physical predicates and structures in `QITFoundation` and `AxQM` so no specification can
silently collapse to `True` or `False`:

* `AxQM.State.expectation` (non-trivial expectation separation across pure states)
* `AxQM.Observable.propagator` (identity at `t = 0`, non-identity at `t = π` for `σ_z`)
* `AxQM.Bosonic.annOp` / `ccr_trunc` (exact CCR below cutoff vs. no-CCR theorem on finite modes)
* `AxQM.IsChannel` (identity / CPTP channel witness vs. non-affine map counterexample)
* `Native.Fock.FState` (valid diagonal Fock state vs. zero-trace and negative-operator rejection)
* `Native.Fock.IsThermal` (`τ_1` thermal state witness vs. vacuum mismatch counterexample)
* `Native.Fock.IsBSOutput` (beam-splitter output existence vs. mismatched-energy counterexample)
* `Native.Fock.FiniteEnergy` (thermal finite-energy state vs. heavy-tailed `1/((k+1)(k+2))` state)
* `QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState` (signed cross-covariance `(σ_x, σ_x + σ_y)` witness vs. uncorrelated `(σ_x, σ_y)` counterexample)
* `QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity` & `johnsonNyquistCurrentNoiseSq` (Boltzmann stationary witness vs. distinct population & pinned ordered resistance anti-monotonicity)
* `QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent` (conserved U(1) charge zero current vs. non-commuting Pauli nonzero current)
* `QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs` & `MaxwellLagrangianStationary` (pinned nonzero-transport 3D solution vs. Gauss-law and Gauss-valid Ampère-law rejections)

Also validates every registered witness/counterexample pair in the elaborated `Environment` for
axiom cleanliness (no `sorryAx`, no `ofReduceBool`, no custom axioms), genuine predicate reference,
non-vacuous conclusion/premise shape, and explicit negation in every counterexample.

Run with `lake env lean scripts/VacuityAudit.lean`.
-/

namespace QITFoundationVacuity

open AxQM Native.Fock ContinuousLinearMap
open scoped InnerProductSpace BigOperators ComplexOrder

noncomputable section

/-! ## 1. States, Observables, and Expectations -/

theorem state_expectation_witness :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S), ψ.toState.expectation A = 1 := by
  refine ⟨qubit, qubitBasis 0, pauliZObservable, ?_⟩
  rw [expectation_toState, PureState.expectation_eq_re_inner,
    pauliZObservable_op_apply_qubitBasis 0]
  change (⟪(qubitBasis 0).vec, (1 : ℂ) • (qubitBasis 0).vec⟫_ℂ).re = 1
  rw [one_smul, qubitBasis_inner_qubitBasis 0 0]
  simp

theorem state_expectation_nontrivial :
    ∃ (S : QSystem.{0}) (ψ₁ ψ₂ : PureState S) (A : Observable S),
      ψ₁.toState.expectation A ≠ ψ₂.toState.expectation A := by
  refine ⟨qubit, qubitBasis 0, qubitBasis 1, pauliZObservable, ?_⟩
  have h0 : (qubitBasis 0).toState.expectation pauliZObservable = 1 := by
    rw [expectation_toState, PureState.expectation_eq_re_inner,
      pauliZObservable_op_apply_qubitBasis 0]
    change (⟪(qubitBasis 0).vec, (1 : ℂ) • (qubitBasis 0).vec⟫_ℂ).re = 1
    rw [one_smul, qubitBasis_inner_qubitBasis 0 0]
    simp
  have h1 : (qubitBasis 1).toState.expectation pauliZObservable = -1 := by
    rw [expectation_toState, PureState.expectation_eq_re_inner,
      pauliZObservable_op_apply_qubitBasis 1, Fin.val_one, pow_one]
    change (⟪(qubitBasis 1).vec, (-1 : ℂ) • (qubitBasis 1).vec⟫_ℂ).re = -1
    rw [inner_smul_right, qubitBasis_inner_qubitBasis 1 1]
    simp
  rw [h0, h1]
  norm_num

/-! ## 2. Hamiltonian Propagator (`Observable.propagator`) -/

theorem propagator_witness :
    ∃ (S : QSystem.{0}) (H : Observable S) (t : ℝ), H.propagator 1 0 t = Evolution.id :=
  ⟨qubit, pauliZObservable, 0, Observable.propagator_self pauliZObservable 1 0⟩

private theorem exp_smul_eigen {S : QSystem} {A : S →L[ℂ] S} {v : S} {c : ℂ}
    (hv : A v = c • v) : NormedSpace.exp A v = Complex.exp c • v := by
  let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℂ _
  have hpow : ∀ k : ℕ, (A ^ k) v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]
  have hA : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k)) (NormedSpace.exp A) := by
    simpa [NormedSpace.exp_eq_tsum] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have hvSum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • c ^ k) • v) (NormedSpace.exp A v) := by
    have h0 := hA.map (ContinuousLinearMap.apply ℂ S v)
      (ContinuousLinearMap.apply ℂ S v).continuous
    simpa [Function.comp_def, smul_apply, hpow, smul_smul] using h0
  have hcSum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • c ^ k) • v) (Complex.exp c • v) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
    simpa [NormedSpace.exp_eq_tsum, Complex.exp_eq_exp_ℂ] using hs
  exact hvSum.unique hcSum

theorem propagator_nontrivial :
    ∃ (S : QSystem.{0}) (H : Observable S) (t : ℝ), H.propagator 1 0 t ≠ Evolution.id := by
  refine ⟨qubit, pauliZObservable, Real.pi, ?_⟩
  intro hEq
  have hop : (pauliZObservable.propagator 1 0 Real.pi).op (qubitBasis 0).vec =
      (Evolution.id : Evolution qubit).op (qubitBasis 0).vec :=
    congrArg (fun U : Evolution qubit => U.op (qubitBasis 0).vec) hEq
  have heig : ((Real.pi : ℂ) • pauliZObservable.generator) (qubitBasis 0).vec =
      (-(Real.pi * Complex.I)) • (qubitBasis 0).vec := by
    simp only [Observable.generator, smul_apply,
      pauliZObservable_op_apply_qubitBasis 0, Fin.val_zero, pow_zero, one_smul, smul_smul]
    congr 1
    ring
  have hprop : (pauliZObservable.propagator 1 0 Real.pi).op =
      NormedSpace.exp ((Real.pi : ℂ) • pauliZObservable.generator) := by
    rw [Observable.propagator_op_generator]
    simp
  rw [hprop, exp_smul_eigen heig, Evolution.id_op, one_apply_eq_self] at hop
  have hexp : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, neg_one_smul] at hop
  have hzero : (2 : ℂ) • (qubitBasis 0).vec = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    exact add_eq_zero_iff_eq_neg.mpr hop.symm
  have hnz : (qubitBasis 0).vec ≠ 0 := by
    intro hz
    have hn := (qubitBasis 0).normalized
    rw [hz, norm_zero] at hn
    norm_num at hn
  rcases smul_eq_zero.mp hzero with h2 | hz
  · norm_num at h2
  · exact hnz hz

/-! ## 3. Truncated Bosonic Mode (`AxQM.Bosonic`) -/

theorem bosonic_sector_ccr_witness :
    ∃ x : AxQM.Bosonic.modeSystem 1, x ≠ 0 ∧
      (AxQM.Bosonic.annOp 1 * AxQM.Bosonic.creOp 1 -
        AxQM.Bosonic.creOp 1 * AxQM.Bosonic.annOp 1) x = x := by
  let x0 : (AxQM.Bosonic.modeSystem 1).space := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  refine ⟨x0, ?_, ?_⟩
  · intro hz
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = 0 := hz
    have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    rw [h0, norm_zero] at hn
    norm_num at hn
  · rw [AxQM.Bosonic.ccr_trunc_op 1, sub_apply, one_apply_eq_self]
    have hsm : ((((1 : ℕ) : ℂ) + 1) • AxQM.Bosonic.toOp 1 (AxQM.Bosonic.topProj 1)) x0 =
        (((1 : ℕ) : ℂ) + 1) • AxQM.Bosonic.toOp 1 (AxQM.Bosonic.topProj 1) x0 := rfl
    have htop : AxQM.Bosonic.toOp 1 (AxQM.Bosonic.topProj 1) x0 = 0 := by
      apply PiLp.ext
      intro i
      rw [AxQM.Bosonic.toOp]
      change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (AxQM.Bosonic.topProj 1)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp i = 0
      rw [Matrix.ofLp_toEuclideanCLM]
      simp [AxQM.Bosonic.topProj, Matrix.mulVec, dotProduct, Matrix.single_apply]
    rw [hsm, htop, smul_zero, sub_zero]

theorem bosonic_no_exact_ccr_counterexample :
    AxQM.Bosonic.annOp 1 * AxQM.Bosonic.creOp 1 -
      AxQM.Bosonic.creOp 1 * AxQM.Bosonic.annOp 1 ≠ 1 :=
  AxQM.Bosonic.no_ccr_mode 1 (AxQM.Bosonic.annOp 1) (AxQM.Bosonic.creOp 1)

/-! ## 4. Quantum Channels (`AxQM.IsChannel`) -/

theorem channel_witness :
    ∃ f : State qubit → State qubit, AxQM.IsChannel f :=
  ⟨id, Wilde.Core.Coding.isChannel_id⟩

private noncomputable def nonAffineQubitMap (ρ : State qubit) : State qubit :=
  letI := Classical.propDecidable
  if ρ = (qubitBasis 0).toState then (qubitBasis 0).toState else (qubitBasis 1).toState

private theorem pureState_inner_self (i j : Fin 2) :
    ⟪(qubitBasis i).vec, (qubitBasis j).toState.op (qubitBasis i).vec⟫_ℂ =
      if j = i then 1 else 0 := by
  rw [PureState.toState_op, InnerProductSpace.rankOne_apply, inner_smul_right,
    qubitBasis_inner_qubitBasis j i, qubitBasis_inner_qubitBasis i j]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

private theorem maxMixed_inner_self (i : Fin 2) :
    ⟪(qubitBasis i).vec, (maximallyMixedState qubit).op (qubitBasis i).vec⟫_ℂ = (2 : ℂ)⁻¹ := by
  rw [maximallyMixedState_op, finrank_qubit_space, smul_apply, one_apply_eq_self,
    inner_smul_right, qubitBasis_inner_qubitBasis]
  norm_num

theorem channel_counterexample :
    ∃ f : State qubit → State qubit, ¬ AxQM.IsChannel f := by
  classical
  refine ⟨nonAffineQubitMap, ?_⟩
  rintro ⟨Φ, _, _, hΦ⟩
  let ρ0 := (qubitBasis 0).toState
  let ρ1 := (qubitBasis 1).toState
  let ρm := maximallyMixedState qubit
  have h01 : ρ0 ≠ ρ1 := by
    intro h
    have htr := congrArg (fun s : State qubit =>
      ⟪(qubitBasis 0).vec, s.op (qubitBasis 0).vec⟫_ℂ) h
    have hv0 : ⟪(qubitBasis 0).vec, ρ0.op (qubitBasis 0).vec⟫_ℂ = 1 := by
      simpa [ρ0] using pureState_inner_self 0 0
    have hv1 : ⟪(qubitBasis 0).vec, ρ1.op (qubitBasis 0).vec⟫_ℂ = 0 := by
      simpa [ρ1] using pureState_inner_self 0 1
    rw [hv0, hv1] at htr
    norm_num at htr
  have hm0 : ρm ≠ ρ0 := by
    intro h
    have hv := congrArg (fun s : State qubit =>
      ⟪(qubitBasis 1).vec, s.op (qubitBasis 1).vec⟫_ℂ) h
    have hvm : ⟪(qubitBasis 1).vec, ρm.op (qubitBasis 1).vec⟫_ℂ = (2 : ℂ)⁻¹ :=
      maxMixed_inner_self 1
    have hv0 : ⟪(qubitBasis 1).vec, ρ0.op (qubitBasis 1).vec⟫_ℂ = 0 := by
      simpa [ρ0] using pureState_inner_self 1 0
    rw [hvm, hv0] at hv
    norm_num at hv
  have hsum : ρ0.op + ρ1.op = 1 := by
    change (qubitBasis 0).toState.op + (qubitBasis 1).toState.op = 1
    apply ContinuousLinearMap.coe_injective
    apply Module.Basis.ext qubitModuleBasis
    intro i
    rw [ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply,
      ContinuousLinearMap.toLinearMap_one, _root_.one_apply_eq_self, qubitModuleBasis_apply]
    change (qubitBasis 0).toState.op (qubitBasis i).vec +
      (qubitBasis 1).toState.op (qubitBasis i).vec = (qubitBasis i).vec
    rw [PureState.toState_op, PureState.toState_op,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      qubitBasis_inner_qubitBasis, qubitBasis_inner_qubitBasis]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) • (qubitBasis 0).vec +
          (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) • (qubitBasis 1).vec = (qubitBasis 0).vec
      simp only [↓reduceIte, Fin.reduceEq, one_smul, zero_smul, add_zero]
    · change (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) • (qubitBasis 0).vec +
          (if (1 : Fin 2) = 1 then (1 : ℂ) else 0) • (qubitBasis 1).vec = (qubitBasis 1).vec
      simp only [↓reduceIte, Fin.reduceEq, one_smul, zero_smul, zero_add]
  have hm_eq : ρm.op = ((2 : ℂ)⁻¹ • ρ0.op) + ((2 : ℂ)⁻¹ • ρ1.op) := by
    rw [← smul_add, hsum]
    simp [ρm, maximallyMixedState_op, finrank_qubit_space]
  have hf0 : Φ ρ0.op = ρ0.op := by
    have h := (hΦ ρ0).symm
    change Φ ρ0.op = (if ρ0 = (qubitBasis 0).toState then (qubitBasis 0).toState
      else (qubitBasis 1).toState).op at h
    simpa [ρ0] using h
  have hf1 : Φ ρ1.op = ρ1.op := by
    have h := (hΦ ρ1).symm
    change Φ ρ1.op = (if ρ1 = (qubitBasis 0).toState then (qubitBasis 0).toState
      else (qubitBasis 1).toState).op at h
    rwa [ite_eq_right (fun hcontra => h01 hcontra.symm)] at h
  have hfm : Φ ρm.op = ρ1.op := by
    have h := (hΦ ρm).symm
    change Φ ρm.op = (if ρm = (qubitBasis 0).toState then (qubitBasis 0).toState
      else (qubitBasis 1).toState).op at h
    rwa [ite_eq_right (fun hcontra => hm0 hcontra)] at h
  have hlin : Φ ρm.op = ρm.op := by
    rw [hm_eq, map_add, map_smul, map_smul, hf0, hf1, ← hm_eq]
  have heq : ρ1.op = ρm.op := hfm.symm.trans hlin
  have hv := congrArg (fun T : qubit.space →L[ℂ] qubit.space =>
    ⟪(qubitBasis 1).vec, T (qubitBasis 1).vec⟫_ℂ) heq
  have hv1 : ⟪(qubitBasis 1).vec, ρ1.op (qubitBasis 1).vec⟫_ℂ = 1 := by
    simpa [ρ1] using pureState_inner_self 1 1
  have hvm : ⟪(qubitBasis 1).vec, ρm.op (qubitBasis 1).vec⟫_ℂ = (2 : ℂ)⁻¹ :=
    maxMixed_inner_self 1
  rw [hv1, hvm] at hv
  norm_num at hv

/-! ## 5. Fock States (`Native.Fock.FState`) -/

theorem fstate_witness :
    ∃ ρ : FState 1, (mel ρ.op 0 0).re = 1 := by
  refine ⟨thermalState 1 (le_refl 0), ?_⟩
  have h := isThermal_thermalState 1 (le_refl 0) 0 0
  simp only [↓reduceIte, Pi.zero_apply, pow_zero, zero_add, one_pow, div_one,
    Finset.prod_const_one, Complex.ofReal_one] at h
  rw [h]
  simp

theorem fstate_counterexample :
    ¬ ∃ ρ : FState 1, ρ.op = 0 := by
  rintro ⟨ρ, h0⟩
  have htr := ρ.trace_one
  rw [h0] at htr
  have hzero : HasSum (fun k : Occ 1 =>
      (mel (0 : FockSpace 1 →L[ℂ] FockSpace 1) k k).re) 0 := by
    simp [mel]
  exact zero_ne_one (hzero.unique htr)

/-! ## 6. Thermal States (`Native.Fock.IsThermal`) -/

theorem isThermal_witness :
    ∃ ρ : FState 1, IsThermal 1 ρ :=
  ⟨thermalState 1 zero_le_one, isThermal_thermalState 1 zero_le_one⟩

theorem isThermal_counterexample :
    ∃ ρ : FState 1, ¬ IsThermal 1 ρ := by
  refine ⟨thermalState 1 (le_refl 0), ?_⟩
  intro h
  have h1 := h 0 0
  have h0 := isThermal_thermalState 1 (le_refl 0) 0 0
  rw [h0] at h1
  simp only [↓reduceIte, Pi.zero_apply, pow_zero, zero_add, one_pow, div_one,
    Finset.prod_const_one, Complex.ofReal_one] at h1
  norm_num at h1

/-! ## 7. Beam-Splitter Output (`Native.Fock.IsBSOutput`) -/

theorem isBSOutput_witness :
    ∃ ρC : FState 1,
      IsBSOutput (1 / 2) (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one) ρC :=
  ⟨EntropyPhotonNumber.beamOutput (1 / 2) ⟨by norm_num, by norm_num⟩
      (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one),
    EntropyPhotonNumber.beamOutput_spec (1 / 2) ⟨by norm_num, by norm_num⟩
      (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one)⟩

theorem isBSOutput_counterexample :
    ∃ ρC : FState 1,
      ¬ IsBSOutput (1 / 2) (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one) ρC := by
  refine ⟨thermalState 1 (le_refl 0), ?_⟩
  intro h
  have hth := ThermalBeam.bsOutput_thermal 1 (1 / 2) ⟨by norm_num, by norm_num⟩
    (le_refl 0) zero_le_one (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one)
    (thermalState 1 (le_refl 0)) (isThermal_thermalState 1 (le_refl 0))
    (isThermal_thermalState 1 zero_le_one) h
  have h1 := hth 0 0
  have h0 := isThermal_thermalState 1 (le_refl 0) 0 0
  rw [h0] at h1
  simp only [↓reduceIte, Pi.zero_apply, pow_zero, zero_add, one_pow, div_one,
    Finset.prod_const_one, Complex.ofReal_one] at h1
  norm_num at h1

/-! ## 8. Finite Energy (`Native.Fock.FiniteEnergy`) -/

theorem finiteEnergy_witness :
    ∃ ρ : FState 1, FiniteEnergy ρ :=
  ⟨thermalState 1 zero_le_one, finiteEnergy_thermalState 1 zero_le_one⟩

private def heavyTail1D (m : ℕ) : ℝ :=
  1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))

private theorem heavyTail1D_nonneg (m : ℕ) : 0 ≤ heavyTail1D m := by
  unfold heavyTail1D; positivity

private theorem heavyTail1D_hasSum : HasSum heavyTail1D 1 := by
  have hdiff : ∀ m : ℕ, heavyTail1D m = 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
    intro m
    unfold heavyTail1D
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsum : ∀ N : ℕ, ∑ m ∈ Finset.range N, heavyTail1D m = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    simp_rw [hdiff]
    have ht := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) N
    push_cast at ht
    simpa [add_assoc, one_add_one_eq_two] using ht
  have htend : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, heavyTail1D m)
      Filter.atTop (nhds 1) := by
    simp_rw [hsum]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact hasSum_iff_tendsto_nat_of_nonneg heavyTail1D_nonneg 1 |>.mpr htend

private def occ1EquivNat : Occ 1 ≃ ℕ where
  toFun k := k 0
  invFun m _ := m
  left_inv k := funext fun j => by fin_cases j; rfl
  right_inv _ := rfl

theorem finiteEnergy_counterexample :
    ∃ ρ : FState 1, ¬ FiniteEnergy ρ := by
  let p : Occ 1 → ℝ := fun k => heavyTail1D (occ1EquivNat k)
  have hp : ∀ k, 0 ≤ p k := fun k => heavyTail1D_nonneg _
  have hs : HasSum p 1 := (occ1EquivNat.hasSum_iff (f := heavyTail1D)).mpr heavyTail1D_hasSum
  refine ⟨diagonalState p hp hs, ?_⟩
  intro hfin
  have hsum : Summable (fun k : Occ 1 => (photons k : ℝ) * p k) := by
    refine hfin.congr fun k => ?_
    rw [diagonalState_mel]
    simp
  have hnat : Summable (fun m : ℕ => (m : ℝ) * heavyTail1D m) := by
    have hcomp : Summable ((fun m : ℕ => (m : ℝ) * heavyTail1D m) ∘ occ1EquivNat) := by
      refine hsum.congr fun k => ?_
      simp [Function.comp_apply, p, photons, occ1EquivNat]
    exact (occ1EquivNat.summable_iff (f := fun m : ℕ => (m : ℝ) * heavyTail1D m)).mp hcomp
  have hle : ∀ m : ℕ, (1 / 6 : ℝ) * (1 / ((m : ℝ) + 1)) ≤ ((m + 1 : ℕ) : ℝ) * heavyTail1D (m + 1) := by
    intro m
    unfold heavyTail1D
    have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hpos3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 2 := by positivity
    rw [div_mul_div_comm, one_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * heavyTail1D (m + 1)) :=
    (summable_nat_add_iff 1).mpr hnat
  have hharmShift : Summable (fun m : ℕ => (1 / 6 : ℝ) * (1 / ((m : ℝ) + 1))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hshift
  have hharm : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) := by
    simpa [smul_eq_mul] using (hharmShift.const_smul (6 : ℝ))
  have hharm0 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hharm)
  exact Real.not_summable_one_div_natCast hharm0

/-! ## 9. Uncertainty Relation (`QITFoundation.Uncertainty.variance`) -/

private theorem pauliX_exp_ket0 : (qubitBasis 0).expectation pauliXObservable = 0 := by
  rw [PureState.expectation_eq_re_inner, qubitBasis_vec,
    show (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = WithLp.toLp 2 (Pi.single 0 1) by rfl,
    pauliXObservable_apply_toLp]
  have hinner : ⟪WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℂ)),
      WithLp.toLp 2 (Concrete.pauliX.mulVec (Pi.single 0 1))⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp [Concrete.pauliX, Matrix.mulVec, Fin.sum_univ_two]
  erw [hinner]
  simp

private theorem pauliY_exp_ket0 : (qubitBasis 0).expectation pauliYObservable = 0 := by
  rw [PureState.expectation_eq_re_inner, qubitBasis_vec,
    show (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = WithLp.toLp 2 (Pi.single 0 1) by rfl,
    pauliYObservable_apply_toLp]
  have hinner : ⟪WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℂ)),
      WithLp.toLp 2 (Concrete.pauliY.mulVec (Pi.single 0 1))⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp [Concrete.pauliY, Matrix.mulVec, Fin.sum_univ_two]
  erw [hinner]
  simp

theorem uncertaintyVariance_pauli_saturates :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A B : Observable S),
      AxQM.PureState.variance ψ A = 1 ∧
      AxQM.PureState.variance ψ B = 1 ∧
      QITFoundation.Uncertainty.covariance ψ A B = 0 ∧
      ((1 / 2 : ℝ) * ψ.expectation (A.icomm B)) ^ 2 = 1 := by
  refine ⟨qubit, qubitBasis 0, pauliXObservable, pauliYObservable, ?_⟩
  have hsqX : (qubitBasis 0).expectation pauliXObservable.sq = 1 := by
    rw [PureState.expectation_eq_re_inner, Observable.sq_op, pow_two,
      pauliXObservable_op_mul_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  have hsqY : (qubitBasis 0).expectation pauliYObservable.sq = 1 := by
    rw [PureState.expectation_eq_re_inner, Observable.sq_op, pow_two,
      pauliYObservable_op_mul_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  have hanticomm : (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable).op = 0 := by
    rw [QITFoundation.Uncertainty.Observable.anticomm_op,
      pauliXObservable_op_anticomm_pauliYObservable_op]
    abel
  have hanticomm_exp :
      (qubitBasis 0).expectation
        (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable) = 0 := by
    rw [PureState.expectation_eq_re_inner, hanticomm, zero_apply,
      inner_zero_right]
    simp
  have hicomm_op : (pauliXObservable.icomm pauliYObservable).op = (-2 : ℂ) • pauliZObservable.op := by
    have hmat : Complex.I • (Concrete.pauliX * Concrete.pauliY - Concrete.pauliY * Concrete.pauliX) =
        (-2 : ℂ) • Concrete.pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Concrete.pauliX, Concrete.pauliY, Concrete.pauliZ]
      · apply Complex.ext <;> simp; norm_num
      · apply Complex.ext <;> simp; norm_num
    have hc := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) hmat
    simp only [map_sub, map_mul, map_smul, ← pauliXObservable_op, ← pauliYObservable_op,
      ← pauliZObservable_op] at hc
    exact hc
  have hicomm_exp : (qubitBasis 0).expectation (pauliXObservable.icomm pauliYObservable) = -2 := by
    rw [PureState.expectation_eq_re_inner, hicomm_op, smul_apply,
      pauliZObservable_op_apply_qubitBasis 0, Fin.val_zero, pow_zero, one_smul, inner_smul_right,
      qubitBasis_inner_qubitBasis 0 0]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [AxQM.PureState.variance, hsqX, pauliX_exp_ket0]; norm_num
  · rw [AxQM.PureState.variance, hsqY, pauliY_exp_ket0]; norm_num
  · rw [QITFoundation.Uncertainty.covariance, hanticomm_exp, pauliX_exp_ket0, pauliY_exp_ket0]
    norm_num
  · rw [hicomm_exp]; norm_num

theorem uncertaintyVariance_witness :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S),
      AxQM.PureState.variance ψ A = 1 := by
  refine ⟨qubit, qubitBasis 0, pauliXObservable, ?_⟩
  have hsqX : (qubitBasis 0).expectation pauliXObservable.sq = 1 := by
    rw [PureState.expectation_eq_re_inner, Observable.sq_op, pow_two,
      pauliXObservable_op_mul_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  rw [AxQM.PureState.variance, hsqX, pauliX_exp_ket0]
  norm_num

theorem uncertaintyVariance_counterexample :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S),
      AxQM.PureState.variance ψ A ≠ 1 := by
  refine ⟨qubit, qubitBasis 0, pauliZObservable, ?_⟩
  have hz : pauliZObservable.op (qubitBasis 0).vec = (1 : ℂ) • (qubitBasis 0).vec := by
    simpa using pauliZObservable_op_apply_qubitBasis 0
  have hexp : (qubitBasis 0).expectation pauliZObservable = 1 := by
    rw [PureState.expectation_eq_re_inner, hz, one_smul, qubitBasis_inner_qubitBasis 0 0]
    simp
  have hsq : (qubitBasis 0).expectation pauliZObservable.sq = 1 := by
    rw [PureState.expectation_eq_re_inner, Observable.sq_op, pow_two,
      pauliZObservable_op_mul_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  rw [AxQM.PureState.variance, hsq, hexp]
  norm_num

theorem uncertaintyCovariance_witness :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A B : Observable S),
      QITFoundation.Uncertainty.covariance ψ A B = 1 := by
  refine ⟨qubit, qubitBasis 0, pauliXObservable, pauliXObservable, ?_⟩
  have hanti :
      (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliXObservable).op =
        (2 : ℂ) • (1 : qubit.space →L[ℂ] qubit.space) := by
    rw [QITFoundation.Uncertainty.Observable.anticomm_op, pauliXObservable_op_mul_self, two_smul]
  have hexp_anti :
      (qubitBasis 0).expectation
        (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliXObservable) = 2 := by
    rw [PureState.expectation_eq_re_inner, hanti, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  rw [QITFoundation.Uncertainty.covariance, hexp_anti, pauliX_exp_ket0]
  norm_num

theorem uncertaintyCovariance_counterexample :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (A B : Observable S),
      QITFoundation.Uncertainty.covariance ψ A B ≠ 1 := by
  refine ⟨qubit, qubitBasis 0, pauliXObservable, pauliYObservable, ?_⟩
  have hanticomm :
      (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable).op = 0 := by
    rw [QITFoundation.Uncertainty.Observable.anticomm_op,
      pauliXObservable_op_anticomm_pauliYObservable_op]
    abel
  have hanticomm_exp :
      (qubitBasis 0).expectation
        (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable) = 0 := by
    rw [PureState.expectation_eq_re_inner, hanticomm, zero_apply, inner_zero_right]
    simp
  rw [QITFoundation.Uncertainty.covariance, hanticomm_exp, pauliX_exp_ket0, pauliY_exp_ket0]
  norm_num

/-! ## 10. Lindblad Semigroup (`QITFoundation.Lindblad.Lindbladian.semigroup`) -/

private def ket1Mat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

private theorem ket1Mat_toCLM_eq :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ket1Mat = (qubitBasis 1).toState.op := by
  refine ContinuousLinearMap.ext fun v => ?_
  let vq : qubit.space := v
  have hinner : ⟪(qubitBasis 1).vec, vq⟫_ℂ = v.ofLp 1 := by
    rw [qubitBasis_vec]
    change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) v = _
    rw [EuclideanSpace.inner_single_left]
    simp
  have hrhs : (qubitBasis 1).toState.op vq = (v.ofLp 1) • (qubitBasis 1).vec := by
    rw [PureState.toState_op, InnerProductSpace.rankOne_apply, hinner]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ket1Mat v = (qubitBasis 1).toState.op vq
  rw [hrhs]
  apply PiLp.ext
  intro i
  rw [Matrix.ofLp_toEuclideanCLM, qubitBasis_vec]
  change ket1Mat.mulVec v.ofLp i = (v.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp i
  rw [PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [ket1Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem lindbladSemigroup_trace_preserved :
    LinearMap.trace ℂ qubit.space
      (((QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ket1Mat) :
        qubit.space →L[ℂ] qubit.space) : qubit.space →ₗ[ℂ] qubit.space) = 1 := by
  erw [QITFoundation.Lindblad.Lindbladian.trace_semigroup, ket1Mat_toCLM_eq,
    (qubitBasis 1).toState.trace_op_eq_one]

theorem lindbladSemigroup_witness :
    (QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
        (Wilde.Applications.QOptics.adMat (1 - Real.exp (-1)) !![0, 0; 0, 1]) := by
  simpa using QITFoundation.Lindblad.Lindbladian.qubitAD_semigroup_eq_adMat
    (γ := 1) (t := 1) zero_le_one zero_le_one !![0, 0; 0, 1]

theorem lindbladSemigroup_counterexample :
    (QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]) ≠
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1] := by
  rw [show (QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
      (Wilde.Applications.QOptics.adMat (1 - Real.exp (-1)) !![0, 0; 0, 1]) by
    simpa using QITFoundation.Lindblad.Lindbladian.qubitAD_semigroup_eq_adMat
      (γ := 1) (t := 1) zero_le_one zero_le_one !![0, 0; 0, 1]]
  intro h
  have hmat := Matrix.toEuclideanCLM.injective h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hmat
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsqrt : Real.sqrt (1 - Real.exp (-1)) * Real.sqrt (1 - Real.exp (-1)) = 1 - Real.exp (-1) :=
    Real.mul_self_sqrt (sub_nonneg.mpr hexp_lt.le)
  simp only [Wilde.Applications.QOptics.adMat, Wilde.Applications.QOptics.adK0,
    Wilde.Applications.QOptics.adK1, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal] at h00
  simp only [zero_mul, mul_zero, add_zero, zero_add, mul_one, ← Complex.ofReal_mul,
    hsqrt, Complex.ofReal_re, Complex.zero_re] at h00
  linarith

/-! ## 11. Gaussian Symplectic Group (`QITFoundation.Bosonic.Gaussian.IsSymplectic`) -/

theorem gaussianSqueezer_one_nontrivial :
    QITFoundation.Bosonic.Gaussian.singleModeSqueezer 1 (Sum.inl 0) (Sum.inl 0) ≠ 1 := by
  intro h
  simp [QITFoundation.Bosonic.Gaussian.singleModeSqueezer, Real.exp_eq_one_iff] at h

theorem gaussianSymplectic_witness :
    QITFoundation.Bosonic.Gaussian.IsSymplectic
      (QITFoundation.Bosonic.Gaussian.singleModeSqueezer 1) :=
  QITFoundation.Bosonic.Gaussian.isSymplectic_singleModeSqueezer 1

theorem gaussianSymplectic_counterexample :
    ∃ S : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
      (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ,
      ¬ QITFoundation.Bosonic.Gaussian.IsSymplectic S := by
  refine ⟨(2 : ℝ) • 1, ?_⟩
  intro h
  have h0 : (((2 : ℝ) • (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
      (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ)) *
      QITFoundation.Bosonic.Gaussian.omegaMatrix 1 *
      Matrix.transpose ((2 : ℝ) • (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
      (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ))) (Sum.inl 0) (Sum.inr 0) =
    (QITFoundation.Bosonic.Gaussian.omegaMatrix 1) (Sum.inl 0) (Sum.inr 0) :=
    congrArg (fun M : Matrix _ _ ℝ => M (Sum.inl 0) (Sum.inr 0)) h
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    QITFoundation.Bosonic.Gaussian.omegaMatrix, Matrix.fromBlocks_apply₁₂,
    Matrix.one_apply_eq] at h0
  norm_num at h0

/-! ## 12. Gaussian Bona-Fide Uncertainty Condition (`QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance`) -/

theorem gaussianCovariance_witness :
    QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance
      (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
        (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ) :=
  (QITFoundation.Bosonic.Gaussian.vacuum 1).isBonaFideCovariance

theorem gaussianCovariance_counterexample :
    ¬ QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance
      ((1 / 2 : ℝ) • (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
        (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ)) := by
  intro h
  let v : QITFoundation.Bosonic.Gaussian.ModeIdx 1 → ℂ :=
    Sum.elim (fun _ => (1 : ℂ)) (fun _ => Complex.I)
  have hnonneg := h.2.dotProduct_mulVec_nonneg v
  have hval :
      star v ⬝ᵥ
          (QITFoundation.Bosonic.Gaussian.uncertaintyMatrix
            ((1 / 2 : ℝ) • (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
              (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ))).mulVec v = (-1 : ℂ) := by
    simp [v, QITFoundation.Bosonic.Gaussian.uncertaintyMatrix,
      QITFoundation.Bosonic.Gaussian.iOmegaMatrix, QITFoundation.Bosonic.Gaussian.omegaMatrix,
      dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    norm_num [Complex.ext_iff]
  rw [hval] at hnonneg
  have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.nonneg_iff.mp hnonneg).1
  norm_num at hre

/-! ## 12. Optical Network Passivity (`QITFoundation.Optics.IsPassiveMat`) -/

theorem opticsPassive_witness :
    ∃ S : Matrix (Fin 1) (Fin 1) ℂ, QITFoundation.Optics.IsPassiveMat S := by
  refine ⟨(1 / 2 : ℂ) • 1, ?_⟩
  rw [QITFoundation.Optics.isPassiveMat_iff_dotProduct]
  intro v
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_one]
  have hterm : (star ((1 / 2 : ℂ) * v 0) * ((1 / 2 : ℂ) * v 0)).re =
      (1 / 4 : ℝ) * (star (v 0) * v 0).re := by
    have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [star_mul', hs]
    have hm : ((1 / 2 : ℂ) * star (v 0) * ((1 / 2 : ℂ) * v 0)) =
        ((1 / 4 : ℝ) : ℂ) * (star (v 0) * v 0) := by
      push_cast; ring
    rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hterm]
  have hre : 0 ≤ (star (v 0) * v 0).re := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  linarith

theorem opticsPassive_counterexample :
    ∃ S : Matrix (Fin 1) (Fin 1) ℂ, ¬ QITFoundation.Optics.IsPassiveMat S := by
  refine ⟨(2 : ℂ) • 1, ?_⟩
  rw [QITFoundation.Optics.isPassiveMat_iff_dotProduct]
  push Not
  refine ⟨fun _ => 1, ?_⟩
  norm_num [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct]

/-! ## 13. Multi-Mode Heisenberg–Langevin Passivity (`QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair`) -/

theorem gaussianPassiveComplex_witness :
    QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair
      !![(0 : ℂ), (3 / 5 : ℂ); 0, 0] !![(4 / 5 : ℂ), 0; 0, 1] := by
  unfold QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, map_div₀, map_ofNat]
  norm_num

theorem gaussianPassiveComplex_witness_lossy_nonnormal :
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (3 / 5 : ℂ); 0, 0]
    let L : Matrix (Fin 2) (Fin 2) ℂ := !![(4 / 5 : ℂ), 0; 0, 1]
    L ≠ 0 ∧ T * T.conjTranspose ≠ T.conjTranspose * T := by
  refine ⟨?_, ?_⟩
  · intro hL
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hL
    norm_num at h00
  · intro hN
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hN
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_div₀, map_ofNat] at h00

theorem gaussianPassiveComplex_counterexample :
    ¬ QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair
      !![(0 : ℂ), 1; 0, 0] !![(1 : ℂ), 0; 0, 0] := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp [Matrix.vecMul, dotProduct] at h11

theorem gaussianPassiveComplex_counterexample_col_gram_holds :
    (!![(0 : ℂ), 1; 0, 0]).conjTranspose * !![(0 : ℂ), 1; 0, 0] +
      (!![(1 : ℂ), 0; 0, 0]).conjTranspose * !![(1 : ℂ), 0; 0, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-! ## 14. Gaussian–AxQM Bridge (`QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState`) -/

private theorem pauliX_icomm_pauliY_op :
    (pauliXObservable.icomm pauliYObservable).op = (-2 : ℂ) • pauliZObservable.op := by
  have hmat : Complex.I • (Concrete.pauliX * Concrete.pauliY - Concrete.pauliY * Concrete.pauliX) =
      (-2 : ℂ) • Concrete.pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Concrete.pauliX, Concrete.pauliY, Concrete.pauliZ]
    · apply Complex.ext <;> simp; norm_num
    · apply Complex.ext <;> simp; norm_num
  have hc := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) hmat
  simp only [map_sub, map_mul, map_smul, ← pauliXObservable_op, ← pauliYObservable_op,
    ← pauliZObservable_op] at hc
  exact hc

private theorem pauliX_icomm_pauliY_exp_ket0 :
    (qubitBasis 0).expectation (pauliXObservable.icomm pauliYObservable) = -2 := by
  rw [PureState.expectation_eq_re_inner, pauliX_icomm_pauliY_op, smul_apply,
    pauliZObservable_op_apply_qubitBasis 0, Fin.val_zero, pow_zero, one_smul, inner_smul_right,
    qubitBasis_inner_qubitBasis 0 0]
  simp

private def pauliXPlusYObservable : Observable qubit where
  op := pauliXObservable.op + pauliYObservable.op
  selfAdjoint := by
    rw [IsSelfAdjoint, star_add, pauliXObservable.selfAdjoint.star_eq,
      pauliYObservable.selfAdjoint.star_eq]

theorem gaussianBridge_witness :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (Q P : Observable S)
      (hccr : (2 : ℝ) ≤ |ψ.expectation (Q.icomm P)|),
      (QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState ψ Q P hccr).cov
        (Sum.inl 0) (Sum.inr 0) = 1 := by
  have hicomm_eq :
      (pauliXObservable.icomm pauliXPlusYObservable).op =
        (pauliXObservable.icomm pauliYObservable).op := by
    change Complex.I • (pauliXObservable.op * (pauliXObservable.op + pauliYObservable.op) -
        (pauliXObservable.op + pauliYObservable.op) * pauliXObservable.op) =
      Complex.I • (pauliXObservable.op * pauliYObservable.op -
        pauliYObservable.op * pauliXObservable.op)
    rw [mul_add, add_mul]
    congr 1
    abel
  have hexp_icomm :
      (qubitBasis 0).expectation (pauliXObservable.icomm pauliXPlusYObservable) = -2 := by
    rw [PureState.expectation_eq_re_inner, hicomm_eq, ← PureState.expectation_eq_re_inner,
      pauliX_icomm_pauliY_exp_ket0]
  have hccr :
      (2 : ℝ) ≤ |(qubitBasis 0).expectation (pauliXObservable.icomm pauliXPlusYObservable)| := by
    rw [hexp_icomm]
    norm_num
  refine ⟨qubit, qubitBasis 0, pauliXObservable, pauliXPlusYObservable, hccr, ?_⟩
  have hexp_XY : (qubitBasis 0).expectation pauliXPlusYObservable = 0 := by
    have hx : (⟪(qubitBasis 0).vec, pauliXObservable.op (qubitBasis 0).vec⟫_ℂ).re = 0 := by
      have hp := pauliX_exp_ket0
      rw [PureState.expectation_eq_re_inner] at hp
      exact hp
    have hy : (⟪(qubitBasis 0).vec, pauliYObservable.op (qubitBasis 0).vec⟫_ℂ).re = 0 := by
      have hp := pauliY_exp_ket0
      rw [PureState.expectation_eq_re_inner] at hp
      exact hp
    rw [PureState.expectation_eq_re_inner]
    change (⟪(qubitBasis 0).vec, (pauliXObservable.op + pauliYObservable.op) (qubitBasis 0).vec⟫_ℂ).re = 0
    rw [add_apply, inner_add_right, Complex.add_re, hx, hy, add_zero]
  have hanti_op :
      (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliXPlusYObservable).op =
        (2 : ℂ) • (1 : qubit.space →L[ℂ] qubit.space) := by
    rw [QITFoundation.Uncertainty.Observable.anticomm_op]
    change pauliXObservable.op * (pauliXObservable.op + pauliYObservable.op) +
        (pauliXObservable.op + pauliYObservable.op) * pauliXObservable.op = _
    rw [mul_add, add_mul, pauliXObservable_op_mul_self]
    have hac := pauliXObservable_op_anticomm_pauliYObservable_op
    have hsum : (1 : qubit.space →L[ℂ] qubit.space) +
        pauliXObservable.op * pauliYObservable.op +
        (1 + pauliYObservable.op * pauliXObservable.op) =
        (1 + 1) + (pauliXObservable.op * pauliYObservable.op +
          pauliYObservable.op * pauliXObservable.op) := by abel
    rw [hsum, hac, neg_add_cancel, add_zero, two_smul]
  have hanti_exp :
      (qubitBasis 0).expectation
        (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliXPlusYObservable) = 2 := by
    rw [PureState.expectation_eq_re_inner, hanti_op, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, (qubitBasis 0).normalized]
    simp
  simp only [QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState,
    QITFoundation.Bosonic.GaussianBridge.singleModeGaussianOfBounds,
    Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq]
  rw [QITFoundation.Uncertainty.covariance, hanti_exp, pauliX_exp_ket0, hexp_XY]
  norm_num

theorem gaussianBridge_counterexample :
    ∃ (S : QSystem.{0}) (ψ : PureState S) (Q P : Observable S)
      (hccr : (2 : ℝ) ≤ |ψ.expectation (Q.icomm P)|),
      (QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState ψ Q P hccr).cov
        (Sum.inl 0) (Sum.inr 0) ≠ 1 := by
  have hccr : (2 : ℝ) ≤ |(qubitBasis 0).expectation (pauliXObservable.icomm pauliYObservable)| := by
    rw [pauliX_icomm_pauliY_exp_ket0]
    norm_num
  refine ⟨qubit, qubitBasis 0, pauliXObservable, pauliYObservable, hccr, ?_⟩
  have hanticomm :
      (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable).op = 0 := by
    rw [QITFoundation.Uncertainty.Observable.anticomm_op,
      pauliXObservable_op_anticomm_pauliYObservable_op]
    abel
  have hanticomm_exp :
      (qubitBasis 0).expectation
        (QITFoundation.Uncertainty.Observable.anticomm pauliXObservable pauliYObservable) = 0 := by
    rw [PureState.expectation_eq_re_inner, hanticomm, zero_apply, inner_zero_right]
    simp
  simp only [QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState,
    QITFoundation.Bosonic.GaussianBridge.singleModeGaussianOfBounds,
    Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq]
  rw [QITFoundation.Uncertainty.covariance, hanticomm_exp, pauliX_exp_ket0, pauliY_exp_ket0]
  norm_num

/-! ## 15. Boltzmann Gibbs Density & Johnson–Nyquist Noise (`QITFoundation.Thermodynamics.Boltzmann`) -/

theorem boltzmannGibbs_witness :
    ∃ (E₀ E₁ kB T : ℝ),
      QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity E₀ E₁ kB T 0 0 = 3 / 4 := by
  refine ⟨0, 1, 1, AxQM.Concrete.boltzmannTemperature 0 1 1 (3 / 4), ?_⟩
  have hstat :=
    (QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity_stationary 0 1 1 (3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hstat
  simpa using h00

theorem boltzmannGibbs_counterexample :
    ∃ (E₀ E₁ kB T : ℝ),
      QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity E₀ E₁ kB T 0 0 ≠ 3 / 4 := by
  refine ⟨0, 1, 1, AxQM.Concrete.boltzmannTemperature 0 1 1 (2 / 3), ?_⟩
  have hstat :=
    (QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity_stationary 0 1 1 (2 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hstat
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h00
  rw [h00]
  norm_num

theorem johnsonNyquist_witness :
    QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 2 = 4 := by
  unfold QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq
    QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentPSD
  norm_num

theorem johnsonNyquist_ordered_decrease :
    QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 4 = 2 ∧
    QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 4 <
      QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 2 := by
  refine ⟨?_, ?_⟩
  · unfold QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq
      QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentPSD
    norm_num
  · exact QITFoundation.Thermodynamics.Boltzmann.johnsonNyquist_strict_anti_mono_R 1 1 2 2 4
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem johnsonNyquist_counterexample :
    QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 4 ≠ 4 := by
  rw [johnsonNyquist_ordered_decrease.1]
  norm_num

/-! ## 16. Quantum Ehrenfest Current (`QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent`) -/

theorem ehrenfestCurrent_witness :
    ∃ (S : QSystem.{0}) (H X : Observable S) (ψ : PureState S) (t : ℝ),
      QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent H X ψ t = 0 := by
  refine ⟨qubit, pauliZObservable, pauliZObservable, qubitBasis 0, 0, ?_⟩
  exact (QITFoundation.Electromagnetism.ChargeContinuity.quantum_charge_conservation_from_heisenberg
    pauliZObservable pauliZObservable (qubitBasis 0) 0 rfl).2

theorem ehrenfestCurrent_counterexample :
    ∃ (S : QSystem.{0}) (H X : Observable S) (ψ : PureState S) (t : ℝ),
      QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent H X ψ t ≠ 0 := by
  refine ⟨qubit, pauliXObservable, pauliYObservable, qubitBasis 0, 0, ?_⟩
  unfold QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent
  have hev : (pauliXObservable.hamEvolution 0).evolvePure (qubitBasis 0) = qubitBasis 0 := by
    rw [Observable.hamEvolution_eq_propagator, Observable.propagator_self]
    ext1
    simp [Evolution.evolvePure, Evolution.id_op]
    rfl
  rw [hev, pauliX_icomm_pauliY_exp_ket0]
  norm_num

/-! ## 17. Field-Level 3D Maxwell PDEs & Local Lagrangian Stationarity (`QITFoundation.Electromagnetism.Maxwell3D`) -/

private theorem maxwell_zero_potentials_unit_charge_not_inhom :
    ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
      (fun _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ _ => 0) := by
  intro hM
  have hg := hM.gauss_electric (fun _ => 0)
  have hE0 :
      QITFoundation.Electromagnetism.Maxwell3D.electricField
        (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    funext p i
    simp [QITFoundation.Electromagnetism.Maxwell3D.electricField,
      QITFoundation.Electromagnetism.Maxwell3D.grad3D,
      QITFoundation.Electromagnetism.Maxwell3D.timeDeriv,
      QITFoundation.Electromagnetism.Maxwell3D.spaceDeriv,
      QITFoundation.Electromagnetism.Maxwell3D.partialDeriv]
  rw [hE0] at hg
  simp [QITFoundation.Electromagnetism.Maxwell3D.div3D,
    QITFoundation.Electromagnetism.Maxwell3D.spaceDeriv,
    QITFoundation.Electromagnetism.Maxwell3D.partialDeriv] at hg

theorem maxwellInhomogeneous_ampere_counterexample :
    ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ i => if i = 0 then 1 else 0) := by
  intro hM
  have ha := hM.ampere_maxwell (fun _ => 0) 0
  have hE0 :
      QITFoundation.Electromagnetism.Maxwell3D.electricField
        (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    funext p i
    simp [QITFoundation.Electromagnetism.Maxwell3D.electricField,
      QITFoundation.Electromagnetism.Maxwell3D.grad3D,
      QITFoundation.Electromagnetism.Maxwell3D.timeDeriv,
      QITFoundation.Electromagnetism.Maxwell3D.spaceDeriv,
      QITFoundation.Electromagnetism.Maxwell3D.partialDeriv]
  have hB0 :
      QITFoundation.Electromagnetism.Maxwell3D.magneticField
        (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
    funext p i
    fin_cases i <;> simp [QITFoundation.Electromagnetism.Maxwell3D.magneticField,
      QITFoundation.Electromagnetism.Maxwell3D.curl3D,
      QITFoundation.Electromagnetism.Maxwell3D.spaceDeriv,
      QITFoundation.Electromagnetism.Maxwell3D.partialDeriv]
  rw [hE0, hB0] at ha
  simp [QITFoundation.Electromagnetism.Maxwell3D.curl3D,
    QITFoundation.Electromagnetism.Maxwell3D.timeDerivVec,
    QITFoundation.Electromagnetism.Maxwell3D.timeDeriv,
    QITFoundation.Electromagnetism.Maxwell3D.spaceDeriv,
    QITFoundation.Electromagnetism.Maxwell3D.partialDeriv] at ha

theorem maxwellInhomogeneous_witness :
    QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
      (fun p => p 0 * (p 1) ^ 2 / 2) (fun _ _ => 0) (fun p => -1 * p 0)
      (fun p i => if i = 0 then 1 * p 1 else 0) :=
  (QITFoundation.Electromagnetism.Maxwell3D.maxwellInhomogeneousEqs_nonzero_transport_inhabited
    1 1 zero_lt_one zero_lt_one).1

theorem maxwellInhomogeneous_counterexample :
    ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
      (fun _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ _ => 0) :=
  maxwell_zero_potentials_unit_charge_not_inhom

theorem maxwellLagrangianStationary_witness :
    QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary 1 1
      (fun p => p 0 * (p 1) ^ 2 / 2) (fun _ _ => 0) (fun p => -1 * p 0)
      (fun p i => if i = 0 then 1 * p 1 else 0) :=
  (QITFoundation.Electromagnetism.Maxwell3D.maxwellLagrangianStationary_nonzero_transport_inhabited
    1 1 zero_lt_one zero_lt_one).1

theorem maxwellLagrangianStationary_counterexample :
    ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary 1 1
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ i => if i = 0 then 1 else 0) := by
  intro hS
  exact maxwellInhomogeneous_ampere_counterexample
    (QITFoundation.Electromagnetism.Maxwell3D.maxwellInhomogeneousEqs_of_lagrangian_stationary hS)

end

end QITFoundationVacuity

namespace QITFoundationVacuityGate

open Lean

structure VacuityPair where
  target : Name
  isPredicateTarget : Bool
  witness : Name
  counterexample : Name

def vacuityRegistry : List VacuityPair :=
  [ ⟨``AxQM.State.expectation, false,
      ``QITFoundationVacuity.state_expectation_witness,
      ``QITFoundationVacuity.state_expectation_nontrivial⟩,
    ⟨``AxQM.Observable.propagator, false,
      ``QITFoundationVacuity.propagator_witness,
      ``QITFoundationVacuity.propagator_nontrivial⟩,
    ⟨``AxQM.Bosonic.annOp, false,
      ``QITFoundationVacuity.bosonic_sector_ccr_witness,
      ``QITFoundationVacuity.bosonic_no_exact_ccr_counterexample⟩,
    ⟨``AxQM.IsChannel, true,
      ``QITFoundationVacuity.channel_witness,
      ``QITFoundationVacuity.channel_counterexample⟩,
    ⟨``Native.Fock.FState, false,
      ``QITFoundationVacuity.fstate_witness,
      ``QITFoundationVacuity.fstate_counterexample⟩,
    ⟨``Native.Fock.IsThermal, true,
      ``QITFoundationVacuity.isThermal_witness,
      ``QITFoundationVacuity.isThermal_counterexample⟩,
    ⟨``Native.Fock.IsBSOutput, true,
      ``QITFoundationVacuity.isBSOutput_witness,
      ``QITFoundationVacuity.isBSOutput_counterexample⟩,
    ⟨``Native.Fock.FiniteEnergy, true,
      ``QITFoundationVacuity.finiteEnergy_witness,
      ``QITFoundationVacuity.finiteEnergy_counterexample⟩,
    ⟨``AxQM.PureState.variance, false,
      ``QITFoundationVacuity.uncertaintyVariance_witness,
      ``QITFoundationVacuity.uncertaintyVariance_counterexample⟩,
    ⟨``QITFoundation.Uncertainty.covariance, false,
      ``QITFoundationVacuity.uncertaintyCovariance_witness,
      ``QITFoundationVacuity.uncertaintyCovariance_counterexample⟩,
    ⟨``QITFoundation.Lindblad.Lindbladian.semigroup, false,
      ``QITFoundationVacuity.lindbladSemigroup_witness,
      ``QITFoundationVacuity.lindbladSemigroup_counterexample⟩,
    ⟨``QITFoundation.Bosonic.Gaussian.IsSymplectic, true,
      ``QITFoundationVacuity.gaussianSymplectic_witness,
      ``QITFoundationVacuity.gaussianSymplectic_counterexample⟩,
    ⟨``QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance, true,
      ``QITFoundationVacuity.gaussianCovariance_witness,
      ``QITFoundationVacuity.gaussianCovariance_counterexample⟩,
    ⟨``QITFoundation.Optics.IsPassiveMat, true,
      ``QITFoundationVacuity.opticsPassive_witness,
      ``QITFoundationVacuity.opticsPassive_counterexample⟩,
    ⟨``QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair, true,
      ``QITFoundationVacuity.gaussianPassiveComplex_witness,
      ``QITFoundationVacuity.gaussianPassiveComplex_counterexample⟩,
    ⟨``QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState, false,
      ``QITFoundationVacuity.gaussianBridge_witness,
      ``QITFoundationVacuity.gaussianBridge_counterexample⟩,
    ⟨``QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity, false,
      ``QITFoundationVacuity.boltzmannGibbs_witness,
      ``QITFoundationVacuity.boltzmannGibbs_counterexample⟩,
    ⟨``QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq, false,
      ``QITFoundationVacuity.johnsonNyquist_witness,
      ``QITFoundationVacuity.johnsonNyquist_counterexample⟩,
    ⟨``QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent, false,
      ``QITFoundationVacuity.ehrenfestCurrent_witness,
      ``QITFoundationVacuity.ehrenfestCurrent_counterexample⟩,
    ⟨``QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs, true,
      ``QITFoundationVacuity.maxwellInhomogeneous_witness,
      ``QITFoundationVacuity.maxwellInhomogeneous_counterexample⟩,
    ⟨``QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary, true,
      ``QITFoundationVacuity.maxwellLagrangianStationary_witness,
      ``QITFoundationVacuity.maxwellLagrangianStationary_counterexample⟩ ]

namespace Spec

open AxQM Native.Fock ContinuousLinearMap
open scoped InnerProductSpace BigOperators ComplexOrder

noncomputable section

def stateExpectationWitness : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S), ψ.toState.expectation A = 1

def stateExpectationCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (ψ₁ ψ₂ : PureState S) (A : Observable S),
    ψ₁.toState.expectation A ≠ ψ₂.toState.expectation A

def propagatorWitness : Prop :=
  ∃ (S : QSystem.{0}) (H : Observable S) (t : ℝ), H.propagator 1 0 t = Evolution.id

def propagatorCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (H : Observable S) (t : ℝ), H.propagator 1 0 t ≠ Evolution.id

def bosonicWitness : Prop :=
  ∃ x : AxQM.Bosonic.modeSystem 1, x ≠ 0 ∧
    (AxQM.Bosonic.annOp 1 * AxQM.Bosonic.creOp 1 -
      AxQM.Bosonic.creOp 1 * AxQM.Bosonic.annOp 1) x = x

def bosonicCounterexample : Prop :=
  AxQM.Bosonic.annOp 1 * AxQM.Bosonic.creOp 1 -
    AxQM.Bosonic.creOp 1 * AxQM.Bosonic.annOp 1 ≠ 1

def isChannelWitness : Prop :=
  ∃ f : State qubit → State qubit, AxQM.IsChannel f

def isChannelCounterexample : Prop :=
  ∃ f : State qubit → State qubit, ¬ AxQM.IsChannel f

def fstateWitness : Prop :=
  ∃ ρ : FState 1, (mel ρ.op 0 0).re = 1

def fstateCounterexample : Prop :=
  ¬ ∃ ρ : FState 1, ρ.op = 0

def isThermalWitness : Prop :=
  ∃ ρ : FState 1, IsThermal 1 ρ

def isThermalCounterexample : Prop :=
  ∃ ρ : FState 1, ¬ IsThermal 1 ρ

def isBSOutputWitness : Prop :=
  ∃ ρC : FState 1,
    IsBSOutput (1 / 2) (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one) ρC

def isBSOutputCounterexample : Prop :=
  ∃ ρC : FState 1,
    ¬ IsBSOutput (1 / 2) (thermalState 1 (le_refl 0)) (thermalState 1 zero_le_one) ρC

def finiteEnergyWitness : Prop :=
  ∃ ρ : FState 1, FiniteEnergy ρ

def finiteEnergyCounterexample : Prop :=
  ∃ ρ : FState 1, ¬ FiniteEnergy ρ

def uncertaintyVarianceWitness : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S),
    AxQM.PureState.variance ψ A = 1

def uncertaintyVarianceCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (A : Observable S),
    AxQM.PureState.variance ψ A ≠ 1

def uncertaintyCovarianceWitness : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (A B : Observable S),
    QITFoundation.Uncertainty.covariance ψ A B = 1

def uncertaintyCovarianceCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (A B : Observable S),
    QITFoundation.Uncertainty.covariance ψ A B ≠ 1

def lindbladSemigroupWitness : Prop :=
  (QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
      (Wilde.Applications.QOptics.adMat (1 - Real.exp (-1)) !![0, 0; 0, 1])

def lindbladSemigroupCounterexample : Prop :=
  (QITFoundation.Lindblad.Lindbladian.qubitAD 1 zero_le_one).semigroup 1
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]) ≠
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![0, 0; 0, 1]

def gaussianSymplecticWitness : Prop :=
  QITFoundation.Bosonic.Gaussian.IsSymplectic
    (QITFoundation.Bosonic.Gaussian.singleModeSqueezer 1)

def gaussianSymplecticCounterexample : Prop :=
  ∃ S : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
    (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ,
    ¬ QITFoundation.Bosonic.Gaussian.IsSymplectic S

def gaussianCovarianceWitness : Prop :=
  QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance
    (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
      (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ)

def gaussianCovarianceCounterexample : Prop :=
  ¬ QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance
    ((1 / 2 : ℝ) • (1 : Matrix (QITFoundation.Bosonic.Gaussian.ModeIdx 1)
      (QITFoundation.Bosonic.Gaussian.ModeIdx 1) ℝ))

def opticsPassiveWitness : Prop :=
  ∃ S : Matrix (Fin 1) (Fin 1) ℂ, QITFoundation.Optics.IsPassiveMat S

def opticsPassiveCounterexample : Prop :=
  ∃ S : Matrix (Fin 1) (Fin 1) ℂ, ¬ QITFoundation.Optics.IsPassiveMat S

def gaussianPassiveComplexWitness : Prop :=
  QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair
    !![(0 : ℂ), (3 / 5 : ℂ); 0, 0] !![(4 / 5 : ℂ), 0; 0, 1]

def gaussianPassiveComplexCounterexample : Prop :=
  ¬ QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair
    !![(0 : ℂ), 1; 0, 0] !![(1 : ℂ), 0; 0, 0]

def gaussianBridgeWitness : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (Q P : Observable S)
    (hccr : (2 : ℝ) ≤ |ψ.expectation (Q.icomm P)|),
    (QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState ψ Q P hccr).cov
      (Sum.inl 0) (Sum.inr 0) = 1

def gaussianBridgeCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (ψ : PureState S) (Q P : Observable S)
    (hccr : (2 : ℝ) ≤ |ψ.expectation (Q.icomm P)|),
    (QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState ψ Q P hccr).cov
      (Sum.inl 0) (Sum.inr 0) ≠ 1

def boltzmannGibbsWitness : Prop :=
  ∃ (E₀ E₁ kB T : ℝ),
    QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity E₀ E₁ kB T 0 0 = 3 / 4

def boltzmannGibbsCounterexample : Prop :=
  ∃ (E₀ E₁ kB T : ℝ),
    QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity E₀ E₁ kB T 0 0 ≠ 3 / 4

def johnsonNyquistWitness : Prop :=
  QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 2 = 4

def johnsonNyquistCounterexample : Prop :=
  QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq 1 1 2 4 ≠ 4

def ehrenfestCurrentWitness : Prop :=
  ∃ (S : QSystem.{0}) (H X : Observable S) (ψ : PureState S) (t : ℝ),
    QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent H X ψ t = 0

def ehrenfestCurrentCounterexample : Prop :=
  ∃ (S : QSystem.{0}) (H X : Observable S) (ψ : PureState S) (t : ℝ),
    QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent H X ψ t ≠ 0

def maxwellInhomogeneousWitness : Prop :=
  QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
    (fun p => p 0 * (p 1) ^ 2 / 2) (fun _ _ => 0) (fun p => -1 * p 0)
    (fun p i => if i = 0 then 1 * p 1 else 0)

def maxwellInhomogeneousCounterexample : Prop :=
  ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs 1 1
    (fun _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ _ => 0)

def maxwellLagrangianStationaryWitness : Prop :=
  QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary 1 1
    (fun p => p 0 * (p 1) ^ 2 / 2) (fun _ _ => 0) (fun p => -1 * p 0)
    (fun p i => if i = 0 then 1 * p 1 else 0)

def maxwellLagrangianStationaryCounterexample : Prop :=
  ¬ QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary 1 1
    (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ i => if i = 0 then 1 else 0)

end

end Spec

def requiredVacuityTargets : List (Name × Bool × Name × Name) :=
  [ (``AxQM.State.expectation, false,
      ``Spec.stateExpectationWitness, ``Spec.stateExpectationCounterexample),
    (``AxQM.Observable.propagator, false,
      ``Spec.propagatorWitness, ``Spec.propagatorCounterexample),
    (``AxQM.Bosonic.annOp, false,
      ``Spec.bosonicWitness, ``Spec.bosonicCounterexample),
    (``AxQM.IsChannel, true,
      ``Spec.isChannelWitness, ``Spec.isChannelCounterexample),
    (``Native.Fock.FState, false,
      ``Spec.fstateWitness, ``Spec.fstateCounterexample),
    (``Native.Fock.IsThermal, true,
      ``Spec.isThermalWitness, ``Spec.isThermalCounterexample),
    (``Native.Fock.IsBSOutput, true,
      ``Spec.isBSOutputWitness, ``Spec.isBSOutputCounterexample),
    (``Native.Fock.FiniteEnergy, true,
      ``Spec.finiteEnergyWitness, ``Spec.finiteEnergyCounterexample),
    (``AxQM.PureState.variance, false,
      ``Spec.uncertaintyVarianceWitness, ``Spec.uncertaintyVarianceCounterexample),
    (``QITFoundation.Uncertainty.covariance, false,
      ``Spec.uncertaintyCovarianceWitness, ``Spec.uncertaintyCovarianceCounterexample),
    (``QITFoundation.Lindblad.Lindbladian.semigroup, false,
      ``Spec.lindbladSemigroupWitness, ``Spec.lindbladSemigroupCounterexample),
    (``QITFoundation.Bosonic.Gaussian.IsSymplectic, true,
      ``Spec.gaussianSymplecticWitness, ``Spec.gaussianSymplecticCounterexample),
    (``QITFoundation.Bosonic.Gaussian.IsBonaFideCovariance, true,
      ``Spec.gaussianCovarianceWitness, ``Spec.gaussianCovarianceCounterexample),
    (``QITFoundation.Optics.IsPassiveMat, true,
      ``Spec.opticsPassiveWitness, ``Spec.opticsPassiveCounterexample),
    (``QITFoundation.Bosonic.Gaussian.IsPassiveComplexPair, true,
      ``Spec.gaussianPassiveComplexWitness, ``Spec.gaussianPassiveComplexCounterexample),
    (``QITFoundation.Bosonic.GaussianBridge.gaussianStateOfAxQMPureState, false,
      ``Spec.gaussianBridgeWitness, ``Spec.gaussianBridgeCounterexample),
    (``QITFoundation.Thermodynamics.Boltzmann.gibbsTwoLevelDensity, false,
      ``Spec.boltzmannGibbsWitness, ``Spec.boltzmannGibbsCounterexample),
    (``QITFoundation.Thermodynamics.Boltzmann.johnsonNyquistCurrentNoiseSq, false,
      ``Spec.johnsonNyquistWitness, ``Spec.johnsonNyquistCounterexample),
    (``QITFoundation.Electromagnetism.ChargeContinuity.ehrenfestCurrent, false,
      ``Spec.ehrenfestCurrentWitness, ``Spec.ehrenfestCurrentCounterexample),
    (``QITFoundation.Electromagnetism.Maxwell3D.MaxwellInhomogeneousEqs, true,
      ``Spec.maxwellInhomogeneousWitness, ``Spec.maxwellInhomogeneousCounterexample),
    (``QITFoundation.Electromagnetism.Maxwell3D.MaxwellLagrangianStationary, true,
      ``Spec.maxwellLagrangianStationaryWitness, ``Spec.maxwellLagrangianStationaryCounterexample) ]

def standardAxioms : NameSet :=
  .ofList [``propext, ``Classical.choice, ``Quot.sound]

def directConstDeps (ci : ConstantInfo) : Array Name :=
  let extra : Array Name := match ci with
    | .inductInfo iv => iv.ctors.toArray
    | .ctorInfo cv => #[cv.induct]
    | .recInfo rv => rv.rules.toArray.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
    | _ => #[]
  ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[] ++ extra

structure TarjanState where
  nextIdx : Nat := 0
  indices : NameMap Nat := {}
  lowlink : NameMap Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  memo : NameMap NameSet := {}

partial def nonstandardAxioms (env : Environment) (n : Name) :
    StateM TarjanState NameSet := do
  let st ← get
  if let some s := st.memo.find? n then return s
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    indices := st.indices.insert n idx
    lowlink := st.lowlink.insert n idx
    onStack := st.onStack.insert n
    stack := st.stack.push n }
  let ci? := env.find? n
  let mut acc : NameSet := match ci? with
    | some (.axiomInfo _) => if standardAxioms.contains n then {} else NameSet.empty.insert n
    | _ => {}
  let deps : Array Name := match ci? with
    | some ci => if ci matches .axiomInfo _ then #[] else directConstDeps ci
    | none => #[]
  for d in deps do
    if d == n then continue
    let stD ← get
    if let some dRes := stD.memo.find? d then
      acc := acc.append dRes
    else if stD.onStack.contains d then
      let dIdx := (stD.indices.find? d).getD idx
      let curLow := (stD.lowlink.find? n).getD idx
      if dIdx < curLow then
        modify fun s => { s with lowlink := s.lowlink.insert n dIdx }
    else
      let dRes ← nonstandardAxioms env d
      acc := acc.append dRes
      let stAfter ← get
      let dLow := (stAfter.lowlink.find? d).getD idx
      let curLow := (stAfter.lowlink.find? n).getD idx
      if dLow < curLow then
        modify fun s => { s with lowlink := s.lowlink.insert n dLow }
  let stEnd ← get
  if (stEnd.lowlink.find? n).getD idx == idx then
    let mut stk := stEnd.stack
    let mut onStk := stEnd.onStack
    let mut memo' := stEnd.memo
    while !stk.isEmpty do
      let top := stk.back!
      stk := stk.pop
      onStk := onStk.erase top
      memo' := memo'.insert top acc
      if top == n then break
    set { stEnd with stack := stk, onStack := onStk, memo := memo' }
    return acc
  else
    return acc

/-- Peel outer `∃ x, ...` quantifiers and metadata while recording binder domains. -/
partial def peelExists (e : Expr) (doms : Array Expr := #[]) : Array Expr × Expr :=
  match e with
  | .mdata _ b => peelExists b doms
  | .app (.app (.const ``Exists _) dom) (.lam _ _ b _) => peelExists b (doms.push dom)
  | _ => (doms, e)

/-- Detect propositional implication / universal quantification along assertion connectives
(`∀ _ / _ → _`, inside `Exists`, `And`, `Or`, `Not`). Rejects vacuous `∀ ρ, P ρ → ...` shapes. -/
partial def hasPropositionalImplication : Expr → Bool
  | .forallE _ _ _ _ => true
  | .mdata _ b       => hasPropositionalImplication b
  | .app (.app (.const ``Exists _) _) (.lam _ _ b _) => hasPropositionalImplication b
  | .app (.app (.const ``And _) l) r =>
      hasPropositionalImplication l || hasPropositionalImplication r
  | .app (.app (.const ``Or _) l) r =>
      hasPropositionalImplication l || hasPropositionalImplication r
  | .app (.const ``Not _) b => hasPropositionalImplication b
  | _ => false

partial def hasTrivialTrueConclusion : Expr → Bool
  | .forallE _ _ b _ => hasTrivialTrueConclusion b
  | .lam _ _ b _     => hasTrivialTrueConclusion b
  | .mdata _ b       => hasTrivialTrueConclusion b
  | e                =>
      e.isConstOf ``True ||
      (e.isAppOfArity ``Exists 2 && hasTrivialTrueConclusion e.appArg!)

partial def hasFalsePremise : Expr → Bool
  | .forallE _ t b _ => t.isConstOf ``False || hasFalsePremise b
  | .mdata _ b       => hasFalsePremise b
  | _                => false

/-- Peel outer `∃ x, ...` binders in `MetaM`, recording all binder `FVarId`s,
the subset of `FVarId`s whose binder domain mentions `target` (`targetFVars`),
and whether every opened binder appears somewhere in its instantiated body. -/
partial def withPeelExistsMeta (target : Name) (e : Expr)
    (allFVars : Array FVarId := #[]) (targetFVars : Array FVarId := #[])
    (allUsed : Bool := true)
    (k : Array FVarId → Array FVarId → Bool → Expr → MetaM Bool) : MetaM Bool := do
  let e' := e.consumeMData
  match e' with
  | .app (.app (.const ``Exists _) dom) (.lam n _ b bi) =>
      Meta.withLocalDecl n bi dom fun x => do
        let fv := x.fvarId!
        let bInst := b.instantiate1 x
        let usedHere := bInst.containsFVar fv
        let targetFVars' :=
          if dom.getUsedConstants.contains target then targetFVars.push fv else targetFVars
        withPeelExistsMeta target bInst (allFVars.push fv) targetFVars'
          (allUsed && usedHere) k
  | _ => k allFVars targetFVars allUsed e'

private def isTargetGroundedSideM (target : Name) (targetFVars : Array FVarId)
    (lhs rhs : Expr) : Bool :=
  lhs.getUsedConstants.contains target || rhs.getUsedConstants.contains target ||
    targetFVars.any (fun fv => lhs.containsFVar fv || rhs.containsFVar fv)

private def isPropCarrier (carrier : Expr) : MetaM Bool := do
  let wh ← Meta.whnf carrier
  return (wh matches .sort .zero)

private def isAtomicTargetEqM (target : Name) (targetFVars : Array FVarId)
    (e : Expr) : MetaM Bool := do
  let body := e.consumeMData
  if body.isAppOfArity ``Eq 3 then
    let args := body.getAppArgs
    if ← isPropCarrier args[0]! then
      return false
    let lhs := args[1]!
    let rhs := args[2]!
    if ← Meta.withDefault (Meta.isDefEq lhs rhs) then
      return false
    return isTargetGroundedSideM target targetFVars lhs rhs
  else
    return false

private def isAtomicNonTrivialNeM (e : Expr) : MetaM Bool := do
  let body := e.consumeMData
  if body.isAppOfArity ``Ne 3 then
    let args := body.getAppArgs
    if ← isPropCarrier args[0]! then
      return false
    return !(← Meta.withDefault (Meta.isDefEq args[1]! args[2]!))
  else
    return false

/-- Strict `MetaM` witness conclusion gate:
- Every `∃` binder must be used in its body.
- For `isPredTarget = true`: after peeling `∃` binders, conclusion MUST directly be headed by `target`.
- For `isPredTarget = false`: conclusion MUST be non-`Prop` atomic non-defeq `Eq` (or `Ne ∧ Eq`)
  grounded in `target` (either via constant `target` in operands or via a specific `targetFVar`
  whose binder domain referenced `target`). -/
def isStrictWitnessM (target : Name) (isPredTarget : Bool) (e : Expr) : MetaM Bool :=
  withPeelExistsMeta target e #[] #[] true fun _ targetFVars allUsed rawBody => do
    unless allUsed do return false
    let body := rawBody.consumeMData
    if isPredTarget then
      return body.getAppFn.isConstOf target
    else
      if ← isAtomicTargetEqM target targetFVars body then
        return true
      if body.isAppOfArity ``And 2 then
        let args := body.getAppArgs
        let l := args[0]!
        let r := args[1]!
        if (← isAtomicNonTrivialNeM l) && (← isAtomicTargetEqM target targetFVars r) then
          return true
        if (← isAtomicTargetEqM target targetFVars l) && (← isAtomicNonTrivialNeM r) then
          return true
      return false

/-- Strict `MetaM` counterexample gate:
- Every `∃` binder must be used in its body.
- For `isPredTarget = true`: conclusion MUST be `Not inner` where `inner` is headed by `target`.
- For `isPredTarget = false`: conclusion MUST be either:
  (a) `Ne α lhs rhs` (non-`Prop`, non-defeq, grounded via `target` or specific `targetFVars`), or
  (b) `Not (∃ ..., lhs = rhs)` with NO outer `∃` binders, non-empty inner `∃` binders where EVERY
      inner binder domain references `target` (`innerTargetFVars.size == innerAllFVars.size`) and is
      used, and atomic non-`Prop` non-defeq grounded `Eq`. -/
def isStrictCounterexampleM (target : Name) (isPredTarget : Bool) (e : Expr) : MetaM Bool :=
  withPeelExistsMeta target e #[] #[] true fun outerFVars targetFVars allUsed rawBody => do
    unless allUsed do return false
    let body := rawBody.consumeMData
    if isPredTarget then
      return body.isAppOfArity ``Not 1 && body.appArg!.consumeMData.getAppFn.isConstOf target
    else if body.isAppOfArity ``Ne 3 then
      let args := body.getAppArgs
      if ← isPropCarrier args[0]! then
        return false
      let lhs := args[1]!
      let rhs := args[2]!
      if ← Meta.withDefault (Meta.isDefEq lhs rhs) then
        return false
      return isTargetGroundedSideM target targetFVars lhs rhs
    else if body.isAppOfArity ``Not 1 then
      unless outerFVars.isEmpty do
        return false
      withPeelExistsMeta target body.appArg! #[] #[] true fun innerFVars innerTargetFVars innerUsed innerRaw => do
        unless !innerFVars.isEmpty && innerUsed && innerTargetFVars.size == innerFVars.size do
          return false
        isAtomicTargetEqM target innerTargetFVars innerRaw
    else
      return false

def verifyVacuityRegistry (rawEnv : Environment) (pairs : List VacuityPair) : MetaM Unit := do
  let env := rawEnv.setExporting false
  withEnv env do
    let mut tarjanSt : TarjanState := {}
    let mut failures : Array String := #[]
    let mut seenPairs : NameMap VacuityPair := {}
    if pairs.isEmpty then
      failures := failures.push "vacuity registry is empty"
    for pair in pairs do
      if seenPairs.contains pair.target then
        failures := failures.push s!"duplicate target in vacuity registry: {pair.target}"
      seenPairs := seenPairs.insert pair.target pair
      if !(env.contains pair.target) then
        failures := failures.push s!"target symbol missing from Environment: {pair.target}"
      if pair.witness == pair.counterexample then
        failures := failures.push
          s!"{pair.target}: witness and counterexample must be distinct declarations ({pair.witness})"
      if let (some ciW, some ciC) := (env.find? pair.witness, env.find? pair.counterexample) then
        if ciW.type == ciC.type then
          failures := failures.push
            s!"{pair.target}: witness {pair.witness} and counterexample {pair.counterexample} have identical types"
      for (label, thmName, requireNeg) in
          [("witness", pair.witness, false), ("counterexample", pair.counterexample, true)] do
        match env.find? thmName with
        | none =>
            failures := failures.push s!"{pair.target}: missing {label} theorem {thmName}"
        | some ci =>
            if !(ci matches .thmInfo _) then
              failures := failures.push s!"{pair.target}: {label} {thmName} is not a theorem"
            let (axs, tarjanSt') := (nonstandardAxioms env thmName).run tarjanSt
            tarjanSt := tarjanSt'
            unless axs.isEmpty do
              failures := failures.push
                s!"{pair.target}: {label} {thmName} depends on non-standard axioms {axs.toList}"
            if hasTrivialTrueConclusion ci.type then
              failures := failures.push
                s!"{pair.target}: {label} {thmName} has trivial `True` conclusion"
            if hasFalsePremise ci.type then
              failures := failures.push
                s!"{pair.target}: {label} {thmName} has contradictory `False` premise"
            let usedInType := ci.type.getUsedConstants
            unless usedInType.contains pair.target do
              failures := failures.push
                s!"{pair.target}: {label} {thmName} statement does not reference target {pair.target}"
            if hasPropositionalImplication ci.type then
              failures := failures.push
                s!"{pair.target}: {label} {thmName} contains vacuous/unwitnessed implication (`∀`/`→`) on assertion spine"
            if requireNeg then
              unless ← isStrictCounterexampleM pair.target pair.isPredicateTarget ci.type do
                failures := failures.push
                  s!"{pair.target}: counterexample {thmName} lacks strict grounded falsification conclusion"
            else
              let (_, stripped) := peelExists ci.type
              let fn := stripped.consumeMData.getAppFn
              if fn.isConstOf ``Not || fn.isConstOf ``Ne || fn.isConstOf ``False then
                failures := failures.push
                  s!"{pair.target}: witness {thmName} has negated/falsification conclusion"
              unless ← isStrictWitnessM pair.target pair.isPredicateTarget ci.type do
                failures := failures.push
                  s!"{pair.target}: witness {thmName} does not satisfy strict witness shape"
    for (reqTarget, reqIsPred, expWName, expCName) in requiredVacuityTargets do
      match seenPairs.find? reqTarget with
      | none =>
          failures := failures.push s!"required vacuity target missing from registry: {reqTarget}"
      | some pair =>
          if pair.isPredicateTarget != reqIsPred then
            failures := failures.push
              s!"required vacuity target {reqTarget} has wrong isPredicateTarget={pair.isPredicateTarget} (expected {reqIsPred})"
          match env.find? expWName, env.find? pair.witness with
          | some (.defnInfo specW), some ciW =>
              unless ← Meta.withTransparency .instances (Meta.isDefEq ciW.type specW.value) do
                failures := failures.push
                  s!"required vacuity target {reqTarget}: witness {pair.witness} statement does not match pinned specification {expWName}"
          | none, _ =>
              failures := failures.push
                s!"required vacuity target {reqTarget}: missing pinned witness specification {expWName}"
          | some _, _ =>
              failures := failures.push
                s!"required vacuity target {reqTarget}: pinned witness specification {expWName} is not a def"
          match env.find? expCName, env.find? pair.counterexample with
          | some (.defnInfo specC), some ciC =>
              unless ← Meta.withTransparency .instances (Meta.isDefEq ciC.type specC.value) do
                failures := failures.push
                  s!"required vacuity target {reqTarget}: counterexample {pair.counterexample} statement does not match pinned specification {expCName}"
          | none, _ =>
              failures := failures.push
                s!"required vacuity target {reqTarget}: missing pinned counterexample specification {expCName}"
          | some _, _ =>
              failures := failures.push
                s!"required vacuity target {reqTarget}: pinned counterexample specification {expCName} is not a def"
    if failures.isEmpty then
      IO.println s!"vacuity audit: OK, {pairs.length} witness/counterexample pairs verified sorry-free & non-vacuous"
    else
      for f in failures do
        IO.eprintln s!"vacuity audit: {f}"
      throwError s!"vacuity audit FAILED: {failures.size} violation(s)"

end QITFoundationVacuityGate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  QITFoundationVacuityGate.verifyVacuityRegistry (← getEnv) QITFoundationVacuityGate.vacuityRegistry
