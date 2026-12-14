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

Also validates every registered witness/counterexample pair in the elaborated `Environment` for
axiom cleanliness (no `sorryAx`, no `ofReduceBool`, no custom axioms), genuine predicate reference,
non-vacuous conclusion/premise shape, and explicit negation in every counterexample.

Run with `lake env lean scripts/VacuityAudit.lean`.
-/

namespace QITFoundationVacuity

open AxQM Native.Fock ContinuousLinearMap
open scoped InnerProductSpace BigOperators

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
      ``QITFoundationVacuity.finiteEnergy_counterexample⟩ ]

namespace Spec

open AxQM Native.Fock ContinuousLinearMap
open scoped InnerProductSpace BigOperators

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
      ``Spec.finiteEnergyWitness, ``Spec.finiteEnergyCounterexample) ]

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
