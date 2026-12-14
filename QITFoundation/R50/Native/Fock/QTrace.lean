/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer F: positive trace via diagonal sums, compact eigenbases, entropy operator, finite-energy entropy bounds.
Closely adapted from openai/math `OAI.Analysis.QuantumTrace.Basic` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb); see NOTICE. -/
import Mathlib

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory

namespace QuantumTrace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι κ : Type*}

def diagonalTrace (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (inner ℂ (b i) (T (b i))).re

omit [CompleteSpace E] in
theorem basis_hasSum_norm_sq (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert! h using 1
  · ext i
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm x (b i), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

omit [CompleteSpace E] in
theorem basis_tsum_enorm_sq (b : HilbertBasis ι ℂ E) (x : E) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (basis_hasSum_norm_sq b x).summable,
    (basis_hasSum_norm_sq b x).tsum_eq]

theorem sqrt_inner_eq {T : E →L[ℂ] E} (hT : T.IsPositive) (x : E) :
    (inner ℂ x (T x)).re = ‖CFC.sqrt T x‖ ^ 2 := by
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hs : (CFC.sqrt T).IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have he : CFC.sqrt T (CFC.sqrt T x) = T x := by
    simpa [pow_two] using congrArg (fun A : E →L[ℂ] E => A x) (CFC.sq_sqrt T hn)
  have hr : inner ℂ x (CFC.sqrt T (CFC.sqrt T x)) =
      inner ℂ (CFC.sqrt T x) (CFC.sqrt T x) := by
    exact (hs x (CFC.sqrt T x)).symm
  rw [← he, hr]
  simp [← Complex.ofReal_pow]

theorem diagonalTrace_eq_sqrt (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) :
    diagonalTrace b T = ∑' i, ENNReal.ofReal (‖CFC.sqrt T (b i)‖ ^ 2) := by
  simp only [diagonalTrace, sqrt_inner_eq hT]

omit [CompleteSpace E] in
theorem sum_norm_sq_basis_independent (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E) (hT : T.IsSymmetric) :
    (∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)) =
      ∑' j, ENNReal.ofReal (‖T (c j)‖ ^ 2) := by
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) := by
      simp only [basis_tsum_enorm_sq]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (c j) (T (b i))‖ ^ 2) := tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (T (c j))‖ ^ 2) := by
      congr 1; ext j
      congr 1; ext i
      have he : inner ℂ (c j) (T (b i)) = inner ℂ (T (c j)) (b i) :=
        (hT (c j) (b i)).symm
      rw [he, norm_inner_symm]
    _ = _ := by simp only [basis_tsum_enorm_sq]

theorem diagonalTrace_basis_independent (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ E) {T : E →L[ℂ] E} (hT : T.IsPositive) :
    diagonalTrace b T = diagonalTrace c T := by
  rw [diagonalTrace_eq_sqrt b hT, diagonalTrace_eq_sqrt c hT]
  apply sum_norm_sq_basis_independent
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem quadratic_le_trace_mul_norm_sq (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) (x : E) :
    (inner ℂ x (T x)).re ≤ τ * ‖x‖ ^ 2 := by
  let S := CFC.sqrt T
  have hs : S.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric
  have ht' : HasSum (fun i => ‖S (b i)‖ ^ 2) τ := by
    simpa only [sqrt_inner_eq hT] using ht
  rw [sqrt_inner_eq hT, ← (basis_hasSum_norm_sq b (S x)).tsum_eq,
    ← ht'.tsum_eq, ← tsum_mul_right]
  apply Summable.tsum_le_tsum
  · intro i
    have he : inner ℂ (b i) (S x) = inner ℂ (S (b i)) x := (hs (b i) x).symm
    rw [he]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (S (b i)) x) 2
  · exact (basis_hasSum_norm_sq b (S x)).summable
  · exact ht'.summable.mul_right _

theorem operator_le_trace_smul_id (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    T ≤ (τ : ℂ) • ContinuousLinearMap.id ℂ E := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨?_, ?_⟩
  · exact (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.id).sub hT.isSymmetric
  · intro x
    change 0 ≤ (inner ℂ (((τ : ℂ) • ContinuousLinearMap.id ℂ E - T) x) x).re
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
      hT.inner_left_eq_inner_right x x]
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
      sub_nonneg.mpr (quadratic_le_trace_mul_norm_sq b hT ht x)

theorem norm_le_trace (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) : ‖T‖ ≤ τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => hT.re_inner_nonneg_right (b i))
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (operator_le_trace_smul_id b hT ht) (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  apply h.trans
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn ContinuousLinearMap.norm_id_le

end

section
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type*}

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_apply_sq_le_basis_sum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) (x : E) :
    ‖T x‖ ^ 2 ≤ τ * ‖x‖ ^ 2 := by
  have hlim := ((T.hasSum (b.hasSum_repr x)).norm).pow 2
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro s
  simp only [map_smul]
  calc
    ‖∑ i ∈ s, b.repr x i • T (b i)‖ ^ 2 ≤
        (∑ i ∈ s, ‖b.repr x i‖ * ‖T (b i)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul] using norm_sum_le s (fun i => b.repr x i • T (b i))
    _ ≤ (∑ i ∈ s, ‖b.repr x i‖ ^ 2) * (∑ i ∈ s, ‖T (b i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ ‖x‖ ^ 2 * τ := by
      apply mul_le_mul
      · simpa only [b.repr_apply_apply] using b.orthonormal.sum_inner_products_le x (s := s)
      · simpa only [ht.tsum_eq] using ht.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · exact sq_nonneg _
    _ = _ := mul_comm _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_le_sqrt_basis_sum (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) :
    ‖T‖ ≤ Real.sqrt τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => sq_nonneg _)
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt hn]
  exact norm_apply_sq_le_basis_sum b T ht x

end

section
open Filter ContinuousLinearMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type*}

def basisApprox (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F) (s : Finset ι) : E →L[ℂ] F :=
  ∑ i ∈ s, rankOne ℂ (T (b i)) (b i)

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_apply_basis (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) (j : ι) [Decidable (j ∈ s)] : basisApprox b T s (b j) = if j ∈ s then T (b j) else 0 := by
  classical
  simp only [basisApprox, sum_apply, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  simp

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_isCompactOperator (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (s : Finset ι) : IsCompactOperator (basisApprox b T s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [basisApprox] using (isCompactOperator_zero : IsCompactOperator (0 : E →L[ℂ] F))
  | @insert j s hj hs =>
    rw [basisApprox, Finset.sum_insert hj]
    apply IsCompactOperator.add _ hs
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng (toSpanSingleton ℂ (T (b j)))).comp_clm (innerSL ℂ (b j))

omit [CompleteSpace E] [CompleteSpace F] in
theorem basisApprox_norm_sub_le (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    {τ : ℝ} (ht : HasSum (fun i => ‖T (b i)‖ ^ 2) τ) (s : Finset ι) :
    ‖T - basisApprox b T s‖ ≤ Real.sqrt (τ - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
  classical
  apply norm_le_sqrt_basis_sum b
  have hfin : HasSum (fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
    have hh := (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (f := fun i => if i ∈ s then ‖T (b i)‖ ^ 2 else 0)
      (s := s) (by intro i hi; simp [hi]))
    simpa using hh
  convert! ht.sub hfin using 1
  ext i
  simp only [sub_apply, basisApprox_apply_basis]
  split_ifs <;> simp

omit [CompleteSpace E] in
theorem compact_of_summable_basis_norm_sq (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] F)
    (ht : Summable (fun i => ‖T (b i)‖ ^ 2)) : IsCompactOperator T := by
  have hlim : Tendsto (fun s : Finset ι => basisApprox b T s) atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun s : Finset ι =>
        Real.sqrt ((∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)) atTop (𝓝 0) := by
      convert! Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ht.hasSum) using 1
      simp
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ hzero
    intro s
    rw [norm_sub_rev]
    exact basisApprox_norm_sub_le b T ht.hasSum s
  exact isCompactOperator_of_tendsto hlim
    (Eventually.of_forall (fun s => basisApprox_isCompactOperator b T s))

end

section
open ContinuousLinearMap Module.End Submodule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem compact_of_positive_finite_trace (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive)
    (ht : Summable (fun i => (inner ℂ (b i) (T (b i))).re)) : IsCompactOperator T := by
  have hs : IsCompactOperator (CFC.sqrt T : E →L[ℂ] E) := compact_of_summable_basis_norm_sq b _
    (by simpa only [sqrt_inner_eq hT] using ht)
  have he : (CFC.sqrt T) ∘L CFC.sqrt T = T := by
    simpa only [pow_two, ContinuousLinearMap.mul_def] using CFC.sq_sqrt T
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  rw [← he]
  exact hs.comp_clm _

theorem exists_eigenbasis {T : E →L[ℂ] E} (hc : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (J : Type u) (b : HilbertBasis J ℂ E) (e : J → ℂ),
      ∀ j, T (b j) = e j • b j := by
  classical
  let S (μ : ℂ) := eigenspace T.toLinearMap μ
  let α (μ : ℂ) := Classical.choose (exists_hilbertBasis ℂ (S μ))
  let b (μ : ℂ) : HilbertBasis (α μ) ℂ (S μ) :=
    Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ (S μ)))
  let v : (Σ μ, α μ) → E := fun a => (b a.1 a.2 : E)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (b μ).orthonormal)
  have hsp : (span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hzero (μ : ℂ) (y : S μ) : inner ℂ x (y : E) = 0 := by
      have hi (i : α μ) : inner ℂ x ((b μ i : S μ) : E) = 0 := by
        exact (mem_orthogonal' _ _).mp hx _ (subset_span ⟨⟨μ, i⟩, rfl⟩)
      have hh := ((innerSL ℂ x).comp (S μ).subtypeL).hasSum ((b μ).hasSum_repr y)
      simpa [ContinuousLinearMap.comp_apply, hi] using hh.tsum_eq.symm
    have hx' : x ∈ (⨆ μ, eigenspace T.toLinearMap μ)ᗮ := by
      rw [← iInf_orthogonal]
      apply (mem_iInf _).mpr
      intro μ
      rw [mem_orthogonal']
      intro y hy
      exact hzero μ ⟨y, hy⟩
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hx'
  refine ⟨Σ μ, α μ, HilbertBasis.mkOfOrthogonalEqBot hv hsp, Sigma.fst, ?_⟩
  intro j
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (b j.1 j.2).property

end

section
open ContinuousLinearMap Module.End
open scoped ContinuousFunctionalCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem cfc_apply_eigenvector {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x : E} {μ : ℂ} (he : T x = μ • x) (f : ℂ → ℂ)
    (hf : ContinuousOn f (spectrum ℂ T)) : cfc f T x = f μ • x := by
  by_cases hx : x = 0
  · simp [hx]
  have hev : HasEigenvalue T.toLinearMap μ :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr he, hx⟩
  have hm : μ ∈ spectrum ℂ T := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact hev.mem_spectrum
  have hr := hs.conj_eigenvalue_eq_self hev
  have allf (g : C(spectrum ℂ T, ℂ)) :
      cfcHom hs.isSelfAdjoint.isStarNormal g x = g ⟨μ, hm⟩ • x := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change cfcHom hs.isSelfAdjoint.isStarNormal (algebraMap ℂ C(spectrum ℂ T, ℂ) r) x = r • x
      rw [AlgHomClass.commutes]
      rfl
    | id => simpa only [cfcHom_id, ContinuousMap.restrict_apply, ContinuousMap.id_apply] using he
    | star_id =>
      rw [map_star, cfcHom_id, hs.isSelfAdjoint.star_eq]
      simpa [hr] using he
    | add g h hg hh => simp [map_add, hg, hh, add_smul]
    | mul g h hg hh =>
      simp only [map_mul, mul_apply_eq_comp, hh, map_smul, hg,
        ContinuousMap.mul_apply, mul_smul]
      exact smul_comm _ _ _
    | frequently g hg =>
      have hc : IsClosed {g : C(spectrum ℂ T, ℂ) |
          cfcHom hs.isSelfAdjoint.isStarNormal g x = g ⟨μ, hm⟩ • x} :=
        isClosed_eq ((cfcHom_continuous _).clm_apply continuous_const)
          ((continuous_eval_const _).smul continuous_const)
      exact hc.closure_eq.le hg.mem_closure
  rw [cfc_apply f T hs.isSelfAdjoint.isStarNormal hf]
  exact allf ⟨_, hf.domRestrict⟩

def entropyOperator (T : E →L[ℂ] E) : E →L[ℂ] E := cfc Real.negMulLog T

theorem entropyOperator_eq_complex {T : E →L[ℂ] E} (hs : T.IsSymmetric) :
    entropyOperator T = cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T := by
  rw [entropyOperator, cfc_real_eq_complex Real.negMulLog hs.isSelfAdjoint]
  congr 1
  funext z
  simp [Real.negMulLog_def]

theorem entropyOperator_positive {T : E →L[ℂ] E} (hp : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    (entropyOperator T).IsPositive := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    have : entropyOperator T = 0 := Subsingleton.elim _ _
    rw [this]
    exact isPositive_zero
  | inr h =>
    apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    exact cfc_nonneg (fun x hx => Real.negMulLog_nonneg
    (spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp) hx)
    ((Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans hn)))

end

section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι κ : Type*}

theorem hasSum_trace_basis (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    HasSum (fun i => (inner ℂ (c i) (T (c i))).re) τ := by
  have hnB (i : ι) : 0 ≤ (inner ℂ (b i) (T (b i))).re := hp.re_inner_nonneg_right _
  have hnC (i : κ) : 0 ≤ (inner ℂ (c i) (T (c i))).re := hp.re_inner_nonneg_right _
  have hb : diagonalTrace b T = ENNReal.ofReal τ := by
    rw [diagonalTrace, ← ENNReal.ofReal_tsum_of_nonneg hnB ht.summable, ht.tsum_eq]
  have hc : diagonalTrace c T = ENNReal.ofReal τ :=
    (diagonalTrace_basis_independent b c hp).symm.trans hb
  have hn : τ ≥ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Filter.Eventually.of_forall (fun s => Finset.sum_nonneg (fun i _ => hp.re_inner_nonneg_right (b i))))
  have hfin : (∑' i, ENNReal.ofReal (inner ℂ (c i) (T (c i))).re) ≠ ⊤ := by
    rw [← diagonalTrace, hc]
    exact ENNReal.ofReal_ne_top
  have hh := ENNReal.hasSum_toReal hfin
  simp only [ENNReal.toReal_ofReal (hnC _)] at hh
  have he : (∑' i, (inner ℂ (c i) (T (c i))).re) = τ := by
    rw [← ENNReal.toReal_ofReal hn, ← hc, diagonalTrace, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hnC _)]
  exact he ▸ hh

theorem exists_positive_eigenbasis (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    ∃ (J : Type u) (c : HilbertBasis J ℂ E) (p : J → ℝ),
      (∀ j, 0 ≤ p j) ∧ HasSum p τ ∧ ∀ j, T (c j) = (p j : ℂ) • c j := by
  obtain ⟨J, c, e, he⟩ := exists_eigenbasis
    (compact_of_positive_finite_trace b hp ht.summable) hp.isSymmetric
  have hie (j : J) : inner ℂ (c j) (T (c j)) = e j := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, c.orthonormal.norm_eq_one]
    simp
  have her (j : J) : (e j).re ≥ 0 := by
    rw [← hie]
    exact hp.re_inner_nonneg_right _
  have hec (j : J) : (e j).re = e j := by
    have hr := hp.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he j), c.orthonormal.ne_zero j⟩)
    apply Complex.ext
    · rfl
    · have := congrArg Complex.im hr
      simp only [Complex.conj_im] at this
      simpa using (show (0 : ℝ) = (e j).im by linarith)
  refine ⟨J, c, fun j => (e j).re, her, ?_, ?_⟩
  · simpa only [hie] using hasSum_trace_basis b c hp ht
  · intro j
    rw [hec, he]

omit [CompleteSpace E] in

theorem hasSum_quadratic_eigenbasis (b : HilbertBasis ι ℂ E) (T : E →L[ℂ] E)
    (p : ι → ℝ) (he : ∀ j, T (b j) = (p j : ℂ) • b j) (x : E) :
    HasSum (fun j => p j * ‖inner ℂ (b j) x‖ ^ 2) (inner ℂ x (T x)).re := by
  have hh := ((T.hasSum (b.hasSum_repr x)).mapL (innerSL ℂ x)).mapL Complex.reCLM
  convert! hh using 1
  ext j
  simp only [Complex.reCLM_apply, innerSL_apply_apply, b.repr_apply_apply,
    ContinuousLinearMap.map_smul, he, smul_eq_mul]
  rw [← inner_conj_symm x (b j)]
  have hn := Complex.mul_conj (inner ℂ (b j) x)
  rw [← mul_assoc, mul_right_comm, hn]
  simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_pow, mul_comm]

end

section

variable {ι : Type*}

theorem entropy_jensen_hasSum {p w : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i, 0 ≤ w i) (hw1 : HasSum w 1) {a s : ℝ}
    (ha : HasSum (fun i => w i * p i) a)
    (hs : HasSum (fun i => w i * Real.negMulLog (p i)) s) :
    s ≤ Real.negMulLog a := by
  apply le_of_tendsto_of_tendsto hs (Real.continuous_negMulLog.tendsto a |>.comp ha)
  apply Filter.Eventually.of_forall
  intro t
  have ht : ∑ i ∈ t, w i ≤ 1 := by
    rw [← hw1.tsum_eq]
    exact hw1.summable.sum_le_tsum t (fun i _ => hw i)
  have hf := Real.concaveOn_negMulLog.map_add_sum_le
    (t := t) (w := w) (p := p) (v := 1 - ∑ i ∈ t, w i) (q := 0)
    (fun i _ => hw i) (by ring) (fun i _ => hp i) (sub_nonneg.mpr ht) (by simp)
  simpa [Function.comp_def] using hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem entropyOperator_apply_eigenvector {T : E →L[ℂ] E} (hs : T.IsSymmetric)
    {x : E} {p : ℝ} (he : T x = (p : ℂ) • x) :
    entropyOperator T x = (Real.negMulLog p : ℂ) • x := by
  rw [entropyOperator_eq_complex hs]
  have hf : Continuous (fun z : ℂ => (Real.negMulLog z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_negMulLog.comp Complex.continuous_re)
  simpa [Real.negMulLog_def] using cfc_apply_eigenvector hs he _ hf.continuousOn

theorem entropyOperator_quadratic_le (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ)
    (x : E) (hx : ‖x‖ = 1) :
    (inner ℂ x (entropyOperator T x)).re ≤ Real.negMulLog (inner ℂ x (T x)).re := by
  obtain ⟨J, c, p, hpn, _, he⟩ := exists_positive_eigenbasis b hp ht
  apply entropy_jensen_hasSum hpn (fun j => sq_nonneg ‖inner ℂ (c j) x‖)
  · simpa only [hx, one_pow] using basis_hasSum_norm_sq c x
  · simpa only [mul_comm] using hasSum_quadratic_eigenbasis c T p he x
  · simpa only [mul_comm] using hasSum_quadratic_eigenbasis c (entropyOperator T)
      (fun j => Real.negMulLog (p j)) (fun j => entropyOperator_apply_eigenvector hp.isSymmetric (he j)) x

end

section

theorem negMulLog_le_crossEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ q - p + p * (-Real.log q) := by
  by_cases hz : p = 0
  · simp [hz, le_of_lt hq]
  have h := mul_le_mul_of_nonneg_left
    (Real.negMulLog_le_one_sub_self (div_nonneg hp hq.le)) hq.le
  change q * (-(p / q) * Real.log (p / q)) ≤ q * (1 - p / q) at h
  rw [Real.log_div hz hq.ne'] at h
  have hl : q * (-(p / q) * (Real.log p - Real.log q)) =
      -p * Real.log p + p * Real.log q := by field_simp; ring
  have hr : q * (1 - p / q) = q - p := by field_simp
  rw [hl, hr] at h
  dsimp [Real.negMulLog]
  linarith

theorem entropy_summable_and_le_crossEntropy {ι : Type*} (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : HasSum p 1) (hq1 : HasSum q 1)
    (hcross : Summable (fun i => p i * (-Real.log (q i)))) :
    Summable (fun i => Real.negMulLog (p i)) ∧
      (∑' i, Real.negMulLog (p i)) ≤ ∑' i, p i * (-Real.log (q i)) := by
  have hp_le (i : ι) : p i ≤ 1 := by
    simpa only [hp1.tsum_eq] using hp1.summable.le_tsum i (fun j _ => hp j)
  have he0 (i : ι) : 0 ≤ Real.negMulLog (p i) := Real.negMulLog_nonneg (hp i) (hp_le i)
  have hle (i : ι) := negMulLog_le_crossEntropy (hp i) (hq i)
  have hsum := (hq1.summable.sub hp1.summable).add hcross
  have he : Summable (fun i => Real.negMulLog (p i)) :=
    Summable.of_nonneg_of_le he0 hle hsum
  refine ⟨he, ?_⟩
  have hh := he.tsum_le_tsum hle hsum
  rw [(hq1.summable.sub hp1.summable).tsum_add hcross,
    hq1.summable.tsum_sub hp1.summable, hp1.tsum_eq, hq1.tsum_eq] at hh
  simpa only [sub_self, zero_add] using hh

theorem tsum_finite_product (n : ℕ) (w : ℕ → ℝ≥0∞) :
    (∑' k : Fin n → ℕ, ∏ j, w (k j)) = (∑' m, w m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod' ]
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ']

def thermalWeight (n : ℕ) (r : ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ j, ((r + 1)⁻¹ * (r / (r + 1)) ^ (k j))

theorem thermalWeight_pos (n : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin n → ℕ) :
    0 < thermalWeight n r k := by
  apply Finset.prod_pos
  intro j _
  positivity

theorem hasSum_thermalWeight (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasSum (thermalWeight n r) 1 := by
  have hr1 : 0 < r + 1 := by linarith
  have hz : r / (r + 1) < 1 := (div_lt_one hr1).mpr (by linarith)
  have hw : HasSum (fun m : ℕ => (r + 1)⁻¹ * (r / (r + 1)) ^ m) 1 := by
    convert! (hasSum_geometric_of_lt_one (div_nonneg hr.le hr1.le) hz).mul_left (r + 1)⁻¹ using 1
    field_simp
    ring
  have he : (∑' m : ℕ, ENNReal.ofReal ((r + 1)⁻¹ * (r / (r + 1)) ^ m)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hw.summable, hw.tsum_eq]
    simp
  have ht : (∑' k : Fin n → ℕ, ENNReal.ofReal (thermalWeight n r k)) = 1 := by
    calc
      _ = ∑' k : Fin n → ℕ, ∏ j, ENNReal.ofReal ((r + 1)⁻¹ * (r / (r + 1)) ^ k j) := by
        congr 1; ext k
        exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)
      _ = 1 := by rw [tsum_finite_product n (fun m => ENNReal.ofReal ((r + 1)⁻¹ * (r / (r + 1)) ^ m)), he, one_pow]
  have hf : (∑' k : Fin n → ℕ, ENNReal.ofReal (thermalWeight n r k)) ≠ ⊤ := by
    rw [ht]; exact ENNReal.one_ne_top
  have hs := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ht] at hs
  simpa only [ENNReal.toReal_ofReal (thermalWeight_pos n hr _).le, ENNReal.toReal_one] using hs

theorem log_thermalWeight (n : ℕ) {r : ℝ} (hr : 0 < r) (k : Fin n → ℕ) :
    -Real.log (thermalWeight n r k) =
      n * Real.log (r + 1) + (∑ j, (k j : ℝ)) * Real.log ((r + 1) / r) := by
  have hr1 : 0 < r + 1 := by linarith
  rw [thermalWeight, Real.log_prod (fun _ _ => by positivity)]
  simp only [Real.log_mul (inv_ne_zero hr1.ne') (pow_ne_zero _ (div_ne_zero hr.ne' hr1.ne')),
    Real.log_inv, Real.log_pow, Real.log_div hr.ne' hr1.ne',
    Real.log_div hr1.ne' hr.ne', Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul]
  ring

theorem summable_thermal_crossEntropy {n : ℕ} {p : (Fin n → ℕ) → ℝ}
    (hp : Summable p) (hE : Summable (fun k => (∑ j, (k j : ℝ)) * p k))
    {r : ℝ} (hr : 0 < r) :
    Summable (fun k => p k * (-Real.log (thermalWeight n r k))) := by
  have hh := (hp.mul_right (n * Real.log (r + 1))).add
    (hE.mul_right (Real.log ((r + 1) / r)))
  convert! hh using 1
  ext k
  rw [log_thermalWeight n hr k]
  ring

theorem tsum_thermal_crossEntropy {n : ℕ} {p : (Fin n → ℕ) → ℝ}
    (hp : HasSum p 1) (hE : Summable (fun k => (∑ j, (k j : ℝ)) * p k))
    {r : ℝ} (hr : 0 < r) :
    (∑' k, p k * (-Real.log (thermalWeight n r k))) =
      n * Real.log (r + 1) + (∑' k, (∑ j, (k j : ℝ)) * p k) * Real.log ((r + 1) / r) := by
  have he (k : Fin n → ℕ) : p k * (-Real.log (thermalWeight n r k)) =
      p k * (n * Real.log (r + 1)) + ((∑ j, (k j : ℝ)) * p k) * Real.log ((r + 1) / r) := by
    rw [log_thermalWeight n hr k]; ring
  simp only [he]
  rw [(hp.summable.mul_right _).tsum_add (hE.mul_right _), tsum_mul_right,
    tsum_mul_right, hp.tsum_eq, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem entropy_summable_finite_energy {n : ℕ} (b : HilbertBasis (Fin n → ℕ) ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1)
    (hE : Summable (fun k => (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re)) :
    Summable (fun k => (inner ℂ (b k) (entropyOperator T (b k))).re) := by
  have hc := (entropy_summable_and_le_crossEntropy
    (fun k => (inner ℂ (b k) (T (b k))).re) (thermalWeight n 1)
    (fun k => hp.re_inner_nonneg_right (b k)) (thermalWeight_pos n zero_lt_one)
    ht (hasSum_thermalWeight n zero_lt_one)
    (summable_thermal_crossEntropy ht.summable hE zero_lt_one)).1
  have hn : ‖T‖ ≤ 1 := by
    exact norm_le_trace b hp ht
  exact Summable.of_nonneg_of_le
    (fun k => (entropyOperator_positive hp hn).re_inner_nonneg_right (b k))
    (fun k => entropyOperator_quadratic_le b hp ht (b k) (b.orthonormal.norm_eq_one k)) hc

theorem entropy_le_thermal_crossEntropy {n : ℕ} (b : HilbertBasis (Fin n → ℕ) ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1)
    (hE : Summable (fun k => (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re))
    {r : ℝ} (hr : 0 < r) :
    (∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re) ≤
      n * Real.log (r + 1) +
      (∑' k, (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re) * Real.log ((r + 1) / r) := by
  have hc := entropy_summable_and_le_crossEntropy
    (fun k => (inner ℂ (b k) (T (b k))).re) (thermalWeight n r)
    (fun k => hp.re_inner_nonneg_right (b k)) (thermalWeight_pos n hr)
    ht (hasSum_thermalWeight n hr) (summable_thermal_crossEntropy ht.summable hE hr)
  calc
    _ ≤ ∑' k, Real.negMulLog (inner ℂ (b k) (T (b k))).re :=
      (entropy_summable_finite_energy b hp ht hE).tsum_le_tsum
        (fun k => entropyOperator_quadratic_le b hp ht (b k) (b.orthonormal.norm_eq_one k)) hc.1
    _ ≤ _ := by
      rw [← tsum_thermal_crossEntropy ht hE hr]
      exact hc.2

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem entropy_nonneg (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1) :
    0 ≤ ∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re := by
  exact tsum_nonneg (fun k =>
    (entropyOperator_positive hp (norm_le_trace b hp ht)).re_inner_nonneg_right (b k))

theorem entropy_energy_bound {n : ℕ} (hn : 0 < n) (b : HilbertBasis (Fin n → ℕ) ℂ E)
    {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun k => (inner ℂ (b k) (T (b k))).re) 1)
    (hE : Summable (fun k => (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re)) :
    let e := ∑' k, (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re
    (∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re) ≤
      n * ((e / n + 1) * Real.log (e / n + 1) - (e / n) * Real.log (e / n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let e := ∑' k, (∑ j, (k j : ℝ)) * (inner ℂ (b k) (T (b k))).re
  have he : 0 ≤ e := tsum_nonneg (fun k =>
    mul_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (hp.re_inner_nonneg_right _))
  change _ ≤ n * ((e / n + 1) * Real.log (e / n + 1) - e / n * Real.log (e / n))
  rcases eq_or_lt_of_le he with he0 | hepos
  · have hez : e = 0 := he0.symm
    simp only [hez, zero_div, zero_add, Real.log_one, mul_zero, zero_mul, sub_zero]
    by_contra h
    have hS : 0 < ∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re := lt_of_not_ge h
    let r := (∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re) / (2 * n)
    have hr : 0 < r := div_pos hS (mul_pos (by norm_num) hnR)
    have hu := entropy_le_thermal_crossEntropy b hp ht hE hr
    change _ ≤ n * Real.log (r + 1) + e * _ at hu
    rw [hez, zero_mul, add_zero] at hu
    have hl : n * Real.log (r + 1) ≤ n * r := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos (by linarith : 0 < r + 1)) hnR.le
    have hrval : n * r = (∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re) / 2 := by
      dsimp [r]
      field_simp
    linarith
  · have hr : 0 < e / n := div_pos hepos hnR
    have hu := entropy_le_thermal_crossEntropy b hp ht hE hr
    change _ ≤ n * Real.log (e / n + 1) + e * _ at hu
    convert hu using 1
    rw [Real.log_div (by positivity : e / n + 1 ≠ 0) hr.ne']
    field_simp
    ring

end

end QuantumTrace

end

end Native.Fock
