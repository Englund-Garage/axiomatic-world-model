/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer F: existence, uniqueness and finite energy of the beam-splitter output: square-root columns, partial trace over the discarded port, `beamOutput` = Tr_d[U(ρA⊗ρB)U†], `beamOutput_spec`, `beamOutput_finiteEnergy`, `output_unique`.
Closely adapted from openai/math `OAI.InformationTheory.PhotonNumber.Gibbs` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb); see NOTICE. -/
import QITFoundation.R50.Native.Fock.Beam
import QITFoundation.R50.Native.Fock.TensorLp
import QITFoundation.R50.Native.Fock.Thermal

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory

/-- Field alias so OpenAI-style `ρ.positive` reads as our `ρ.pos`. -/
theorem FState.positive {n : ℕ} (ρ : FState n) : ρ.op.IsPositive := ρ.pos

-- ===== adapted from OAI.InformationTheory.PhotonNumber.Gibbs lines 153-186 =====
namespace EntropyPhotonNumber

def channelNumberBasis (n : ℕ) : HilbertBasis (Occ n) ℂ (FockSpace n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

@[simp] theorem channelNumberBasis_apply {n : ℕ} (a : Occ n) :
    channelNumberBasis n a = ket a := by
  exact ((channelNumberBasis n).repr_symm_single a).symm

def rootColumn {n : ℕ} (ρ : FState n) (a : Occ n) : FockSpace n :=
  TraceEnsemble.positiveRoot ρ.op (ket a)

theorem rootColumn_norm {n : ℕ} (ρ : FState n) :
    HasSum (fun a => ‖rootColumn ρ a‖^2) 1 := by
  have h := ρ.trace_one
  simp only [mel, TraceEnsemble.sqrt_quadratic ρ.positive] at h
  exact h

theorem rootColumn_operator {n : ℕ} (ρ : FState n) :
    TraceEnsemble.operator (rootColumn ρ) = ρ.op := by
  have ht : Summable (fun a => (inner ℂ (channelNumberBasis n a)
      (ρ.op (channelNumberBasis n a))).re) := by
    simpa only [channelNumberBasis_apply, mel] using ρ.trace_one.summable
  have h := TraceEnsemble.sqrt_ensemble (T := ρ.op) (channelNumberBasis n) ρ.positive ht
  simp only [channelNumberBasis_apply] at h
  convert! h using 1

def numberMoment {n : ℕ} (m : ℕ) (ρ : FState n) : ℝ :=
  ∑' k, (1+(photons k : ℝ))^m * (mel ρ.op k k).re

def FiniteMoment {n : ℕ} (m : ℕ) (ρ : FState n) : Prop :=
  Summable (fun k => (1+(photons k : ℝ))^m * (mel ρ.op k k).re)

end EntropyPhotonNumber

-- ===== adapted from OAI.InformationTheory.PhotonNumber.BeamTrace lines 981-1017, 1028 =====
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open ContinuousLinearMap
open scoped ENNReal

namespace EntropyPhotonNumber
variable {n : ℕ}
theorem entry_ext {T R : FockSpace n →L[ℂ] FockSpace n}
    (h : ∀ k l, mel T k l = mel R k l) : T = R := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro l
  apply ContinuousLinearMap.ext
  intro c
  apply lp.ext
  funext k
  have h₁ : lp.single (E := fun _ : Occ n => ℂ) 2 l c = c • ket l := by
    simp [ket, ← lp.single_smul]
  change T (lp.single 2 l c) k = R (lp.single 2 l c) k
  rw [h₁, map_smul, map_smul]
  have he := h k l
  simpa [mel, ket, lp.inner_single_left] using congrArg (fun z : ℂ => c*z) he
end EntropyPhotonNumber

namespace TensorLp
variable {A B I : Type*}
theorem slice_family_summable (x : I → H (A × B)) (hx : Summable (fun i => ‖x i‖^2)) :
    Summable (fun ie : I × B => ‖slice (x ie.1) ie.2‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => (hasSum_slice_norm_sq (x i)).summable, ?_⟩
  simpa only [(hasSum_slice_norm_sq _).tsum_eq] using hx

end TensorLp

-- ===== adapted from OAI.InformationTheory.PhotonNumber.BeamTrace lines 1161-1279 =====
namespace TensorLp
variable {A B I : Type*}

theorem hasSum_slice_family {v : I → H (A × B)} {t : ℝ}
    (hv : HasSum (fun i => ‖v i‖^2) t) :
    HasSum (fun bi : B × I => ‖slice (v bi.2) bi.1‖^2) t := by
  have hp (i : I) : (∑' b, ‖slice (v i) b‖^2) = ‖v i‖^2 := (hasSum_slice_norm_sq (v i)).tsum_eq
  have hd : Summable (fun ib : I × B => ‖slice (v ib.1) ib.2‖^2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => (hasSum_slice_norm_sq (v i)).summable, ?_⟩
    simpa only [hp] using hv.summable
  have ht : (∑' ib : I × B, ‖slice (v ib.1) ib.2‖^2) = t := by
    rw [hd.tsum_prod]
    simpa only [hp] using hv.tsum_eq
  have hsum : HasSum (fun ib : I × B => ‖slice (v ib.1) ib.2‖^2) t := ht ▸ hd.hasSum
  exact (Equiv.prodComm B I).hasSum_iff.mpr hsum

def partialTrace (v : I → H (A × B)) : H A →L[ℂ] H A :=
  TraceEnsemble.operator (fun bi : B × I => slice (v bi.2) bi.1)

theorem partialTrace_positive {v : I → H (A × B)}
    (hv : Summable (fun i => ‖v i‖^2)) : (partialTrace v).IsPositive :=
  TraceEnsemble.positive (hasSum_slice_family hv.hasSum).summable

theorem partialTrace_trace {v : I → H (A × B)} {t : ℝ}
    (hv : HasSum (fun i => ‖v i‖^2) t) (b : HilbertBasis A ℂ (H A)) :
    HasSum (fun a => (inner ℂ (b a) (partialTrace v (b a))).re) t :=
  TraceEnsemble.trace (hasSum_slice_family hv) b

theorem partialTrace_entry [DecidableEq A] [DecidableEq B]
    {v : I → H (A × B)} (hv : Summable (fun i => ‖v i‖^2)) (a c : A) :
    HasSum (fun b => inner ℂ (lp.single 2 (a,b) 1)
      (TraceEnsemble.operator v (lp.single 2 (c,b) 1)))
      (inner ℂ (lp.single 2 a 1) (partialTrace v (lp.single 2 c 1))) := by
  have hs := TraceEnsemble.hasSum_entry (hasSum_slice_family hv.hasSum).summable
    (lp.single 2 a 1) (lp.single 2 c 1)
  have hrow (b : B) : HasSum
      (fun i => inner ℂ (lp.single 2 a 1) (slice (v i) b) *
        inner ℂ (slice (v i) b) (lp.single 2 c 1))
      (inner ℂ (lp.single 2 (a,b) 1) (TraceEnsemble.operator v (lp.single 2 (c,b) 1))) := by
    convert! TraceEnsemble.hasSum_entry hv (lp.single 2 (a,b) 1) (lp.single 2 (c,b) 1) using 1
    ext i
    simp [lp.inner_single_left, lp.inner_single_right, slice_apply]
  exact hs.prod_fiberwise hrow

end TensorLp

namespace TraceEnsemble
open TensorLp
variable {A B I J : Type*}

theorem hasSum_tensor_norm {v : I → H A} {w : J → H B} {a b : ℝ}
    (hv : HasSum (fun i => ‖v i‖^2) a) (hw : HasSum (fun j => ‖w j‖^2) b) :
    HasSum (fun ij : I × J => ‖tensor (v ij.1) (w ij.2)‖^2) (a*b) := by
  have hs : Summable (fun ij : I × J => ‖v ij.1‖^2 * ‖w ij.2‖^2) :=
    Summable.mul_of_nonneg (f := fun i => ‖v i‖^2) (g := fun j => ‖w j‖^2) hv.summable hw.summable
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have h : HasSum (fun ij : I × J => ‖v ij.1‖^2 * ‖w ij.2‖^2) (a*b) :=
    HasSum.mul (f := fun i => ‖v i‖^2) (g := fun j => ‖w j‖^2) hv hw hs
  have he : (fun ij : I × J => ‖tensor (v ij.1) (w ij.2)‖^2) =
      fun ij : I × J => ‖v ij.1‖^2 * ‖w ij.2‖^2 :=
    funext fun ij => tensor_norm_sq (v ij.1) (w ij.2)
  rw [he]
  exact h

theorem tensor_entry [DecidableEq A] [DecidableEq B]
    {v : I → H A} {w : J → H B}
    (hv : Summable (fun i => ‖v i‖^2)) (hw : Summable (fun j => ‖w j‖^2))
    (a c : A) (b d : B) :
    inner ℂ (lp.single 2 (a,b) 1)
      (operator (fun ij : I × J => tensor (v ij.1) (w ij.2)) (lp.single 2 (c,d) 1)) =
      inner ℂ (lp.single 2 a 1) (operator v (lp.single 2 c 1)) *
      inner ℂ (lp.single 2 b 1) (operator w (lp.single 2 d 1)) := by
  apply (hasSum_entry (hasSum_tensor_norm hv.hasSum hw.hasSum).summable _ _).unique
  convert! (hasSum_entry hv (lp.single 2 a 1) (lp.single 2 c 1)).mul
    (hasSum_entry hw (lp.single 2 b 1) (lp.single 2 d 1))
    (summable_mul_of_summable_norm
      (f := fun i => inner ℂ (lp.single 2 a 1) (v i)*inner ℂ (v i) (lp.single 2 c 1))
      (g := fun j => inner ℂ (lp.single 2 b 1) (w j)*inner ℂ (w j) (lp.single 2 d 1))
      (summable_entry_norm hv (lp.single 2 a 1) (lp.single 2 c 1))
      (summable_entry_norm hw (lp.single 2 b 1) (lp.single 2 d 1))) using 1
  ext ij
  simp only [lp.inner_single_left, lp.inner_single_right, tensor_apply, RCLike.inner_apply, map_mul, map_one]
  ring

theorem unitary_entry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : I → E} (hv : Summable (fun i => ‖v i‖^2))
    (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    inner ℂ x (operator (fun i => U (v i)) y) =
      inner ℂ (U.symm x) (operator v (U.symm y)) := by
  have hu : Summable (fun i => ‖U (v i)‖^2) := by simpa only [U.norm_map] using hv
  apply (hasSum_entry hu x y).unique
  convert! hasSum_entry hv (U.symm x) (U.symm y) using 1
  ext i
  have h₁ : inner ℂ x (U (v i)) = inner ℂ (U.symm x) (v i) := by
    simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm x) (v i)
  have h₂ : inner ℂ (U (v i)) y = inner ℂ (v i) (U.symm y) := by
    simpa only [U.apply_symm_apply] using U.inner_map_map (v i) (U.symm y)
  rw [h₁,h₂]

end TraceEnsemble

namespace EntropyPhotonNumber
open TensorLp
theorem beam_ensemble_entry {n : ℕ} {I J : Type*} (η : ℝ) (hη : η ∈ Set.Icc 0 1)
    (ρ σ : FState n) (v : I → FockSpace n) (w : J → FockSpace n)
    (hv : HasSum (fun i => ‖v i‖^2) 1) (hw : HasSum (fun j => ‖w j‖^2) 1)
    (hev : TraceEnsemble.operator v = ρ.op) (hew : TraceEnsemble.operator w = σ.op)
    (k l e : Occ n) :
    inner ℂ (lp.single 2 (k,e) 1)
      (TraceEnsemble.operator (fun ij : I × J => beamUnitary η hη (tensor (v ij.1) (w ij.2)))
        (lp.single 2 (l,e) 1)) = outBlock η ρ σ k l e := by
  rw [TraceEnsemble.unitary_entry (TraceEnsemble.hasSum_tensor_norm hv hw).summable]
  rw [beam_symm_number, beam_symm_number]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold outBlock
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [TraceEnsemble.tensor_entry hv.summable hw.summable, hev, hew]
  simp only [mel, ket]
  ring

end EntropyPhotonNumber

-- ===== adapted from OAI.InformationTheory.PhotonNumber.Continuity lines 7-69 =====
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open ContinuousLinearMap
open scoped ENNReal
open Set Filter Topology Complex MeasureTheory
open Set Filter Topology Complex Metric
open MeasureTheory Set Filter Topology Complex Metric InnerProductSpace
open scoped ENNReal NNReal
open Filter Topology

namespace EntropyPhotonNumber
open TensorLp
def mixedVector {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n)
    (ab : PairedIndex n) : JointFock n :=
  beamUnitary η hη (tensor (rootColumn ρA ab.1) (rootColumn ρB ab.2))

theorem mixedVector_norm {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n) :
    HasSum (fun ab => ‖mixedVector η hη ρA ρB ab‖^2) 1 := by
  simpa only [mixedVector, LinearIsometryEquiv.norm_map, one_mul] using
    TraceEnsemble.hasSum_tensor_norm (rootColumn_norm ρA) (rootColumn_norm ρB)

def beamOutput {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n) : FState n where
  op := partialTrace (mixedVector η hη ρA ρB)
  pos := partialTrace_positive (mixedVector_norm η hη ρA ρB).summable
  trace_one := by
    simpa only [channelNumberBasis_apply, mel] using
      partialTrace_trace (mixedVector_norm η hη ρA ρB) (channelNumberBasis n)

theorem mixedVector_entry {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n)
    (k l e : Occ n) :
    inner ℂ (lp.single 2 (k,e) 1)
      (TraceEnsemble.operator (mixedVector η hη ρA ρB) (lp.single 2 (l,e) 1)) =
        outBlock η ρA ρB k l e := by
  unfold mixedVector
  rw [TraceEnsemble.unitary_entry
    (TraceEnsemble.hasSum_tensor_norm (rootColumn_norm ρA) (rootColumn_norm ρB)).summable]
  rw [beam_symm_number, beam_symm_number]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold outBlock
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [TraceEnsemble.tensor_entry (rootColumn_norm ρA).summable (rootColumn_norm ρB).summable,
    rootColumn_operator, rootColumn_operator]
  simp only [mel, ket]
  ring

theorem beamOutput_spec {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n) :
    IsBSOutput η ρA ρB (beamOutput η hη ρA ρB) := by
  intro k l
  have h := partialTrace_entry (mixedVector_norm η hη ρA ρB).summable k l
  simpa only [mixedVector_entry, beamOutput, mel, ket] using h

end EntropyPhotonNumber

-- ===== adapted from OAI.InformationTheory.PhotonNumber.Continuity lines 71-299 =====
namespace BlockUnitary
variable {J : Type*} [Fintype J]

theorem finite_transform_norm_sq (U : J → J → ℝ)
    (hc : ∀ a b, ∑ k, U k a*U k b = if a=b then 1 else 0) (z : J → ℂ) :
    (∑ k, ‖∑ a, (U k a : ℂ)*z a‖^2) = ∑ a, ‖z a‖^2 := by
  classical
  let v : J → EuclideanSpace ℂ J := fun a => WithLp.toLp 2 (fun k => (U k a : ℂ))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a b
    change (∑ k, (U k b : ℂ)*star (U k a : ℂ)) = _
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hc]
    by_cases hab : a=b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  have hi := hv.inner_sum z z Finset.univ
  have he : (∑ a, z a • v a) = WithLp.toLp 2 (fun k => ∑ a, (U k a : ℂ)*z a) := by
    ext k
    simp [v, mul_comm]
  have hnorm : ‖∑ a, z a • v a‖^2 = ∑ a, ‖z a‖^2 := by
    calc
      _ = (inner ℂ (∑ a, z a • v a) (∑ a, z a • v a)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = (∑ a, conj (z a)*z a).re := congrArg Complex.re hi
      _ = _ := by simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  rw [he, EuclideanSpace.norm_sq_eq] at hnorm
  exact hnorm

variable {S : Type*} {I : S → Type*} [∀ s, Fintype (I s)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem unitary_coordinate (b : HilbertBasis (Sigma I) ℂ E)
    (U : ∀ s, I s → I s → ℝ)
    (hcol : ∀ s a d, ∑ k, U s k a*U s k d = if a=d then 1 else 0)
    (hrow : ∀ s k l, ∑ a, U s k a*U s l a = if k=l then 1 else 0)
    (x : E) (s : S) (k : I s) :
    inner ℂ (b ⟨s,k⟩) (unitary b U hcol hrow x) =
      ∑ a, (U s k a : ℂ)* inner ℂ (b ⟨s,a⟩) x := by
  have hi := (unitary b U hcol hrow).inner_map_map
    ((unitary b U hcol hrow).symm (b ⟨s,k⟩)) x
  rw [LinearIsometryEquiv.apply_symm_apply, unitary_symm_apply_basis] at hi
  rw [hi]
  simp only [sum_inner, inner_smul_left, Complex.conj_ofReal]

theorem unitary_sector_mass (b : HilbertBasis (Sigma I) ℂ E)
    (U : ∀ s, I s → I s → ℝ)
    (hcol : ∀ s a d, ∑ k, U s k a*U s k d = if a=d then 1 else 0)
    (hrow : ∀ s k l, ∑ a, U s k a*U s l a = if k=l then 1 else 0)
    (x : E) (s : S) :
    (∑ k, ‖inner ℂ (b ⟨s,k⟩) (unitary b U hcol hrow x)‖^2) =
      ∑ k, ‖inner ℂ (b ⟨s,k⟩) x‖^2 := by
  simp only [unitary_coordinate]
  exact finite_transform_norm_sq (U s) (hcol s) _

theorem unitary_weighted_mass (b : HilbertBasis (Sigma I) ℂ E)
    (U : ∀ s, I s → I s → ℝ)
    (hcol : ∀ s a d, ∑ k, U s k a*U s k d = if a=d then 1 else 0)
    (hrow : ∀ s k l, ∑ a, U s k a*U s l a = if k=l then 1 else 0)
    (x : E) (w : S → ℝ≥0∞) :
    (∑' i : Sigma I, w i.1 * ENNReal.ofReal (‖inner ℂ (b i) (unitary b U hcol hrow x)‖^2)) =
      ∑' i : Sigma I, w i.1 * ENNReal.ofReal (‖inner ℂ (b i) x‖^2) := by
  rw [tsum_sigma', tsum_sigma']
  congr 1
  funext s
  simp only [tsum_fintype, ← Finset.mul_sum]
  congr 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), unitary_sector_mass]

end BlockUnitary

namespace TensorLp
variable {A B I : Type*}

def vectorMoment (w : A → ℝ≥0∞) (x : H A) : ℝ≥0∞ :=
  ∑' a, w a * ENNReal.ofReal (‖x a‖^2)

def matrixMoment [DecidableEq A] (w : A → ℝ≥0∞) (T : H A →L[ℂ] H A) : ℝ≥0∞ :=
  ∑' a, w a * ENNReal.ofReal (inner ℂ (lp.single 2 a 1) (T (lp.single 2 a 1))).re

theorem vectorMoment_one (x : H A) : vectorMoment (fun _ => 1) x = ENNReal.ofReal (‖x‖^2) := by
  simp only [vectorMoment, one_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hasSum_square x).summable,
    (hasSum_square x).tsum_eq]

theorem matrixMoment_ensemble [DecidableEq A] {v : I → H A}
    (hv : Summable (fun i => ‖v i‖^2)) (w : A → ℝ≥0∞) :
    matrixMoment w (TraceEnsemble.operator v) = ∑' i, vectorMoment w (v i) := by
  have he (a : A) : ENNReal.ofReal
      (inner ℂ (lp.single 2 a 1) (TraceEnsemble.operator v (lp.single 2 a 1))).re =
      ∑' i, ENNReal.ofReal (‖v i a‖^2) := by
    have h : HasSum (fun i => ‖v i a‖^2)
        (inner ℂ (lp.single 2 a 1) (TraceEnsemble.operator v (lp.single 2 a 1))).re := by
      convert! TraceEnsemble.hasSum_quadratic hv (lp.single 2 a 1) using 1
      ext i
      simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  simp only [matrixMoment, he, ← ENNReal.tsum_mul_left, vectorMoment]
  exact tsum_comm

theorem partialTrace_moment [DecidableEq A] {v : I → H (A × B)}
    (hv : Summable (fun i => ‖v i‖^2)) (w : A → ℝ≥0∞) :
    matrixMoment w (partialTrace v) = ∑' i, vectorMoment (fun ab : A × B => w ab.1) (v i) := by
  rw [partialTrace, matrixMoment_ensemble (hasSum_slice_family hv.hasSum).summable]
  simp only [vectorMoment, slice_apply]
  rw [tsum_prod', tsum_comm]
  congr 1
  funext i
  rw [tsum_comm, ← tsum_prod]

theorem tensor_add_moment (w : A → ℝ≥0∞) (u : B → ℝ≥0∞) (x : H A) (y : H B) :
    vectorMoment (fun ab : A × B => w ab.1+u ab.2) (tensor x y) =
      vectorMoment w x * ENNReal.ofReal (‖y‖^2) +
      ENNReal.ofReal (‖x‖^2) * vectorMoment u y := by
  have hx : (∑' a, ENNReal.ofReal (‖x a‖^2)) = ENNReal.ofReal (‖x‖^2) := by
    simpa only [vectorMoment, one_mul] using vectorMoment_one x
  have hy : (∑' b, ENNReal.ofReal (‖y b‖^2)) = ENNReal.ofReal (‖y‖^2) := by
    simpa only [vectorMoment, one_mul] using vectorMoment_one y
  change (∑' ab : A × B, (w ab.1+u ab.2)*ENNReal.ofReal (‖x ab.1*y ab.2‖^2)) = _
  simp only [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    add_mul, tsum_add, tsum_prod']
  congr 1
  · simp only [← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hy, vectorMoment]
  · simp only [mul_left_comm (u _) (ENNReal.ofReal _), ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, hx, vectorMoment]

theorem ensemble_tensor_add_moment [DecidableEq A] [DecidableEq B]
    {v : I → H A} {J : Type*} {z : J → H B}
    (hv : HasSum (fun i => ‖v i‖^2) 1) (hz : HasSum (fun j => ‖z j‖^2) 1)
    (w : A → ℝ≥0∞) (u : B → ℝ≥0∞) :
    (∑' ij : I × J, vectorMoment (fun ab : A × B => w ab.1+u ab.2) (tensor (v ij.1) (z ij.2))) =
      matrixMoment w (TraceEnsemble.operator v) + matrixMoment u (TraceEnsemble.operator z) := by
  have hv₁ : (∑' i, ENNReal.ofReal (‖v i‖^2)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hv.summable, hv.tsum_eq]
    norm_num
  have hz₁ : (∑' j, ENNReal.ofReal (‖z j‖^2)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hz.summable, hz.tsum_eq]
    norm_num
  simp only [tensor_add_moment, tsum_add, tsum_prod',
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hv₁, hz₁, one_mul, mul_one]
  rw [matrixMoment_ensemble hv.summable, matrixMoment_ensemble hz.summable]

end TensorLp

namespace EntropyPhotonNumber
open TensorLp FischerBeam

theorem beam_sector_weighted_mass {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1)
    (x : JointFock n) (w : Occ n → ℝ≥0∞) :
    (∑' a : NumberSector n, w a.1 * ENNReal.ofReal
      (‖inner ℂ (jointSectorBasis n a) (beamUnitary η hη x)‖^2)) =
      ∑' a : NumberSector n, w a.1 * ENNReal.ofReal (‖inner ℂ (jointSectorBasis n a) x‖^2) := by
  unfold beamUnitary
  exact BlockUnitary.unitary_weighted_mass _ _ _ _ _ _

theorem beam_vector_moment {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1)
    (x : JointFock n) (w : Occ n → ℝ≥0∞) :
    vectorMoment (fun ab : PairedIndex n => w (fun j => ab.1 j+ab.2 j)) (beamUnitary η hη x) =
      vectorMoment (fun ab : PairedIndex n => w (fun j => ab.1 j+ab.2 j)) x := by
  unfold vectorMoment
  rw [← (sectorEquiv n).tsum_eq (fun ab => w (fun j => ab.1 j+ab.2 j) *
    ENNReal.ofReal (‖beamUnitary η hη x ab‖^2)),
    ← (sectorEquiv n).tsum_eq (fun ab => w (fun j => ab.1 j+ab.2 j) *
    ENNReal.ofReal (‖x ab‖^2))]
  have he (a : NumberSector n) :
      (fun j => (sectorEquiv n a).1 j+(sectorEquiv n a).2 j) = a.1 := by
    funext j
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (a.2 j).isLt)
  simpa only [he, jointSectorBasis_apply, lp.inner_single_left, RCLike.inner_apply,
    map_one, one_mul, mul_one] using beam_sector_weighted_mass η hη x w

theorem beam_total_moment {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (x : JointFock n) :
    vectorMoment (fun ab : PairedIndex n => (photons ab.1 : ℝ≥0∞)+photons ab.2)
      (beamUnitary η hη x) =
      vectorMoment (fun ab : PairedIndex n => (photons ab.1 : ℝ≥0∞)+photons ab.2) x := by
  simpa only [photons, Finset.sum_add_distrib, Nat.cast_add] using
    beam_vector_moment η hη x (fun k => (photons k : ℝ≥0∞))

def energyMoment {n : ℕ} (ρ : FState n) : ℝ≥0∞ :=
  matrixMoment (fun k => (photons k : ℝ≥0∞)) ρ.op

theorem energyMoment_eq {n : ℕ} (ρ : FState n) :
    energyMoment ρ = ∑' k, ENNReal.ofReal ((photons k : ℝ)*(mel ρ.op k k).re) := by
  simp only [energyMoment, matrixMoment, mel, ket,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem finiteEnergy_iff {n : ℕ} (ρ : FState n) : FiniteEnergy ρ ↔ energyMoment ρ < ⊤ := by
  rw [energyMoment_eq]
  have hp (k : Occ n) : 0 ≤ (photons k : ℝ)*(mel ρ.op k k).re :=
    mul_nonneg (Nat.cast_nonneg _) (ρ.positive.re_inner_nonneg_right _)
  constructor
  · intro h
    exact h.tsum_ofReal_lt_top
  · intro h
    have hs := ENNReal.summable_toReal h.ne
    change Summable (fun k => (photons k : ℝ)*(mel ρ.op k k).re)
    simpa only [ENNReal.toReal_ofReal (hp _)] using hs

theorem beamOutput_energy_le {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) (ρA ρB : FState n) :
    energyMoment (beamOutput η hη ρA ρB) ≤ energyMoment ρA + energyMoment ρB := by
  change matrixMoment _ (partialTrace (mixedVector η hη ρA ρB)) ≤ _
  rw [partialTrace_moment (mixedVector_norm η hη ρA ρB).summable]
  calc
    _ ≤ ∑' a, vectorMoment (fun ab : PairedIndex n =>
        (photons ab.1 : ℝ≥0∞)+photons ab.2) (mixedVector η hη ρA ρB a) := by
      apply tsum_le_tsum
      intro a
      apply tsum_le_tsum
      intro ab
      exact mul_le_mul' le_self_add le_rfl
    _ = ∑' a : PairedIndex n, vectorMoment (fun ab : PairedIndex n =>
        (photons ab.1 : ℝ≥0∞)+photons ab.2)
        (tensor (rootColumn ρA a.1) (rootColumn ρB a.2)) := by
      simp only [mixedVector, beam_total_moment]
    _ = energyMoment ρA + energyMoment ρB := by
      rw [ensemble_tensor_add_moment (rootColumn_norm ρA) (rootColumn_norm ρB)
        (fun k => (photons k : ℝ≥0∞)) (fun k => (photons k : ℝ≥0∞)),
        rootColumn_operator, rootColumn_operator]
      rfl

theorem beamOutput_finiteEnergy {n : ℕ} (η : ℝ) (hη : η ∈ Set.Icc 0 1) {ρA ρB : FState n}
    (hA : FiniteEnergy ρA) (hB : FiniteEnergy ρB) : FiniteEnergy (beamOutput η hη ρA ρB) := by
  apply (finiteEnergy_iff _).mpr
  exact (beamOutput_energy_le η hη ρA ρB).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(finiteEnergy_iff ρA).mp hA, (finiteEnergy_iff ρB).mp hB⟩)

end EntropyPhotonNumber

-- ===== adapted from OAI.InformationTheory.PhotonNumber.Continuity lines 448-461 =====
namespace EntropyPhotonNumber
theorem state_ext {n : ℕ} {ρ σ : FState n} (h : ρ.op = σ.op) : ρ = σ := by
  cases ρ; cases σ; cases h; rfl

theorem output_unique {n : ℕ} {η : ℝ} {ρA ρB ρC ρD : FState n}
    (hC : IsBSOutput η ρA ρB ρC) (hD : IsBSOutput η ρA ρB ρD) :
    ρC = ρD := by
  apply state_ext
  exact entry_ext fun k l => (hC k l).unique (hD k l)

theorem output_eq {n : ℕ} {η : ℝ} (hη : η ∈ Set.Icc 0 1) {ρA ρB ρC : FState n}
    (hC : IsBSOutput η ρA ρB ρC) : ρC = beamOutput η hη ρA ρB :=
  output_unique hC (beamOutput_spec η hη ρA ρB)

end EntropyPhotonNumber

end

end Native.Fock
