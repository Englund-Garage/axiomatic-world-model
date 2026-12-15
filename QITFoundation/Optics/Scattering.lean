/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Bosonic.Gaussian
import ToMathlib.Analysis.Matrix.SVD
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt

/-!
# Optical Scattering Networks: Redheffer Star Product, Halmos Unitary Dilation, and Caves Noise Floor

Linear multi-port optical scattering networks on finite mode index sets:

* **Passivity & losslessness**: `IsPassiveMat M` (`(1 - Mᴴ M).PosSemidef`),
  `IsStrictContraction M` (`(1 - Mᴴ M).PosDef`), and `IsLossless M` (`M ∈ unitaryGroup`).
* **Redheffer star product** (`redheffer A B`): cascade composition of two-port block scattering
  matrices `A` (`m ⊕ n`) and `B` (`n ⊕ p`), proved closed under both passivity and losslessness via
  internal-wave energy conservation.
* **Halmos unitary dilation** (`exists_lossless_dilation_of_passive`): every passive `n × n`
  scattering matrix embeds as the upper-left block of a `2n × 2n` lossless unitary scattering
  matrix (via SVD).
* **Caves quantum noise limit** (`caves_added_noise_floor`, `caves_input_referred_noise_bound`,
  `lossless_row_noise_floor`): bosonic CCR preservation (`|g|² + ∑|p_j|² - ∑|q_l|² = 1`) and
  unitary scattering conservation force `N_add,out ≥ (1/2) |1 - G|` and input-referred
  `A_noise ≥ (1/2) |1 - 1/G|`.
-/

open Matrix
open scoped ComplexOrder BigOperators

noncomputable section

namespace QITFoundation.Optics

section Passivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Passivity of a linear scattering matrix `M`: `1 - Mᴴ * M ≥ 0` (`PosSemidef`). -/
def IsPassiveMat (M : Matrix ι ι ℂ) : Prop :=
  (1 - Mᴴ * M).PosSemidef

/-- Strict contraction: `1 - Mᴴ * M > 0` (`PosDef`), guaranteeing internal loop invertibility. -/
def IsStrictContraction (M : Matrix ι ι ℂ) : Prop :=
  (1 - Mᴴ * M).PosDef

/-- Lossless (unitary) scattering network: `M ∈ unitaryGroup ι ℂ`. -/
def IsLossless (M : Matrix ι ι ℂ) : Prop :=
  M ∈ Matrix.unitaryGroup ι ℂ

theorem isHermitian_one_sub_conjTranspose_mul (M : Matrix ι ι ℂ) :
    (1 - Mᴴ * M).IsHermitian := by
  refine IsHermitian.sub isHermitian_one ?_
  simpa using (posSemidef_conjTranspose_mul_self M).isHermitian

/-- Passivity is equivalent to non-amplification of Euclidean norm squared:
`‖M v‖² ≤ ‖v‖²` for all input wave vectors `v`. -/
theorem isPassiveMat_iff_dotProduct (M : Matrix ι ι ℂ) :
    IsPassiveMat M ↔ ∀ v : ι → ℂ, (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  have hHerm := isHermitian_one_sub_conjTranspose_mul M
  have hid (v : ι → ℂ) :
      star v ⬝ᵥ (1 - Mᴴ * M) *ᵥ v = star v ⬝ᵥ v - star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [IsPassiveMat, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hnonneg⟩ v => ?_, fun hle => ⟨hHerm, fun v => ?_⟩⟩
  · have h0 := (Complex.nonneg_iff.mp (hnonneg v)).1
    rw [hid v, Complex.sub_re] at h0
    linarith
  · have him : (star v ⬝ᵥ (1 - Mᴴ * M) *ᵥ v).im = 0 := by
      have hc := hHerm.star_dotProduct_mulVec_comm v v
      have hi := congrArg Complex.im hc
      simp only [Complex.star_def, Complex.conj_im] at hi
      linarith
    rw [Complex.nonneg_iff]
    refine ⟨?_, him.symm⟩
    rw [hid v, Complex.sub_re]
    linarith [hle v]

/-- Passivity is invariant under taking the adjoint (`1 - Mᴴ M ≥ 0 ↔ 1 - M Mᴴ ≥ 0`) via the
Schur complement of `fromBlocks 1 M Mᴴ 1`. -/
theorem isPassiveMat_iff_conjTranspose (M : Matrix ι ι ℂ) :
    IsPassiveMat M ↔ IsPassiveMat Mᴴ := by
  have h1 : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  let : Invertible (1 : Matrix ι ι ℂ) := invertibleOne
  have hb1 : (Matrix.fromBlocks (1 : Matrix ι ι ℂ) M Mᴴ 1).PosSemidef ↔
      (1 - Mᴴ * (1 : Matrix ι ι ℂ)⁻¹ * M).PosSemidef :=
    Matrix.PosDef.fromBlocks₁₁ M (1 : Matrix ι ι ℂ) h1
  have hb2 : (Matrix.fromBlocks (1 : Matrix ι ι ℂ) M Mᴴ 1).PosSemidef ↔
      (1 - M * (1 : Matrix ι ι ℂ)⁻¹ * Mᴴ).PosSemidef :=
    Matrix.PosDef.fromBlocks₂₂ (1 : Matrix ι ι ℂ) M h1
  simp only [inv_one, Matrix.mul_one] at hb1 hb2
  unfold IsPassiveMat
  have hm : Mᴴᴴ = M := Matrix.conjTranspose_conjTranspose M
  rw [← hb1, hb2, hm]

theorem IsLossless.isPassiveMat {M : Matrix ι ι ℂ} (hM : IsLossless M) : IsPassiveMat M := by
  unfold IsPassiveMat
  have hmm : Mᴴ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM
  rw [hmm, sub_self]
  exact Matrix.PosSemidef.zero

theorem IsLossless.mul_conjTranspose {M : Matrix ι ι ℂ} (hM : IsLossless M) : M * Mᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM

theorem IsLossless.conjTranspose_mul {M : Matrix ι ι ℂ} (hM : IsLossless M) : Mᴴ * M = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM

private theorem eq_zero_of_quad_zero {H : Matrix ι ι ℂ}
    (hz : ∀ v : ι → ℂ, star v ⬝ᵥ H *ᵥ v = 0) : H = 0 := by
  have hdiag : ∀ i : ι, H i i = 0 := fun i => by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hz (Pi.single i (1 : ℂ))
  have hquad_pair : ∀ i j : ι, i ≠ j → ∀ α : ℂ,
      α * H i j + star α * H j i = 0 := by
    intro i j hij α
    have hv := hz (Pi.single i (1 : ℂ) + Pi.single j α)
    have hs : ∀ (k₁ k₂ : ι) (c₁ c₂ : ℂ),
        star (Pi.single k₁ c₁) ⬝ᵥ H *ᵥ (Pi.single k₂ c₂) = star c₁ * c₂ * H k₁ k₂ := by
      intro k₁ k₂ c₁ c₂
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite star]
      ring
    have hsum : star (Pi.single i (1 : ℂ) + Pi.single j α) ⬝ᵥ
          H *ᵥ (Pi.single i (1 : ℂ) + Pi.single j α) =
        H i i + α * H i j + star α * H j i + (star α * α) * H j j := by
      rw [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hs, hs, hs, hs]
      simp
      ring
    rw [hsum] at hv
    simp only [hdiag, mul_zero, zero_add, add_zero] at hv
    exact hv
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have h1 := hquad_pair i j hij (1 : ℂ)
    have hI := hquad_pair i j hij Complex.I
    simp only [star_one, one_mul, Complex.star_def, Complex.conj_I] at h1 hI
    have hI' : H i j - H j i = 0 := by
      calc
        H i j - H j i
          = 1 * H i j + (-1) * H j i := by ring
        _ = ((-Complex.I) * Complex.I) * H i j + ((-Complex.I) * (-Complex.I)) * H j i := by
          have hii : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
          have hnn : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
          rw [hii, hnn]
        _ = (-Complex.I) * (Complex.I * H i j + (-Complex.I) * H j i) := by ring
        _ = 0 := by rw [hI, mul_zero]
    have h2 : (2 : ℂ) * H i j = 0 := by
      calc
        (2 : ℂ) * H i j = (H i j + H j i) + (H i j - H j i) := by ring
        _ = 0 := by rw [h1, hI', add_zero]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- A scattering matrix `M` is lossless iff it preserves Euclidean wave power `‖M v‖² = ‖v‖²`
for every input vector `v`. -/
theorem isLossless_iff_dotProduct (M : Matrix ι ι ℂ) :
    IsLossless M ↔ ∀ v : ι → ℂ, star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h.conjTranspose_mul,
      Matrix.one_mulVec]
  · have hz : ∀ v : ι → ℂ, star v ⬝ᵥ (1 - Mᴴ * M) *ᵥ v = 0 := fun v => by
      have hid : star v ⬝ᵥ (1 - Mᴴ * M) *ᵥ v = star v ⬝ᵥ v - star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hid, h v, sub_self]
    have hzero := eq_zero_of_quad_zero hz
    have hunit : Mᴴ * M = 1 := sub_eq_zero.mp hzero |>.symm
    rw [IsLossless, Matrix.mem_unitaryGroup_iff']
    simpa [Matrix.star_eq_conjTranspose] using hunit

end Passivity

/-! ## Redheffer Star Product & Internal-Wave Energy Closure -/

/-- Two-port block scattering matrix acting on `(a_in : m → ℂ, b_in : n → ℂ)`. -/
structure TwoPortS (m n : Type*) where
  s11 : Matrix m m ℂ
  s12 : Matrix m n ℂ
  s21 : Matrix n m ℂ
  s22 : Matrix n n ℂ

namespace TwoPortS

/-- View a `TwoPortS m n` as a single block matrix on `m ⊕ n`. -/
def toMatrix {m n : Type*} (A : TwoPortS m n) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks A.s11 A.s12 A.s21 A.s22

/-- Cascade **Redheffer star product** `A ★ B` connecting `A`'s `n`-port right side to `B`'s
`n`-port left side, gated on internal feedback loop invertibility `IsUnit (1 - A.s22 * B.s11)`
so singular/inconsistent loops cannot silently construct a scattering matrix. -/
def redheffer {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p) (_hLoop : IsUnit (1 - A.s22 * B.s11)) :
    TwoPortS m p where
  s11 := A.s11 + A.s12 * (1 - B.s11 * A.s22)⁻¹ * B.s11 * A.s21
  s12 := A.s12 * (1 - B.s11 * A.s22)⁻¹ * B.s12
  s21 := B.s21 * (1 - A.s22 * B.s11)⁻¹ * A.s21
  s22 := B.s22 + B.s21 * (1 - A.s22 * B.s11)⁻¹ * A.s22 * B.s12

/-- Checked Redheffer star product returning `none` when `(1 - A.s22 * B.s11)` is singular. -/
def redheffer? {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p) : Option (TwoPortS m p) :=
  letI := Classical.propDecidable (IsUnit (1 - A.s22 * B.s11))
  if hLoop : IsUnit (1 - A.s22 * B.s11) then some (redheffer A B hLoop) else none

theorem redheffer?_eq_some {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p) (hLoop : IsUnit (1 - A.s22 * B.s11)) :
    redheffer? A B = some (redheffer A B hLoop) := by
  unfold redheffer?
  split_ifs
  rfl

theorem redheffer?_eq_none {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p) (hSing : ¬ IsUnit (1 - A.s22 * B.s11)) :
    redheffer? A B = none := by
  unfold redheffer?
  split_ifs
  rfl

/-- An inconsistent scalar feedback loop (`A₂₂ = B₁₁ = A₂₁ = 1`) yields `redheffer? A B = none`. -/
theorem singular_loop_redheffer?_none :
    let A : TwoPortS (Fin 1) (Fin 1) := ⟨0, 0, 1, 1⟩
    let B : TwoPortS (Fin 1) (Fin 1) := ⟨1, 0, 0, 0⟩
    redheffer? A B = none := by
  intro A B
  refine redheffer?_eq_none A B ?_
  intro hU
  have hzero : (1 - A.s22 * B.s11 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    simp [A, B]
  rw [hzero, isUnit_zero_iff] at hU
  have h00 := congrFun (congrFun hU (0 : Fin 1)) (0 : Fin 1)
  simp at h00

private theorem normSq_sum_elim {m n : Type*} [Fintype m] [Fintype n]
    (a : m → ℂ) (b : n → ℂ) :
    star (Sum.elim a b) ⬝ᵥ Sum.elim a b = star a ⬝ᵥ a + star b ⬝ᵥ b := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem woodbury_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℂ} (hU : IsUnit (1 - X * Y)) :
    (1 - Y * X) * (1 + Y * (1 - X * Y)⁻¹ * X) = 1 ∧
      (1 - Y * X)⁻¹ = 1 + Y * (1 - X * Y)⁻¹ * X ∧
      IsUnit (1 - Y * X) ∧
      (1 - Y * X)⁻¹ * Y = Y * (1 - X * Y)⁻¹ := by
  have hUdet : IsUnit (1 - X * Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hmul : (1 - X * Y) * (1 - X * Y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hUdet
  have hmul' : (1 - X * Y)⁻¹ * (1 - X * Y) = 1 := Matrix.nonsing_inv_mul _ hUdet
  have hcomm_aux : (1 - Y * X) * Y = Y * (1 - X * Y) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hcomm_aux' : X * (1 - Y * X) = (1 - X * Y) * X := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hR : (1 - Y * X) * (1 + Y * (1 - X * Y)⁻¹ * X) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc (1 - Y * X),
      ← Matrix.mul_assoc (1 - Y * X) Y, hcomm_aux, Matrix.mul_assoc Y, hmul, Matrix.mul_one,
      sub_add_cancel]
  have hL : (1 + Y * (1 - X * Y)⁻¹ * X) * (1 - Y * X) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (Y * (1 - X * Y)⁻¹) X (1 - Y * X),
      hcomm_aux', Matrix.mul_assoc Y ((1 - X * Y)⁻¹) _,
      ← Matrix.mul_assoc ((1 - X * Y)⁻¹) (1 - X * Y) X, hmul', Matrix.one_mul, sub_add_cancel]
  have hUnitYX : IsUnit (1 - Y * X) := by
    refine ⟨⟨1 - Y * X, 1 + Y * (1 - X * Y)⁻¹ * X, hR, hL⟩, rfl⟩
  have hinvL : (1 - Y * X)⁻¹ * (1 - Y * X) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitYX)
  have hinvEq : (1 - Y * X)⁻¹ = 1 + Y * (1 - X * Y)⁻¹ * X := by
    calc
      (1 - Y * X)⁻¹ = (1 - Y * X)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - Y * X)⁻¹ * ((1 - Y * X) * (1 + Y * (1 - X * Y)⁻¹ * X)) := by rw [hR]
      _ = ((1 - Y * X)⁻¹ * (1 - Y * X)) * (1 + Y * (1 - X * Y)⁻¹ * X) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 + Y * (1 - X * Y)⁻¹ * X := by rw [hinvL, Matrix.one_mul]
  have hcomm : (1 - Y * X)⁻¹ * Y = Y * (1 - X * Y)⁻¹ := by
    calc
      (1 - Y * X)⁻¹ * Y
        = (1 - Y * X)⁻¹ * (Y * ((1 - X * Y) * (1 - X * Y)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((1 - Y * X)⁻¹ * (1 - Y * X)) * (Y * (1 - X * Y)⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Y * (1 - X * Y)⁻¹ := by rw [hinvL, Matrix.one_mul]
  exact ⟨hR, hinvEq, hUnitYX, hcomm⟩

private theorem redheffer_wave_coupling {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p) (hLoop : IsUnit (1 - A.s22 * B.s11))
    (a : m → ℂ) (b : p → ℂ) :
    let u : n → ℂ := (1 - A.s22 * B.s11)⁻¹ *ᵥ (A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b))
    let w : n → ℂ := B.s11 *ᵥ u + B.s12 *ᵥ b
    A.s21 *ᵥ a + A.s22 *ᵥ w = u ∧
      ((redheffer A B hLoop).toMatrix *ᵥ Sum.elim a b) =
        Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) (B.s21 *ᵥ u + B.s22 *ᵥ b) := by
  intro u w
  have hu_eq : (1 - A.s22 * B.s11) *ᵥ u = A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b) := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLoop), Matrix.one_mulVec]
  have hau : A.s21 *ᵥ a + A.s22 *ᵥ w = u := by
    dsimp [w]
    have hsub : u - (A.s22 * B.s11) *ᵥ u = A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b) := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hu_eq
    have hm : A.s22 *ᵥ (B.s11 *ᵥ u) = (A.s22 * B.s11) *ᵥ u := Matrix.mulVec_mulVec _ _ _
    calc
      A.s21 *ᵥ a + A.s22 *ᵥ (B.s11 *ᵥ u + B.s12 *ᵥ b)
        = (A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b)) + A.s22 *ᵥ (B.s11 *ᵥ u) := by
            rw [Matrix.mulVec_add, add_assoc, add_comm (A.s22 *ᵥ (B.s11 *ᵥ u))]
      _ = (u - (A.s22 * B.s11) *ᵥ u) + (A.s22 * B.s11) *ᵥ u := by
            rw [← hsub, hm]
      _ = u := sub_add_cancel _ _
  refine ⟨hau, ?_⟩
  obtain ⟨_, hinvEq, _, hcomm⟩ := woodbury_inv hLoop
  have hu_split :
      (1 - A.s22 * B.s11)⁻¹ *ᵥ (A.s21 *ᵥ a) +
        (1 - A.s22 * B.s11)⁻¹ *ᵥ (A.s22 *ᵥ (B.s12 *ᵥ b)) = u := by
    dsimp [u]
    rw [← Matrix.mulVec_add]
  have h1 : (redheffer A B hLoop).s11 *ᵥ a + (redheffer A B hLoop).s12 *ᵥ b =
      A.s11 *ᵥ a + A.s12 *ᵥ w := by
    dsimp [redheffer, w]
    have hs11 : A.s12 * (1 - B.s11 * A.s22)⁻¹ * B.s11 * A.s21 =
        A.s12 * B.s11 * (1 - A.s22 * B.s11)⁻¹ * A.s21 := by
      rw [Matrix.mul_assoc A.s12 _ B.s11, hcomm, ← Matrix.mul_assoc A.s12 B.s11 _]
    have hs12 : A.s12 * (1 - B.s11 * A.s22)⁻¹ * B.s12 =
        A.s12 * B.s12 + A.s12 * B.s11 * (1 - A.s22 * B.s11)⁻¹ * A.s22 * B.s12 := by
      rw [hinvEq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [hs11, hs12]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
    rw [add_add_add_comm, ← Matrix.mulVec_add, ← Matrix.mulVec_add, hu_split, add_assoc,
      add_comm (A.s12 *ᵥ (B.s12 *ᵥ b)), ← Matrix.mulVec_add]
  have h2 : (redheffer A B hLoop).s21 *ᵥ a + (redheffer A B hLoop).s22 *ᵥ b =
      B.s21 *ᵥ u + B.s22 *ᵥ b := by
    dsimp [redheffer]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [add_comm (B.s22 *ᵥ b), ← add_assoc, ← Matrix.mulVec_add, hu_split]
  simp only [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
  change Sum.elim ((redheffer A B hLoop).s11 *ᵥ a + (redheffer A B hLoop).s12 *ᵥ b)
      ((redheffer A B hLoop).s21 *ᵥ a + (redheffer A B hLoop).s22 *ᵥ b) =
    Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) (B.s21 *ᵥ u + B.s22 *ᵥ b)
  rw [h1, h2]

/-- **Redheffer passivity closure**: if two-port networks `A` and `B` are passive and the internal
loop `(1 - A₂₂ B₁₁)` is invertible, then their cascade `A ★ B` is passive. -/
theorem redheffer_isPassive {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p)
    (hA : IsPassiveMat A.toMatrix) (hB : IsPassiveMat B.toMatrix)
    (hLoop : IsUnit (1 - A.s22 * B.s11)) :
    IsPassiveMat (redheffer A B hLoop).toMatrix := by
  rw [isPassiveMat_iff_dotProduct] at hA hB ⊢
  intro v
  let a : m → ℂ := v ∘ Sum.inl
  let b : p → ℂ := v ∘ Sum.inr
  let u : n → ℂ := (1 - A.s22 * B.s11)⁻¹ *ᵥ (A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b))
  let w : n → ℂ := B.s11 *ᵥ u + B.s12 *ᵥ b
  obtain ⟨hau, hred⟩ := redheffer_wave_coupling A B hLoop a b
  have hAe := hA (Sum.elim a w)
  have hBe := hB (Sum.elim u b)
  have hAmv : A.toMatrix *ᵥ Sum.elim a w = Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) u := by
    simp only [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
    change Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) (A.s21 *ᵥ a + A.s22 *ᵥ w) = _
    rw [hau]
  have hBmv : B.toMatrix *ᵥ Sum.elim u b = Sum.elim w (B.s21 *ᵥ u + B.s22 *ᵥ b) := by
    simp only [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
    rfl
  rw [hAmv, normSq_sum_elim, normSq_sum_elim, Complex.add_re, Complex.add_re] at hAe
  rw [hBmv, normSq_sum_elim, normSq_sum_elim, Complex.add_re, Complex.add_re] at hBe
  have hv_eq : v = Sum.elim a b := by
    ext x; rcases x with x | x <;> rfl
  rw [hv_eq, hred, normSq_sum_elim, normSq_sum_elim, Complex.add_re, Complex.add_re]
  linarith

/-- **Redheffer losslessness closure**: if two-port networks `A` and `B` are lossless (unitary)
and `(1 - A₂₂ B₁₁)` is invertible, then `A ★ B` is lossless (unitary). -/
theorem redheffer_isLossless {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p)
    (hA : IsLossless A.toMatrix) (hB : IsLossless B.toMatrix)
    (hLoop : IsUnit (1 - A.s22 * B.s11)) :
    IsLossless (redheffer A B hLoop).toMatrix := by
  rw [isLossless_iff_dotProduct] at hA hB ⊢
  intro v
  let a : m → ℂ := v ∘ Sum.inl
  let b : p → ℂ := v ∘ Sum.inr
  let u : n → ℂ := (1 - A.s22 * B.s11)⁻¹ *ᵥ (A.s21 *ᵥ a + A.s22 *ᵥ (B.s12 *ᵥ b))
  let w : n → ℂ := B.s11 *ᵥ u + B.s12 *ᵥ b
  obtain ⟨hau, hred⟩ := redheffer_wave_coupling A B hLoop a b
  have hAe := hA (Sum.elim a w)
  have hBe := hB (Sum.elim u b)
  have hAmv : A.toMatrix *ᵥ Sum.elim a w = Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) u := by
    simp only [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
    change Sum.elim (A.s11 *ᵥ a + A.s12 *ᵥ w) (A.s21 *ᵥ a + A.s22 *ᵥ w) = _
    rw [hau]
  have hBmv : B.toMatrix *ᵥ Sum.elim u b = Sum.elim w (B.s21 *ᵥ u + B.s22 *ᵥ b) := by
    simp only [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
    rfl
  rw [hAmv, normSq_sum_elim, normSq_sum_elim] at hAe
  rw [hBmv, normSq_sum_elim, normSq_sum_elim] at hBe
  have hv_eq : v = Sum.elim a b := by
    ext x; rcases x with x | x <;> rfl
  rw [hv_eq, hred, normSq_sum_elim, normSq_sum_elim]
  have hsum :
      star (A.s11 *ᵥ a + A.s12 *ᵥ w) ⬝ᵥ (A.s11 *ᵥ a + A.s12 *ᵥ w) +
        star (B.s21 *ᵥ u + B.s22 *ᵥ b) ⬝ᵥ (B.s21 *ᵥ u + B.s22 *ᵥ b) =
      star a ⬝ᵥ a + star b ⬝ᵥ b := by
    linear_combination hAe + hBe
  exact hsum

/-- Strict contraction `A₂₂` composed with passive `B₁₁` guarantees `(1 - A₂₂ B₁₁)` is invertible. -/
theorem isUnit_loop_of_contraction {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : TwoPortS m n) (B : TwoPortS n p)
    (hAc : IsStrictContraction A.s22) (hBp : IsPassiveMat B.toMatrix) :
    IsUnit (1 - A.s22 * B.s11) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨x, hne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hBx : (star (B.s11 *ᵥ x) ⬝ᵥ (B.s11 *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
    have hBe := ((isPassiveMat_iff_dotProduct B.toMatrix).mp hBp) (Sum.elim x 0)
    have hBm : B.toMatrix *ᵥ Sum.elim x (0 : p → ℂ) = Sum.elim (B.s11 *ᵥ x) (B.s21 *ᵥ x) := by
      simp [TwoPortS.toMatrix, Matrix.fromBlocks_mulVec]
    rw [hBm, normSq_sum_elim, normSq_sum_elim] at hBe
    have hnonneg : 0 ≤ (star (B.s21 *ᵥ x) ⬝ᵥ (B.s21 *ᵥ x)).re := by
      have hs : (0 : ℂ) ≤ star (B.s21 *ᵥ x) ⬝ᵥ (B.s21 *ᵥ x) := by
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
      exact (Complex.nonneg_iff.mp hs).1
    have h0 : star (0 : p → ℂ) ⬝ᵥ (0 : p → ℂ) = 0 := by simp
    rw [h0, add_zero, Complex.add_re] at hBe
    linarith
  have hy_eq : A.s22 *ᵥ (B.s11 *ᵥ x) = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hx
    exact hx.symm
  set y : n → ℂ := B.s11 *ᵥ x
  have hy_ne : y ≠ 0 := fun hy0 => hne (by rw [← hy_eq, hy0, Matrix.mulVec_zero])
  have hpos := Complex.nonneg_iff.mp (hAc.dotProduct_mulVec_pos hy_ne).le
  have hlt : 0 < (star y ⬝ᵥ (1 - A.s22ᴴ * A.s22) *ᵥ y).re := by
    have hgt := hAc.dotProduct_mulVec_pos hy_ne
    by_contra hle
    have heq0 : (star y ⬝ᵥ (1 - A.s22ᴴ * A.s22) *ᵥ y).re = 0 := le_antisymm (not_lt.mp hle) hpos.1
    have hc0 : star y ⬝ᵥ (1 - A.s22ᴴ * A.s22) *ᵥ y = 0 :=
      Complex.ext heq0 hpos.2.symm
    exact hgt.ne' hc0
  have hid : star y ⬝ᵥ (1 - A.s22ᴴ * A.s22) *ᵥ y = star y ⬝ᵥ y - star (A.s22 *ᵥ y) ⬝ᵥ (A.s22 *ᵥ y) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [hid, hy_eq, Complex.sub_re] at hlt
  linarith

end TwoPortS

/-! ## Halmos Unitary Dilation via SVD -/

/-- **Halmos unitary dilation**: every passive `n × n` scattering matrix `S` embeds as the
upper-left `(Sum.inl, Sum.inl)` block of a lossless unitary `2n × 2n` scattering matrix `W`. -/
theorem exists_lossless_dilation_of_passive {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : IsPassiveMat S) :
    ∃ W : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      IsLossless W ∧ ∀ i j : n, W (Sum.inl i) (Sum.inl j) = S i j := by
  obtain ⟨U, V, d, hU, hV, _hd0, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary S
  set D : Matrix n n ℂ := Matrix.diagonal (Complex.ofReal ∘ d)
  have hSVD' : S = U * D * V := hSVD
  have hUU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : V * Vᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hSD : Sᴴ * S = Vᴴ * (Dᴴ * D) * V := by
    rw [hSVD']
    calc
      (U * D * V)ᴴ * (U * D * V) = Vᴴ * Dᴴ * (Uᴴ * U) * D * V := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * (Dᴴ * D) * V := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hPSD : (1 - Dᴴ * D).PosSemidef := by
    have hconj := hS.mul_mul_conjTranspose_same V
    have heq : V * (1 - Sᴴ * S) * Vᴴ = 1 - Dᴴ * D := by
      rw [hSD]
      calc
        V * (1 - Vᴴ * (Dᴴ * D) * V) * Vᴴ
          = V * Vᴴ - (V * Vᴴ) * (Dᴴ * D) * (V * Vᴴ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 - Dᴴ * D := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hconj
  have hd_le_one : ∀ i : n, d i ^ 2 ≤ 1 := by
    intro i
    have h0 := (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ)))).1
    have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (1 - Dᴴ * D) *ᵥ (Pi.single i (1 : ℂ)) =
        ((1 - d i ^ 2 : ℝ) : ℂ) := by
      have hDD : Dᴴ * D = Matrix.diagonal (fun k => ((d k ^ 2 : ℝ) : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [D, Matrix.mul_apply, Matrix.diagonal_apply, sq]
        · simp [D, Matrix.mul_apply, Matrix.diagonal_apply, hab]
      rw [hDD]
      simp [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Pi.single_apply, apply_ite star]
    rw [hval, Complex.ofReal_re] at h0
    linarith
  let t : n → ℝ := fun i => Real.sqrt (1 - d i ^ 2)
  have ht_sq : ∀ i : n, d i ^ 2 + t i ^ 2 = 1 := fun i => by
    have := Real.sq_sqrt (sub_nonneg.mpr (hd_le_one i))
    dsimp [t]
    linarith
  let T : Matrix n n ℂ := Matrix.diagonal (Complex.ofReal ∘ t)
  have hDH : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hTH : Tᴴ = T := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [T]
    · simp [T, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hDT_comm : D * T = T * D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, T, mul_comm]
    · simp [D, T, hij]
  have hsum_sq : D * D + T * T = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, T, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, Function.comp_apply]
      have hs : ((d i : ℂ) * (d i : ℂ)) + ((t i : ℂ) * (t i : ℂ)) = ((d i ^ 2 + t i ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hs, ht_sq i, Complex.ofReal_one]
    · simp [D, T, Matrix.diagonal_mul_diagonal, hij]
  let C : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks D (-T) T D
  have hsum_sq' : T * T + D * D = 1 := by rw [add_comm, hsum_sq]
  have hC_unit : C ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Cᴴ * C = 1
    simp only [C, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hDH, hTH,
      Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hsum_sq, hsum_sq', hDT_comm]
    simp only [neg_add_cancel, Matrix.fromBlocks_one]
  let UL : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks U 0 0 1
  let VR : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks V 0 0 1
  have hUL : UL ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [UL, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hUU,
      Matrix.fromBlocks_one]
  have hVR : VR ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hVVs : Vᴴ * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
    simp only [VR, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hVVs,
      Matrix.fromBlocks_one]
  refine ⟨UL * C * VR, Submonoid.mul_mem _ (Submonoid.mul_mem _ hUL hC_unit) hVR, fun i j => ?_⟩
  have hblock : UL * C * VR = Matrix.fromBlocks (U * D * V) (-(U * T)) (T * V) D := by
    simp only [UL, C, VR, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, neg_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  rw [hblock, Matrix.fromBlocks_apply₁₁, ← hSVD']

/-- Construct an `M`-mode `QITFoundation.Bosonic.Gaussian.PassiveLossyChannel M M` directly from any
`IsPassiveMat T` certificate via Halmos unitary dilation. -/
theorem exists_passiveLossyChannel_of_isPassiveMat {M : ℕ} (T : Matrix (Fin M) (Fin M) ℂ)
    (hT : IsPassiveMat T) :
    ∃ c : QITFoundation.Bosonic.Gaussian.PassiveLossyChannel M M,
      c.sigMat = QITFoundation.Bosonic.Gaussian.quadratureMatrix T := by
  obtain ⟨W, hWloss, hW11⟩ := exists_lossless_dilation_of_passive T hT
  have hWU : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hWloss
  have hW_eq : Matrix.fromBlocks W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ = W := by
    ext (i | i) (j | j) <;> rfl
  have hT_eq : W.toBlocks₁₁ = T := by
    ext i j
    exact hW11 i j
  rw [← hW_eq, hT_eq] at hWU
  exact ⟨QITFoundation.Bosonic.Gaussian.PassiveLossyChannel.ofDilationUnitary
    T W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ hWU, rfl⟩

/-! ## Caves (1982) Quantum-Limited Linear Amplifier Noise Floor -/

/-- Added output quadrature noise of a phase-insensitive bosonic linear channel combining passive
ports `p` (occupancies `nTh ≥ 0`) and idler/conjugate ports `q` (occupancies `mTh ≥ 0`). -/
def addedOutputNoise {m k : ℕ} (p : Fin m → ℂ) (q : Fin k → ℂ)
    (nTh : Fin m → ℝ) (mTh : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ j : Fin m, Complex.normSq (p j) * (2 * nTh j + 1)) +
      (∑ l : Fin k, Complex.normSq (q l) * (2 * mTh l + 1)))

/-- **Caves (1982) output added-noise theorem**: bosonic canonical commutation preservation
`|g|² + ∑|p_j|² - ∑|q_l|² = 1` with thermal occupancies `nTh, mTh ≥ 0` forces
`addedOutputNoise ≥ (1/2) |1 - |g|²|`. -/
theorem caves_added_noise_floor {m k : ℕ} (g : ℂ) (p : Fin m → ℂ) (q : Fin k → ℂ)
    (nTh : Fin m → ℝ) (mTh : Fin k → ℝ)
    (hn : ∀ j, 0 ≤ nTh j) (hm : ∀ l, 0 ≤ mTh l)
    (hccr : Complex.normSq g + (∑ j, Complex.normSq (p j)) - (∑ l, Complex.normSq (q l)) = 1) :
    (1 / 2 : ℝ) * |1 - Complex.normSq g| ≤ addedOutputNoise p q nTh mTh := by
  have hp0 : 0 ≤ ∑ j, Complex.normSq (p j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hq0 : 0 ≤ ∑ l, Complex.normSq (q l) :=
    Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
  have hsum_le : (∑ j, Complex.normSq (p j)) + (∑ l, Complex.normSq (q l)) ≤
      2 * addedOutputNoise p q nTh mTh := by
    unfold addedOutputNoise
    have h1 : ∑ j, Complex.normSq (p j) ≤ ∑ j, Complex.normSq (p j) * (2 * nTh j + 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hfac : 1 ≤ 2 * nTh j + 1 := by linarith [hn j]
      simpa using mul_le_mul_of_nonneg_left hfac (Complex.normSq_nonneg (p j))
    have h2 : ∑ l, Complex.normSq (q l) ≤ ∑ l, Complex.normSq (q l) * (2 * mTh l + 1) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hfac : 1 ≤ 2 * mTh l + 1 := by linarith [hm l]
      simpa using mul_le_mul_of_nonneg_left hfac (Complex.normSq_nonneg (q l))
    linarith
  have habs : |1 - Complex.normSq g| ≤ (∑ j, Complex.normSq (p j)) + (∑ l, Complex.normSq (q l)) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- **Caves (1982) input-referred quantum noise limit**: for nonzero power gain `G = |g|² > 0`,
`addedOutputNoise / G ≥ (1/2) |1 - G⁻¹|`. -/
theorem caves_input_referred_noise_bound {m k : ℕ} {g : ℂ} (hg : g ≠ 0)
    (p : Fin m → ℂ) (q : Fin k → ℂ) (nTh : Fin m → ℝ) (mTh : Fin k → ℝ)
    (hn : ∀ j, 0 ≤ nTh j) (hm : ∀ l, 0 ≤ mTh l)
    (hccr : Complex.normSq g + (∑ j, Complex.normSq (p j)) - (∑ l, Complex.normSq (q l)) = 1) :
    (1 / 2 : ℝ) * |1 - (Complex.normSq g)⁻¹| ≤
      addedOutputNoise p q nTh mTh / Complex.normSq g := by
  have hG : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hfloor := caves_added_noise_floor g p q nTh mTh hn hm hccr
  have heq : |1 - (Complex.normSq g)⁻¹| = |1 - Complex.normSq g| / Complex.normSq g := by
    have hsub : 1 - (Complex.normSq g)⁻¹ = (Complex.normSq g - 1) / Complex.normSq g := by
      field_simp
    rw [hsub, abs_div, abs_of_pos hG, abs_sub_comm]
  rw [heq]
  have hdiv := div_le_div_of_nonneg_right hfloor hG.le
  simpa only [mul_div_assoc] using hdiv

/-- **Passive lossless-dilation noise floor**: in any lossless multi-port unitary scattering matrix
`W`, a signal mode with power transmission `G = |W_{0,0}|²` satisfies `G ≤ 1` and couples vacuum
fluctuations into the output equal to `(1/2) (1 - G)`. -/
theorem lossless_row_noise_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℂ) (hW : IsLossless W) :
    Complex.normSq (W (Sum.inl 0) (Sum.inl 0)) ≤ 1 ∧
      (1 / 2 : ℝ) * ∑ j : ι, Complex.normSq (W (Sum.inl 0) (Sum.inr j)) =
        (1 / 2 : ℝ) * (1 - Complex.normSq (W (Sum.inl 0) (Sum.inl 0))) := by
  have hmul : (W * Wᴴ) (Sum.inl 0) (Sum.inl 0) = 1 := by
    rw [hW.mul_conjTranspose, Matrix.one_apply_eq]
  have hrow : Complex.normSq (W (Sum.inl 0) (Sum.inl 0)) +
      ∑ j : ι, Complex.normSq (W (Sum.inl 0) (Sum.inr j)) = 1 := by
    have hsum : (W * Wᴴ) (Sum.inl 0) (Sum.inl 0) =
        ((Complex.normSq (W (Sum.inl 0) (Sum.inl 0)) +
          ∑ j : ι, Complex.normSq (W (Sum.inl 0) (Sum.inr j)) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_one]
      have hterm : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hterm]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm]
    rw [hmul] at hsum
    exact_mod_cast hsum.symm
  have hnonneg : 0 ≤ ∑ j : ι, Complex.normSq (W (Sum.inl 0) (Sum.inr j)) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  constructor <;> linarith

/-- **Exact vacuum-attenuator added noise**: a single-mode passive attenuator (`k = 0`) with
coupler loss `|p₀|² = 1 - |g|²` and vacuum environment (`nTh = 0`) has exact output added
quadrature noise `(1 / 2) * (1 - |g|²)`, pinning `addedOutputNoise`'s `1 / 2` normalization
directly in Lean's kernel. -/
theorem addedOutputNoise_vacuum_attenuator_eq (g : ℂ) (p : Fin 1 → ℂ)
    (hp : Complex.normSq (p 0) = 1 - Complex.normSq g) :
    addedOutputNoise p (fun _ : Fin 0 => (0 : ℂ)) (fun _ => 0) (fun _ => 0) =
      (1 / 2 : ℝ) * (1 - Complex.normSq g) := by
  unfold addedOutputNoise
  rw [Fin.sum_univ_one, Fintype.sum_empty]
  simp [hp]

end QITFoundation.Optics
