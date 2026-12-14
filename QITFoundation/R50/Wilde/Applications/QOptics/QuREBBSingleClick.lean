import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampMatrix
import QITFoundation.R50.Wilde.Applications.QOptics.BeamSplitter
import QITFoundation.R50.Wilde.Applications.QOptics.HOM

/-!
# QuREBB Protocol A: single-click heralded spin state
Port of the Apache-2.0 formalization of Wilde's text by the same author. Ideal π-pulse emission,
photon loss, balanced mixing, and threshold detection are treated at matrix level.
Source model: QuREBB, arXiv:2310.19878, Sec. VII / Table 1.
-/
open Matrix
open scoped ComplexOrder
namespace Wilde.Applications.QOptics.QuREBB
noncomputable section

/-- Spin pair `(Alice, Bob)`. -/
abbrev Spin2 := Fin 2 × Fin 2
/-- Spin pair and two photon modes truncated at two photons. -/
abbrev Joint := Spin2 × TwoMode 2
/-- Ideal emission π-pulse on the spin superposition. -/
def nodeKet (α : ℝ) : Fin 2 × Fin 2 → ℂ := fun sp =>
  if sp = (0, 0) then (Real.sqrt (1 - α) : ℂ) else if sp = (1, 1) then (Real.sqrt α : ℂ) else 0

def nodeState (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  vecMulVec (nodeKet α) (star (nodeKet α))
/-- Photon loss with spin untouched. -/
def nodeLoss (γ : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK0 γ) * ρ * (kronecker 1 (adK0 γ))ᴴ +
  kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK1 γ) * ρ * (kronecker 1 (adK1 γ))ᴴ
/-- Truncation, used only on indices below two. -/
def cut (p : Fin 3) : Fin 2 := ⟨min p.val 1, by omega⟩
/-- Two nodes with photon qubits embedded into the two-photon sector. -/
def joint (ρA ρB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix Joint Joint ℂ :=
  fun i j =>
    if i.2.1.val < 2 ∧ i.2.2.val < 2 ∧ j.2.1.val < 2 ∧ j.2.2.val < 2 then
      ρA (i.1.1, cut i.2.1) (j.1.1, cut j.2.1) * ρB (i.1.2, cut i.2.2) (j.1.2, cut j.2.2)
    else 0
/-- Balanced mixing of the photon modes. -/
def mix : Matrix Joint Joint ℂ := kronecker (1 : Matrix Spin2 Spin2 ℂ) (bs 2 (Real.pi / 4))
/-- Threshold detector on mode A. -/
def clickA : Matrix (TwoMode 2) (TwoMode 2) ℂ :=
  fun a b => if a = b ∧ a.1 ≠ 0 then 1 else 0
/-- Unnormalized spin state heralded by a click at A. -/
def heralded (α η : ℝ) : Matrix Spin2 Spin2 ℂ :=
  let ρ := joint (nodeLoss (1 - η) (nodeState α)) (nodeLoss (1 - η) (nodeState α))
  let P := kronecker (1 : Matrix Spin2 Spin2 ℂ) clickA
  traceEnv (P * (mix * ρ * mixᴴ) * Pᴴ)
/-- Positive Bell vector. -/
def psiPlus : Spin2 → ℂ := fun s =>
  if s = (0, 1) ∨ s = (1, 0) then ((Real.sqrt 2)⁻¹ : ℂ) else 0

def downDown : Spin2 → ℂ := Pi.single (1, 1) 1
/-- A spin label tensored with a photon vector. -/
def sv (s : Spin2) (φ : TwoMode 2 → ℂ) : Joint → ℂ := fun x => if x.1 = s then φ x.2 else 0

theorem sv_add (s : Spin2) (φ ψ : TwoMode 2 → ℂ) : sv s (φ + ψ) = sv s φ + sv s ψ := by
  funext x; simp only [sv, Pi.add_apply]; split_ifs <;> simp

theorem sv_sub (s : Spin2) (φ ψ : TwoMode 2 → ℂ) : sv s (φ - ψ) = sv s φ - sv s ψ := by
  funext x; simp only [sv, Pi.sub_apply]; split_ifs <;> simp

theorem sv_smul (s : Spin2) (c : ℂ) (φ : TwoMode 2 → ℂ) : sv s (c • φ) = c • sv s φ := by
  funext x; simp only [sv, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem sv_zero (s : Spin2) : sv s 0 = 0 := by
  funext x; simp [sv]

theorem kron_one_mulVec_sv (B : Matrix (TwoMode 2) (TwoMode 2) ℂ) (s : Spin2) (φ : TwoMode 2 → ℂ) :
    kronecker (1 : Matrix Spin2 Spin2 ℂ) B *ᵥ sv s φ = sv s (B *ᵥ φ) := by
  funext ⟨t, x⟩
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · by_cases h : t = s
    · subst h; simp [sv, mulVec, dotProduct]
    · simp [sv, h]
  · intro b _ hb; simp [sv, hb]
  · simp

theorem clickA_ket (m n : Fin 3) : clickA *ᵥ ket m n = if m ≠ 0 then ket m n else 0 := by
  funext p
  simp only [mulVec, dotProduct, clickA, ket, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  split_ifs with h1 h2 h3 <;> simp_all [Prod.ext_iff, Pi.single_apply]

theorem cut_eq_iff (x : Fin 3) (p : Fin 2) :
    ((x : ℕ) < 2 ∧ cut x = p) ↔ x = Fin.castLE (by omega) p := by
  fin_cases x <;> fin_cases p <;> simp [cut, Fin.ext_iff]
/-- Embedding two node vectors into the joint sector. -/
def emb2 (v w : Fin 2 × Fin 2 → ℂ) : Joint → ℂ := fun i =>
  if (i.2.1 : ℕ) < 2 ∧ (i.2.2 : ℕ) < 2 then v (i.1.1, cut i.2.1) * w (i.1.2, cut i.2.2) else 0

theorem joint_vecMulVec (u w : Fin 2 × Fin 2 → ℂ) :
    joint (vecMulVec u (star u)) (vecMulVec w (star w)) =
      vecMulVec (emb2 u w) (star (emb2 u w)) := by
  ext i j
  simp only [joint, emb2, vecMulVec_apply, Pi.star_apply]
  split_ifs with h1 h2 h3 <;> simp_all
  ring

theorem joint_add_left (A B C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    joint (A + B) C = joint A C + joint B C := by
  ext i j; simp only [joint, Matrix.add_apply]; split_ifs <;> ring

theorem joint_add_right (A B C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    joint A (B + C) = joint A B + joint A C := by
  ext i j; simp only [joint, Matrix.add_apply]; split_ifs <;> ring

theorem emb2_add_left (u u' w : Fin 2 × Fin 2 → ℂ) : emb2 (u + u') w = emb2 u w + emb2 u' w := by
  funext i; simp only [emb2, Pi.add_apply]; split_ifs <;> ring

theorem emb2_add_right (u w w' : Fin 2 × Fin 2 → ℂ) : emb2 u (w + w') = emb2 u w + emb2 u w' := by
  funext i; simp only [emb2, Pi.add_apply]; split_ifs <;> ring

theorem emb2_smul_left (c : ℂ) (u w : Fin 2 × Fin 2 → ℂ) : emb2 (c • u) w = c • emb2 u w := by
  funext i; simp only [emb2, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem emb2_smul_right (c : ℂ) (u w : Fin 2 × Fin 2 → ℂ) : emb2 u (c • w) = c • emb2 u w := by
  funext i; simp only [emb2, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem emb2_single (a b p q : Fin 2) :
    emb2 (Pi.single (a, p) 1) (Pi.single (b, q) 1) =
      sv (a, b) (ket (Fin.castLE (by omega) p) (Fin.castLE (by omega) q)) := by
  funext ⟨⟨s1, s2⟩, ⟨m, n⟩⟩
  have hm := cut_eq_iff m p
  have hn := cut_eq_iff n q
  simp only [emb2, sv, ket, Pi.single_apply, Prod.mk.injEq]
  by_cases hs1 : s1 = a <;> by_cases hs2 : s2 = b <;>
    by_cases hmp : m = Fin.castLE (by omega) p <;> by_cases hnq : n = Fin.castLE (by omega) q <;>
    simp_all

theorem single_mulVec_star (U : Matrix Joint Joint ℂ) (y : Joint → ℂ) :
    U * vecMulVec y (star y) * Uᴴ = vecMulVec (U *ᵥ y) (star (U *ᵥ y)) := by
  rw [conj_vecMulVec, star_star]

theorem node_K0 (α η : ℝ) (hη0 : 0 ≤ η) :
    kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK0 (1 - η)) *ᵥ nodeKet α =
      (Real.sqrt (1 - α) : ℂ) • (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) +
        ((Real.sqrt α * Real.sqrt η : ℝ) : ℂ) • (Pi.single (1, 1) 1 : Fin 2 × Fin 2 → ℂ) := by
  have _ := hη0
  funext ⟨s, p⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    adK0, nodeKet, sub_sub_cancel]
  fin_cases s <;> fin_cases p <;> simp
  ring

theorem node_K1 (α η : ℝ) :
    kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK1 (1 - η)) *ᵥ nodeKet α =
      ((Real.sqrt (1 - η) * Real.sqrt α : ℝ) : ℂ) • (Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ) := by
  funext ⟨s, p⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    adK1, nodeKet]
  fin_cases s <;> fin_cases p <;> simp

theorem nodeLoss_nodeState (α η : ℝ) :
    nodeLoss (1 - η) (nodeState α) =
      vecMulVec (kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK0 (1 - η)) *ᵥ nodeKet α)
        (star (kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK0 (1 - η)) *ᵥ nodeKet α)) +
      vecMulVec (kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK1 (1 - η)) *ᵥ nodeKet α)
        (star (kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK1 (1 - η)) *ᵥ nodeKet α)) := by
  simp only [nodeLoss, nodeState, conj_vecMulVec, star_star]

theorem castLE_zero3 (h : 2 ≤ 3) : Fin.castLE h (0 : Fin 2) = (0 : Fin 3) := Fin.ext rfl
theorem castLE_one3 (h : 2 ≤ 3) : Fin.castLE h (1 : Fin 2) = (1 : Fin 3) := Fin.ext rfl

theorem conj_add {n : Type*} [Fintype n] [DecidableEq n] (U A B : Matrix n n ℂ) :
    U * (A + B) * Uᴴ = U * A * Uᴴ + U * B * Uᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul]

theorem traceEnv_add (A B : Matrix Joint Joint ℂ) : traceEnv (A + B) = traceEnv A + traceEnv B := by
  ext i j; simp [traceEnv, Finset.sum_add_distrib]

theorem bs_pi4_10 : bs 2 (Real.pi / 4) *ᵥ (ket 1 0 : TwoMode 2 → ℂ) =
    (Real.cos (Real.pi / 4) : ℂ) • ket 1 0 - (Real.sin (Real.pi / 4) : ℂ) • ket 0 1 :=
  bs_one_zero 1 _

theorem bs_pi4_01 : bs 2 (Real.pi / 4) *ᵥ (ket 0 1 : TwoMode 2 → ℂ) =
    (Real.sin (Real.pi / 4) : ℂ) • ket 1 0 + (Real.cos (Real.pi / 4) : ℂ) • ket 0 1 :=
  bs_zero_one 1 _

theorem bs_pi4_11 : bs 2 (Real.pi / 4) *ᵥ (ket 1 1 : TwoMode 2 → ℂ) =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 2 0 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket 0 2 :=
  (hom_bunching 0).1

theorem bs_pi4_00 : bs 2 (Real.pi / 4) *ᵥ (ket 0 0 : TwoMode 2 → ℂ) = ket 0 0 :=
  bs_vacuum 1 _
/-- Click-projected, mixed two-node vector. -/
def yv (u w : Fin 2 × Fin 2 → ℂ) : Joint → ℂ :=
  kronecker (1 : Matrix Spin2 Spin2 ℂ) clickA *ᵥ (mix *ᵥ emb2 u w)

def u0 (α η : ℝ) : Fin 2 × Fin 2 → ℂ :=
  (Real.sqrt (1 - α) : ℂ) • (Pi.single (0, 0) 1 : Fin 2 × Fin 2 → ℂ) +
    ((Real.sqrt α * Real.sqrt η : ℝ) : ℂ) • (Pi.single (1, 1) 1 : Fin 2 × Fin 2 → ℂ)

def u1 (α η : ℝ) : Fin 2 × Fin 2 → ℂ :=
  ((Real.sqrt (1 - η) * Real.sqrt α : ℝ) : ℂ) • (Pi.single (1, 0) 1 : Fin 2 × Fin 2 → ℂ)

theorem yv_00 (α η : ℝ) : yv (u0 α η) (u0 α η) =
    ((Real.sqrt (1 - α) * (Real.sqrt α * Real.sqrt η) * (Real.sqrt 2 / 2) : ℝ) : ℂ) •
        (sv (0, 1) (ket 1 0) + sv (1, 0) (ket 1 0)) +
      (((Real.sqrt α * Real.sqrt η) * (Real.sqrt α * Real.sqrt η) * (1 / Real.sqrt 2) : ℝ) : ℂ) •
        sv (1, 1) (ket 2 0) := by
  simp only [yv, u0, emb2_add_left, emb2_add_right, emb2_smul_left,
    emb2_smul_right, emb2_single, castLE_zero3, castLE_one3, mix, mulVec_add, mulVec_smul,
    kron_one_mulVec_sv, bs_pi4_00, bs_pi4_01, bs_pi4_10, bs_pi4_11, sv_add, sv_sub, sv_smul,
    mulVec_sub, clickA_ket, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [ne_eq, Fin.one_eq_zero_iff,
    not_true_eq_false, ite_false, sv_zero, smul_zero, sub_zero, add_zero, zero_add]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [not_false_eq_true, ↓reduceIte]
  ring

theorem yv_01 (α η : ℝ) : yv (u0 α η) (u1 α η) =
    (((Real.sqrt α * Real.sqrt η) * (Real.sqrt (1 - η) * Real.sqrt α) * (Real.sqrt 2 / 2) : ℝ) : ℂ) •
      sv (1, 1) (ket 1 0) := by
  simp only [yv, u0, u1, emb2_add_left, emb2_smul_left,
    emb2_smul_right, emb2_single, castLE_zero3, castLE_one3, mix, mulVec_add, mulVec_smul,
    kron_one_mulVec_sv, bs_pi4_00, bs_pi4_10, sv_sub, sv_smul,
    mulVec_sub, clickA_ket, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [ne_eq, Fin.one_eq_zero_iff,
    not_true_eq_false, ite_false, sv_zero, smul_zero, sub_zero, zero_add]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [not_false_eq_true, ↓reduceIte]
  ring

theorem yv_10 (α η : ℝ) : yv (u1 α η) (u0 α η) =
    (((Real.sqrt (1 - η) * Real.sqrt α) * (Real.sqrt α * Real.sqrt η) * (Real.sqrt 2 / 2) : ℝ) : ℂ) •
      sv (1, 1) (ket 1 0) := by
  simp only [yv, u0, u1, emb2_add_right, emb2_smul_left,
    emb2_smul_right, emb2_single, castLE_zero3, castLE_one3, mix, mulVec_add, mulVec_smul,
    kron_one_mulVec_sv, bs_pi4_00, bs_pi4_01, sv_add, sv_smul,
    clickA_ket, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [ne_eq, Fin.one_eq_zero_iff,
    not_true_eq_false, ite_false, sv_zero, smul_zero, add_zero, zero_add]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [not_false_eq_true, ↓reduceIte]
  ring

theorem yv_11 (α η : ℝ) : yv (u1 α η) (u1 α η) = 0 := by
  simp only [yv, u1, emb2_smul_left, emb2_smul_right, emb2_single, castLE_zero3, mix,
    mulVec_smul, kron_one_mulVec_sv, bs_pi4_00, clickA_ket]
  simp [sv_zero]

theorem yv_def (u w : Fin 2 × Fin 2 → ℂ) :
    kronecker (1 : Matrix Spin2 Spin2 ℂ) clickA *ᵥ (mix *ᵥ emb2 u w) = yv u w := rfl

theorem traceEnv_smul (c : ℂ) (A : Matrix Joint Joint ℂ) : traceEnv (c • A) = c • traceEnv A := by
  ext i j; simp [traceEnv, Finset.mul_sum]

theorem vv_add (y z : Joint → ℂ) :
    vecMulVec (y + z) (star (y + z)) =
      vecMulVec y (star y) + vecMulVec y (star z) + vecMulVec z (star y) + vecMulVec z (star z) := by
  ext i j; simp only [vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add, Matrix.add_apply]; ring

theorem vv_smul (r : ℝ) (y z : Joint → ℂ) :
    vecMulVec ((r : ℂ) • y) (star ((r : ℂ) • z)) = (r : ℂ) • (r : ℂ) • vecMulVec y (star z) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  ring

theorem vv_smul_left (r : ℝ) (y z : Joint → ℂ) :
    vecMulVec ((r : ℂ) • y) (star z) = (r : ℂ) • vecMulVec y (star z) := by
  ext i j; simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

theorem vv_smul_right (r : ℝ) (y z : Joint → ℂ) :
    vecMulVec y (star ((r : ℂ) • z)) = (r : ℂ) • vecMulVec y (star z) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  ring

theorem vv_add_left (y y' z : Joint → ℂ) :
    vecMulVec (y + y') (star z) = vecMulVec y (star z) + vecMulVec y' (star z) := by
  ext i j; simp only [vecMulVec_apply, Pi.add_apply, Matrix.add_apply]; ring

theorem vv_add_right (y z z' : Joint → ℂ) :
    vecMulVec y (star (z + z')) = vecMulVec y (star z) + vecMulVec y (star z') := by
  ext i j; simp only [vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add, Matrix.add_apply]; ring

theorem traceEnv_sv (s t : Spin2) (m n m' n' : Fin 3) :
    traceEnv (vecMulVec (sv s (ket m n)) (star (sv t (ket m' n')))) =
      (if (m, n) = (m', n') then (1 : ℂ) else 0) •
        vecMulVec (Pi.single s 1 : Spin2 → ℂ) (Pi.single t 1 : Spin2 → ℂ) := by
  ext i j
  simp only [traceEnv, vecMulVec_apply, Pi.star_apply, sv, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = s <;> by_cases hj : j = t <;>
    simp [hi, hj, ket, Pi.single_apply, apply_ite star, ite_and,
      Finset.sum_ite_eq', eq_comm]

theorem traceEnv_zero_left (z : Joint → ℂ) : vecMulVec (0 : Joint → ℂ) (star z) = 0 := by
  ext i j; simp [vecMulVec_apply]

theorem traceEnv_zero_right (z : Joint → ℂ) : vecMulVec z (star (0 : Joint → ℂ)) = 0 := by
  ext i j; simp [vecMulVec_apply]

/-- QuREBB Protocol A: the unnormalized spin state for a single click at A. -/
theorem heralded_single_click (α η : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    heralded α η =
      ((α * (1 - α) * η : ℝ) : ℂ) • vecMulVec psiPlus (star psiPlus) +
      ((α ^ 2 * η * (1 - η / 2) : ℝ) : ℂ) • vecMulVec downDown (star downDown) := by
  have h0 : kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK0 (1 - η)) *ᵥ nodeKet α = u0 α η :=
    node_K0 α η hη0
  have h1 : kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (adK1 (1 - η)) *ᵥ nodeKet α = u1 α η :=
    node_K1 α η
  simp only [heralded, nodeLoss_nodeState, h0, h1, joint_add_left, joint_add_right,
    joint_vecMulVec, conj_add, single_mulVec_star, yv_def, yv_00, yv_01, yv_10, yv_11,
    traceEnv_add, vv_smul_left, vv_smul_right, vv_add_left, vv_add_right,
    traceEnv_zero_right, traceEnv_smul, traceEnv_sv, add_zero]
  have cA2 : ((Real.sqrt α : ℝ) : ℂ) ^ 2 = α := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hα0]
  have cA4 : ((Real.sqrt α : ℝ) : ℂ) ^ 4 = (α : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, cA2]
  have cB2 : ((Real.sqrt (1 - α) : ℝ) : ℂ) ^ 2 = 1 - α := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have cE2 : ((Real.sqrt η : ℝ) : ℂ) ^ 2 = η := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hη0]
  have cE4 : ((Real.sqrt η : ℝ) : ℂ) ^ 4 = (η : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, cE2]
  have cG2 : ((Real.sqrt (1 - η) : ℝ) : ℂ) ^ 2 = 1 - η := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have cR2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have cRi2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, cR2, one_div]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
  simp [psiPlus, downDown, vecMulVec_apply] <;>
  (ring_nf; simp only [cA2, cA4, cB2, cE2, cE4, cG2, cR2, cRi2]; ring_nf)

end
end Wilde.Applications.QOptics.QuREBB
