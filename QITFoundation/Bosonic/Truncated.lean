/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written on Mathlib and AxQMLib. The matrix-level CCR
proofs are adapted from downstream `QPPhotonics.Fock` (same author, MIT); the names and
signatures are kept so that module can import this one instead.
-/
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Dynamics
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Truncated bosonic modes

One bosonic mode with at most `N` photons has the Fock space `span{|0⟩, …, |N⟩} ≅ ℂ^(N+1)`, with
annihilation `a|n⟩ = √n |n−1⟩` and creation `a† = (a)ᴴ` (Nielsen & Chuang §7.4.1; Wilde §5.2 uses
the same truncation for the beam splitter).

**Truncation, stated explicitly.** No pair of operators on a nonzero finite-dimensional space
satisfies the canonical commutation relation (CCR) `[a, a†] = 1` (`no_ccr_finiteDim`, `no_ccr`;
trace argument). On the truncated space the CCR holds with a defect on the top level,
`[a, a†] = 1 − (N + 1) |N⟩⟨N|` (`ccr_trunc`), so it is exact on the sector `n < N`
(`ccr_trunc_sector`). The number-operator commutators `[a, a†a] = a` and `[a†a, a†] = a†` are exact.

## Main definitions

* `ann N`, `cre N`, `num N`, `topProj N`: the `(N+1) × (N+1)` matrices (`num = a†a`, `topProj = |N⟩⟨N|`).
* `modeSystem N`: the mode as a `QSystem`, state space `EuclideanSpace ℂ (Fin (N + 1))`.
* `annOp N`, `creOp N`: the same operators on `modeSystem N` (adjoint to each other), and
  `numObs N : Observable (modeSystem N)`.
* `twoMode N M = modeSystem N ⊗ modeSystem M` with `annL`, `annR`, `creL`, `creR` (Postulate 4).
-/

open Matrix Complex ContinuousLinearMap

noncomputable section

namespace AxQM.Bosonic

/-! ## Matrix level -/

section Matrix

variable (N : ℕ)

-- provenance: N&C §7.4.1 (a|n⟩ = √n|n−1⟩).
/-- Annihilation on one mode truncated at `N` photons: `a i j = √j` when `j = i + 1`. -/
abbrev ann : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i j => if (j : ℕ) = (i : ℕ) + 1 then (Real.sqrt (j : ℕ) : ℂ) else 0

-- provenance: N&C §7.4.1 (a† is the adjoint of a); same body as downstream `QPPhotonics.Fock.cre`.
/-- Creation operator `a† = (ann N)ᴴ`. -/
abbrev cre : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := (ann N)ᴴ

-- provenance: N&C §7.4.1 (number operator a†a); same body as downstream `QPPhotonics.Fock.num`.
/-- Number operator `a†a`. -/
abbrev num : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := cre N * ann N

-- provenance: projector |N⟩⟨N| (N&C §2.1.6); same body as downstream `QPPhotonics.Fock.topProj`.
/-- Projector onto the top Fock level `|N⟩⟨N|`. -/
def topProj : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.single (Fin.last N) (Fin.last N) 1

-- provenance: trace argument, tr[A, B] = 0 ≠ tr 1 (the standard remark that the
-- CCR has no finite-dimensional representation); new.
/-- **No finite-dimensional CCR**: `[A, B] = 1` is impossible for `(n+1) × (n+1)` matrices. -/
theorem no_ccr_finiteDim {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A * B - B * A ≠ 1 := by
  intro h
  have := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one] at this
  simp at this
  exact absurd this.symm (by exact_mod_cast Nat.succ_ne_zero n)

-- provenance: unfolds `ann`; new.
theorem ann_apply (i j : Fin (N + 1)) :
    ann N i j = if (j : ℕ) = (i : ℕ) + 1 then ((Real.sqrt (j : ℕ) : ℝ) : ℂ) else 0 := rfl

-- provenance: √x √x = x for x ≥ 0 (Mathlib `Real.mul_self_sqrt`); new.
theorem sqrt_mul_self_cast (x : ℝ) (hx : 0 ≤ x) : ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← ofReal_mul, Real.mul_self_sqrt hx]

-- provenance: N&C §7.4.1 (a a†|n⟩ = (n+1)|n⟩ below the cutoff); new.
/-- `a a† = diag(1, 2, …, N, 0)`. -/
theorem ann_mul_cre :
    ann N * cre N =
      Matrix.diagonal (fun i : Fin (N + 1) => if (i : ℕ) < N then ((i : ℕ) : ℂ) + 1 else 0) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [cre, Matrix.conjTranspose_apply]
  by_cases hi : (i : ℕ) < N
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
    · by_cases hij : i = j
      · subst hij
        simp only [ann_apply, ite_true, star_def, conj_ofReal]
        rw [sqrt_mul_self_cast _ (Nat.cast_nonneg _)]
        simp [hi]
      · have h2 : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        simp [ann_apply, h2, hij]
    · intro k _ hk
      have : ¬ ((k : ℕ) = (i : ℕ) + 1) := fun h => hk (Fin.ext (by simp [h]))
      simp [ann_apply, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro k _
      have : ¬ ((k : ℕ) = (i : ℕ) + 1) := by have := k.isLt; omega
      simp [ann_apply, this]

-- provenance: N&C §7.4.1 (a†a|n⟩ = n|n⟩); new.
/-- `a† a = diag(0, 1, …, N)`. -/
theorem cre_mul_ann : num N = Matrix.diagonal (fun i : Fin (N + 1) => ((i : ℕ) : ℂ)) := by
  ext i j
  rw [num, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [cre, Matrix.conjTranspose_apply]
  by_cases hi : 0 < (i : ℕ)
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · by_cases hij : i = j
      · subst hij
        have e : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
        simp only [ann_apply, ← e, ite_true, star_def, conj_ofReal]
        rw [sqrt_mul_self_cast _ (Nat.cast_nonneg _)]
        simp
      · have : ¬ ((j : ℕ) = (i : ℕ) - 1 + 1) := fun h => hij (Fin.ext (by omega))
        simp [ann_apply, this, hij]
    · intro k _ hk
      have : ¬ ((i : ℕ) = (k : ℕ) + 1) := fun h => hk (Fin.ext (by simp; omega))
      simp [ann_apply, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · have : (i : ℕ) = 0 := by omega
      by_cases hij : i = j
      · subst hij; simp [this]
      · simp [hij]
    · intro k _
      have : ¬ ((i : ℕ) = (k : ℕ) + 1) := by omega
      simp [ann_apply, this]

-- provenance: difference of `ann_mul_cre` and `cre_mul_ann`; new.
/-- **Truncated CCR**: `[a, a†] = 1 − (N + 1) |N⟩⟨N|`. -/
theorem ccr_trunc : ann N * cre N - cre N * ann N = 1 - ((N : ℂ) + 1) • topProj N := by
  rw [ann_mul_cre, show cre N * ann N = num N from rfl, cre_mul_ann]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, topProj,
    Matrix.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < N
    · have : ¬ (Fin.last N = i) := fun h => by rw [← h] at hi; simp at hi
      simp [hi, this]
    · have : Fin.last N = i := Fin.ext (by have := i.isLt; simp; omega)
      subst this
      simp
  · have : ¬ (Fin.last N = i ∧ Fin.last N = j) := fun h => hij (h.1.symm.trans h.2)
    simp [hij, this]

-- provenance: `ccr_trunc`, the defect lives only on row `N`; new.
/-- The CCR is **exact on the sector below the cutoff**: row `i < N` of `[a, a†]` is row `i` of `1`. -/
theorem ccr_trunc_sector (i j : Fin (N + 1)) (hi : (i : ℕ) < N) :
    (ann N * cre N - cre N * ann N) i j = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i j := by
  rw [ccr_trunc]
  have : ¬ (Fin.last N = i) := fun h => by rw [← h] at hi; simp at hi
  simp [topProj, this]

-- provenance: `a` maps |n⟩ to |n−1⟩, never onto |N⟩; new.
/-- `|N⟩⟨N| a = 0`: `a` never populates the top level. -/
theorem topProj_mul_ann : topProj N * ann N = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [topProj, Matrix.single_apply, ann_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with h1 h2 <;> simp_all
  have := j.isLt; obtain ⟨_, rfl⟩ := h1; simp at h2; omega

-- provenance: adjoint of `topProj_mul_ann`; new.
/-- `a† |N⟩⟨N| = 0`. -/
theorem cre_mul_topProj : cre N * topProj N = 0 := by
  have h := congrArg Matrix.conjTranspose (topProj_mul_ann N)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h
  have hP : (topProj N)ᴴ = topProj N := by
    ext i j
    by_cases h1 : Fin.last N = i <;> by_cases h2 : Fin.last N = j <;>
      simp [topProj, Matrix.single_apply, h1, h2]
  rw [hP] at h; exact h

-- provenance: N&C §7.4.1 ([a, N̂] = a), exact under truncation; new.
/-- `[a, a†a] = a` (exact on the truncated space). -/
theorem comm_ann_num : ann N * num N - num N * ann N = ann N := by
  have h : ann N * num N - num N * ann N = (ann N * cre N - cre N * ann N) * ann N := by
    simp only [num]; noncomm_ring
  rw [h, ccr_trunc, sub_mul, one_mul, smul_mul_assoc, topProj_mul_ann, smul_zero, sub_zero]

-- provenance: N&C §7.4.1 ([N̂, a†] = a†), exact under truncation; new.
/-- `[a†a, a†] = a†` (exact). -/
theorem comm_num_cre : num N * cre N - cre N * num N = cre N := by
  have h : num N * cre N - cre N * num N = cre N * (ann N * cre N - cre N * ann N) := by
    simp only [num]; noncomm_ring
  rw [h, ccr_trunc, mul_sub, mul_one, mul_smul_comm, cre_mul_topProj, smul_zero, sub_zero]

end Matrix

/-! ## Operator level: the mode as a quantum system -/

section Mode

variable (N : ℕ)

-- provenance: N&C §7.4.1 (truncated Fock space ≅ ℂ^(N+1)); Postulate 1 (`QSystem.ofModel`); new.
/-- One bosonic mode truncated at `N` photons, as a quantum system on `ℂ^(N+1)`. -/
abbrev modeSystem : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin (N + 1)))

-- provenance: Mathlib's ⋆-algebra equivalence `Matrix.toEuclideanCLM`, at `modeSystem N`; new.
/-- Matrices on `ℂ^(N+1)` as operators on the mode (a ⋆-algebra equivalence). -/
abbrev toOp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ≃⋆ₐ[ℂ] (modeSystem N →L[ℂ] modeSystem N) :=
  Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ)

-- provenance: matrix ↦ operator by `toOp`; new.
/-- The annihilation operator on `modeSystem N`. -/
def annOp : modeSystem N →L[ℂ] modeSystem N := toOp N (ann N)

-- provenance: as `annOp`; new.
/-- The creation operator on `modeSystem N`. -/
def creOp : modeSystem N →L[ℂ] modeSystem N := toOp N (cre N)

-- provenance: `toEuclideanCLM` preserves `star` (Mathlib `map_star`); new.
/-- `a†` is the Hilbert-space adjoint of `a`. -/
theorem adjoint_annOp : adjoint (annOp N) = creOp N := by
  rw [← star_eq_adjoint, annOp, creOp, ← map_star, Matrix.star_eq_conjTranspose]

-- provenance: a†a is Hermitian (Mathlib `Matrix.isHermitian_conjTranspose_mul_self`); new.
/-- The number operator `a†a` as an observable of the mode. -/
def numObs : Observable (modeSystem N) where
  op := toOp N (num N)
  selfAdjoint := by
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose,
      (Matrix.isHermitian_conjTranspose_mul_self (ann N)).eq]

-- provenance: unfolds `numObs`; `toEuclideanCLM` is multiplicative; new.
/-- The number observable is `a† a`. -/
theorem numObs_op : (numObs N).op = creOp N * annOp N := by
  rw [numObs, creOp, annOp, ← map_mul]

-- provenance: `ccr_trunc` transported by `toEuclideanCLM`; new.
/-- **Truncated CCR on the mode**: `[a, a†] = 1 − (N + 1) |N⟩⟨N|` as operators. -/
theorem ccr_trunc_op :
    annOp N * creOp N - creOp N * annOp N =
      1 - ((N : ℂ) + 1) • toOp N (topProj N) := by
  rw [annOp, creOp, ← map_mul, ← map_mul, ← map_sub, ccr_trunc, map_sub, map_one, map_smul]

-- provenance: `no_ccr_finiteDim` transported by `toEuclideanCLM.symm`; new.
/-- No pair of operators on the mode satisfies the exact CCR. -/
theorem no_ccr_mode (A B : modeSystem N →L[ℂ] modeSystem N) : A * B - B * A ≠ 1 := by
  intro h
  apply no_ccr_finiteDim ((toOp N).symm A) ((toOp N).symm B)
  rw [← map_mul, ← map_mul, ← map_sub, h, map_one]

end Mode

-- provenance: trace argument (Mathlib `LinearMap.trace_mul_comm`, `LinearMap.trace_one`,
-- `Module.finrank_pos`); new.
/-- **No CCR on any nonzero quantum system**: `[A, B] = 1` fails for operators on a nontrivial
`QSystem` (its state space is finite-dimensional). -/
theorem no_ccr {S : QSystem} [Nontrivial S.space] (A B : S →L[ℂ] S) : A * B - B * A ≠ 1 := by
  intro h
  have h1 := congrArg (fun X : S →L[ℂ] S => LinearMap.trace ℂ S (X : S →ₗ[ℂ] S)) h
  have h2 : ((A * B - B * A : S →L[ℂ] S) : S →ₗ[ℂ] S) =
      (A : S →ₗ[ℂ] S) * (B : S →ₗ[ℂ] S) - (B : S →ₗ[ℂ] S) * (A : S →ₗ[ℂ] S) := rfl
  have h3 : ((1 : S →L[ℂ] S) : S →ₗ[ℂ] S) = 1 := rfl
  simp only [h2, h3, map_sub, LinearMap.trace_mul_comm ℂ (A : S →ₗ[ℂ] S), sub_self,
    LinearMap.trace_one] at h1
  have hpos : 0 < Module.finrank ℂ S := Module.finrank_pos
  exact absurd h1.symm (by exact_mod_cast hpos.ne')

/-! ## Two modes (Postulate 4) -/

section TwoMode

variable (N M : ℕ)

-- provenance: N&C §2.2.8 Postulate 4 (composite of two modes); new.
/-- Two truncated modes, `modeSystem N ⊗ modeSystem M`. -/
abbrev twoMode : QSystem := modeSystem N ⊗ modeSystem M

-- provenance: a ⊗ I (N&C §2.1.7); new.
/-- Annihilation on the left mode, `a ⊗ I`. -/
def annL : twoMode N M →L[ℂ] twoMode N M := TensorProduct.mapL (annOp N) 1

-- provenance: I ⊗ b (N&C §2.1.7); new.
/-- Annihilation on the right mode, `I ⊗ b`. -/
def annR : twoMode N M →L[ℂ] twoMode N M := TensorProduct.mapL 1 (annOp M)

-- provenance: a† ⊗ I; new.
/-- Creation on the left mode, `a† ⊗ I`. -/
def creL : twoMode N M →L[ℂ] twoMode N M := TensorProduct.mapL (creOp N) 1

-- provenance: I ⊗ b†; new.
/-- Creation on the right mode, `I ⊗ b†`. -/
def creR : twoMode N M →L[ℂ] twoMode N M := TensorProduct.mapL 1 (creOp M)

-- provenance: (f ⊗ I)(I ⊗ g) = f ⊗ g = (I ⊗ g)(f ⊗ I) (Mathlib `TensorProduct.mapL_mul`); new.
/-- Operators on different modes commute. -/
theorem commute_mapL_left_right (f : modeSystem N →L[ℂ] modeSystem N)
    (g : modeSystem M →L[ℂ] modeSystem M) :
    Commute (TensorProduct.mapL f (1 : modeSystem M →L[ℂ] modeSystem M) : twoMode N M →L[ℂ] _)
      (TensorProduct.mapL (1 : modeSystem N →L[ℂ] modeSystem N) g) := by
  change _ * _ = _ * _
  rw [← TensorProduct.mapL_mul, ← TensorProduct.mapL_mul, mul_one, one_mul, mul_one, one_mul]

-- provenance: `commute_mapL_left_right`; new.
/-- `[a ⊗ I, I ⊗ b] = 0`. -/
theorem commute_annL_annR : Commute (annL N M) (annR N M) := commute_mapL_left_right N M _ _

-- provenance: `commute_mapL_left_right`; new.
/-- `[a ⊗ I, I ⊗ b†] = 0`: the cross CCR between different modes vanishes. -/
theorem commute_annL_creR : Commute (annL N M) (creR N M) := commute_mapL_left_right N M _ _

-- provenance: `ccr_trunc_op` tensored with the identity (Mathlib `TensorProduct.mapL_mul`,
-- `TensorProduct.mapL_add_left`); new.
/-- **Truncated CCR on the left mode**: `[a ⊗ I, a† ⊗ I] = (1 − (N+1)|N⟩⟨N|) ⊗ I`. -/
theorem ccr_trunc_left :
    annL N M * creL N M - creL N M * annL N M =
      TensorProduct.mapL (annOp N * creOp N - creOp N * annOp N) 1 := by
  have h1 : annL N M * creL N M =
      TensorProduct.mapL (annOp N * creOp N) (1 : modeSystem M →L[ℂ] modeSystem M) := by
    have := TensorProduct.mapL_mul (annOp N) (creOp N) (1 : modeSystem M →L[ℂ] modeSystem M) 1
    rw [mul_one] at this
    exact this.symm
  have h2 : creL N M * annL N M =
      TensorProduct.mapL (creOp N * annOp N) (1 : modeSystem M →L[ℂ] modeSystem M) := by
    have := TensorProduct.mapL_mul (creOp N) (annOp N) (1 : modeSystem M →L[ℂ] modeSystem M) 1
    rw [mul_one] at this
    exact this.symm
  have h3 := TensorProduct.mapL_add_left (annOp N * creOp N - creOp N * annOp N)
    (creOp N * annOp N) (1 : modeSystem M →L[ℂ] modeSystem M)
  rw [sub_add_cancel] at h3
  rw [h1, h2, h3]
  exact add_sub_cancel_right _ _

end TwoMode

end AxQM.Bosonic
