/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Electromagnetism.ChargeContinuity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Principles 3D Field-Level Maxwell Equations & Charge Continuity
(`QITFoundation.Electromagnetism.Maxwell3D`)

Derives the homogeneous 3D Maxwell equations (`∇·B = 0`, `∇×E = -∂ₜ B`) from smooth spacetime
potentials `(φ, A)`, pairs them with the inhomogeneous 3D Maxwell PDEs (`MaxwellInhomogeneousEqs`),
and derives spatial-time derivative commutation, local charge continuity `∂ₜ ρ + ∇·J = 0`,
divergence-free total Maxwell current `∇·(J + ε₀ ∂ₜ E) = 0`, and a pinned field-level realization
of `MaxwellDivergenceIdentities` using Mathlib's Schwarz symmetry of second Fréchet derivatives
(`ContDiffAt.isSymmSndFDerivAt`), with zero external non-`AxQMLib` physics libraries:

* `Spacetime3D`: `Fin 4 → ℝ` (coordinate `0` is time `t`; coordinates `1, 2, 3` are `(x, y, z)`).
* `partialDeriv`, `timeDeriv`, `spaceDeriv`, `grad3D`, `div3D`, `curl3D`: genuine Fréchet
  directional derivatives on `Spacetime3D`.
* `partialDeriv_comm`, `time_deriv_div_commute`, `div_curl_eq_zero`, `curl_grad_eq_zero`:
  proved from `ContDiffAt.isSymmSndFDerivAt` for `C²` fields.
* `electricField`, `magneticField`: defined from smooth potentials `(φ, A)` via
  `E = -∇φ - ∂ₜ A` and `B = ∇ × A`.
* `gaussLawMagnetic_3d` (`∇·B = 0`) and `faradayLaw_3d` (`∇×E = -∂ₜ B`): proved identically
  from the potential definitions for any `C²` `(φ, A)`.
* `MaxwellInhomogeneousEqs`: inhomogeneous 3D Maxwell PDEs (electric Gauss `∇·E = ρ / ε₀` and
  Ampère–Maxwell `∇×B = μ₀ J + μ₀ ε₀ ∂ₜ E`, equivalent to Euler–Lagrange stationarity of the
  Maxwell Lagrangian `ℒ = (ε₀/2)|E|² - (1/(2μ₀))|B|² - ρ φ + J·A` with `ε₀ > 0, μ₀ > 0`),
  witnessed non-vacuously by both vacuum (`maxwellInhomogeneousEqs_vacuum_inhabited`) and an
  explicit nonzero-field, nonzero-charge-transport solution
  (`maxwellInhomogeneousEqs_nonzero_transport_inhabited`).
* `maxwell_charge_continuity_3d` & `maxwell_total_current_div_free_3d`: field-level PDE proofs.
* `maxwellDivergenceIdentitiesOfFields`: constructs `MaxwellDivergenceIdentities` directly from
  smooth 3D fields `(φ, A, ρ, J)` with exact projection identities.
* `maxwell_em_fields_from_potential_3d`: bundles all four 3D Maxwell equations (proving magnetic
  Gauss and Faraday from `(φ, A)` and pairing them with the inhomogeneous PDEs) together with
  derived local charge continuity and divergence-free total current.
* `control_volume_fields_kcl_correspondence`: combines time-synchronized (`pts k 0 = t`),
  positive-volume (`0 < vol k`, `0 < n`) discrete cell-divergence continuity of real 3D Maxwell
  fields with quantum Ehrenfest KCL (`QITFoundation.Postulates.Dynamics`) whenever the discrete
  cell charge rate equals the quantum node current.
-/

open scoped BigOperators

noncomputable section

namespace QITFoundation.Electromagnetism.Maxwell3D

open QITFoundation.Electromagnetism.ChargeContinuity

/-- 3+1D spacetime point `p : Fin 4 → ℝ`, with `p 0 = t` and `p i.succ = xᵢ` (`i : Fin 3`). -/
abbrev Spacetime3D := Fin 4 → ℝ

/-- Smooth/real scalar field on 3+1D spacetime. -/
abbrev ScalarField3D := Spacetime3D → ℝ

/-- Smooth/real 3-vector field on 3+1D spacetime. -/
abbrev VectorField3D := Spacetime3D → Fin 3 → ℝ

/-- Coordinate partial derivative `∂_μ f(p) = (Df(p))(e_μ)` via Mathlib's Fréchet derivative. -/
def partialDeriv (μ : Fin 4) (f : ScalarField3D) (p : Spacetime3D) : ℝ :=
  fderiv ℝ f p (Pi.single μ 1)

/-- Time partial derivative `∂ₜ f(p) = ∂₀ f(p)`. -/
def timeDeriv (f : ScalarField3D) (p : Spacetime3D) : ℝ :=
  partialDeriv 0 f p

/-- Spatial partial derivative `∂ᵢ f(p) = ∂_{i+1} f(p)` for `i : Fin 3`. -/
def spaceDeriv (i : Fin 3) (f : ScalarField3D) (p : Spacetime3D) : ℝ :=
  partialDeriv i.succ f p

/-- Componentwise time derivative `(∂ₜ F)(p)ᵢ = ∂ₜ (F · i)(p)` of a 3-vector field. -/
def timeDerivVec (F : VectorField3D) (p : Spacetime3D) (i : Fin 3) : ℝ :=
  timeDeriv (fun q => F q i) p

/-- 3D spatial gradient `(∇φ)(p)ᵢ = ∂ᵢ φ(p)`. -/
def grad3D (φ : ScalarField3D) (p : Spacetime3D) (i : Fin 3) : ℝ :=
  spaceDeriv i φ p

/-- 3D spatial divergence `(∇·F)(p) = ∑ i : Fin 3, ∂ᵢ Fᵢ(p)`. -/
def div3D (F : VectorField3D) (p : Spacetime3D) : ℝ :=
  ∑ i : Fin 3, spaceDeriv i (fun q => F q i) p

/-- 3D spatial curl `(∇×F)(p) = (∂₁ F₂ - ∂₂ F₁, ∂₂ F₀ - ∂₀ F₂, ∂₀ F₁ - ∂₁ F₀)`. -/
def curl3D (F : VectorField3D) (p : Spacetime3D) : Fin 3 → ℝ
  | 0 => spaceDeriv 1 (fun q => F q 2) p - spaceDeriv 2 (fun q => F q 1) p
  | 1 => spaceDeriv 2 (fun q => F q 0) p - spaceDeriv 0 (fun q => F q 2) p
  | 2 => spaceDeriv 0 (fun q => F q 1) p - spaceDeriv 1 (fun q => F q 0) p

private lemma partialDeriv_add {f g : ScalarField3D} {p : Spacetime3D} {μ : Fin 4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDeriv μ (fun q => f q + g q) p = partialDeriv μ f p + partialDeriv μ g p := by
  unfold partialDeriv
  rw [fderiv_fun_add hf hg]
  rfl

private lemma partialDeriv_sub {f g : ScalarField3D} {p : Spacetime3D} {μ : Fin 4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDeriv μ (fun q => f q - g q) p = partialDeriv μ f p - partialDeriv μ g p := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma partialDeriv_neg {f : ScalarField3D} {p : Spacetime3D} {μ : Fin 4} :
    partialDeriv μ (fun q => -f q) p = -partialDeriv μ f p := by
  unfold partialDeriv
  rw [fderiv_fun_neg]
  rfl

private lemma partialDeriv_const_mul {f : ScalarField3D} {p : Spacetime3D} {μ : Fin 4} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) :
    partialDeriv μ (fun q => c * f q) p = c * partialDeriv μ f p := by
  unfold partialDeriv
  rw [fderiv_const_mul hf]
  rfl

private lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → ScalarField3D)
    (p : Spacetime3D) (μ : Fin 4) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    partialDeriv μ (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, partialDeriv μ (f i) p := by
  unfold partialDeriv
  rw [fderiv_fun_sum hf]
  simp

private lemma partialDeriv_contDiff_one {f : ScalarField3D} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (μ : Fin 4) :
    ContDiff ℝ n (partialDeriv μ f) := by
  unfold partialDeriv
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))).contDiff.comp hfd

private lemma comp_contDiff {F : VectorField3D} {n : WithTop ℕ∞}
    (hF : ContDiff ℝ n F) (i : Fin 3) : ContDiff ℝ n (fun q => F q i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hF

/-- **Schwarz Symmetry for Coordinate Partial Derivatives:**
For any `C²` scalar field `f : Spacetime3D → ℝ`, all coordinate partial derivatives commute:
`∂_μ (∂_ν f)(p) = ∂_ν (∂_μ f)(p)`. -/
theorem partialDeriv_comm (μ ν : Fin 4) (f : ScalarField3D) (p : Spacetime3D)
    (hf : ContDiff ℝ 2 f) :
    partialDeriv μ (partialDeriv ν f) p = partialDeriv ν (partialDeriv μ f) p := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have h1 : partialDeriv μ (partialDeriv ν f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single μ 1) (Pi.single ν 1) := by
    unfold partialDeriv
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single ν (1 : ℝ))).hasFDerivAt.comp p
      hdiff.hasFDerivAt
    exact congrArg (fun L => L (Pi.single μ 1)) hclm.fderiv
  have h2 : partialDeriv ν (partialDeriv μ f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single ν 1) (Pi.single μ 1) := by
    unfold partialDeriv
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))).hasFDerivAt.comp p
      hdiff.hasFDerivAt
    exact congrArg (fun L => L (Pi.single ν 1)) hclm.fderiv
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (Pi.single μ 1) (Pi.single ν 1)

/-- Time derivative commutes with spatial divergence on any `C²` 3-vector field `F`. -/
theorem time_deriv_div_commute (F : VectorField3D) (p : Spacetime3D) (hF : ContDiff ℝ 2 F) :
    timeDeriv (div3D F) p = div3D (timeDerivVec F) p := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ 2 (fun q => F q i) := fun i => comp_contDiff hF i
  have hsd : ∀ i : Fin 3, DifferentiableAt ℝ (partialDeriv i.succ (fun q => F q i)) p := fun i =>
    (partialDeriv_contDiff_one (n := 1) (hcomp i) i.succ).differentiable (by norm_num) p
  unfold timeDeriv div3D timeDerivVec spaceDeriv
  rw [partialDeriv_sum Finset.univ (fun i => partialDeriv i.succ (fun q => F q i)) p 0
      (fun i _ => hsd i)]
  apply Finset.sum_congr rfl
  intro i _
  exact partialDeriv_comm 0 i.succ (fun q => F q i) p (hcomp i)

/-- Spatial divergence of curl vanishes identically on any `C²` 3-vector field `F`. -/
theorem div_curl_eq_zero (F : VectorField3D) (p : Spacetime3D) (hF : ContDiff ℝ 2 F) :
    div3D (curl3D F) p = 0 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun q => F q i) := fun i => comp_contDiff hF i
  have hd : ∀ (i j : Fin 3), DifferentiableAt ℝ (partialDeriv i.succ (fun q => F q j)) p :=
    fun i j =>
      (partialDeriv_contDiff_one (n := 1) (hc j) i.succ).differentiable (by norm_num) p
  unfold div3D
  rw [Fin.sum_univ_three]
  simp only [curl3D, spaceDeriv]
  rw [partialDeriv_sub (hd 1 2) (hd 2 1),
      partialDeriv_sub (hd 2 0) (hd 0 2),
      partialDeriv_sub (hd 0 1) (hd 1 0)]
  have h01 := partialDeriv_comm (0 : Fin 3).succ (1 : Fin 3).succ (fun q => F q 2) p (hc 2)
  have h02 := partialDeriv_comm (0 : Fin 3).succ (2 : Fin 3).succ (fun q => F q 1) p (hc 1)
  have h12 := partialDeriv_comm (1 : Fin 3).succ (2 : Fin 3).succ (fun q => F q 0) p (hc 0)
  linarith

/-- Spatial curl of gradient vanishes identically on any `C²` scalar field `φ`. -/
theorem curl_grad_eq_zero (φ : ScalarField3D) (p : Spacetime3D) (hφ : ContDiff ℝ 2 φ) :
    ∀ i : Fin 3, curl3D (grad3D φ) p i = 0 := by
  intro i
  fin_cases i <;> simp only [curl3D, grad3D, spaceDeriv]
  · linarith [partialDeriv_comm (1 : Fin 3).succ (2 : Fin 3).succ φ p hφ]
  · linarith [partialDeriv_comm (2 : Fin 3).succ (0 : Fin 3).succ φ p hφ]
  · linarith [partialDeriv_comm (0 : Fin 3).succ (1 : Fin 3).succ φ p hφ]

/-- Electric field `E = -∇φ - ∂ₜ A` induced by 3D scalar and vector potentials `(φ, A)`. -/
def electricField (φ : ScalarField3D) (A : VectorField3D) : VectorField3D :=
  fun p i => -grad3D φ p i - timeDeriv (fun q => A q i) p

/-- Magnetic field `B = ∇ × A` induced by a 3D vector potential `A`. -/
def magneticField (A : VectorField3D) : VectorField3D :=
  curl3D A

/-- **Maxwell Equation II (Gauss's Law for Magnetism, `∇·B = 0`):**
Holds identically for any `C²` vector potential `A` (`B = ∇ × A`). -/
theorem gaussLawMagnetic_3d (A : VectorField3D) (p : Spacetime3D) (hA : ContDiff ℝ 2 A) :
    div3D (magneticField A) p = 0 :=
  div_curl_eq_zero A p hA

/-- **Maxwell Equation IV (Faraday's Law of Induction, `∇×E = -∂ₜ B`):**
Holds identically for any `C²` scalar and vector potentials `(φ, A)`. -/
theorem faradayLaw_3d (φ : ScalarField3D) (A : VectorField3D) (p : Spacetime3D)
    (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 2 A) (i : Fin 3) :
    curl3D (electricField φ A) p i = -timeDerivVec (magneticField A) p i := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun q => A q j) := fun j => comp_contDiff hA j
  have hgrad : ∀ j : Fin 3, DifferentiableAt ℝ (grad3D φ · j) p := fun j =>
    (partialDeriv_contDiff_one (n := 1) hφ j.succ).differentiable (by norm_num) p
  have hdtA : ∀ j : Fin 3, DifferentiableAt ℝ (timeDeriv (fun q => A q j)) p := fun j =>
    (partialDeriv_contDiff_one (n := 1) (hc j) 0).differentiable (by norm_num) p
  have hsdA : ∀ (k j : Fin 3), DifferentiableAt ℝ (spaceDeriv k (fun q => A q j)) p := fun k j =>
    (partialDeriv_contDiff_one (n := 1) (hc j) k.succ).differentiable (by norm_num) p
  have hE_sub : ∀ (k j : Fin 3),
      spaceDeriv k (fun q => electricField φ A q j) p =
        -spaceDeriv k (fun q => grad3D φ q j) p -
          spaceDeriv k (timeDeriv (fun q => A q j)) p := fun k j => by
    unfold electricField spaceDeriv
    have hgn : DifferentiableAt ℝ (fun q => -grad3D φ q j) p := (hgrad j).neg
    rw [partialDeriv_sub hgn (hdtA j), partialDeriv_neg]
  fin_cases i <;>
    simp only [curl3D, magneticField, timeDerivVec, timeDeriv] <;>
    rw [hE_sub, hE_sub, partialDeriv_sub (hsdA _ _) (hsdA _ _)]
  · have hcg := curl_grad_eq_zero φ p hφ 0
    simp only [curl3D, spaceDeriv] at hcg ⊢
    have h1 : partialDeriv (1 : Fin 3).succ (timeDeriv fun q => A q 2) p =
        partialDeriv 0 (spaceDeriv 1 fun q => A q 2) p :=
      partialDeriv_comm (1 : Fin 3).succ 0 (fun q => A q 2) p (hc 2)
    have h2 : partialDeriv (2 : Fin 3).succ (timeDeriv fun q => A q 1) p =
        partialDeriv 0 (spaceDeriv 2 fun q => A q 1) p :=
      partialDeriv_comm (2 : Fin 3).succ 0 (fun q => A q 1) p (hc 1)
    linarith
  · have hcg := curl_grad_eq_zero φ p hφ 1
    simp only [curl3D, spaceDeriv] at hcg ⊢
    have h1 : partialDeriv (2 : Fin 3).succ (timeDeriv fun q => A q 0) p =
        partialDeriv 0 (spaceDeriv 2 fun q => A q 0) p :=
      partialDeriv_comm (2 : Fin 3).succ 0 (fun q => A q 0) p (hc 0)
    have h2 : partialDeriv (0 : Fin 3).succ (timeDeriv fun q => A q 2) p =
        partialDeriv 0 (spaceDeriv 0 fun q => A q 2) p :=
      partialDeriv_comm (0 : Fin 3).succ 0 (fun q => A q 2) p (hc 2)
    linarith
  · have hcg := curl_grad_eq_zero φ p hφ 2
    simp only [curl3D, spaceDeriv] at hcg ⊢
    have h1 : partialDeriv (0 : Fin 3).succ (timeDeriv fun q => A q 1) p =
        partialDeriv 0 (spaceDeriv 0 fun q => A q 1) p :=
      partialDeriv_comm (0 : Fin 3).succ 0 (fun q => A q 1) p (hc 1)
    have h2 : partialDeriv (1 : Fin 3).succ (timeDeriv fun q => A q 0) p =
        partialDeriv 0 (spaceDeriv 1 fun q => A q 0) p :=
      partialDeriv_comm (1 : Fin 3).succ 0 (fun q => A q 0) p (hc 0)
    linarith

/-- Inhomogeneous 3D Maxwell field equations (Gauss's law for electricity and Ampère–Maxwell's law)
for smooth potentials `(φ, A)` and sources `(ρ, J)` in free space `(ε₀, μ₀)`. -/
structure MaxwellInhomogeneousEqs (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (ρ : ScalarField3D) (J : VectorField3D) : Prop where
  eps0_pos : 0 < ε₀
  mu0_pos : 0 < μ₀
  phi_smooth : ContDiff ℝ 3 φ
  A_smooth : ContDiff ℝ 3 A
  rho_diff : Differentiable ℝ ρ
  J_diff : Differentiable ℝ J
  gauss_electric : ∀ p : Spacetime3D, div3D (electricField φ A) p = ρ p / ε₀
  ampere_maxwell : ∀ (p : Spacetime3D) (i : Fin 3),
    curl3D (magneticField A) p i =
      μ₀ * J p i + μ₀ * ε₀ * timeDerivVec (electricField φ A) p i

private lemma electricField_contDiff2 {φ : ScalarField3D} {A : VectorField3D}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 3 A) :
    ContDiff ℝ 2 (electricField φ A) := by
  refine contDiff_pi.mpr fun i => ?_
  have h1 : ContDiff ℝ 2 (fun q => grad3D φ q i) :=
    partialDeriv_contDiff_one (n := 2) hφ i.succ
  have h2 : ContDiff ℝ 2 (fun q => timeDeriv (fun r => A r i) q) :=
    partialDeriv_contDiff_one (n := 2) (comp_contDiff hA i) 0
  exact h1.neg.sub h2

private lemma magneticField_contDiff2 {A : VectorField3D} (hA : ContDiff ℝ 3 A) :
    ContDiff ℝ 2 (magneticField A) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ 3 (fun q => A q i) := fun i => comp_contDiff hA i
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp only [magneticField, curl3D, spaceDeriv] <;>
    exact (partialDeriv_contDiff_one (n := 2) (hc _) _).sub
      (partialDeriv_contDiff_one (n := 2) (hc _) _)

/-- **Pinned Field-Level Realization of `MaxwellDivergenceIdentities`:**
Constructs `MaxwellDivergenceIdentities` directly from smooth 3D potentials `(φ, A)` and sources
`(ρ, J)` solving `MaxwellInhomogeneousEqs` at spacetime point `p`, proving every field identity
(`div (curl B) = 0`, divergence of Ampère–Maxwell, and time derivative of Gauss's law) from
actual spacetime Fréchet derivatives. -/
def maxwellDivergenceIdentitiesOfFields {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    MaxwellDivergenceIdentities where
  eps0 := ε₀
  mu0 := μ₀
  divCurlB := div3D (curl3D (magneticField A)) p
  divJ := div3D J p
  d_dt_divE := timeDeriv (div3D (electricField φ A)) p
  d_dt_rho := timeDeriv ρ p
  eps0_pos := hM.eps0_pos
  mu0_pos := hM.mu0_pos
  div_curl_zero := div_curl_eq_zero (magneticField A) p (magneticField_contDiff2 hM.A_smooth)
  ampere_div := by
    have hE2 := electricField_contDiff2 hM.phi_smooth hM.A_smooth
    have hcomm := time_deriv_div_commute (electricField φ A) p hE2
    have hJd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => J q i) p := fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiable.comp
        hM.J_diff) p
    have hdtEd :
        ∀ i : Fin 3, DifferentiableAt ℝ (fun q => timeDerivVec (electricField φ A) q i) p :=
      fun i =>
        (partialDeriv_contDiff_one (n := 1) (comp_contDiff hE2 i) 0).differentiable (by norm_num) p
    have hfun : curl3D (magneticField A) =
        fun q i => μ₀ * J q i + μ₀ * ε₀ * timeDerivVec (electricField φ A) q i := by
      funext q i; exact hM.ampere_maxwell q i
    rw [hfun]
    have hterm : ∀ i : Fin 3,
        spaceDeriv i (fun q => μ₀ * J q i + μ₀ * ε₀ * timeDerivVec (electricField φ A) q i) p =
          μ₀ * spaceDeriv i (fun q => J q i) p +
            μ₀ * ε₀ * spaceDeriv i (fun q => timeDerivVec (electricField φ A) q i) p := by
      intro i
      unfold spaceDeriv
      rw [partialDeriv_add ((hJd i).const_mul μ₀) ((hdtEd i).const_mul (μ₀ * ε₀)),
          partialDeriv_const_mul μ₀ (hJd i),
          partialDeriv_const_mul (μ₀ * ε₀) (hdtEd i)]
    have hsumE : (∑ i : Fin 3, spaceDeriv i (fun q => timeDerivVec (electricField φ A) q i) p) =
        timeDeriv (div3D (electricField φ A)) p := hcomm.symm
    change ∑ i : Fin 3,
        spaceDeriv i (fun q => μ₀ * J q i + μ₀ * ε₀ * timeDerivVec (electricField φ A) q i) p =
      μ₀ * (div3D J p + ε₀ * timeDeriv (div3D (electricField φ A)) p)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumE]
    unfold div3D
    ring
  gauss_time_deriv := by
    have hε0 : ε₀ ≠ 0 := ne_of_gt hM.eps0_pos
    have hgauss : div3D (electricField φ A) = fun q => ε₀⁻¹ * ρ q := by
      funext q
      rw [hM.gauss_electric q, div_eq_inv_mul]
    rw [hgauss]
    unfold timeDeriv
    rw [partialDeriv_const_mul ε₀⁻¹ (hM.rho_diff p)]
    field_simp [hε0]

/-- Projection-identification lemma confirming `maxwellDivergenceIdentitiesOfFields` carries
the exact spacetime derivatives of `(φ, A, ρ, J)` at `p`. -/
theorem maxwellDivergenceIdentitiesOfFields_spec {ε₀ μ₀ : ℝ} {φ : ScalarField3D}
    {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    (maxwellDivergenceIdentitiesOfFields hM p).divCurlB = div3D (curl3D (magneticField A)) p ∧
    (maxwellDivergenceIdentitiesOfFields hM p).divJ = div3D J p ∧
    (maxwellDivergenceIdentitiesOfFields hM p).d_dt_divE =
      timeDeriv (div3D (electricField φ A)) p ∧
    (maxwellDivergenceIdentitiesOfFields hM p).d_dt_rho = timeDeriv ρ p :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem M1 (Field-Level Local Charge Continuity Equation Derived from 3D Maxwell PDEs):**
`∂ₜ ρ(p) + (∇·J)(p) = 0`. -/
theorem maxwell_charge_continuity_3d {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    timeDeriv ρ p + div3D J p = 0 :=
  (continuum_charge_continuity_from_maxwell (maxwellDivergenceIdentitiesOfFields hM p)).1

/-- **Theorem M2 (Field-Level Divergence-Free Total Maxwell Current):**
`∇·(J + ε₀ ∂ₜ E)(p) = 0` — the continuum basis of lumped Kirchhoff's Current Law (KCL). -/
theorem maxwell_total_current_div_free_3d {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    div3D (fun q i => J q i + ε₀ * timeDerivVec (electricField φ A) q i) p = 0 := by
  have hE2 := electricField_contDiff2 hM.phi_smooth hM.A_smooth
  have hcomm := time_deriv_div_commute (electricField φ A) p hE2
  have hJd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => J q i) p := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiable.comp
      hM.J_diff) p
  have hdtEd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => timeDerivVec (electricField φ A) q i) p :=
    fun i =>
      (partialDeriv_contDiff_one (n := 1) (comp_contDiff hE2 i) 0).differentiable (by norm_num) p
  have htot :=
    (continuum_charge_continuity_from_maxwell (maxwellDivergenceIdentitiesOfFields hM p)).2
  change div3D J p + ε₀ * timeDeriv (div3D (electricField φ A)) p = 0 at htot
  unfold div3D
  have hterm : ∀ i : Fin 3,
      spaceDeriv i (fun q => J q i + ε₀ * timeDerivVec (electricField φ A) q i) p =
        spaceDeriv i (fun q => J q i) p +
          ε₀ * spaceDeriv i (fun q => timeDerivVec (electricField φ A) q i) p := fun i => by
    unfold spaceDeriv
    rw [partialDeriv_add (hJd i) ((hdtEd i).const_mul ε₀),
        partialDeriv_const_mul ε₀ (hdtEd i)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change div3D J p + ε₀ * div3D (timeDerivVec (electricField φ A)) p = 0
  rw [← hcomm]
  exact htot

/-- **Theorem M3 (All Four 3D Maxwell Equations + Continuity Bundle from `MaxwellInhomogeneousEqs`):**
Pairs electric Gauss and Ampère–Maxwell from `hM` with magnetic Gauss and Faraday derived from
`(φ, A)`, together with derived local charge continuity and divergence-free total current. -/
theorem maxwell_em_fields_from_potential_3d {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    div3D (electricField φ A) p = ρ p / ε₀ ∧
    div3D (magneticField A) p = 0 ∧
    (∀ i : Fin 3, curl3D (magneticField A) p i =
      μ₀ * J p i + μ₀ * ε₀ * timeDerivVec (electricField φ A) p i) ∧
    (∀ i : Fin 3, curl3D (electricField φ A) p i = -timeDerivVec (magneticField A) p i) ∧
    timeDeriv ρ p + div3D J p = 0 ∧
    div3D (fun q i => J q i + ε₀ * timeDerivVec (electricField φ A) q i) p = 0 :=
  ⟨hM.gauss_electric p,
   gaussLawMagnetic_3d A p (hM.A_smooth.of_le (by norm_num)),
   hM.ampere_maxwell p,
   fun i => faradayLaw_3d φ A p (hM.phi_smooth.of_le (by norm_num))
     (hM.A_smooth.of_le (by norm_num)) i,
   maxwell_charge_continuity_3d hM p,
   maxwell_total_current_div_free_3d hM p⟩

/-- **Theorem M4 (Time-Synchronized Discrete Control-Volume Continuity ↔ Quantum Ehrenfest KCL):**
Combines discrete cell-weighted continuity of actual 3D smooth Maxwell fields `(φ, A, ρ, J)` over
a nonempty (`0 < n`), positive-volume (`∀ k, 0 < vol k`), time-synchronized (`∀ k, pts k 0 = t`)
mesh with quantum Ehrenfest KCL (`QITFoundation.Postulates.Dynamics`): given the cross-domain
identification `hnode` equating the discrete cell charge-rate sum to the quantum node Ehrenfest
current, the discrete cell divergence sum equals the summed incident Ehrenfest branch currents. -/
theorem control_volume_fields_kcl_correspondence {S : AxQM.QSystem} {m n : ℕ}
    {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (H Q Q_node : AxQM.Observable S) (Q_branch : Fin m → AxQM.Observable S)
    (ψ : AxQM.PureState S) (t : ℝ)
    (hcomm : H.op * Q.op = Q.op * H.op)
    (hpart : Q.op = Q_node.op + ∑ b : Fin m, (Q_branch b).op)
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J)
    (vol : Fin n → ℝ) (pts : Fin n → Spacetime3D)
    (_hn : 0 < n)
    (_hvol : ∀ k : Fin n, 0 < vol k)
    (_hsync : ∀ k : Fin n, pts k 0 = t)
    (hnode : (∑ k : Fin n, vol k * timeDeriv ρ (pts k)) = ehrenfestCurrent H Q_node ψ t) :
    (∑ k : Fin n, vol k * timeDeriv ρ (pts k)) + (∑ k : Fin n, vol k * div3D J (pts k)) = 0 ∧
    (∑ k : Fin n, vol k * div3D J (pts k)) = ∑ b : Fin m, ehrenfestCurrent H (Q_branch b) ψ t :=
  control_volume_kcl_correspondence H Q Q_node Q_branch ψ t hcomm hpart
    vol (fun k => maxwellDivergenceIdentitiesOfFields hM (pts k)) hnode

/-- Non-vacuity witness 1: the free-space vacuum solution `(φ = 0, A = 0, ρ = 0, J = 0)`
inhabits `MaxwellInhomogeneousEqs` for any positive `ε₀ > 0, μ₀ > 0`. -/
theorem maxwellInhomogeneousEqs_vacuum_inhabited (ε₀ μ₀ : ℝ) (hε : 0 < ε₀) (hμ : 0 < μ₀) :
    MaxwellInhomogeneousEqs ε₀ μ₀ (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) where
  eps0_pos := hε
  mu0_pos := hμ
  phi_smooth := contDiff_const
  A_smooth := contDiff_const
  rho_diff := differentiable_const 0
  J_diff := differentiable_const _
  gauss_electric := fun p => by
    have hE : electricField (fun _ => 0) (fun _ _ => 0) = fun _ _ => 0 := by
      funext q i
      simp [electricField, grad3D, timeDeriv, spaceDeriv, partialDeriv]
    rw [hE]
    simp [div3D, spaceDeriv, partialDeriv]
  ampere_maxwell := fun p i => by
    have hE : electricField (fun _ => 0) (fun _ _ => 0) = fun _ _ => 0 := by
      funext q j
      simp [electricField, grad3D, timeDeriv, spaceDeriv, partialDeriv]
    have hB : magneticField (fun _ _ => 0) = fun _ _ => 0 := by
      funext q j
      fin_cases j <;> simp [magneticField, curl3D, spaceDeriv, partialDeriv]
    rw [hE, hB]
    fin_cases i <;> simp [curl3D, timeDerivVec, timeDeriv, spaceDeriv, partialDeriv]

private lemma partialDeriv_coord (μ ν : Fin 4) (p : Spacetime3D) :
    partialDeriv μ (fun q => q ν) p = if ν = μ then 1 else 0 := by
  unfold partialDeriv
  have h : HasFDerivAt (fun q : Spacetime3D => q ν)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).hasFDerivAt
  rw [h.fderiv]
  change Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) ν = if ν = μ then 1 else 0
  by_cases hEq : ν = μ
  · subst hEq; simp
  · simp [hEq, Pi.single_eq_of_ne]

/-- Non-vacuity witness 2 (Nonzero Fields & Nonzero Charge Transport):
The smooth potential `φ(t, x) = t * x₀² / 2`, `A = 0` induces the nonzero electric field
`E(t, x) = (-t * x₀, 0, 0)`, time-varying charge density `ρ(t, x) = -ε₀ * t`, and nonzero
conduction current `J(t, x) = (ε₀ * x₀, 0, 0)` satisfying all four 3D Maxwell equations and
nontrivial local charge transport (`∂ₜ ρ = -ε₀ ≠ 0`, `∇·J = +ε₀ ≠ 0`, `∂ₜ ρ + ∇·J = 0`). -/
theorem maxwellInhomogeneousEqs_nonzero_transport_inhabited (ε₀ μ₀ : ℝ)
    (hε : 0 < ε₀) (hμ : 0 < μ₀) :
    let φ : ScalarField3D := fun p => p 0 * (p 1) ^ 2 / 2
    let A : VectorField3D := fun _ _ => 0
    let ρ : ScalarField3D := fun p => -ε₀ * p 0
    let J : VectorField3D := fun p i => if i = 0 then ε₀ * p 1 else 0
    MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J ∧
    ∀ p : Spacetime3D, timeDeriv ρ p = -ε₀ ∧ div3D J p = ε₀ := by
  intro φ A ρ J
  have hproj : ∀ ν : Fin 4, ContDiff ℝ 3 (fun p : Spacetime3D => p ν) := fun ν =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).contDiff
  have hφ_smooth : ContDiff ℝ 3 φ := by
    change ContDiff ℝ 3 (fun p : Spacetime3D => p 0 * (p 1) ^ 2 / 2)
    exact ((hproj 0).mul ((hproj 1).pow 2)).div_const 2
  have hρ_diff : Differentiable ℝ ρ := by
    change Differentiable ℝ (fun p : Spacetime3D => -ε₀ * p 0)
    exact ((hproj 0).differentiable (by norm_num)).const_mul (-ε₀)
  have hJ_diff : Differentiable ℝ J := by
    refine differentiable_pi.mpr fun i => ?_
    fin_cases i
    · change Differentiable ℝ (fun p : Spacetime3D => ε₀ * p 1)
      exact ((hproj 1).differentiable (by norm_num)).const_mul ε₀
    · exact differentiable_const 0
    · exact differentiable_const 0
  have hgrad_φ : ∀ (p : Spacetime3D) (i : Fin 3),
      grad3D φ p i = if i = 0 then p 0 * p 1 else 0 := by
    intro p i
    unfold grad3D spaceDeriv partialDeriv
    have h0 : HasFDerivAt (fun q : Spacetime3D => q 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun q : Spacetime3D => q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    have hmul : HasFDerivAt (fun q : Spacetime3D => q 0 * (q 1 * q 1))
        (p 0 • ((p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) +
          (p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) +
         (p 1 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
      h0.mul (h1.mul h1)
    have hφ_fderiv : HasFDerivAt φ
        ((2 : ℝ)⁻¹ •
          (p 0 • ((p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) +
            (p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) +
           (p 1 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) p := by
      have heq : φ = fun q => (2 : ℝ)⁻¹ * (q 0 * (q 1 * q 1)) := by
        funext q; change q 0 * (q 1) ^ 2 / 2 = (2 : ℝ)⁻¹ * (q 0 * (q 1 * q 1)); ring
      rw [heq]
      exact hmul.const_mul (2 : ℝ)⁻¹
    rw [hφ_fderiv.fderiv]
    fin_cases i
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne]; ring
    · simp [Pi.single_eq_of_ne]
    · simp [Pi.single_eq_of_ne]
  have hE_eq : electricField φ A = fun p i => if i = 0 then -(p 0 * p 1) else 0 := by
    funext p i
    unfold electricField
    have hdtA : timeDeriv (fun q => A q i) p = 0 := by
      simp [A, timeDeriv, partialDeriv]
    rw [hgrad_φ p i, hdtA]
    fin_cases i <;> simp
  have hB_eq : magneticField A = fun _ _ => 0 := by
    funext p i
    fin_cases i <;> simp [magneticField, A, curl3D, spaceDeriv, partialDeriv]
  have hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J := {
    eps0_pos := hε
    mu0_pos := hμ
    phi_smooth := hφ_smooth
    A_smooth := contDiff_const
    rho_diff := hρ_diff
    J_diff := hJ_diff
    gauss_electric := fun p => by
      rw [hE_eq]
      unfold div3D
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
      have hd1 : spaceDeriv 1 (fun _ : Spacetime3D => (0 : ℝ)) p = 0 := by
        simp [spaceDeriv, partialDeriv]
      have hd2 : spaceDeriv 2 (fun _ : Spacetime3D => (0 : ℝ)) p = 0 := by
        simp [spaceDeriv, partialDeriv]
      have hd0 : spaceDeriv 0 (fun q : Spacetime3D => -(q 0 * q 1)) p = -p 0 := by
        unfold spaceDeriv partialDeriv
        have h0 : HasFDerivAt (fun q : Spacetime3D => q 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
        have h1 : HasFDerivAt (fun q : Spacetime3D => q 1)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
        have hneg : HasFDerivAt (fun q : Spacetime3D => -(q 0 * q 1))
            (-(p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
              p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) p :=
          (h0.mul h1).neg
        rw [hneg.fderiv]
        simp [Pi.single_eq_same, Pi.single_eq_of_ne]
      rw [hd0, hd1, hd2]
      have hεne : ε₀ ≠ 0 := ne_of_gt hε
      change -p 0 + 0 + 0 = -ε₀ * p 0 / ε₀
      field_simp [hεne]
      ring
    ampere_maxwell := fun p i => by
      rw [hE_eq, hB_eq]
      have hcurl0 : curl3D (fun _ _ => 0) p i = 0 := by
        fin_cases i <;> simp [curl3D, spaceDeriv, partialDeriv]
      rw [hcurl0]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, ite_true, J, timeDerivVec, timeDeriv]
        have hdt : partialDeriv 0 (fun q : Spacetime3D => -(q 0 * q 1)) p = -p 1 := by
          unfold partialDeriv
          have h0 : HasFDerivAt (fun q : Spacetime3D => q 0)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
          have h1 : HasFDerivAt (fun q : Spacetime3D => q 1)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
          have hneg : HasFDerivAt (fun q : Spacetime3D => -(q 0 * q 1))
              (-(p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
                p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) p :=
            (h0.mul h1).neg
          rw [hneg.fderiv]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne]
        rw [hdt]; ring
      · simp [J, timeDerivVec, timeDeriv, partialDeriv]
      · simp [J, timeDerivVec, timeDeriv, partialDeriv]
  }
  refine ⟨hM, fun p => ⟨?_, ?_⟩⟩
  · unfold timeDeriv
    rw [show ρ = fun q => -ε₀ * q 0 from rfl,
        partialDeriv_const_mul (-ε₀) ((hproj 0).differentiable (by norm_num) p),
        partialDeriv_coord 0 0 p]
    simp
  · unfold div3D
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, J]
    have hd0 : spaceDeriv 0 (fun q => ε₀ * q 1) p = ε₀ := by
      unfold spaceDeriv
      rw [partialDeriv_const_mul ε₀ ((hproj 1).differentiable (by norm_num) p),
          partialDeriv_coord (0 : Fin 3).succ 1 p]
      simp
    have hd1 : spaceDeriv 1 (fun _ : Spacetime3D => (0 : ℝ)) p = 0 := by
      simp [spaceDeriv, partialDeriv]
    have hd2 : spaceDeriv 2 (fun _ : Spacetime3D => (0 : ℝ)) p = 0 := by
      simp [spaceDeriv, partialDeriv]
    rw [hd0, hd1, hd2]
    ring

/-! ## Local Variational Derivation of Inhomogeneous 3D Maxwell PDEs from the Maxwell Lagrangian

Defines the 3+1D Maxwell Lagrangian density
`ℒ(φ, A) = (ε₀ / 2) |E|² - (1 / (2 μ₀)) |B|² - ρ φ + J · A`,
its exact Gateaux first variation `δℒ = d/dτ|_{τ=0} ℒ(φ + τ δφ, A + τ δA)`,
and the exact Noether / integration-by-parts 4-divergence boundary term `∂ₜ Λ⁰ + ∇·Λ`.
Proves the exact off-shell Euler–Lagrange first-variation identity
(`maxwell_lagrangian_first_variation_identity`) and derives both electric Gauss's law and the
Ampère–Maxwell law directly from the **local variational stationarity condition**
(`MaxwellLagrangianStationary`: `δℒ(p) = ∂ₜ Λ⁰(p) + ∇·Λ(p)` pointwise for all `C²` variations
`(δφ, δA)` — i.e. the localized first-variation condition that `δℒ` is an exact 4-divergence
without assuming either inhomogeneous PDE or performing an integrated compact-support
localization step).
-/

/-- 3D vector cross product `(u × v)` on `Fin 3 → ℝ`. -/
def cross3D (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- 3+1D Maxwell Lagrangian density
`ℒ(φ, A)(p) = (ε₀ / 2) ∑ᵢ Eᵢ² - (1 / (2 μ₀)) ∑ᵢ Bᵢ² - ρ φ + ∑ᵢ Jᵢ Aᵢ`. -/
def maxwellLagrangianDensity (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (ρ : ScalarField3D) (J : VectorField3D) (p : Spacetime3D) : ℝ :=
  (ε₀ / 2) * (∑ i : Fin 3, (electricField φ A p i) ^ 2) -
    (1 / (2 * μ₀)) * (∑ i : Fin 3, (magneticField A p i) ^ 2) -
    ρ p * φ p + ∑ i : Fin 3, J p i * A p i

/-- Gateaux first variation `d/dτ|_{τ=0} ℒ(φ + τ δφ, A + τ δA)(p)` of the Maxwell Lagrangian
density along field variation `(δφ, δA)`. -/
def maxwellLagrangianFirstVariation (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (ρ : ScalarField3D) (J : VectorField3D)
    (δφ : ScalarField3D) (δA : VectorField3D) (p : Spacetime3D) : ℝ :=
  deriv (fun τ : ℝ =>
    maxwellLagrangianDensity ε₀ μ₀
      (fun q => φ q + τ * δφ q)
      (fun q i => A q i + τ * δA q i)
      ρ J p) 0

/-- Temporal component `Λ⁰(q) = -ε₀ (E(q) · δA(q))` of the Maxwell integration-by-parts
boundary 4-current. -/
def maxwellBoundaryTimeComponent (ε₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (δA : VectorField3D) (q : Spacetime3D) : ℝ :=
  -ε₀ * ∑ i : Fin 3, electricField φ A q i * δA q i

/-- Spatial flux `Λᵢ(q) = -ε₀ Eᵢ(q) δφ(q) + (1 / μ₀) (B(q) × δA(q))ᵢ` of the Maxwell
integration-by-parts boundary 4-current. -/
def maxwellBoundarySpaceFlux (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (δφ : ScalarField3D) (δA : VectorField3D) (q : Spacetime3D) (i : Fin 3) : ℝ :=
  -ε₀ * (electricField φ A q i * δφ q) +
    (1 / μ₀) * cross3D (magneticField A q) (δA q) i

/-- Exact 4-divergence `∂ₜ Λ⁰(p) + ∇·Λ(p)` arising from integration by parts in `δℒ`. -/
def maxwellBoundaryFourDiv (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (δφ : ScalarField3D) (δA : VectorField3D) (p : Spacetime3D) : ℝ :=
  timeDeriv (maxwellBoundaryTimeComponent ε₀ φ A δA) p +
    div3D (maxwellBoundarySpaceFlux ε₀ μ₀ φ A δφ δA) p

private lemma partialDeriv_mul {f g : ScalarField3D} {p : Spacetime3D} {μ : Fin 4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDeriv μ (fun q => f q * g q) p =
      f p * partialDeriv μ g p + g p * partialDeriv μ f p := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma hasDerivAt_quad (a b c : ℝ) :
    HasDerivAt (fun τ : ℝ => a + b * τ + c * τ ^ 2) b 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => b * τ) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have h2 : HasDerivAt (fun τ : ℝ => c * τ ^ 2) 0 0 := by
    have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
    simpa using hp
  have h3 : HasDerivAt (fun τ : ℝ => a + b * τ + c * τ ^ 2) (0 + b + 0) 0 :=
    ((hasDerivAt_const (0 : ℝ) a).add h1).add h2
  simpa using h3

private lemma electricField_perturbation {φ δφ : ScalarField3D} {A δA : VectorField3D}
    {p : Spacetime3D}
    (hφ : DifferentiableAt ℝ φ p) (hδφ : DifferentiableAt ℝ δφ p)
    (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => A q i) p)
    (hδA : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => δA q i) p)
    (τ : ℝ) (i : Fin 3) :
    electricField (fun q => φ q + τ * δφ q) (fun q j => A q j + τ * δA q j) p i =
      electricField φ A p i + τ * electricField δφ δA p i := by
  unfold electricField grad3D spaceDeriv timeDeriv
  rw [partialDeriv_add hφ (hδφ.const_mul τ), partialDeriv_const_mul τ hδφ,
      partialDeriv_add (hA i) ((hδA i).const_mul τ), partialDeriv_const_mul τ (hδA i)]
  ring

private lemma magneticField_perturbation {A δA : VectorField3D} {p : Spacetime3D}
    (hA : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => A q i) p)
    (hδA : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => δA q i) p)
    (τ : ℝ) (i : Fin 3) :
    magneticField (fun q j => A q j + τ * δA q j) p i =
      magneticField A p i + τ * magneticField δA p i := by
  fin_cases i <;> simp only [magneticField, curl3D, spaceDeriv] <;>
    rw [partialDeriv_add (hA _) ((hδA _).const_mul τ), partialDeriv_const_mul τ (hδA _),
        partialDeriv_add (hA _) ((hδA _).const_mul τ), partialDeriv_const_mul τ (hδA _)] <;>
    ring

/-- **Exact Euler–Lagrange First-Variation Identity for 3+1D Electromagnetism:**
For smooth potentials `(φ, A)` (`C³`) and smooth variations `(δφ, δA)` (`C²`), the pointwise
Gateaux derivative `δℒ` of the Maxwell Lagrangian density decomposes identically into the
Euler–Lagrange bulk pairing plus the exact 4-divergence boundary term `∂ₜ Λ⁰ + ∇·Λ`. -/
theorem maxwell_lagrangian_first_variation_identity {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    {δφ : ScalarField3D} {δA : VectorField3D}
    (hφ : ContDiff ℝ 3 φ) (hA : ContDiff ℝ 3 A)
    (hδφ : ContDiff ℝ 2 δφ) (hδA : ContDiff ℝ 2 δA)
    (p : Spacetime3D) :
    maxwellLagrangianFirstVariation ε₀ μ₀ φ A ρ J δφ δA p =
      (ε₀ * div3D (electricField φ A) p - ρ p) * δφ p +
      (∑ i : Fin 3,
        (J p i + ε₀ * timeDerivVec (electricField φ A) p i -
          (1 / μ₀) * curl3D (magneticField A) p i) * δA p i) +
      maxwellBoundaryFourDiv ε₀ μ₀ φ A δφ δA p := by
  have hφd : DifferentiableAt ℝ φ p := hφ.differentiable (by norm_num) p
  have hδφd : DifferentiableAt ℝ δφ p := hδφ.differentiable (by norm_num) p
  have hAd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => A q i) p := fun i =>
    (comp_contDiff hA i).differentiable (by norm_num) p
  have hδAd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => δA q i) p := fun i =>
    (comp_contDiff hδA i).differentiable (by norm_num) p
  have hE2 := electricField_contDiff2 hφ hA
  have hB2 := magneticField_contDiff2 hA
  have hEd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => electricField φ A q i) p := fun i =>
    (comp_contDiff hE2 i).differentiable (by norm_num) p
  have hBd : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => magneticField A q i) p := fun i =>
    (comp_contDiff hB2 i).differentiable (by norm_num) p
  -- Step 1: Compute the exact Gateaux derivative `δℒ` at `τ = 0` via quadratic expansion in `τ`.
  let a : ℝ := maxwellLagrangianDensity ε₀ μ₀ φ A ρ J p
  let b : ℝ :=
    ε₀ * (∑ i : Fin 3, electricField φ A p i * electricField δφ δA p i) -
      (1 / μ₀) * (∑ i : Fin 3, magneticField A p i * magneticField δA p i) -
      ρ p * δφ p + ∑ i : Fin 3, J p i * δA p i
  let c : ℝ :=
    (ε₀ / 2) * (∑ i : Fin 3, (electricField δφ δA p i) ^ 2) -
      (1 / (2 * μ₀)) * (∑ i : Fin 3, (magneticField δA p i) ^ 2)
  have hpoly : (fun τ : ℝ =>
      maxwellLagrangianDensity ε₀ μ₀
        (fun q => φ q + τ * δφ q)
        (fun q i => A q i + τ * δA q i)
        ρ J p) = fun τ : ℝ => a + b * τ + c * τ ^ 2 := by
    funext τ
    unfold maxwellLagrangianDensity
    simp only [a, b, c, maxwellLagrangianDensity,
      electricField_perturbation hφd hδφd hAd hδAd τ,
      magneticField_perturbation hAd hδAd τ,
      Fin.sum_univ_three]
    ring
  have hvar : maxwellLagrangianFirstVariation ε₀ μ₀ φ A ρ J δφ δA p = b := by
    unfold maxwellLagrangianFirstVariation
    rw [hpoly]
    exact (hasDerivAt_quad a b c).deriv
  -- Step 2: Expand the exact 4-divergence boundary term using the Leibniz product rule.
  have hdtΛ : timeDeriv (maxwellBoundaryTimeComponent ε₀ φ A δA) p =
      -ε₀ * ∑ i : Fin 3,
        (electricField φ A p i * timeDeriv (fun q => δA q i) p +
          δA p i * timeDerivVec (electricField φ A) p i) := by
    unfold timeDeriv maxwellBoundaryTimeComponent
    have hsumd : DifferentiableAt ℝ
        (fun q => ∑ i : Fin 3, electricField φ A q i * δA q i) p := by
      refine DifferentiableAt.fun_sum fun i _ => (hEd i).mul (hδAd i)
    rw [partialDeriv_const_mul (-ε₀) hsumd,
        partialDeriv_sum Finset.univ (fun i q => electricField φ A q i * δA q i) p 0
          (fun i _ => (hEd i).mul (hδAd i))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact partialDeriv_mul (hEd i) (hδAd i)
  have hdivΛ : div3D (maxwellBoundarySpaceFlux ε₀ μ₀ φ A δφ δA) p =
      (-ε₀ * (electricField φ A p 0 * spaceDeriv 0 δφ p +
          δφ p * spaceDeriv 0 (fun q => electricField φ A q 0) p) +
        (1 / μ₀) * ((magneticField A p 1 * spaceDeriv 0 (fun q => δA q 2) p +
            δA p 2 * spaceDeriv 0 (fun q => magneticField A q 1) p) -
          (magneticField A p 2 * spaceDeriv 0 (fun q => δA q 1) p +
            δA p 1 * spaceDeriv 0 (fun q => magneticField A q 2) p))) +
      (-ε₀ * (electricField φ A p 1 * spaceDeriv 1 δφ p +
          δφ p * spaceDeriv 1 (fun q => electricField φ A q 1) p) +
        (1 / μ₀) * ((magneticField A p 2 * spaceDeriv 1 (fun q => δA q 0) p +
            δA p 0 * spaceDeriv 1 (fun q => magneticField A q 2) p) -
          (magneticField A p 0 * spaceDeriv 1 (fun q => δA q 2) p +
            δA p 2 * spaceDeriv 1 (fun q => magneticField A q 0) p))) +
      (-ε₀ * (electricField φ A p 2 * spaceDeriv 2 δφ p +
          δφ p * spaceDeriv 2 (fun q => electricField φ A q 2) p) +
        (1 / μ₀) * ((magneticField A p 0 * spaceDeriv 2 (fun q => δA q 1) p +
            δA p 1 * spaceDeriv 2 (fun q => magneticField A q 0) p) -
          (magneticField A p 1 * spaceDeriv 2 (fun q => δA q 0) p +
            δA p 0 * spaceDeriv 2 (fun q => magneticField A q 1) p))) := by
    unfold div3D
    rw [Fin.sum_univ_three]
    have h0 : spaceDeriv 0 (fun q => maxwellBoundarySpaceFlux ε₀ μ₀ φ A δφ δA q 0) p =
        -ε₀ * (electricField φ A p 0 * spaceDeriv 0 δφ p +
          δφ p * spaceDeriv 0 (fun q => electricField φ A q 0) p) +
        (1 / μ₀) * ((magneticField A p 1 * spaceDeriv 0 (fun q => δA q 2) p +
            δA p 2 * spaceDeriv 0 (fun q => magneticField A q 1) p) -
          (magneticField A p 2 * spaceDeriv 0 (fun q => δA q 1) p +
            δA p 1 * spaceDeriv 0 (fun q => magneticField A q 2) p)) := by
      simp only [maxwellBoundarySpaceFlux, cross3D, spaceDeriv]
      have hm0 : DifferentiableAt ℝ (fun q => electricField φ A q 0 * δφ q) p :=
        (hEd 0).mul hδφd
      have ht1 : DifferentiableAt ℝ (fun q => -ε₀ * (electricField φ A q 0 * δφ q)) p :=
        hm0.const_mul (-ε₀)
      have hb12 : DifferentiableAt ℝ (fun q => magneticField A q 1 * δA q 2) p :=
        (hBd 1).mul (hδAd 2)
      have hb21 : DifferentiableAt ℝ (fun q => magneticField A q 2 * δA q 1) p :=
        (hBd 2).mul (hδAd 1)
      have hc1 : DifferentiableAt ℝ
          (fun q => magneticField A q 1 * δA q 2 - magneticField A q 2 * δA q 1) p :=
        hb12.sub hb21
      rw [partialDeriv_add ht1 (hc1.const_mul (1 / μ₀)),
          partialDeriv_const_mul (-ε₀) hm0,
          partialDeriv_const_mul (1 / μ₀) hc1,
          partialDeriv_mul (hEd 0) hδφd,
          partialDeriv_sub hb12 hb21,
          partialDeriv_mul (hBd 1) (hδAd 2),
          partialDeriv_mul (hBd 2) (hδAd 1)]
    have h1 : spaceDeriv 1 (fun q => maxwellBoundarySpaceFlux ε₀ μ₀ φ A δφ δA q 1) p =
        -ε₀ * (electricField φ A p 1 * spaceDeriv 1 δφ p +
          δφ p * spaceDeriv 1 (fun q => electricField φ A q 1) p) +
        (1 / μ₀) * ((magneticField A p 2 * spaceDeriv 1 (fun q => δA q 0) p +
            δA p 0 * spaceDeriv 1 (fun q => magneticField A q 2) p) -
          (magneticField A p 0 * spaceDeriv 1 (fun q => δA q 2) p +
            δA p 2 * spaceDeriv 1 (fun q => magneticField A q 0) p)) := by
      simp only [maxwellBoundarySpaceFlux, cross3D, spaceDeriv]
      have hm1 : DifferentiableAt ℝ (fun q => electricField φ A q 1 * δφ q) p :=
        (hEd 1).mul hδφd
      have ht1 : DifferentiableAt ℝ (fun q => -ε₀ * (electricField φ A q 1 * δφ q)) p :=
        hm1.const_mul (-ε₀)
      have hb20 : DifferentiableAt ℝ (fun q => magneticField A q 2 * δA q 0) p :=
        (hBd 2).mul (hδAd 0)
      have hb02 : DifferentiableAt ℝ (fun q => magneticField A q 0 * δA q 2) p :=
        (hBd 0).mul (hδAd 2)
      have hc1 : DifferentiableAt ℝ
          (fun q => magneticField A q 2 * δA q 0 - magneticField A q 0 * δA q 2) p :=
        hb20.sub hb02
      rw [partialDeriv_add ht1 (hc1.const_mul (1 / μ₀)),
          partialDeriv_const_mul (-ε₀) hm1,
          partialDeriv_const_mul (1 / μ₀) hc1,
          partialDeriv_mul (hEd 1) hδφd,
          partialDeriv_sub hb20 hb02,
          partialDeriv_mul (hBd 2) (hδAd 0),
          partialDeriv_mul (hBd 0) (hδAd 2)]
    have h2 : spaceDeriv 2 (fun q => maxwellBoundarySpaceFlux ε₀ μ₀ φ A δφ δA q 2) p =
        -ε₀ * (electricField φ A p 2 * spaceDeriv 2 δφ p +
          δφ p * spaceDeriv 2 (fun q => electricField φ A q 2) p) +
        (1 / μ₀) * ((magneticField A p 0 * spaceDeriv 2 (fun q => δA q 1) p +
            δA p 1 * spaceDeriv 2 (fun q => magneticField A q 0) p) -
          (magneticField A p 1 * spaceDeriv 2 (fun q => δA q 0) p +
            δA p 0 * spaceDeriv 2 (fun q => magneticField A q 1) p)) := by
      simp only [maxwellBoundarySpaceFlux, cross3D, spaceDeriv]
      have hm2 : DifferentiableAt ℝ (fun q => electricField φ A q 2 * δφ q) p :=
        (hEd 2).mul hδφd
      have ht1 : DifferentiableAt ℝ (fun q => -ε₀ * (electricField φ A q 2 * δφ q)) p :=
        hm2.const_mul (-ε₀)
      have hb01 : DifferentiableAt ℝ (fun q => magneticField A q 0 * δA q 1) p :=
        (hBd 0).mul (hδAd 1)
      have hb10 : DifferentiableAt ℝ (fun q => magneticField A q 1 * δA q 0) p :=
        (hBd 1).mul (hδAd 0)
      have hc1 : DifferentiableAt ℝ
          (fun q => magneticField A q 0 * δA q 1 - magneticField A q 1 * δA q 0) p :=
        hb01.sub hb10
      rw [partialDeriv_add ht1 (hc1.const_mul (1 / μ₀)),
          partialDeriv_const_mul (-ε₀) hm2,
          partialDeriv_const_mul (1 / μ₀) hc1,
          partialDeriv_mul (hEd 2) hδφd,
          partialDeriv_sub hb01 hb10,
          partialDeriv_mul (hBd 0) (hδAd 1),
          partialDeriv_mul (hBd 1) (hδAd 0)]
    rw [h0, h1, h2]
  -- Step 3: Compare `b` with Euler–Lagrange bulk + `∂ₜ Λ⁰ + ∇·Λ` (exact algebraic identity).
  rw [hvar]
  unfold maxwellBoundaryFourDiv
  rw [hdtΛ, hdivΛ]
  simp only [b, div3D, Fin.sum_univ_three, electricField, grad3D, magneticField, curl3D,
    timeDerivVec]
  ring

/-- **Local Variational Stationarity of the 3+1D Maxwell Lagrangian Density
(`MaxwellLagrangianStationary`):**
Bundles the standing free-space and regularity hypotheses (`0 < ε₀`, `0 < μ₀`, `ContDiff ℝ 3 φ`,
`ContDiff ℝ 3 A`, `Differentiable ℝ ρ`, `Differentiable ℝ J`) together with the localized
first-variation stationarity condition for
`ℒ(φ, A) = (ε₀/2)|E|² - (1/(2μ₀))|B|² - ρ φ + J·A`: for every `C²` variation `(δφ, δA)` the
pointwise Gateaux first variation `δℒ(p)` equals the exact 4-divergence boundary term
`∂ₜ Λ⁰(p) + ∇·Λ(p)` at every spacetime point `p`.
This is the pointwise / localized Euler–Lagrange variational condition (not a spacetime-integrated
action functional over compactly supported tests); neither electric Gauss's law nor the
Ampère–Maxwell law is assumed, and both are derived from
`maxwell_lagrangian_first_variation_identity`. -/
structure MaxwellLagrangianStationary (ε₀ μ₀ : ℝ) (φ : ScalarField3D) (A : VectorField3D)
    (ρ : ScalarField3D) (J : VectorField3D) : Prop where
  eps0_pos : 0 < ε₀
  mu0_pos : 0 < μ₀
  phi_smooth : ContDiff ℝ 3 φ
  A_smooth : ContDiff ℝ 3 A
  rho_diff : Differentiable ℝ ρ
  J_diff : Differentiable ℝ J
  lagrangian_stationary : ∀ (δφ : ScalarField3D) (δA : VectorField3D),
    ContDiff ℝ 2 δφ → ContDiff ℝ 2 δA → ∀ p : Spacetime3D,
      maxwellLagrangianFirstVariation ε₀ μ₀ φ A ρ J δφ δA p =
        maxwellBoundaryFourDiv ε₀ μ₀ φ A δφ δA p

/-- **Local Variational Derivation of Inhomogeneous Maxwell PDEs:**
Derives both electric Gauss's law (`∇·E = ρ / ε₀`) and the Ampère–Maxwell law
(`∇×B = μ₀ J + μ₀ ε₀ ∂ₜ E`) directly from `MaxwellLagrangianStationary` via the off-shell
Euler–Lagrange first-variation identity (`maxwell_lagrangian_first_variation_identity`). -/
theorem maxwellInhomogeneousEqs_of_lagrangian_stationary {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hS : MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J) :
    MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J where
  eps0_pos := hS.eps0_pos
  mu0_pos := hS.mu0_pos
  phi_smooth := hS.phi_smooth
  A_smooth := hS.A_smooth
  rho_diff := hS.rho_diff
  J_diff := hS.J_diff
  gauss_electric := fun p => by
    have hδφ : ContDiff ℝ 2 (fun _ : Spacetime3D => (1 : ℝ)) := contDiff_const
    have hδA : ContDiff ℝ 2 (fun (_ : Spacetime3D) (_ : Fin 3) => (0 : ℝ)) := contDiff_const
    have hid := maxwell_lagrangian_first_variation_identity
      (ε₀ := ε₀) (μ₀ := μ₀) (ρ := ρ) (J := J) hS.phi_smooth hS.A_smooth hδφ hδA p
    have hstat := hS.lagrangian_stationary _ _ hδφ hδA p
    rw [hstat] at hid
    simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at hid
    have hε : ε₀ ≠ 0 := ne_of_gt hS.eps0_pos
    have hzero : ε₀ * div3D (electricField φ A) p - ρ p = 0 := by linarith
    field_simp [hε]
    linarith
  ampere_maxwell := fun p i => by
    have hδφ : ContDiff ℝ 2 (fun _ : Spacetime3D => (0 : ℝ)) := contDiff_const
    let δA : VectorField3D := fun _ j => if j = i then (1 : ℝ) else 0
    have hδA : ContDiff ℝ 2 δA := contDiff_const
    have hid := maxwell_lagrangian_first_variation_identity
      (ε₀ := ε₀) (μ₀ := μ₀) (ρ := ρ) (J := J) hS.phi_smooth hS.A_smooth hδφ hδA p
    have hstat := hS.lagrangian_stationary _ _ hδφ hδA p
    rw [hstat] at hid
    have hsum : (∑ j : Fin 3,
        (J p j + ε₀ * timeDerivVec (electricField φ A) p j -
          (1 / μ₀) * curl3D (magneticField A) p j) * δA p j) =
        J p i + ε₀ * timeDerivVec (electricField φ A) p i -
          (1 / μ₀) * curl3D (magneticField A) p i := by
      simp [δA]
    rw [hsum] at hid
    simp only [mul_zero, zero_add] at hid
    have hμ : μ₀ ≠ 0 := ne_of_gt hS.mu0_pos
    have hzero : J p i + ε₀ * timeDerivVec (electricField φ A) p i -
        (1 / μ₀) * curl3D (magneticField A) p i = 0 := by linarith
    have hmul := congrArg (fun x => μ₀ * x) hzero
    field_simp [hμ] at hmul
    linarith

/-- Converse: any solution of `MaxwellInhomogeneousEqs` satisfies `MaxwellLagrangianStationary`. -/
theorem maxwellLagrangianStationary_of_inhomogeneousEqs {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hM : MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J) :
    MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J where
  eps0_pos := hM.eps0_pos
  mu0_pos := hM.mu0_pos
  phi_smooth := hM.phi_smooth
  A_smooth := hM.A_smooth
  rho_diff := hM.rho_diff
  J_diff := hM.J_diff
  lagrangian_stationary := fun δφ δA hδφ hδA p => by
    rw [maxwell_lagrangian_first_variation_identity hM.phi_smooth hM.A_smooth hδφ hδA p]
    have hε : ε₀ ≠ 0 := ne_of_gt hM.eps0_pos
    have hμ : μ₀ ≠ 0 := ne_of_gt hM.mu0_pos
    have hg : ε₀ * div3D (electricField φ A) p - ρ p = 0 := by
      rw [hM.gauss_electric p]
      field_simp [hε]
      ring
    have ha : ∀ i : Fin 3,
        J p i + ε₀ * timeDerivVec (electricField φ A) p i -
          (1 / μ₀) * curl3D (magneticField A) p i = 0 := fun i => by
      rw [hM.ampere_maxwell p i]
      field_simp [hμ]
      ring
    simp only [hg, ha, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- Exact equivalence between the local Euler–Lagrange first-variation condition
(`MaxwellLagrangianStationary`) and the inhomogeneous 3D Maxwell PDEs
(`MaxwellInhomogeneousEqs`). -/
theorem maxwellLagrangianStationary_iff_inhomogeneousEqs {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D} :
    MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J ↔ MaxwellInhomogeneousEqs ε₀ μ₀ φ A ρ J :=
  ⟨maxwellInhomogeneousEqs_of_lagrangian_stationary,
   maxwellLagrangianStationary_of_inhomogeneousEqs⟩

/-- **Theorem V1 (All Four 3D Maxwell Equations + Continuity from Local Lagrangian Stationarity):**
Derives electric Gauss and Ampère–Maxwell from `MaxwellLagrangianStationary`, magnetic Gauss and
Faraday from smooth potentials `(φ, A)`, plus local charge continuity and divergence-free total
current. -/
theorem maxwell_em_fields_from_lagrangian_stationary_3d {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hS : MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    div3D (electricField φ A) p = ρ p / ε₀ ∧
    div3D (magneticField A) p = 0 ∧
    (∀ i : Fin 3, curl3D (magneticField A) p i =
      μ₀ * J p i + μ₀ * ε₀ * timeDerivVec (electricField φ A) p i) ∧
    (∀ i : Fin 3, curl3D (electricField φ A) p i = -timeDerivVec (magneticField A) p i) ∧
    timeDeriv ρ p + div3D J p = 0 ∧
    div3D (fun q i => J q i + ε₀ * timeDerivVec (electricField φ A) q i) p = 0 :=
  maxwell_em_fields_from_potential_3d (maxwellInhomogeneousEqs_of_lagrangian_stationary hS) p

/-- **Theorem V2 (Local Charge Continuity from Local Lagrangian Stationarity).** -/
theorem maxwell_charge_continuity_of_lagrangian_stationary_3d {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hS : MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    timeDeriv ρ p + div3D J p = 0 :=
  maxwell_charge_continuity_3d (maxwellInhomogeneousEqs_of_lagrangian_stationary hS) p

/-- **Theorem V3 (Divergence-Free Total Current from Local Lagrangian Stationarity).** -/
theorem maxwell_total_current_div_free_of_lagrangian_stationary_3d {ε₀ μ₀ : ℝ}
    {φ : ScalarField3D} {A : VectorField3D} {ρ : ScalarField3D} {J : VectorField3D}
    (hS : MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J) (p : Spacetime3D) :
    div3D (fun q i => J q i + ε₀ * timeDerivVec (electricField φ A) q i) p = 0 :=
  maxwell_total_current_div_free_3d (maxwellInhomogeneousEqs_of_lagrangian_stationary hS) p

/-- **Theorem V4 (Discrete Control-Volume Continuity ↔ Quantum Ehrenfest KCL from Local
Lagrangian Stationarity).** -/
theorem control_volume_lagrangian_stationary_kcl_correspondence {S : AxQM.QSystem} {m n : ℕ}
    {ε₀ μ₀ : ℝ} {φ : ScalarField3D} {A : VectorField3D}
    {ρ : ScalarField3D} {J : VectorField3D}
    (H Q Q_node : AxQM.Observable S) (Q_branch : Fin m → AxQM.Observable S)
    (ψ : AxQM.PureState S) (t : ℝ)
    (hcomm : H.op * Q.op = Q.op * H.op)
    (hpart : Q.op = Q_node.op + ∑ b : Fin m, (Q_branch b).op)
    (hS : MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J)
    (vol : Fin n → ℝ) (pts : Fin n → Spacetime3D)
    (hn : 0 < n)
    (hvol : ∀ k : Fin n, 0 < vol k)
    (hsync : ∀ k : Fin n, pts k 0 = t)
    (hnode : (∑ k : Fin n, vol k * timeDeriv ρ (pts k)) = ehrenfestCurrent H Q_node ψ t) :
    (∑ k : Fin n, vol k * timeDeriv ρ (pts k)) + (∑ k : Fin n, vol k * div3D J (pts k)) = 0 ∧
    (∑ k : Fin n, vol k * div3D J (pts k)) = ∑ b : Fin m, ehrenfestCurrent H (Q_branch b) ψ t :=
  control_volume_fields_kcl_correspondence H Q Q_node Q_branch ψ t hcomm hpart
    (maxwellInhomogeneousEqs_of_lagrangian_stationary hS) vol pts hn hvol hsync hnode

/-- Non-vacuity witness 1 for `MaxwellLagrangianStationary`: free-space vacuum solution. -/
theorem maxwellLagrangianStationary_vacuum_inhabited (ε₀ μ₀ : ℝ) (hε : 0 < ε₀) (hμ : 0 < μ₀) :
    MaxwellLagrangianStationary ε₀ μ₀
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) :=
  maxwellLagrangianStationary_of_inhomogeneousEqs
    (maxwellInhomogeneousEqs_vacuum_inhabited ε₀ μ₀ hε hμ)

/-- Non-vacuity witness 2 for `MaxwellLagrangianStationary`: explicit nonzero-field,
nonzero-charge-transport solution (`∂ₜ ρ = -ε₀ ≠ 0`, `∇·J = ε₀ ≠ 0`). -/
theorem maxwellLagrangianStationary_nonzero_transport_inhabited (ε₀ μ₀ : ℝ)
    (hε : 0 < ε₀) (hμ : 0 < μ₀) :
    let φ : ScalarField3D := fun p => p 0 * (p 1) ^ 2 / 2
    let A : VectorField3D := fun _ _ => 0
    let ρ : ScalarField3D := fun p => -ε₀ * p 0
    let J : VectorField3D := fun p i => if i = 0 then ε₀ * p 1 else 0
    MaxwellLagrangianStationary ε₀ μ₀ φ A ρ J ∧
    ∀ p : Spacetime3D, timeDeriv ρ p = -ε₀ ∧ div3D J p = ε₀ := by
  have h := maxwellInhomogeneousEqs_nonzero_transport_inhabited ε₀ μ₀ hε hμ
  exact ⟨maxwellLagrangianStationary_of_inhomogeneousEqs h.1, h.2⟩

end QITFoundation.Electromagnetism.Maxwell3D
