/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Wilde §4.1: computational and X orthonormal bases of a qubit. -/

open AxQM
open scoped InnerProductSpace

noncomputable section

namespace Wilde.Ch04

/-- The computational orthonormal basis of the qubit. -/
def qubitCompBasis : OrthonormalBasis (Fin 2) ℂ qubit.space := EuclideanSpace.basisFun (Fin 2) ℂ

@[simp]
theorem qubitCompBasis_apply (i : Fin 2) : qubitCompBasis i = (qubitBasis i).vec := by
  show EuclideanSpace.basisFun (Fin 2) ℂ i = EuclideanSpace.single i 1
  classical
  rw [EuclideanSpace.basisFun_apply]

/-- The vectors `|±⟩ = (√2)⁻¹ (|0⟩ ± |1⟩)`, with plus indexed by zero. -/
def qubitXVec (i : Fin 2) : qubit.space :=
  (Real.sqrt 2 : ℂ)⁻¹ • (qubitCompBasis 0 + (-1 : ℂ) ^ (i : ℕ) • qubitCompBasis 1)

theorem qubitXVec_zero :
    qubitXVec 0 = (Real.sqrt 2 : ℂ)⁻¹ • ((qubitBasis 0).vec + (qubitBasis 1).vec) := by
  simp [qubitXVec]
  first | done | exact congrArg _ (one_smul ℂ _)

theorem qubitXVec_one :
    qubitXVec 1 = (Real.sqrt 2 : ℂ)⁻¹ • ((qubitBasis 0).vec - (qubitBasis 1).vec) := by
  simp [qubitXVec]
  first | done | exact (congrArg _ (neg_one_smul ℂ _)).trans (sub_eq_add_neg _ _).symm

theorem inner_qubitCompBasis (i j : Fin 2) :
    inner ℂ (qubitCompBasis i) (qubitCompBasis j) = if i = j then (1 : ℂ) else 0 :=
  (orthonormal_iff_ite.mp qubitCompBasis.orthonormal) i j

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
  have h : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, ← Complex.ofReal_mul, h]
  norm_num

theorem inner_qubitXVec (i j : Fin 2) :
    inner ℂ (qubitXVec i) (qubitXVec j) = if i = j then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [qubitXVec, Fin.isValue, pow_zero, pow_one, one_smul,
      neg_one_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_neg_left, inner_neg_right, inner_qubitCompBasis, map_inv₀, Complex.conj_ofReal,
      ite_true] <;>
    norm_num [mul_add, mul_sub, inv_sqrt_two_mul_self]

theorem orthonormal_qubitXVec : Orthonormal ℂ qubitXVec :=
  orthonormal_iff_ite.mpr inner_qubitXVec

/-- Two orthonormal vectors span the two-dimensional qubit space. -/
def qubitXBasis : OrthonormalBasis (Fin 2) ℂ qubit.space :=
  OrthonormalBasis.mk orthonormal_qubitXVec (by
    have hcard : Fintype.card (Fin 2) = Module.finrank ℂ qubit.space := by
      simp [finrank_qubit_space]
    have hspan := (basisOfOrthonormalOfCardEqFinrank orthonormal_qubitXVec hcard).span_eq
    rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
    exact hspan.ge)

@[simp]
theorem qubitXBasis_apply (i : Fin 2) : qubitXBasis i = qubitXVec i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

end Wilde.Ch04
