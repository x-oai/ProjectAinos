/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import ProjectAinos.QuantumMechanics.Finite.Measurement
public import ProjectAinos.QuantumMechanics.Pauli

/-! # Two spins one-half: singlet and triplet

On `ℂ² ⊗ ℂ²`, with the Kronecker product, the exchange operator is
`SWAP = (1 + Σₐ σₐ ⊗ σₐ) / 2`. The triplet and singlet projections `(1 ± SWAP) / 2` have
ranks `3` and `1`, and the total spin satisfies `S² = 2ħ² P_triplet`: the eigenvalue is
`s (s + 1) ħ²` with `s = 1` on the triplet and `s = 0` on the singlet.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker

namespace ProjectAinos.QuantumMechanics.Finite.TwoSpin

open Qubit

/-- Operators on two qubits. -/
abbrev Operator := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The exchange of the two factors. -/
def swapOp : Operator := Matrix.of fun p q => if p = q.swap then 1 else 0

/-- **The exchange operator in Pauli form.** -/
theorem swapOp_eq : swapOp = (2 : ℂ)⁻¹ • (1 + ∑ a, pauli a ⊗ₖ pauli a) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, pauli, Fin.sum_univ_three, kroneckerMap_apply, one_apply] <;> norm_num

theorem swapOp_isHermitian : swapOp.IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, conjTranspose_apply]

theorem swapOp_mul_self : swapOp * swapOp = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapOp, mul_apply, one_apply]

theorem trace_swapOp : swapOp.trace = 2 := by
  rw [trace, Fintype.sum_prod_type]
  simp only [diag_apply, swapOp, of_apply, Fin.sum_univ_two, Prod.swap_prod_mk, Prod.mk.injEq]
  norm_num

/-- The projection onto the symmetric (triplet) subspace. -/
def tripletProj : Operator := (2 : ℂ)⁻¹ • (1 + swapOp)

/-- The projection onto the antisymmetric (singlet) subspace. -/
def singletProj : Operator := (2 : ℂ)⁻¹ • (1 - swapOp)

theorem isProjection_tripletProj : IsProjection tripletProj := by
  refine ⟨?_, ?_⟩
  · simp [IsHermitian, tripletProj, conjTranspose_smul, swapOp_isHermitian.eq]
  · simp only [tripletProj, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one,
      swapOp_mul_self]
    module

theorem isProjection_singletProj : IsProjection singletProj := by
  refine ⟨?_, ?_⟩
  · simp [IsHermitian, singletProj, conjTranspose_smul, swapOp_isHermitian.eq]
  · simp only [singletProj, smul_mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one,
      swapOp_mul_self]
    module

theorem tripletProj_add_singletProj : tripletProj + singletProj = 1 := by
  simp only [tripletProj, singletProj]
  module

theorem tripletProj_mul_singletProj : tripletProj * singletProj = 0 := by
  simp only [tripletProj, singletProj, smul_mul_smul_comm, mul_sub, add_mul, one_mul, mul_one,
    swapOp_mul_self]
  module

theorem swapOp_mul_tripletProj : swapOp * tripletProj = tripletProj := by
  simp only [tripletProj, mul_smul_comm, mul_add, mul_one, swapOp_mul_self]
  module

theorem swapOp_mul_singletProj : swapOp * singletProj = -singletProj := by
  simp only [singletProj, mul_smul_comm, mul_sub, mul_one, swapOp_mul_self]
  module

/-- The triplet subspace has dimension three. -/
theorem rank_tripletProj : tripletProj.rank = 3 := by
  have ht : tripletProj.trace = 3 := by
    rw [tripletProj, trace_smul, trace_add, trace_one, trace_swapOp]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    norm_num
  have h := rank_eq_trace_of_mul_self isProjection_tripletProj.2
  rw [ht] at h
  exact_mod_cast h

/-- The singlet subspace has dimension one. -/
theorem rank_singletProj : singletProj.rank = 1 := by
  have ht : singletProj.trace = 1 := by
    rw [singletProj, trace_smul, trace_sub, trace_one, trace_swapOp]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    norm_num
  have h := rank_eq_trace_of_mul_self isProjection_singletProj.2
  rw [ht] at h
  exact_mod_cast h

/-- The singlet vector `|01⟩ - |10⟩`. -/
def singletKet : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem singletProj_eq_vecMulVec :
    singletProj = (2 : ℂ)⁻¹ • vecMulVec singletKet (star singletKet) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [singletProj, swapOp, singletKet, vecMulVec_apply, one_apply]

/-- The spin operators `Sₐ = (ħ/2) σₐ` of one spin. -/
def spin (ħ : ℝ) (a : Fin 3) : Qubit.Operator := ((ħ / 2 : ℝ) : ℂ) • pauli a

/-- The components of the total spin `Sₐ ⊗ 1 + 1 ⊗ Sₐ`. -/
def totalSpin (ħ : ℝ) (a : Fin 3) : Operator := spin ħ a ⊗ₖ 1 + 1 ⊗ₖ spin ħ a

/-- The square of the total spin. -/
def totalSpinSq (ħ : ℝ) : Operator := ∑ a, totalSpin ħ a * totalSpin ħ a

theorem totalSpin_mul_self (ħ : ℝ) (a : Fin 3) :
    totalSpin ħ a * totalSpin ħ a =
      ((ħ ^ 2 / 2 : ℝ) : ℂ) • (1 + pauli a ⊗ₖ pauli a) := by
  simp only [totalSpin, spin, add_mul, mul_add, ← mul_kronecker_mul, smul_mul_smul_comm,
    pauli_square, mul_one, one_mul, smul_kronecker, kronecker_smul, one_kronecker_one]
  push_cast
  module

/-- **Total spin of two spins one-half.** `S² = 2ħ² P_triplet`. -/
theorem totalSpinSq_eq (ħ : ℝ) : totalSpinSq ħ = ((2 * ħ ^ 2 : ℝ) : ℂ) • tripletProj := by
  have hsum : ∑ a, pauli a ⊗ₖ pauli a = (2 : ℂ) • swapOp - 1 := by
    rw [swapOp_eq, smul_smul]
    norm_num
  simp only [totalSpinSq, totalSpin_mul_self, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum, tripletProj]
  push_cast
  module

/-- The triplet has `S² = s (s + 1) ħ²` with `s = 1`. -/
theorem totalSpinSq_mul_tripletProj (ħ : ℝ) :
    totalSpinSq ħ * tripletProj = ((2 * ħ ^ 2 : ℝ) : ℂ) • tripletProj := by
  rw [totalSpinSq_eq, smul_mul_assoc, isProjection_tripletProj.2]

/-- The singlet has `S² = 0`. -/
theorem totalSpinSq_mul_singletProj (ħ : ℝ) : totalSpinSq ħ * singletProj = 0 := by
  rw [totalSpinSq_eq, smul_mul_assoc, tripletProj_mul_singletProj, smul_zero]

end ProjectAinos.QuantumMechanics.Finite.TwoSpin
