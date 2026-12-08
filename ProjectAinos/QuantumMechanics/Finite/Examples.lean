/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.Dynamics
public import ProjectAinos.QuantumMechanics.Pauli

/-! # Checks of the finite Born rule and dynamics on a qubit

* **Larmor precession.** For `H = (ħω/2) σ_z` and the initial state along `+x`, the
  expectation of `σ_x` is `cos (ω t)` and that of `σ_z` stays zero.
* **Stationary energy eigenstate.** The state `|0⟩⟨0|` does not evolve under `H`.
* **Zero-probability outcome.** In the state `|0⟩⟨0|`, the outcome `|1⟩` has probability
  zero, and its Lüders update is not a state.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite.Examples

/-- A spin in a magnetic field along `z`: `H = (ħω/2) σ_z`. -/
def precessionHamiltonian (ħ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ħ * ω / 2 : ℝ) : ℂ) • Qubit.pauli 2

theorem precessionHamiltonian_eq (ħ ω : ℝ) :
    precessionHamiltonian ħ ω =
      diagonal ![((ħ * ω / 2 : ℝ) : ℂ), -((ħ * ω / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [precessionHamiltonian, Qubit.pauli]

theorem precessionHamiltonian_isHermitian (ħ ω : ℝ) :
    (precessionHamiltonian ħ ω).IsHermitian := by
  rw [precessionHamiltonian_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, diagonal]

theorem evolution_precession {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    evolution ħ (precessionHamiltonian ħ ω) t =
      diagonal ![Complex.exp (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ))),
        Complex.exp (Complex.I * ((ω * t / 2 : ℝ) : ℂ))] := by
  rw [evolution, precessionHamiltonian_eq, ← diagonal_smul, exp_diagonal, Pi.exp_def,
    ← Complex.exp_eq_exp_ℂ]
  congr 1
  funext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, phase]
    congr 1
    push_cast
    field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, phase]
    congr 1
    push_cast
    field_simp

/-- The spin state along `+x`. -/
def xPlus : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • !![1, 1; 1, 1]

theorem xPlus_eq_smul_vecMulVec :
    xPlus = (2 : ℂ)⁻¹ • vecMulVec ![1, 1] (star ![(1 : ℂ), 1]) := by
  ext i j
  rw [Matrix.smul_apply, vecMulVec_apply, xPlus, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem isDensity_xPlus : IsDensity xPlus := by
  refine ⟨?_, ?_⟩
  · rw [xPlus_eq_smul_vecMulVec]
    refine (posSemidef_vecMulVec_self_star _).smul ?_
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  · simp [xPlus, trace, Fin.sum_univ_two]
    norm_num

theorem cos_two_mul_eq_exp (a : ℝ) :
    (Real.cos (2 * a) : ℂ) =
      (Complex.exp (Complex.I * a) * Complex.exp (Complex.I * a) +
        Complex.exp (-(Complex.I * a)) * Complex.exp (-(Complex.I * a))) / 2 := by
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_cos, eq_div_iff two_ne_zero,
    mul_comm, Complex.two_cos]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- **Larmor precession.** The expectation of `σ_x` rotates as `cos (ω t)`. -/
theorem precession_expectation_x {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    (schrodinger ħ (precessionHamiltonian ħ ω) t xPlus * Qubit.pauli 0).trace =
      Real.cos (ω * t) := by
  rw [schrodinger, evolution_precession hħ, show ω * t = 2 * (ω * t / 2) by ring,
    cos_two_mul_eq_exp]
  generalize ω * t / 2 = a
  simp only [xPlus, Qubit.pauli, trace, Fin.sum_univ_two, diag_apply, mul_apply,
    diagonal_apply, star_apply, Matrix.smul_apply]
  simp [← Complex.exp_conj]
  ring

/-- The expectation of `σ_z` stays zero. -/
theorem precession_expectation_z {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    (schrodinger ħ (precessionHamiltonian ħ ω) t xPlus * Qubit.pauli 2).trace = 0 := by
  rw [schrodinger, evolution_precession hħ]
  generalize ω * t / 2 = a
  simp only [xPlus, Qubit.pauli, trace, Fin.sum_univ_two, diag_apply, mul_apply,
    diagonal_apply, star_apply, Matrix.smul_apply]
  simp [← Complex.exp_conj]
  ring

/-- The density matrix `|0⟩⟨0|`. -/
def ketZero : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

/-- The projection onto `|1⟩`. -/
def projOne : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

theorem ketZero_eq_vecMulVec : ketZero = vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ketZero, vecMulVec_apply]

theorem isDensity_ketZero : IsDensity ketZero := by
  refine ⟨?_, ?_⟩
  · rw [ketZero_eq_vecMulVec]
    exact posSemidef_vecMulVec_self_star _
  · simp [ketZero, trace_diagonal, Fin.sum_univ_two]

theorem isProjection_projOne : IsProjection projOne := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projOne, conjTranspose_apply, diagonal]
  · rw [projOne, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp

/-- **Stationary energy eigenstate.** `|0⟩` is an eigenvector of `H` with energy `ħω/2`. -/
theorem schrodinger_ketZero (ħ ω t : ℝ) :
    schrodinger ħ (precessionHamiltonian ħ ω) t ketZero = ketZero := by
  rw [ketZero_eq_vecMulVec]
  refine schrodinger_vecMulVec_of_mulVec_eq (precessionHamiltonian_isHermitian ħ ω)
    (E := ħ * ω / 2) ?_ ħ t
  rw [precessionHamiltonian_eq]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, diagonal, Pi.single_apply]

/-- **Zero-probability outcome.** -/
theorem born_ketZero_projOne : born ketZero projOne = 0 := by
  simp [born, ketZero, projOne, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]

theorem not_isDensity_luders_ketZero_projOne : ¬ IsDensity (luders ketZero projOne) :=
  not_isDensity_luders isDensity_ketZero isProjection_projOne born_ketZero_projOne

end ProjectAinos.QuantumMechanics.Finite.Examples
