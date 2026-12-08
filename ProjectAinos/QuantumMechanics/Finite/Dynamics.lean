/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import ProjectAinos.QuantumMechanics.Finite.Measurement

/-! # Unitary dynamics of a finite quantum system

For a Hermitian Hamiltonian `H` and a reduced Planck constant `ħ`, the evolution operator is
`U(t) = exp (-(i t / ħ) H)`. It is unitary, satisfies the group law and the Schrödinger
equation `dU/dt = -(i/ħ) H U`. States evolve by `ρ ↦ U ρ U*` (Schrödinger picture) and
observables by `A ↦ U* A U` (Heisenberg picture); the two pictures give the same expectations
and Born probabilities.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The phase factor `-(i t / ħ)` of the evolution at time `t`. -/
def phase (ħ t : ℝ) : ℂ := -(Complex.I * ((t / ħ : ℝ) : ℂ))

/-- The evolution operator `exp (-(i t / ħ) H)`. -/
def evolution (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (phase ħ t • H)

variable {H : Matrix n n ℂ}

theorem evolution_eq_sum (hH : H.IsHermitian) (ħ t : ℝ) :
    evolution ħ H t =
      ∑ x ∈ spectrumSet hH, Complex.exp (phase ħ t * x) • eigenProjection hH x :=
  exp_smul_eq_sum hH _

theorem evolution_eq_unitaryConj (hH : H.IsHermitian) (ħ t : ℝ) :
    evolution ħ H t = unitaryConj hH.eigenvectorUnitary
      (diagonal fun i => Complex.exp (phase ħ t * hH.eigenvalues i)) := by
  rw [evolution_eq_sum hH, sum_smul_eigenProjection hH (fun x => Complex.exp (phase ħ t * x))]

theorem star_exp_phase_mul (ħ t x : ℝ) :
    star (Complex.exp (phase ħ t * x)) * Complex.exp (phase ħ t * x) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp [phase]

theorem exp_phase_mul_star (ħ t x : ℝ) :
    Complex.exp (phase ħ t * x) * star (Complex.exp (phase ħ t * x)) = 1 := by
  rw [mul_comm, star_exp_phase_mul]

/-- **Unitarity.** -/
theorem evolution_mem_unitaryGroup (hH : H.IsHermitian) (ħ t : ℝ) :
    evolution ħ H t ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', evolution_eq_unitaryConj hH, ← map_star, ← map_mul,
    star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← map_one (unitaryConj hH.eigenvectorUnitary), ← diagonal_one]
  congr 2
  funext i
  exact star_exp_phase_mul ħ t _

/-- The evolution operator as an element of the unitary group. -/
def evolutionUnitary (hH : H.IsHermitian) (ħ t : ℝ) : unitaryGroup n ℂ :=
  ⟨evolution ħ H t, evolution_mem_unitaryGroup hH ħ t⟩

theorem evolution_zero (ħ : ℝ) (H : Matrix n n ℂ) : evolution ħ H 0 = 1 := by
  simp [evolution, phase]

/-- **Group law.** -/
theorem evolution_add (hH : H.IsHermitian) (ħ s t : ℝ) :
    evolution ħ H (s + t) = evolution ħ H s * evolution ħ H t := by
  rw [evolution_eq_unitaryConj hH, evolution_eq_unitaryConj hH, evolution_eq_unitaryConj hH,
    ← map_mul,
    diagonal_mul_diagonal]
  congr 2
  funext i
  rw [← Complex.exp_add]
  congr 1
  simp only [phase, add_div]
  push_cast
  ring

/-- An entry of a unitary conjugate of a diagonal matrix. -/
theorem unitaryConj_diagonal_apply (U : unitaryGroup n ℂ) (d : n → ℂ) (i j : n) :
    unitaryConj U (diagonal d) i j =
      ∑ k, (U : Matrix n n ℂ) i k * d k * star ((U : Matrix n n ℂ) j k) := by
  simp [mul_apply, diagonal, star_apply]

/-- **Schrödinger equation.** `d U(t)/dt = -(i/ħ) H U(t)`, entry by entry. -/
theorem hasDerivAt_evolution (hH : H.IsHermitian) (ħ t : ℝ) (i j : n) :
    HasDerivAt (fun t => evolution ħ H t i j)
      ((-(Complex.I / ħ) • (H * evolution ħ H t)) i j) t := by
  set U := hH.eigenvectorUnitary
  set e := hH.eigenvalues
  have hfun : (fun t => evolution ħ H t i j) = fun t =>
      ∑ k, (U : Matrix n n ℂ) i k * Complex.exp (phase ħ t * e k) *
        star ((U : Matrix n n ℂ) j k) := by
    funext t
    rw [evolution_eq_unitaryConj hH, unitaryConj_diagonal_apply]
  have hrhs : (-(Complex.I / ħ) • (H * evolution ħ H t)) i j =
      ∑ k, (U : Matrix n n ℂ) i k *
        (Complex.exp (phase ħ t * e k) * (-(Complex.I / ħ) * e k)) *
          star ((U : Matrix n n ℂ) j k) := by
    have hHU : H * evolution ħ H t = unitaryConj U
        (diagonal fun k => (e k : ℂ) * Complex.exp (phase ħ t * e k)) := by
      rw [evolution_eq_unitaryConj hH]
      conv_lhs => arg 1; rw [eq_unitaryConj hH]
      rw [← map_mul, diagonal_mul_diagonal]
    rw [Matrix.smul_apply, hHU, unitaryConj_diagonal_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfun, hrhs]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => phase ħ t * e k) (-(Complex.I / ħ) * e k) t := by
    have h₁ : HasDerivAt (fun t : ℝ => ((t / ħ : ℝ) : ℂ)) ((1 / ħ : ℝ) : ℂ) t :=
      ((hasDerivAt_id t).div_const ħ).ofReal_comp
    have h₂ := (h₁.const_mul (-Complex.I)).mul_const (e k : ℂ)
    have hf : (fun t : ℝ => phase ħ t * e k) =
        fun t : ℝ => -Complex.I * ((t / ħ : ℝ) : ℂ) * e k := by
      funext t
      simp [phase]
    rw [hf]
    convert h₂ using 1
    push_cast
    ring
  exact (hlin.cexp.const_mul ((U : Matrix n n ℂ) i k)).mul_const (star ((U : Matrix n n ℂ) j k))

/-- The Schrödinger picture: states evolve. -/
def schrodinger (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  evolution ħ H t * ρ * star (evolution ħ H t)

/-- The Heisenberg picture: observables evolve. -/
def heisenberg (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  star (evolution ħ H t) * A * evolution ħ H t

theorem isDensity_schrodinger (hH : H.IsHermitian) (ħ t : ℝ) {ρ : Matrix n n ℂ}
    (hρ : IsDensity ρ) : IsDensity (schrodinger ħ H t ρ) :=
  hρ.conj (evolutionUnitary hH ħ t)

/-- **Schrödinger and Heisenberg pictures agree.** -/
theorem trace_schrodinger_mul (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) (ρ A : Matrix n n ℂ) :
    (schrodinger ħ H t ρ * A).trace = (ρ * heisenberg ħ H t A).trace := by
  set U := evolution ħ H t
  calc (U * ρ * star U * A).trace = (U * (ρ * star U * A)).trace := by simp only [mul_assoc]
    _ = (ρ * star U * A * U).trace := trace_mul_comm _ _
    _ = (ρ * (star U * A * U)).trace := by simp only [mul_assoc]

theorem born_schrodinger (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ) (ρ P : Matrix n n ℂ) :
    born (schrodinger ħ H t ρ) P = born ρ (heisenberg ħ H t P) := by
  rw [born, born, trace_schrodinger_mul]

/-- The Heisenberg picture preserves projections. -/
theorem isProjection_heisenberg (hH : H.IsHermitian) (ħ t : ℝ) {P : Matrix n n ℂ}
    (hP : IsProjection P) : IsProjection (heisenberg ħ H t P) := by
  have hU := evolution_mem_unitaryGroup hH ħ t
  have h₁ : evolution ħ H t * star (evolution ħ H t) = 1 := Unitary.mul_star_self_of_mem hU
  refine ⟨?_, ?_⟩
  · have hPs : star P = P := hP.1
    show star (star (evolution ħ H t) * P * evolution ħ H t) = _
    rw [star_mul, star_mul, star_star, hPs]
    simp only [heisenberg, mul_assoc]
  · simp only [heisenberg]
    calc star (evolution ħ H t) * P * evolution ħ H t *
          (star (evolution ħ H t) * P * evolution ħ H t)
        = star (evolution ħ H t) * P * (evolution ħ H t * star (evolution ħ H t)) * P *
            evolution ħ H t := by simp only [mul_assoc]
      _ = star (evolution ħ H t) * P * evolution ħ H t := by
          rw [h₁, mul_one, mul_assoc (star (evolution ħ H t)) P P, hP.2]

/-- **Energy eigenstates.** An eigenvector of the Hamiltonian only acquires a phase. -/
theorem evolution_mulVec_of_mulVec_eq (hH : H.IsHermitian) {v : n → ℂ} {E : ℝ}
    (hv : H *ᵥ v = (E : ℂ) • v) (ħ t : ℝ) :
    evolution ħ H t *ᵥ v = Complex.exp (phase ħ t * E) • v := by
  rw [evolution_eq_sum hH, sum_mulVec]
  simp only [smul_mulVec, eigenProjection_mulVec_of_mulVec_eq hH hv, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hE
  · rfl
  · have h := eigenProjection_mulVec_of_mulVec_eq hH hv E
    rw [ite_eq_left rfl, eigenProjection_eq_zero hH hE, zero_mulVec] at h
    rw [← h, smul_zero]

omit [DecidableEq n] in
/-- Conjugating a rank-one matrix. -/
theorem mul_vecMulVec_mul_star (M : Matrix n n ℂ) (v : n → ℂ) :
    M * vecMulVec v (star v) * star M = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, star_eq_conjTranspose]

/-- **Stationarity.** The projector onto an energy eigenvector does not evolve. -/
theorem schrodinger_vecMulVec_of_mulVec_eq (hH : H.IsHermitian) {v : n → ℂ} {E : ℝ}
    (hv : H *ᵥ v = (E : ℂ) • v) (ħ t : ℝ) :
    schrodinger ħ H t (vecMulVec v (star v)) = vecMulVec v (star v) := by
  rw [schrodinger, mul_vecMulVec_mul_star, evolution_mulVec_of_mulVec_eq hH hv]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := exp_phase_mul_star ħ t E
  linear_combination (v i * star (v j)) * h

end ProjectAinos.QuantumMechanics.Finite
