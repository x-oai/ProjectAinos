/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.State
public import Mathlib.Data.Fintype.Pi

/-! # The Bernstein–Vazirani algorithm

`n` qubits are indexed by bit strings `x : Fin n → Fin 2`. The hidden string `a` defines the
phase oracle `O_a |x⟩ = (-1)^{a·x} |x⟩`. The circuit `H^{⊗n} O_a H^{⊗n}` maps `|0…0⟩` to
`|a⟩`, so one query finds `a` with probability one. The proof is the character sum
`∑ₓ (-1)^{u·x} = 2ⁿ [u = 0]`, a product over the qubits of `1 + (-1)^{u_l}`.
-/

@[expose] public section
noncomputable section

open Matrix

namespace ProjectAinos.QuantumInformation.BernsteinVazirani

open ProjectAinos.QuantumMechanics.Finite

variable {n : ℕ}

/-- The sign `(-1)^{x·y}` of two bit strings. -/
def sign (x y : Fin n → Fin 2) : ℂ := ∏ l, (-1) ^ ((x l).val * (y l).val)

theorem sign_comm (x y : Fin n → Fin 2) : sign x y = sign y x := by
  simp only [sign, mul_comm]

theorem sign_zero_right (x : Fin n → Fin 2) : sign x 0 = 1 := by
  simp [sign]

/-- The amplitude `1/√2` of a Hadamard gate. -/
def hAmp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem hAmp_mul_self : hAmp * hAmp = 2⁻¹ := by
  rw [hAmp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

/-- The tensor power `H^{⊗n}` of the Hadamard gate. -/
def hadamardN (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => hAmp ^ n * sign x y

/-- The phase oracle `O_a = diag((-1)^{a·x})`. -/
def oracle (a : Fin n → Fin 2) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  diagonal fun x => sign a x

theorem sum_two (u v : Fin 2) :
    ∑ t : Fin 2, (-1 : ℂ) ^ (u.val * t.val) * (-1) ^ (v.val * t.val) =
      if u = v then 2 else 0 := by
  fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two, one_add_one_eq_two]

/-- **The character sum**: `∑ₓ (-1)^{u·x} (-1)^{v·x} = 2ⁿ [u = v]`. -/
theorem sum_sign_mul_sign (u v : Fin n → Fin 2) :
    ∑ x, sign u x * sign v x = if u = v then 2 ^ n else 0 := by
  simp only [sign, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (f := fun (l : Fin n) (t : Fin 2) => (-1 : ℂ) ^ ((u l).val * t.val) * (-1) ^ ((v l).val * t.val))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [sum_two]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem hadamardN_conjTranspose_mul_self : (hadamardN n)ᴴ * hadamardN n = 1 := by
  ext x y
  have hs : ∀ z w : Fin n → Fin 2, star (sign z w) = sign z w := by
    intro z w
    simp [sign, star_prod]
  have ha : star hAmp = hAmp := by simp [hAmp]
  simp only [hadamardN, mul_apply, conjTranspose_apply, of_apply, star_mul', star_pow, ha, hs]
  have : ∀ z, hAmp ^ n * sign z x * (hAmp ^ n * sign z y) =
      (hAmp * hAmp) ^ n * (sign x z * sign y z) := by
    intro z
    rw [mul_pow, sign_comm z x, sign_comm z y]
    ring
  simp only [this, ← Finset.mul_sum, sum_sign_mul_sign, hAmp_mul_self, one_apply]
  split_ifs <;> simp

theorem oracle_conjTranspose_mul_self (a : Fin n → Fin 2) : (oracle a)ᴴ * oracle a = 1 := by
  rw [oracle, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext x
  simp only [sign, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l _ => ?_
  rw [star_pow, star_neg, star_one, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The output state `H^{⊗n} O_a H^{⊗n} |0…0⟩` of the circuit. -/
def output (a : Fin n → Fin 2) : (Fin n → Fin 2) → ℂ :=
  hadamardN n *ᵥ (oracle a *ᵥ (hadamardN n *ᵥ Pi.single 0 1))

/-- **The Bernstein–Vazirani circuit outputs the hidden string exactly.** -/
theorem output_eq (a : Fin n → Fin 2) : output a = Pi.single a 1 := by
  ext y
  have h1 : hadamardN n *ᵥ Pi.single 0 1 = fun x => hAmp ^ n := by
    ext x
    simp [hadamardN, mulVec, dotProduct, Pi.single_apply, sign_zero_right]
  have h2 : ∀ x, hAmp ^ n * sign y x * (sign a x * hAmp ^ n) =
      (hAmp * hAmp) ^ n * (sign y x * sign a x) := by
    intro x
    rw [mul_pow]
    ring
  have h3 : oracle a *ᵥ (fun _ => hAmp ^ n) = fun x => sign a x * hAmp ^ n := by
    ext x
    simp [oracle, mulVec_diagonal]
  rw [output, h1, h3]
  simp only [hadamardN, mulVec, dotProduct, of_apply, h2, ← Finset.mul_sum, sum_sign_mul_sign,
    hAmp_mul_self, Pi.single_apply]
  split_ifs <;> simp

/-- The circuit finds the hidden string with probability one. -/
theorem prob_output (a : Fin n → Fin 2) : Complex.normSq (output a a) = 1 := by
  simp [output_eq]

end ProjectAinos.QuantumInformation.BernsteinVazirani
