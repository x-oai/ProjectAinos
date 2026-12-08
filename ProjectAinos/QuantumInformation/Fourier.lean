/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.State
public import Mathlib.Analysis.Fourier.ZMod

/-! # The quantum Fourier transform

The quantum Fourier transform on `ℤ/N` is the matrix `F_{k j} = N^{-1/2} e^{2πi jk/N}`, written
with Mathlib's standard character `stdAddChar`. It is unitary by the orthogonality of the
characters, and it is `√N` times Mathlib's inverse discrete Fourier transform `𝓕⁻`.

For `N = 2ⁿ` the output index `k` is a bit string `c`, and the amplitude factors over the
qubits:
`F |j⟩ = ⊗ₗ (|0⟩ + e^{2πi j 2ˡ/2ⁿ} |1⟩)/√2`.
Writing the input `j` in bits `b` too, the phase of qubit `l` is a product of controlled phases
`e^{2πi 2^{l+m}/2ⁿ}` over the bits `m` of `j` with `l + m < n`; the others are `1`. The phase
with `l + m = n - 1` is the sign of a Hadamard gate, and the phases with `l + m < n - 1` are the
`n(n-1)/2` controlled phase gates of the circuit.
-/

@[expose] public section
noncomputable section

open Matrix ZMod

namespace ProjectAinos.QuantumInformation.Fourier

open ProjectAinos.QuantumMechanics.Finite

section General

variable (N : ℕ) [NeZero N]

/-- The quantum Fourier transform `|j⟩ ↦ N^{-1/2} ∑ₖ e^{2πi jk/N} |k⟩`. -/
def qft : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k j => (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * stdAddChar (j * k)

variable {N}

theorem qft_apply (k j : ZMod N) :
    qft N k j = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * stdAddChar (j * k) := rfl

/-- The orthogonality of the characters of `ℤ/N`. -/
theorem sum_stdAddChar_mul (t : ZMod N) :
    ∑ i, stdAddChar (t * i) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- **The quantum Fourier transform is unitary.** -/
theorem qft_conjTranspose_mul_self : (qft N)ᴴ * qft N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hs : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    push_cast
    rfl
  ext j j'
  have h : ∀ k : ZMod N, star (qft N k j) * qft N k j' =
      (N : ℂ)⁻¹ * stdAddChar ((j' - j) * k) := by
    intro k
    rw [qft_apply, qft_apply, star_mul', Complex.star_def, ← AddChar.map_neg_eq_conj,
      Complex.conj_ofReal, mul_mul_mul_comm, hs, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [mul_apply, conjTranspose_apply, h, ← Finset.mul_sum, sum_stdAddChar_mul,
    sub_eq_zero, one_apply]
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hN
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact mul_zero _

theorem qft_mem_unitaryGroup : qft N ∈ unitaryGroup (ZMod N) ℂ :=
  mem_unitaryGroup_iff'.mpr qft_conjTranspose_mul_self

/-- The quantum Fourier transform is `√N` times Mathlib's inverse discrete Fourier transform. -/
theorem qft_mulVec (v : ZMod N → ℂ) : qft N *ᵥ v = ((Real.sqrt N : ℝ) : ℂ) • 𝓕⁻ v := by
  have hN : (Real.sqrt N : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hs : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (Real.sqrt N : ℂ) * (N : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv]
    have : (N : ℂ) = (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
      push_cast
      rfl
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  ext k
  simp only [mulVec, dotProduct, qft_apply, Pi.smul_apply, invDFT_apply, smul_eq_mul,
    Finset.mul_sum, hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end General

/-! ## The product formula for `N = 2ⁿ` -/

section Qubits

variable {n : ℕ}

/-- The number with binary digits `c`, as an element of `ℤ/2ⁿ`. -/
def fromBits (c : Fin n → Fin 2) : ZMod (2 ^ n) := ∑ l, ((c l).val : ZMod (2 ^ n)) * 2 ^ (l : ℕ)

/-- The standard character turns sums into products. -/
theorem stdAddChar_sum {N : ℕ} [NeZero N] {ι : Type} (s : Finset ι) (f : ι → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

theorem stdAddChar_mul_bit {N : ℕ} [NeZero N] (x : ZMod N) (b : Fin 2) :
    stdAddChar (x * (b.val : ZMod N)) = if b = 1 then stdAddChar x else 1 := by
  fin_cases b <;> simp

theorem sqrt_two_pow_inv (n : ℕ) :
    (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ n := by
  have h : Real.sqrt ((2 ^ n : ℕ) : ℝ) = Real.sqrt 2 ^ n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n),
      ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [h, ← inv_pow]
  push_cast
  rfl

/-- **The product formula**: the quantum Fourier transform of `|j⟩` on `n` qubits is the
product state `⊗ₗ (|0⟩ + e^{2πi j 2ˡ/2ⁿ} |1⟩)/√2`. -/
theorem qft_fromBits (c : Fin n → Fin 2) (j : ZMod (2 ^ n)) :
    qft (2 ^ n) (fromBits c) j =
      ∏ l, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if c l = 1 then stdAddChar (j * 2 ^ (l : ℕ)) else 1) := by
  rw [qft_apply, sqrt_two_pow_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, fromBits, Finset.mul_sum, stdAddChar_sum]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mul_comm ((c l).val : ZMod (2 ^ n)), ← mul_assoc, stdAddChar_mul_bit]

/-- A phase `e^{2πi 2ᵖ/2ⁿ}` with `p ≥ n` is trivial. -/
theorem stdAddChar_two_pow_of_le {p : ℕ} (h : n ≤ p) :
    stdAddChar ((2 : ZMod (2 ^ n)) ^ p) = 1 := by
  have : (2 : ZMod (2 ^ n)) ^ p = 0 := by
    rw [← Nat.add_sub_cancel' h, pow_add]
    have h2 : (2 : ZMod (2 ^ n)) ^ n = 0 := by
      exact_mod_cast ZMod.natCast_self (2 ^ n)
    rw [h2, zero_mul]
  rw [this, AddChar.map_zero_eq_one]

/-- **The circuit of the quantum Fourier transform**: on bit strings, the amplitude is a
product, over the output qubits `l`, of a Hadamard amplitude and the controlled phases
`e^{2πi 2^{l+m}/2ⁿ}` of the input bits `m`; the phases with `l + m ≥ n` are trivial. -/
theorem qft_fromBits_fromBits (c b : Fin n → Fin 2) :
    qft (2 ^ n) (fromBits c) (fromBits b) =
      ∏ l, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ∏ m, (if c l = 1 ∧ b m = 1 then stdAddChar ((2 : ZMod (2 ^ n)) ^ ((l : ℕ) + m)) else 1) := by
  rw [qft_fromBits]
  refine Finset.prod_congr rfl fun l _ => ?_
  congr 1
  by_cases hc : c l = 1
  · simp only [hc, ite_true, true_and]
    rw [fromBits, Finset.sum_mul, stdAddChar_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    have : ((b m).val : ZMod (2 ^ n)) * 2 ^ (m : ℕ) * 2 ^ (l : ℕ) =
        2 ^ ((l : ℕ) + m) * ((b m).val : ZMod (2 ^ n)) := by
      rw [pow_add]
      ring
    rw [this, stdAddChar_mul_bit]
  · simp [hc]

end Qubits

end ProjectAinos.QuantumInformation.Fourier
