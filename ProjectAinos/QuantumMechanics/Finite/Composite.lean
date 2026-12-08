/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import ProjectAinos.QuantumMechanics.Finite.State

/-! # Composite systems and partial traces

Operators on a composite system `m × n` are matrices indexed by pairs, and product operators
are Kronecker products. The partial trace over either factor is the sum of the diagonal
blocks; it is the Kraus map of the bras `⟨k|` of the traced factor, so it preserves positive
semidefinite matrices and the trace, and it maps states to states.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite

variable {m n : Type}

/-- The partial trace over the second factor. -/
def partialTraceRight [Fintype n] (X : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i j => ∑ k, X (i, k) (j, k)

/-- The partial trace over the first factor. -/
def partialTraceLeft [Fintype m] (X : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun a b => ∑ i, X (i, a) (i, b)

theorem partialTraceRight_apply [Fintype n] (X : Matrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRight X i j = ∑ k, X (i, k) (j, k) := rfl

theorem partialTraceLeft_apply [Fintype m] (X : Matrix (m × n) (m × n) ℂ) (a b : n) :
    partialTraceLeft X a b = ∑ i, X (i, a) (i, b) := rfl

theorem partialTraceRight_kronecker [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [partialTraceRight_apply, kroneckerMap_apply, trace, ← Finset.mul_sum, mul_comm]

theorem partialTraceLeft_kronecker [Fintype m] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext a b
  simp [partialTraceLeft_apply, kroneckerMap_apply, trace, ← Finset.sum_mul]

theorem trace_partialTraceRight [Fintype m] [Fintype n] (X : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight X).trace = X.trace := by
  simp [trace, partialTraceRight_apply, Fintype.sum_prod_type]

theorem trace_partialTraceLeft [Fintype m] [Fintype n] (X : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeft X).trace = X.trace := by
  simp only [trace, diag_apply, partialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The partial trace is dual to `A ↦ A ⊗ 1`. -/
theorem trace_partialTraceRight_mul [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) (A : Matrix m m ℂ) :
    (partialTraceRight X * A).trace = (X * (A ⊗ₖ (1 : Matrix n n ℂ))).trace := by
  simp only [trace, diag_apply, mul_apply, partialTraceRight_apply,
    kroneckerMap_apply, one_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The partial trace is dual to `B ↦ 1 ⊗ B`. -/
theorem trace_partialTraceLeft_mul [Fintype m] [Fintype n] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) (B : Matrix n n ℂ) :
    (partialTraceLeft X * B).trace = (X * ((1 : Matrix m m ℂ) ⊗ₖ B)).trace := by
  have h : ∀ (i : m) (a : n),
      ∑ p : m × n, X (i, a) p * ((1 : Matrix m m ℂ) ⊗ₖ B) p (i, a) =
        ∑ b, X (i, a) (i, b) * B b a := by
    intro i a
    simp [Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
  simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, h, partialTraceLeft_apply,
    Finset.sum_mul]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The bra `⟨k|` of the second factor, as a map from `m × n` to `m`. -/
def braRight (m : Type) {n : Type} [DecidableEq m] [DecidableEq n] (k : n) :
    Matrix m (m × n) ℂ :=
  Matrix.of fun i p => if p = (i, k) then 1 else 0

/-- The bra `⟨i|` of the first factor, as a map from `m × n` to `n`. -/
def braLeft {m : Type} (n : Type) [DecidableEq m] [DecidableEq n] (i : m) :
    Matrix n (m × n) ℂ :=
  Matrix.of fun a p => if p = (i, a) then 1 else 0

theorem braRight_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (k : n)
    {l : Type} (Y : Matrix (m × n) l ℂ) (i : m) (j : l) :
    (braRight m k * Y) i j = Y (i, k) j := by
  simp [braRight, mul_apply]

theorem braLeft_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (i : m)
    {l : Type} (Y : Matrix (m × n) l ℂ) (a : n) (j : l) :
    (braLeft n i * Y) a j = Y (i, a) j := by
  simp [braLeft, mul_apply]

theorem mul_braRight_conjTranspose [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (k : n) {l : Type} (Y : Matrix l (m × n) ℂ) (j : l) (i : m) :
    (Y * (braRight m k)ᴴ) j i = Y j (i, k) := by
  simp [braRight, mul_apply, conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

theorem mul_braLeft_conjTranspose [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i : m) {l : Type} (Y : Matrix l (m × n) ℂ) (j : l) (a : n) :
    (Y * (braLeft n i)ᴴ) j a = Y j (i, a) := by
  simp [braLeft, mul_apply, conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

/-- The partial trace in Kraus form. -/
theorem partialTraceRight_eq_sum [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight X = ∑ k, braRight m k * X * (braRight m k)ᴴ := by
  ext i j
  simp [partialTraceRight_apply, Matrix.sum_apply, mul_braRight_conjTranspose, braRight_mul]

theorem partialTraceLeft_eq_sum [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft X = ∑ i, braLeft n i * X * (braLeft n i)ᴴ := by
  ext a b
  simp [partialTraceLeft_apply, Matrix.sum_apply, mul_braLeft_conjTranspose, braLeft_mul]

theorem posSemidef_partialTraceRight [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.PosSemidef) : (partialTraceRight X).PosSemidef := by
  classical
  rw [partialTraceRight_eq_sum]
  exact posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

theorem posSemidef_partialTraceLeft [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.PosSemidef) : (partialTraceLeft X).PosSemidef := by
  classical
  rw [partialTraceLeft_eq_sum]
  exact posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same _

/-- **Marginals of states are states.** -/
theorem isDensity_partialTraceRight [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ}
    (hX : IsDensity X) : IsDensity (partialTraceRight X) :=
  ⟨posSemidef_partialTraceRight hX.1, by rw [trace_partialTraceRight, hX.2]⟩

theorem isDensity_partialTraceLeft [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ}
    (hX : IsDensity X) : IsDensity (partialTraceLeft X) :=
  ⟨posSemidef_partialTraceLeft hX.1, by rw [trace_partialTraceLeft, hX.2]⟩

/-- Product states are states. -/
theorem isDensity_kronecker [Fintype m] [Fintype n] {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) : IsDensity (ρ ⊗ₖ σ) :=
  ⟨hρ.1.kronecker hσ.1, by rw [trace_kronecker, hρ.2, hσ.2, one_mul]⟩

end ProjectAinos.QuantumMechanics.Finite
