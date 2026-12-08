/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The trace obstruction to a finite canonical commutation relation

The trace of a commutator vanishes, while the trace of `iħ · 1` on a nonzero space does not.
So no finite matrices satisfy `[X, P] = iħ · 1` for `ħ ≠ 0`: the canonical commutation relation
needs an infinite-dimensional Hilbert space.
-/

@[expose] public section

open Matrix

namespace ProjectAinos.QuantumMechanics.Finite

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The commutator `[A, B] = A B - B A`. -/
def commutator (A B : Matrix n n ℂ) : Matrix n n ℂ := A * B - B * A

omit [DecidableEq n] in
theorem trace_commutator (A B : Matrix n n ℂ) : (commutator A B).trace = 0 := by
  rw [commutator, trace_sub, trace_mul_comm, sub_self]

/-- **No finite canonical commutation relation.** On a nonzero finite-dimensional space, no
matrices `X` and `P` satisfy `[X, P] = iħ · 1` when `ħ ≠ 0`. -/
theorem not_exists_commutator_eq [Nonempty n] {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ∃ X P : Matrix n n ℂ, commutator X P = (Complex.I * ħ) • (1 : Matrix n n ℂ) := by
  rintro ⟨X, P, h⟩
  have htr := congrArg trace h
  rw [trace_commutator, trace_smul, trace_one, smul_eq_mul] at htr
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)) hc htr.symm

end ProjectAinos.QuantumMechanics.Finite
