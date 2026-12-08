/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.Composite

/-! # No-cloning

A cloner is a unitary `U` on two copies of a system and a pure blank state `β` with
`U (ρ ⊗ β) U* = ρ ⊗ ρ`. Unitary conjugation preserves the overlap `tr(XY)`, so two pure states
`ρ₁, ρ₂` cloned by the same `U` and `β` have an overlap `t = tr(ρ₁ρ₂)` with `t = t²`. Hence
`t = 0`, or `t = 1` and then `ρ₁ = ρ₂`: two distinct pure states that are not orthogonal have
no common cloner. The basis states of an orthonormal basis do have one, the permutation
`|i, j⟩ ↦ |i, (i₀ i) j⟩`, which calibrates the statement.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumInformation

open ProjectAinos.QuantumMechanics.Finite

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Unitary conjugation preserves the overlap `tr(XY)`. -/
theorem trace_conj_mul_conj {k : Type} [Fintype k] [DecidableEq k] (U : unitaryGroup k ℂ)
    (X Y : Matrix k k ℂ) :
    ((U : Matrix k k ℂ) * X * star (U : Matrix k k ℂ) *
        ((U : Matrix k k ℂ) * Y * star (U : Matrix k k ℂ))).trace = (X * Y).trace := by
  have h : (U : Matrix k k ℂ) * X * star (U : Matrix k k ℂ) *
      ((U : Matrix k k ℂ) * Y * star (U : Matrix k k ℂ)) =
      (U : Matrix k k ℂ) * (X * Y) * star (U : Matrix k k ℂ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix k k ℂ)) (U : Matrix k k ℂ), star_mul_unitary,
      Matrix.one_mul]
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, star_mul_unitary, Matrix.one_mul]

omit [DecidableEq n] in
/-- Two pure states with overlap one are equal. -/
theorem eq_of_trace_mul_eq_one {ρ₁ ρ₂ : Matrix n n ℂ} (h₁ : IsDensity ρ₁) (h₁p : ρ₁ * ρ₁ = ρ₁)
    (h₂ : IsDensity ρ₂) (h₂p : ρ₂ * ρ₂ = ρ₂) (ht : (ρ₁ * ρ₂).trace = 1) : ρ₁ = ρ₂ := by
  have hD : (ρ₁ - ρ₂)ᴴ = ρ₁ - ρ₂ := (h₁.1.isHermitian.sub h₂.1.isHermitian).eq
  have h0 : ((ρ₁ - ρ₂)ᴴ * (ρ₁ - ρ₂)).trace = 0 := by
    rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h₁p, h₂p, trace_sub, trace_sub,
      trace_sub, trace_mul_comm ρ₂ ρ₁, ht, h₁.2, h₂.2]
    ring
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

/-- **No-cloning.** If one unitary and one pure blank clone two pure states, the states are
equal or orthogonal. -/
theorem eq_or_trace_mul_eq_zero_of_clone {ρ₁ ρ₂ β : Matrix n n ℂ} (h₁ : IsDensity ρ₁)
    (h₁p : ρ₁ * ρ₁ = ρ₁) (h₂ : IsDensity ρ₂) (h₂p : ρ₂ * ρ₂ = ρ₂) (hβ : IsDensity β)
    (hβp : β * β = β) (U : unitaryGroup (n × n) ℂ)
    (hU₁ : (U : Matrix (n × n) (n × n) ℂ) * (ρ₁ ⊗ₖ β) * star (U : Matrix (n × n) (n × n) ℂ) =
      ρ₁ ⊗ₖ ρ₁)
    (hU₂ : (U : Matrix (n × n) (n × n) ℂ) * (ρ₂ ⊗ₖ β) * star (U : Matrix (n × n) (n × n) ℂ) =
      ρ₂ ⊗ₖ ρ₂) :
    ρ₁ = ρ₂ ∨ (ρ₁ * ρ₂).trace = 0 := by
  have h := trace_conj_mul_conj U (ρ₁ ⊗ₖ β) (ρ₂ ⊗ₖ β)
  rw [hU₁, hU₂, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker,
    hβp, hβ.2, mul_one] at h
  have h2 : (ρ₁ * ρ₂).trace * ((ρ₁ * ρ₂).trace - 1) = 0 := by
    rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inr h3
  · exact Or.inl (eq_of_trace_mul_eq_one h₁ h₁p h₂ h₂p (sub_eq_zero.mp h3))

/-- Two distinct pure states that are not orthogonal have no common cloner. -/
theorem not_exists_cloner {ρ₁ ρ₂ : Matrix n n ℂ} (h₁ : IsDensity ρ₁) (h₁p : ρ₁ * ρ₁ = ρ₁)
    (h₂ : IsDensity ρ₂) (h₂p : ρ₂ * ρ₂ = ρ₂) (hne : ρ₁ ≠ ρ₂) (hov : (ρ₁ * ρ₂).trace ≠ 0) :
    ¬ ∃ (β : Matrix n n ℂ) (U : unitaryGroup (n × n) ℂ), IsDensity β ∧ β * β = β ∧
      (U : Matrix (n × n) (n × n) ℂ) * (ρ₁ ⊗ₖ β) * star (U : Matrix (n × n) (n × n) ℂ) =
        ρ₁ ⊗ₖ ρ₁ ∧
      (U : Matrix (n × n) (n × n) ℂ) * (ρ₂ ⊗ₖ β) * star (U : Matrix (n × n) (n × n) ℂ) =
        ρ₂ ⊗ₖ ρ₂ := by
  rintro ⟨β, U, hβ, hβp, hU₁, hU₂⟩
  rcases eq_or_trace_mul_eq_zero_of_clone h₁ h₁p h₂ h₂p hβ hβp U hU₁ hU₂ with h | h
  · exact hne h
  · exact hov h

/-! ## The basis cloner -/

/-- The permutation `(i, j) ↦ (i, (i₀ i) j)` of `n × n`, an involution. -/
def clonePerm (i₀ : n) : Equiv.Perm (n × n) where
  toFun p := (p.1, Equiv.swap i₀ p.1 p.2)
  invFun p := (p.1, Equiv.swap i₀ p.1 p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The permutation matrix of `clonePerm`. -/
def basisCloner (i₀ : n) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q => if q = clonePerm i₀ p then 1 else 0

theorem basisCloner_mem_unitaryGroup (i₀ : n) : basisCloner i₀ ∈ unitaryGroup (n × n) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext p q
  simp only [basisCloner, mul_apply, star_apply, of_apply, apply_ite (star : ℂ → ℂ), star_one,
    star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    one_apply, (clonePerm i₀).injective.eq_iff]
  exact if_congr eq_comm rfl rfl

/-- The basis state `|i⟩⟨i|`. -/
def basisState (i : n) : Matrix n n ℂ := Matrix.single i i 1

theorem isDensity_basisState (i : n) : IsDensity (basisState i) := by
  refine ⟨?_, by simp [basisState]⟩
  have : basisState i = vecMulVec (Pi.single i 1) (star (Pi.single i (1 : ℂ))) := by
    ext a b
    by_cases ha : i = a
    · subst ha
      by_cases hb : i = b
      · subst hb
        simp [basisState, vecMulVec_apply]
      · simp [basisState, vecMulVec_apply, hb, Ne.symm hb]
    · simp [basisState, vecMulVec_apply, ha, Ne.symm ha]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

theorem basisState_mul_self (i : n) : basisState i * basisState i = basisState i := by
  simp [basisState]

theorem basisCloner_conj (i₀ : n) (X : Matrix (n × n) (n × n) ℂ) :
    basisCloner i₀ * X * star (basisCloner i₀) = X.submatrix (clonePerm i₀) (clonePerm i₀) := by
  ext p q
  simp [basisCloner, mul_apply, star_apply, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite,
    Finset.sum_ite_eq']

/-- **The basis cloner clones every basis state**, with the blank `|i₀⟩⟨i₀|`. -/
theorem basisCloner_clone (i₀ i : n) :
    basisCloner i₀ * (basisState i ⊗ₖ basisState i₀) * star (basisCloner i₀) =
      basisState i ⊗ₖ basisState i := by
  rw [basisCloner_conj]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [submatrix_apply, kroneckerMap_apply, basisState, Matrix.single_apply, clonePerm,
    Equiv.coe_fn_mk]
  by_cases ha : i = a
  · subst ha
    by_cases hc : i = c
    · subst hc
      have key : ∀ x, i₀ = Equiv.swap i₀ i x ↔ i = x := fun x => by
        rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
      simp only [key]
    · simp [hc]
  · simp [ha]

end ProjectAinos.QuantumInformation
