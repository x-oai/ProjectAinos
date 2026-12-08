/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Spectral projections of a Hermitian matrix

For a Hermitian matrix `A` with eigenvector unitary `U` and eigenvalues `e`, the spectral
projection onto a real number `x` is `U · diag(e i = x) · U*`. The projections are Hermitian,
idempotent and mutually orthogonal; over the spectrum they sum to one and resolve `A`. The
exponential of `c • A` is the spectral sum of `exp (c x)`.
-/

@[expose] public section
noncomputable section

open Matrix Unitary
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Conjugation by a unitary matrix, as a star-algebra automorphism. -/
abbrev unitaryConj (U : unitaryGroup n ℂ) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  conjStarAlgAut ℂ (Matrix n n ℂ) U

theorem unitaryConj_apply (U : unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    unitaryConj U X = (U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ) := rfl

theorem inv_unitary (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)⁻¹ = star (U : Matrix n n ℂ) :=
  inv_eq_left_inv (Unitary.star_mul_self_of_mem U.2)

/-- The exponential commutes with unitary conjugation of a diagonal matrix. -/
theorem exp_unitaryConj_diagonal (U : unitaryGroup n ℂ) (d : n → ℂ) :
    NormedSpace.exp (unitaryConj U (diagonal d)) =
      unitaryConj U (diagonal fun i => Complex.exp (d i)) := by
  have hU : IsUnit (U : Matrix n n ℂ) :=
    IsUnit.of_mul_eq_one _ (Unitary.mul_star_self_of_mem U.2)
  rw [unitaryConj_apply, unitaryConj_apply, ← inv_unitary, exp_conj _ _ hU, exp_diagonal,
    Pi.exp_def, Complex.exp_eq_exp_ℂ]

variable {A : Matrix n n ℂ}

theorem eq_unitaryConj (hA : A.IsHermitian) :
    A = unitaryConj hA.eigenvectorUnitary (diagonal fun i => (hA.eigenvalues i : ℂ)) :=
  hA.spectral_theorem

/-- The spectral projection of a Hermitian matrix onto the real number `x`; it is zero
unless `x` is an eigenvalue. -/
def eigenProjection (hA : A.IsHermitian) (x : ℝ) : Matrix n n ℂ :=
  unitaryConj hA.eigenvectorUnitary
    (diagonal fun i => if hA.eigenvalues i = x then (1 : ℂ) else 0)

/-- The spectrum of a Hermitian matrix as a finite set of reals. -/
def spectrumSet (hA : A.IsHermitian) : Finset ℝ := Finset.univ.image hA.eigenvalues

theorem mem_spectrumSet (hA : A.IsHermitian) (i : n) : hA.eigenvalues i ∈ spectrumSet hA :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem eigenProjection_isHermitian (hA : A.IsHermitian) (x : ℝ) :
    (eigenProjection hA x).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, eigenProjection, ← map_star, star_eq_conjTranspose,
    diagonal_conjTranspose]
  congr 2
  funext i
  split_ifs <;> simp [*]

theorem eigenProjection_mul (hA : A.IsHermitian) (x y : ℝ) :
    eigenProjection hA x * eigenProjection hA y =
      if x = y then eigenProjection hA x else 0 := by
  rw [eigenProjection, eigenProjection, ← map_mul, diagonal_mul_diagonal]
  split_ifs with hxy
  · subst hxy
    congr 2
    funext i
    split_ifs <;> simp
  · rw [← map_zero (unitaryConj hA.eigenvectorUnitary), ← diagonal_zero]
    congr 2
    funext i
    split_ifs with h₁ h₂ <;> simp_all

theorem eigenProjection_mul_self (hA : A.IsHermitian) (x : ℝ) :
    eigenProjection hA x * eigenProjection hA x = eigenProjection hA x := by
  rw [eigenProjection_mul, ite_eq_left rfl]

theorem eigenProjection_mul_of_ne (hA : A.IsHermitian) {x y : ℝ} (h : x ≠ y) :
    eigenProjection hA x * eigenProjection hA y = 0 := by
  rw [eigenProjection_mul, ite_eq_right h]

theorem eigenProjection_posSemidef (hA : A.IsHermitian) (x : ℝ) :
    (eigenProjection hA x).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (eigenProjection hA x)
  rwa [(eigenProjection_isHermitian hA x).eq, eigenProjection_mul_self] at h

theorem eigenProjection_eq_zero (hA : A.IsHermitian) {x : ℝ} (hx : x ∉ spectrumSet hA) :
    eigenProjection hA x = 0 := by
  rw [eigenProjection, ← map_zero (unitaryConj hA.eigenvectorUnitary), ← diagonal_zero]
  congr 2
  funext i
  rw [ite_eq_right]
  rintro rfl
  exact hx (mem_spectrumSet hA i)

/-- The diagonal identity behind the spectral resolution. -/
theorem sum_spectrumSet_ite (hA : A.IsHermitian) (f : ℝ → ℂ) (i : n) :
    ∑ x ∈ spectrumSet hA, (if hA.eigenvalues i = x then f x else 0) = f (hA.eigenvalues i) := by
  rw [Finset.sum_ite_eq, ite_eq_left (mem_spectrumSet hA i)]

/-- Spectral sums of projections. -/
theorem sum_smul_eigenProjection (hA : A.IsHermitian) (f : ℝ → ℂ) :
    ∑ x ∈ spectrumSet hA, f x • eigenProjection hA x =
      unitaryConj hA.eigenvectorUnitary (diagonal fun i => f (hA.eigenvalues i)) := by
  simp only [eigenProjection, ← map_smul, ← map_sum]
  congr 1
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact sum_spectrumSet_ite hA f i
  · simp [diagonal_apply_ne _ hij]

/-- **Resolution of the identity.** -/
theorem sum_eigenProjection (hA : A.IsHermitian) :
    ∑ x ∈ spectrumSet hA, eigenProjection hA x = 1 := by
  have h := sum_smul_eigenProjection hA (fun _ => 1)
  simp only [one_smul, diagonal_one, map_one] at h
  exact h

/-- **Spectral resolution.** -/
theorem sum_smul_eigenProjection_eq (hA : A.IsHermitian) :
    ∑ x ∈ spectrumSet hA, (x : ℂ) • eigenProjection hA x = A := by
  rw [sum_smul_eigenProjection hA (fun x => (x : ℂ)), ← eq_unitaryConj hA]

theorem mul_eigenProjection (hA : A.IsHermitian) (x : ℝ) :
    A * eigenProjection hA x = (x : ℂ) • eigenProjection hA x := by
  rw [show A * eigenProjection hA x = unitaryConj hA.eigenvectorUnitary
      (diagonal fun i => (hA.eigenvalues i : ℂ)) * eigenProjection hA x from
    congrArg (· * eigenProjection hA x) (eq_unitaryConj hA)]
  rw [eigenProjection, ← map_mul, diagonal_mul_diagonal, ← map_smul, ← diagonal_smul]
  congr 2
  funext i
  split_ifs with h
  · simp [h]
  · simp [h]

theorem eigenProjection_mul_eq (hA : A.IsHermitian) (x : ℝ) :
    eigenProjection hA x * A = (x : ℂ) • eigenProjection hA x := by
  rw [show eigenProjection hA x * A = eigenProjection hA x * unitaryConj
      hA.eigenvectorUnitary (diagonal fun i => (hA.eigenvalues i : ℂ)) from
    congrArg (eigenProjection hA x * ·) (eq_unitaryConj hA)]
  rw [eigenProjection, ← map_mul, diagonal_mul_diagonal, ← map_smul, ← diagonal_smul]
  congr 2
  funext i
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Spectral form of the exponential.** -/
theorem exp_smul_eq_sum (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • A) =
      ∑ x ∈ spectrumSet hA, Complex.exp (c * x) • eigenProjection hA x := by
  rw [sum_smul_eigenProjection hA (fun x => Complex.exp (c * x))]
  conv_lhs => rw [eq_unitaryConj hA]
  rw [← map_smul, ← diagonal_smul, exp_unitaryConj_diagonal]
  rfl

/-- An eigenvector lies in the range of the projection onto its eigenvalue and in the kernel
of the others. -/
theorem eigenProjection_mulVec_of_mulVec_eq (hA : A.IsHermitian) {v : n → ℂ} {E : ℝ}
    (hv : A *ᵥ v = (E : ℂ) • v) (x : ℝ) :
    eigenProjection hA x *ᵥ v = if x = E then v else 0 := by
  have hvanish : ∀ y : ℝ, y ≠ E → eigenProjection hA y *ᵥ v = 0 := by
    intro y hy
    have h₁ : eigenProjection hA y *ᵥ (A *ᵥ v) = (y : ℂ) • (eigenProjection hA y *ᵥ v) := by
      rw [mulVec_mulVec, eigenProjection_mul_eq, smul_mulVec]
    have h₂ : eigenProjection hA y *ᵥ (A *ᵥ v) = (E : ℂ) • (eigenProjection hA y *ᵥ v) := by
      rw [hv, mulVec_smul]
    have key : ((y : ℂ) - E) • (eigenProjection hA y *ᵥ v) = 0 := by
      rw [sub_smul, ← h₁, ← h₂, sub_self]
    exact (smul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hy))
  split_ifs with h
  · subst h
    have hsum : ∑ y ∈ spectrumSet hA, eigenProjection hA y *ᵥ v = v := by
      rw [← sum_mulVec, sum_eigenProjection, one_mulVec]
    rw [Finset.sum_eq_single x (fun y _ hy => hvanish y hy)
      (fun hx => by rw [eigenProjection_eq_zero hA hx, zero_mulVec])] at hsum
    exact hsum
  · exact hvanish x h

end ProjectAinos.QuantumMechanics.Finite
