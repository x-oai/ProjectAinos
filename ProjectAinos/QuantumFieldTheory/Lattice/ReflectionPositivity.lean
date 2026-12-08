/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reflection positivity of a lattice covariance

Let `A` be a symmetric matrix on a finite set `Λ` with a nonnegative quadratic form and an
inverse, invariant under an involution `θ` of `Λ`. Let `P ⊆ Λ` be disjoint from `θ P`, let
`θ` fix every point outside `P ∪ θ P`, and let `A` have no entry between `P` and `θ P`. Then
the covariance `A⁻¹` is **reflection positive**: `⟨θ F, A⁻¹ F⟩ ≥ 0` for every `F` supported in
`P` (`reflection_positive`).

The proof is a harmonic extension. With `u = A⁻¹ F` and `w = u ∘ θ`, the vector `h` equal to
`w` on `P` and to `u` elsewhere satisfies `⟨θ F, A⁻¹ F⟩ = ⟨h, A h⟩`.

The instance is the Gaussian free field on the periodic lattice `ZMod (2N) × S`: the operator
`m² − Δ + K` with the time Laplacian of the cycle `ZMod (2N)` and a symmetric spatial coupling
`K` with a nonnegative form (`latticeOperator`). Its inverse is reflection positive for the
time reflection `t ↦ −t` through the sites `0` and `N`
(`latticeOperator_reflection_positive`). The two-dimensional torus `ZMod (2N) × ZMod L`, with
the cycle Laplacian as `K`, is an instance (`torus_reflection_positive`).
-/

@[expose] public section
noncomputable section

open Matrix

namespace ProjectAinos.QuantumFieldTheory.Lattice

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **Reflection positivity of the inverse of a matrix without coupling across the plane.** -/
theorem reflection_positive (A : Matrix Λ Λ ℝ) (hsymm : Aᵀ = A)
    (hpos : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) (hunit : IsUnit A) (θ : Λ → Λ)
    (hθ : Function.Involutive θ) (hAθ : ∀ i j, A (θ i) (θ j) = A i j) (P : Set Λ)
    (hP : ∀ i ∈ P, θ i ∉ P) (hfix : ∀ i, i ∉ P → θ i ∉ P → θ i = i)
    (hcut : ∀ i ∈ P, ∀ j, θ j ∈ P → A i j = 0) (F : Λ → ℝ) (hF : ∀ i ∉ P, F i = 0) :
    0 ≤ (F ∘ θ) ⬝ᵥ (A⁻¹ *ᵥ F) := by
  classical
  have hu : A *ᵥ (A⁻¹ *ᵥ F) = F := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hunit), one_mulVec]
  generalize A⁻¹ *ᵥ F = u at hu ⊢
  let e : Λ ≃ Λ := hθ.toPerm θ
  have he (i : Λ) : e i = θ i := rfl
  have hw (j : Λ) : (A *ᵥ (u ∘ θ)) j = F (θ j) := by
    rw [← hu]
    simp only [mulVec, dotProduct, Function.comp_apply]
    rw [← e.sum_comp (fun k => A (θ j) k * u k)]
    simp only [he, hAθ]
  have hT : (F ∘ θ) ⬝ᵥ u = F ⬝ᵥ (u ∘ θ) := by
    simp only [dotProduct, Function.comp_apply]
    rw [← e.sum_comp (fun i => F i * u (θ i))]
    simp only [he, hθ _]
  let h : Λ → ℝ := fun i => if i ∈ P then u (θ i) else u i
  have h1 : F ⬝ᵥ (u ∘ θ) = F ⬝ᵥ h := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ P
    · simp [h, hi]
    · simp [hF i hi]
  have h2 : F ⬝ᵥ h = h ⬝ᵥ (A *ᵥ u) := by rw [hu, dotProduct_comm]
  have hvec (j : Λ) (hj : j ∈ P) : (h ᵥ* A) j = 0 := by
    have hj' : (h ᵥ* A) j = (A *ᵥ (u ∘ θ)) j := by
      simp only [vecMul, mulVec, dotProduct, Function.comp_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkj : A k j = A j k := by rw [← transpose_apply A j k, hsymm]
      rw [hkj]
      by_cases hk : k ∈ P
      · simp only [h, hk, ↓reduceIte]
        ring
      · by_cases hθk : θ k ∈ P
        · rw [hcut j hj k hθk]
          ring
        · simp only [h, hk, ↓reduceIte, hfix k hk hθk]
          ring
    rw [hj', hw]
    exact hF _ (hP j hj)
  have h3 : h ⬝ᵥ (A *ᵥ u) = h ⬝ᵥ (A *ᵥ h) := by
    rw [dotProduct_mulVec h A u, dotProduct_mulVec h A h]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ P
    · rw [hvec j hj, zero_mul, zero_mul]
    · simp [h, hj]
  rw [hT, h1, h2, h3]
  exact hpos h

/-! ### The cycle Laplacian -/

/-- The Laplacian `(−Δ y)(t) = 2 y(t) − y(t + 1) − y(t − 1)` of the cycle `ZMod n`. -/
def cycleLaplacian (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ := fun t t' =>
  2 * (if t' = t then 1 else 0) - (if t' = t + 1 then 1 else 0) - (if t' = t - 1 then 1 else 0)

variable {n : ℕ} [NeZero n]

theorem cycleLaplacian_mulVec (y : ZMod n → ℝ) (t : ZMod n) :
    (cycleLaplacian n *ᵥ y) t = 2 * y t - y (t + 1) - y (t - 1) := by
  simp [cycleLaplacian, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [NeZero n] in
theorem cycleLaplacian_transpose : (cycleLaplacian n)ᵀ = cycleLaplacian n := by
  ext t t'
  have e1 : t = t' ↔ t' = t := eq_comm
  have e2 : t = t' + 1 ↔ t' = t - 1 := by
    constructor <;> intro h <;> linear_combination -h
  have e3 : t = t' - 1 ↔ t' = t + 1 := by
    constructor <;> intro h <;> linear_combination -h
  simp only [transpose_apply, cycleLaplacian, e1, e2, e3]
  ring

omit [NeZero n] in
theorem cycleLaplacian_neg (t t' : ZMod n) :
    cycleLaplacian n (-t) (-t') = cycleLaplacian n t t' := by
  simp only [cycleLaplacian, neg_inj, show ∀ a b : ZMod n, (-b = -a + 1 ↔ b = a - 1) from
    fun a b => by constructor <;> intro h <;> linear_combination -h,
    show ∀ a b : ZMod n, (-b = -a - 1 ↔ b = a + 1) from
    fun a b => by constructor <;> intro h <;> linear_combination -h]
  ring

/-- The form of the cycle Laplacian is the sum of the squared differences. -/
theorem dotProduct_cycleLaplacian (y : ZMod n → ℝ) :
    y ⬝ᵥ (cycleLaplacian n *ᵥ y) = ∑ t, (y (t + 1) - y t) ^ 2 := by
  have hshift (f : ZMod n → ℝ) : ∑ t, f (t + 1) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  simp only [dotProduct, cycleLaplacian_mulVec]
  calc ∑ t, y t * (2 * y t - y (t + 1) - y (t - 1))
      = ∑ t, ((y (t + 1) - y t) ^ 2 + (y t ^ 2 - y (t + 1) ^ 2)
          + (y (t + 1) * y (t + 1 - 1) - y t * y (t - 1))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [add_sub_cancel_right]
        ring
    _ = ∑ t, (y (t + 1) - y t) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, hshift (fun t => y t ^ 2),
          hshift (fun t => y t * y (t - 1))]
        ring

theorem cycleLaplacian_nonneg (y : ZMod n → ℝ) : 0 ≤ y ⬝ᵥ (cycleLaplacian n *ᵥ y) := by
  rw [dotProduct_cycleLaplacian]
  exact Finset.sum_nonneg fun t _ => sq_nonneg _

/-! ### The periodic lattice -/

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The time Laplacian of the lattice `ZMod n × S`. -/
def timeLaplacian (n : ℕ) (S : Type) [DecidableEq S] :
    Matrix (ZMod n × S) (ZMod n × S) ℝ := fun i j =>
  if i.2 = j.2 then cycleLaplacian n i.1 j.1 else 0

/-- A spatial coupling `K` acting at each time of the lattice `ZMod n × S`. -/
def spaceCoupling (n : ℕ) (K : Matrix S S ℝ) : Matrix (ZMod n × S) (ZMod n × S) ℝ :=
  fun i j => if i.1 = j.1 then K i.2 j.2 else 0

/-- The lattice operator `m² − Δ_time + K` on `ZMod (2N) × S`. -/
def latticeOperator (N : ℕ) (m : ℝ) (K : Matrix S S ℝ) :
    Matrix (ZMod (2 * N) × S) (ZMod (2 * N) × S) ℝ :=
  (m ^ 2) • 1 + timeLaplacian (2 * N) S + spaceCoupling (2 * N) K

/-- The time reflection `(t, s) ↦ (−t, s)`. -/
def timeReflection (N : ℕ) (S : Type) (i : ZMod (2 * N) × S) : ZMod (2 * N) × S := (-i.1, i.2)

theorem timeLaplacian_mulVec (x : ZMod n × S → ℝ) (i : ZMod n × S) :
    (timeLaplacian n S *ᵥ x) i = (cycleLaplacian n *ᵥ fun t => x (t, i.2)) i.1 := by
  simp only [timeLaplacian, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

omit [DecidableEq S] in
theorem spaceCoupling_mulVec (K : Matrix S S ℝ) (x : ZMod n × S → ℝ) (i : ZMod n × S) :
    (spaceCoupling n K *ᵥ x) i = (K *ᵥ fun s => x (i.1, s)) i.2 := by
  simp only [spaceCoupling, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem dotProduct_timeLaplacian (x : ZMod n × S → ℝ) :
    x ⬝ᵥ (timeLaplacian n S *ᵥ x) =
      ∑ s, (fun t => x (t, s)) ⬝ᵥ (cycleLaplacian n *ᵥ fun t => x (t, s)) := by
  simp only [dotProduct, timeLaplacian_mulVec, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq S] in
theorem dotProduct_spaceCoupling (K : Matrix S S ℝ) (x : ZMod n × S → ℝ) :
    x ⬝ᵥ (spaceCoupling n K *ᵥ x) =
      ∑ t, (fun s => x (t, s)) ⬝ᵥ (K *ᵥ fun s => x (t, s)) := by
  simp only [dotProduct, spaceCoupling_mulVec, Fintype.sum_prod_type]

omit [NeZero n] [Fintype S] in
theorem timeLaplacian_transpose : (timeLaplacian n S)ᵀ = timeLaplacian n S := by
  ext i j
  simp only [transpose_apply, timeLaplacian, eq_comm (a := j.2)]
  split_ifs
  · rw [← transpose_apply (cycleLaplacian n), cycleLaplacian_transpose]
  · rfl

omit [NeZero n] [Fintype S] [DecidableEq S] in
theorem spaceCoupling_transpose {K : Matrix S S ℝ} (hK : Kᵀ = K) :
    (spaceCoupling n K)ᵀ = spaceCoupling n K := by
  ext i j
  simp only [transpose_apply, spaceCoupling, eq_comm (a := j.1)]
  split_ifs
  · rw [← transpose_apply K, hK]
  · rfl

/-! ### The reflection through the sites `0` and `N` -/

section Reflection

variable {N : ℕ} [NeZero N]

/-- The open half `0 < t < N` of the cycle `ZMod (2N)`. -/
def upperHalf (N : ℕ) (t : ZMod (2 * N)) : Prop := 0 < t.val ∧ t.val < N

theorem val_neg (t : ZMod (2 * N)) : (-t).val = if t.val = 0 then 0 else 2 * N - t.val := by
  rw [ZMod.neg_val]
  simp only [← ZMod.val_eq_zero t]

theorem val_lt_two_mul (t : ZMod (2 * N)) : t.val < 2 * N := ZMod.val_lt t

theorem one_lt_two_mul : 1 < 2 * N := by
  have := NeZero.pos N
  omega

theorem val_add_one {t : ZMod (2 * N)} (ht : t.val < N) : (t + 1).val = t.val + 1 := by
  have : Fact (1 < 2 * N) := ⟨one_lt_two_mul⟩
  rw [ZMod.val_add_of_lt, ZMod.val_one]
  rw [ZMod.val_one]
  omega

theorem val_sub_one {t : ZMod (2 * N)} (ht : 0 < t.val) : (t - 1).val = t.val - 1 := by
  have : Fact (1 < 2 * N) := ⟨one_lt_two_mul⟩
  rw [ZMod.val_sub, ZMod.val_one]
  rw [ZMod.val_one]
  omega

theorem not_upperHalf_neg {t : ZMod (2 * N)} (ht : upperHalf N t) : ¬upperHalf N (-t) := by
  have h2 := val_lt_two_mul t
  unfold upperHalf at *
  rw [val_neg]
  split_ifs <;> omega

theorem not_upperHalf_neg_add_one {t : ZMod (2 * N)} (ht : upperHalf N t) :
    ¬upperHalf N (-(t + 1)) := by
  have h1 := val_add_one ht.2
  have h2 := val_lt_two_mul (t + 1)
  unfold upperHalf at *
  rw [val_neg, h1]
  split_ifs <;> omega

theorem not_upperHalf_neg_sub_one {t : ZMod (2 * N)} (ht : upperHalf N t) :
    ¬upperHalf N (-(t - 1)) := by
  have h1 := val_sub_one ht.1
  have h2 := val_lt_two_mul t
  unfold upperHalf at *
  rw [val_neg, h1]
  split_ifs <;> omega

theorem neg_eq_self_of_not_upperHalf {t : ZMod (2 * N)} (ht : ¬upperHalf N t)
    (ht' : ¬upperHalf N (-t)) : -t = t := by
  have h2 := val_lt_two_mul t
  unfold upperHalf at *
  rw [val_neg] at ht'
  apply ZMod.val_injective
  rw [val_neg]
  split_ifs at ht' ⊢ <;> omega

end Reflection

/-! ### Reflection positivity of the lattice covariance -/

theorem dotProduct_self_nonneg' {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

variable {N : ℕ} [NeZero N]

omit [Fintype S] [NeZero N] in
theorem latticeOperator_transpose (m : ℝ) {K : Matrix S S ℝ} (hK : Kᵀ = K) :
    (latticeOperator N m K)ᵀ = latticeOperator N m K := by
  rw [latticeOperator, transpose_add, transpose_add, transpose_smul, transpose_one,
    timeLaplacian_transpose, spaceCoupling_transpose hK]

/-- The form of the lattice operator is at least `m² ‖x‖²`. -/
theorem le_dotProduct_latticeOperator (m : ℝ) {K : Matrix S S ℝ}
    (hKpos : ∀ y, 0 ≤ y ⬝ᵥ (K *ᵥ y)) (x : ZMod (2 * N) × S → ℝ) :
    m ^ 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (latticeOperator N m K *ᵥ x) := by
  rw [latticeOperator, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_timeLaplacian,
    dotProduct_spaceCoupling]
  have h1 := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) =>
    cycleLaplacian_nonneg (n := 2 * N) fun t => x (t, s)
  have h2 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hKpos fun s => x (t, s)
  linarith

theorem isUnit_latticeOperator {m : ℝ} (hm : m ≠ 0) {K : Matrix S S ℝ}
    (hKpos : ∀ y, 0 ≤ y ⬝ᵥ (K *ᵥ y)) : IsUnit (latticeOperator N m K) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have hz : latticeOperator N m K *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have h := le_dotProduct_latticeOperator (N := N) m hKpos (x - y)
  rw [hz, dotProduct_zero] at h
  have hm2 : 0 < m ^ 2 := by positivity
  have hdot : (x - y) ⬝ᵥ (x - y) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hm2) (dotProduct_self_nonneg' _)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

omit [Fintype S] [NeZero N] in
theorem latticeOperator_timeReflection (m : ℝ) (K : Matrix S S ℝ) (i j : ZMod (2 * N) × S) :
    latticeOperator N m K (timeReflection N S i) (timeReflection N S j) =
      latticeOperator N m K i j := by
  simp only [latticeOperator, Matrix.add_apply, Matrix.smul_apply, timeLaplacian, spaceCoupling,
    timeReflection, one_apply, Prod.ext_iff, neg_inj, cycleLaplacian_neg]

omit [Fintype S] in
theorem latticeOperator_eq_zero (m : ℝ) (K : Matrix S S ℝ) {i j : ZMod (2 * N) × S}
    (hi : upperHalf N i.1) (hj : upperHalf N (-j.1)) : latticeOperator N m K i j = 0 := by
  have hne : i.1 ≠ j.1 := fun h => not_upperHalf_neg hi (h ▸ hj)
  have hadd : j.1 ≠ i.1 + 1 := fun h => not_upperHalf_neg_add_one hi (h ▸ hj)
  have hsub : j.1 ≠ i.1 - 1 := fun h => not_upperHalf_neg_sub_one hi (h ▸ hj)
  simp [latticeOperator, timeLaplacian, spaceCoupling, cycleLaplacian, one_apply,
    Prod.ext_iff, hne, hne.symm, hadd, hsub]

/-- **The lattice covariance `(m² − Δ + K)⁻¹` is reflection positive** for the time reflection
through the sites `0` and `N` of the periodic lattice `ZMod (2N) × S`. -/
theorem latticeOperator_reflection_positive {m : ℝ} (hm : m ≠ 0) {K : Matrix S S ℝ}
    (hK : Kᵀ = K) (hKpos : ∀ y, 0 ≤ y ⬝ᵥ (K *ᵥ y)) (F : ZMod (2 * N) × S → ℝ)
    (hF : ∀ i, ¬upperHalf N i.1 → F i = 0) :
    0 ≤ (F ∘ timeReflection N S) ⬝ᵥ ((latticeOperator N m K)⁻¹ *ᵥ F) := by
  refine reflection_positive _ (latticeOperator_transpose m hK)
    (fun x => (mul_nonneg (sq_nonneg m) (dotProduct_self_nonneg' x)).trans
      (le_dotProduct_latticeOperator m hKpos x))
    (isUnit_latticeOperator hm hKpos) _ (fun i => by simp [timeReflection])
    (latticeOperator_timeReflection m K) {i | upperHalf N i.1}
    (fun i hi => not_upperHalf_neg hi) (fun i hi hθi => ?_)
    (fun i hi j hj => latticeOperator_eq_zero m K hi hj) F hF
  exact Prod.ext (neg_eq_self_of_not_upperHalf hi hθi) rfl

/-- **The two-dimensional torus**: the covariance `(m² − Δ)⁻¹` of `ZMod (2N) × ZMod L` is
reflection positive. -/
theorem torus_reflection_positive (L : ℕ) [NeZero L] {m : ℝ} (hm : m ≠ 0)
    (F : ZMod (2 * N) × ZMod L → ℝ) (hF : ∀ i, ¬upperHalf N i.1 → F i = 0) :
    0 ≤ (F ∘ timeReflection N (ZMod L)) ⬝ᵥ
      ((latticeOperator N m (cycleLaplacian L))⁻¹ *ᵥ F) :=
  latticeOperator_reflection_positive hm cycleLaplacian_transpose cycleLaplacian_nonneg F hF

end ProjectAinos.QuantumFieldTheory.Lattice
