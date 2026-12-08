/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumStatisticalMechanics.Equilibration
public import ProjectAinos.QuantumStatisticalMechanics.Typicality
public import ProjectAinos.StatisticalMechanics.BoxOccupancy

/-! # Noninteracting two-level sites

A block of `k` sites and an environment of `M` sites, each with levels `0` and `1` and the common
gap `Δ ≠ 0`, have the Hamiltonian `Δ · (number of excitations)`, diagonal in the configuration
basis. The energy shell `{Δ m}` is the `m`-excitation sector, of dimension `C(k + M, m)`.

* `born_sectorState_blockCount`: in the microcanonical state of the sector, the number of
  excitations measured on the block has the **hypergeometric law**
  `C(k, j) C(M, m - j) / C(k + M, m)`.
* `born_sectorState_sq`: its variance is `k m (N - k)(N - m) / (N² (N - 1))` with `N = k + M`.
* `born_sectorState_deviation_le`: **Chebyshev's bound** for the deviation of the block count from
  its mean `k m / N`, and the finite-size bound `k / (4 a²)`.
* `shellLaw_real_deviation_le`: the same bound for **typical pure states** of the sector.
* `born_schrodinger_basisState`: a configuration of the sector is a stationary state whose block
  count never changes; with the whole block excited it stays out of equilibrium.

The counting of configurations reuses `BoxOccupancy.card_leftCount_eq` of Topic 6.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace ProjectAinos.QuantumStatisticalMechanics.Spins

open ProjectAinos.QuantumMechanics.Finite ProjectAinos.StatisticalMechanics.BoxOccupancy

/-! ### Counting excitations -/

/-- The number of excited sites of a configuration. -/
def excitations {k : ℕ} (s : Fin k → Bool) : ℕ := #{i | s i = true}

theorem card_excitations_eq (k j : ℕ) :
    #{s : Fin k → Bool | excitations s = j} = k.choose j :=
  card_leftCount_eq k j

theorem excitations_le {k : ℕ} (s : Fin k → Bool) : excitations s ≤ k :=
  (card_filter_le _ _).trans (by simp)

/-- Sums of a function of the number of excitations. -/
theorem sum_excitations (k : ℕ) (f : ℕ → ℝ) :
    ∑ s : Fin k → Bool, f (excitations s) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * f j := by
  rw [← sum_fiberwise_of_maps_to' (t := range (k + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (excitations_le s)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, card_excitations_eq, nsmul_eq_mul]

/-- Configurations of a block of `k` sites and an environment of `M` sites. -/
abbrev Config (k M : ℕ) : Type := (Fin k → Bool) × (Fin M → Bool)

/-- The total number of excitations. -/
def totalExcitations {k M : ℕ} (p : Config k M) : ℕ := excitations p.1 + excitations p.2

/-- Sums over the `m`-excitation sector of a function of the block count. -/
theorem sum_sector (k M m : ℕ) (g : ℕ → ℝ) :
    ∑ p : Config k M, (if totalExcitations p = m then g (excitations p.1) else 0) =
      ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * g x.1 := by
  have h : ∀ p : Config k M, (if totalExcitations p = m then g (excitations p.1) else 0) =
      if excitations p.1 + excitations p.2 = m then g (excitations p.1) else 0 := fun _ => rfl
  have hprod : ∑ p : Config k M,
      (if totalExcitations p = m then g (excitations p.1) else 0) =
      ∑ s : Fin k → Bool, ∑ l ∈ range (M + 1),
        (M.choose l : ℝ) * (if excitations s + l = m then g (excitations s) else 0) := by
    rw [sum_congr rfl fun p _ => h p, Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ =>
      sum_excitations M fun l => if excitations s + l = m then g (excitations s) else 0
  rw [hprod]
  refine (sum_excitations k fun j => ∑ l ∈ range (M + 1),
    (M.choose l : ℝ) * if j + l = m then g j else 0).trans ?_
  calc ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ∑ l ∈ range (M + 1),
        (M.choose l : ℝ) * (if j + l = m then g j else 0)
      = ∑ x ∈ range (k + 1) ×ˢ range (M + 1),
          if x.1 + x.2 = m then (k.choose x.1 * M.choose x.2 : ℝ) * g x.1 else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
    _ = ∑ x ∈ (range (k + 1) ×ˢ range (M + 1)).filter (fun x => x.1 + x.2 = m),
          (k.choose x.1 * M.choose x.2 : ℝ) * g x.1 := (sum_filter _ _).symm
    _ = _ := by
        refine sum_subset (fun x hx => mem_antidiagonal.mpr (mem_filter.mp hx).2) ?_
        intro x hx hnot
        have hx' := mem_antidiagonal.mp hx
        rw [mem_filter, mem_product, mem_range, mem_range] at hnot
        by_cases h1 : x.1 < k + 1
        · have h2 : M < x.2 := by
            by_contra h2
            exact hnot ⟨⟨h1, by omega⟩, hx'⟩
          rw [Nat.choose_eq_zero_of_lt h2]
          simp
        · rw [Nat.choose_eq_zero_of_lt (by omega : k < x.1)]
          simp

/-- **Vandermonde's identity**, the dimension of the sector. -/
theorem sum_antidiagonal_choose (k M m : ℕ) :
    ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) = (k + M).choose m := by
  rw [Nat.add_choose_eq]
  push_cast
  rfl

/-- The first shift identity: `∑ j C(k + 1, j) C(M, l) = (k + 1) C(k + M, m)` over
`j + l = m + 1`. -/
theorem sum_antidiagonal_succ_mul (k M m : ℕ) :
    ∑ x ∈ antidiagonal (m + 1), ((k + 1).choose x.1 * M.choose x.2 : ℝ) * x.1 =
      (k + 1) * (k + M).choose m := by
  rw [Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [← sum_antidiagonal_choose k M m, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : ((k + 1 : ℕ) : ℝ) * k.choose x.1 = ((k + 1).choose (x.1 + 1) : ℝ) * (x.1 + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k x.1
  push_cast at h ⊢
  linear_combination (-(M.choose x.2 : ℝ)) * h

/-- The second shift identity, for the factorial moment `j (j - 1)`. -/
theorem sum_antidiagonal_succ_succ_mul (k M m : ℕ) :
    ∑ x ∈ antidiagonal (m + 2), ((k + 2).choose x.1 * M.choose x.2 : ℝ) * (x.1 * (x.1 - 1)) =
      (k + 2) * (k + 1) * (k + M).choose m := by
  rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, sub_self, mul_zero]
  rw [← sum_antidiagonal_choose k M m, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h₁ : ((k + 1 : ℕ) : ℝ) * k.choose x.1 =
      ((k + 1).choose (x.1 + 1) : ℝ) * (x.1 + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k x.1
  have h₂ : ((k + 2 : ℕ) : ℝ) * (k + 1).choose (x.1 + 1) =
      ((k + 2).choose (x.1 + 2) : ℝ) * (x.1 + 2 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + 1) (x.1 + 1)
  push_cast at h₁ h₂ ⊢
  linear_combination (-(M.choose x.2 : ℝ) * (x.1 + 1)) * h₂ +
    (-(M.choose x.2 : ℝ) * (k + 2)) * h₁

/-- **The mean of the hypergeometric law**, as an identity of sums. -/
theorem sum_antidiagonal_mul (k M m : ℕ) :
    (∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * x.1) * (k + M) =
      k * m * (k + M).choose m := by
  rcases m with _ | m
  · simp
  rcases k with _ | k
  · rw [sum_eq_zero fun x _ => ?_]
    · simp
    · rcases Nat.eq_zero_or_pos x.1 with h | h
      · simp [h]
      · rw [Nat.choose_eq_zero_of_lt h]
        simp
  rw [sum_antidiagonal_succ_mul]
  have h : (((k + M) + 1 : ℕ) : ℝ) * (k + M).choose m =
      (((k + M) + 1).choose (m + 1) : ℝ) * (m + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + M) m
  have hk : k + 1 + M = k + M + 1 := by omega
  rw [hk]
  push_cast at h ⊢
  linear_combination ((k : ℝ) + 1) * h

/-- **The second factorial moment of the hypergeometric law**, as an identity of sums. -/
theorem sum_antidiagonal_mul_sub_one (k M m : ℕ) :
    (∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * (x.1 * (x.1 - 1))) *
        ((k + M) * (k + M - 1)) =
      k * (k - 1) * (m * (m - 1)) * (k + M).choose m := by
  have hzero : ∀ x ∈ antidiagonal m, x.1 ≤ 1 → (x.1 : ℝ) * (x.1 - 1) = 0 := by
    intro x _ hx
    interval_cases h : x.1 <;> simp
  rcases m with _ | _ | m
  · simp
  · rw [sum_eq_zero fun x hx => by
      rw [hzero x hx (by have := mem_antidiagonal.mp hx; omega), mul_zero]]
    simp
  rcases k with _ | _ | k
  · rw [sum_eq_zero fun x hx => ?_]
    · simp
    · rcases Nat.lt_or_ge x.1 2 with h | h
      · rw [hzero x hx (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < x.1)]
        simp
  · rw [sum_eq_zero fun x hx => ?_]
    · simp
    · rcases Nat.lt_or_ge x.1 2 with h | h
      · rw [hzero x hx (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < x.1)]
        simp
  rw [sum_antidiagonal_succ_succ_mul]
  have h₁ : (((k + M) + 1 : ℕ) : ℝ) * (k + M).choose m =
      (((k + M) + 1).choose (m + 1) : ℝ) * (m + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + M) m
  have h₂ : (((k + M) + 2 : ℕ) : ℝ) * ((k + M) + 1).choose (m + 1) =
      (((k + M) + 2).choose (m + 2) : ℝ) * (m + 2 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + M + 1) (m + 1)
  have hk : k + 1 + 1 + M = k + M + 2 := by omega
  rw [hk]
  push_cast at h₁ h₂ ⊢
  linear_combination ((k : ℝ) + 2) * (k + 1) * (m + 1) * h₂ +
    ((k : ℝ) + 2) * (k + 1) * (k + M + 2) * h₁

/-! ### The spin model and its microcanonical state -/

variable {k M : ℕ}

/-- The energy `Δ · (number of excitations)` of a configuration. -/
def energy (Δ : ℝ) (p : Config k M) : ℝ := Δ * totalExcitations p

/-- The Hamiltonian of `k + M` noninteracting two-level sites with gap `Δ`. -/
abbrev hamiltonian (k M : ℕ) (Δ : ℝ) : Matrix (Config k M) (Config k M) ℂ :=
  diagonal fun p => (energy Δ p : ℂ)

theorem isHermitian_hamiltonian (k M : ℕ) (Δ : ℝ) : (hamiltonian k M Δ).IsHermitian :=
  isHermitian_diagonal_ofReal _

/-- The energy shell `{Δ m}` of the `m`-excitation sector. -/
def sector (Δ : ℝ) (m : ℕ) : Set ℝ := {Δ * m}

theorem indicator_sector {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℕ) (p : Config k M) :
    (sector Δ m).indicator (1 : ℝ → ℝ) (energy Δ p) = if totalExcitations p = m then 1 else 0 := by
  by_cases h : totalExcitations p = m
  · simp [sector, energy, h]
  · rw [Set.indicator_of_notMem]
    · simp [h]
    · simp only [sector, energy, Set.mem_singleton_iff, mul_eq_mul_left_iff, hΔ, or_false]
      exact_mod_cast h

/-- The microcanonical state of the `m`-excitation sector. -/
abbrev sectorState (k M : ℕ) (Δ : ℝ) (m : ℕ) : Matrix (Config k M) (Config k M) ℂ :=
  microcanonical (isHermitian_hamiltonian k M Δ) (sector Δ m)

/-- **The sector has dimension `C(k + M, m)`.** -/
theorem shellDim_sector {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℕ) :
    (shellDim (isHermitian_hamiltonian k M Δ) (sector Δ m) : ℝ) = (k + M).choose m := by
  rw [shellDim_diagonal]
  simp_rw [indicator_sector hΔ]
  have h := sum_sector k M m fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_antidiagonal_choose]

theorem shellDim_sector_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hm : m ≤ k + M) :
    shellDim (isHermitian_hamiltonian k M Δ) (sector Δ m) ≠ 0 := by
  have h := shellDim_sector (k := k) (M := M) hΔ m
  have hpos : (0 : ℝ) < (k + M).choose m := by exact_mod_cast Nat.choose_pos hm
  intro h0
  rw [h0, Nat.cast_zero] at h
  linarith

theorem sectorState_eq {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℕ) :
    sectorState k M Δ m = diagonal fun p =>
      (((if totalExcitations p = m then ((k + M).choose m : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
  rw [sectorState, microcanonical_diagonal, shellDim_sector hΔ]
  congr 1
  funext p
  rw [indicator_sector hΔ]
  split_ifs <;> simp

theorem isDensity_sectorState {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hm : m ≤ k + M) :
    IsDensity (sectorState k M Δ m) :=
  isDensity_microcanonical _ (shellDim_sector_ne_zero hΔ hm)

/-! ### Observables of the block -/

/-- A function `g (K)` of the number `K` of excitations in the block, as an observable of the
whole system. -/
def blockObservable (k M : ℕ) (g : ℕ → ℝ) : Matrix (Config k M) (Config k M) ℂ :=
  diagonal fun p => (g (excitations p.1) : ℂ)

/-- A block observable acts on the block alone: it is `g (K) ⊗ 1`. -/
theorem blockObservable_eq_kronecker (g : ℕ → ℝ) :
    blockObservable k M g =
      (diagonal fun s : Fin k → Bool => (g (excitations s) : ℂ)) ⊗ₖ
        (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, blockObservable]
  simp

theorem posSemidef_blockObservable {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) :
    (blockObservable k M g).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun p => by exact_mod_cast hg _

/-- The microcanonical mean of a block observable is a hypergeometric sum. -/
theorem born_sectorState_blockObservable {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℕ) (g : ℕ → ℝ) :
    born (sectorState k M Δ m) (blockObservable k M g) =
      (∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * g x.1) / (k + M).choose m := by
  rw [sectorState_eq hΔ, blockObservable, born_diagonal_diagonal, ← sum_sector, sum_div]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [div_eq_inv_mul]

/-- **The hypergeometric law.** In the microcanonical state of the `m`-excitation sector the
number of excitations measured on the block is `j` with probability
`C(k, j) C(M, m - j) / C(k + M, m)`. -/
theorem born_sectorState_blockCount {Δ : ℝ} (hΔ : Δ ≠ 0) (m j : ℕ) :
    born (sectorState k M Δ m) (blockObservable k M fun i => if i = j then 1 else 0) =
      if j ≤ m then (k.choose j * M.choose (m - j) : ℝ) / (k + M).choose m else 0 := by
  rw [born_sectorState_blockObservable hΔ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  by_cases hj : j ≤ m
  · simp [hj, Nat.lt_succ_of_le hj]
  · have hj' : ¬ j < m + 1 := fun h => hj (Nat.le_of_lt_succ h)
    simp [hj, hj']

/-! ### Mean, variance and concentration of the block count -/

/-- The mean `k m / N` of the block count, with `N = k + M`. -/
def blockMean (k M m : ℕ) : ℝ := k * m / (k + M)

/-- The variance `k m M (N - m) / (N² (N - 1))` of the block count, with `N = k + M`. -/
def blockVariance (k M m : ℕ) : ℝ := k * m * M * (k + M - m) / ((k + M) ^ 2 * (k + M - 1))

theorem born_sectorState_mean {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hm : m ≤ k + M) (hN : 0 < k + M) :
    born (sectorState k M Δ m) (blockObservable k M fun i => i) = blockMean k M m := by
  have hN' : (0 : ℝ) < k + M := by exact_mod_cast hN
  rw [born_sectorState_blockObservable hΔ, blockMean,
    div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hm).ne') hN'.ne']
  linarith [sum_antidiagonal_mul k M m]

/-- **The variance of the hypergeometric law.** -/
theorem born_sectorState_sq {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hm : m ≤ k + M) (hN : 2 ≤ k + M) :
    born (sectorState k M Δ m) (blockObservable k M fun i => ((i : ℝ) - blockMean k M m) ^ 2) =
      blockVariance k M m := by
  rw [born_sectorState_blockObservable hΔ]
  set μ := blockMean k M m with hμ
  have hexp : ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * ((x.1 : ℝ) - μ) ^ 2 =
      (∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * (x.1 * (x.1 - 1))) +
        (1 - 2 * μ) * (∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * x.1) +
        μ ^ 2 * ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [hexp, sum_antidiagonal_choose]
  set D : ℝ := (((k + M).choose m : ℕ) : ℝ) with hD
  set S1 := ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * x.1
  set S2 := ∑ x ∈ antidiagonal m, (k.choose x.1 * M.choose x.2 : ℝ) * (x.1 * (x.1 - 1))
  have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast (Nat.choose_pos hm).ne'
  have hN0 : (k + M : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ k + M := by exact_mod_cast hN
    linarith
  have hN1 : (k + M - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ k + M := by exact_mod_cast hN
    linarith
  have h0 := sum_antidiagonal_choose k M m
  have h1 : S1 * (k + M) = k * m * D := sum_antidiagonal_mul k M m
  have h2 : S2 * ((k + M) * (k + M - 1)) = k * (k - 1) * (m * (m - 1)) * D :=
    sum_antidiagonal_mul_sub_one k M m
  have hS1 : S1 = k * m * D / (k + M) := by
    rw [eq_div_iff hN0]
    exact h1
  have hS2 : S2 = k * (k - 1) * (m * (m - 1)) * D / ((k + M) * (k + M - 1)) := by
    rw [eq_div_iff (mul_ne_zero hN0 hN1)]
    exact h2
  rw [hS1, hS2, hμ, blockMean, blockVariance]
  field_simp
  ring

/-- **Chebyshev's bound** for the deviation of the block count from its mean. -/
theorem born_sectorState_deviation_le {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hm : m ≤ k + M)
    (hN : 2 ≤ k + M) {a : ℝ} (ha : 0 < a) :
    born (sectorState k M Δ m)
        (blockObservable k M fun i => if a ≤ |(i : ℝ) - blockMean k M m| then 1 else 0) ≤
      blockVariance k M m / a ^ 2 := by
  rw [← born_sectorState_sq hΔ hm hN, born_sectorState_blockObservable hΔ,
    born_sectorState_blockObservable hΔ, div_right_comm]
  have hD : (0 : ℝ) ≤ (k + M).choose m := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hD
  rw [sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h
  · rw [one_le_div (by positivity), ← sq_abs ((x.1 : ℝ) - blockMean k M m)]
    exact pow_le_pow_left₀ ha.le h 2
  · positivity

/-- The variance of the block count is at most `k / 4`. -/
theorem blockVariance_le {m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k + M) (hN : 2 ≤ k + M) :
    blockVariance k M m ≤ k / 4 := by
  have hN' : (2 : ℝ) ≤ k + M := by exact_mod_cast hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k + M := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [blockVariance, div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by norm_num)]
  have hsq : 4 * (m * (k + M - m)) ≤ ((k : ℝ) + M) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + M - 2 * m)]
  have hMk : (M : ℝ) ≤ k + M - 1 := by linarith
  have hx : (0 : ℝ) ≤ m * (k + M - m) := mul_nonneg hm0 (by linarith)
  calc (k : ℝ) * m * M * (k + M - m) * 4 = (k : ℝ) * M * (4 * (m * (k + M - m))) := by ring
    _ ≤ (k : ℝ) * (k + M - 1) * (((k : ℝ) + M) ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hMk (by positivity)) hsq (by positivity)
        exact mul_nonneg (by positivity) (by linarith)
    _ = (k : ℝ) * ((k + M) ^ 2 * (k + M - 1)) := by ring

/-- **Finite-size concentration of the block count** in the microcanonical state. -/
theorem born_sectorState_deviation_le_div {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hk : 1 ≤ k)
    (hm : m ≤ k + M) (hN : 2 ≤ k + M) {a : ℝ} (ha : 0 < a) :
    born (sectorState k M Δ m)
        (blockObservable k M fun i => if a ≤ |(i : ℝ) - blockMean k M m| then 1 else 0) ≤
      k / (4 * a ^ 2) := by
  refine (born_sectorState_deviation_le hΔ hm hN ha).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (blockVariance_le hk hm hN) (by positivity)

/-- **Concentration for typical pure states.** For a uniformly distributed unit vector `ψ` of
the `m`-excitation sector, the probability that `ψ` gives weight more than `δ` to a deviation
`|K - k m / N| ≥ a` of the block count is at most `k / (4 a² δ)`. -/
theorem shellLaw_real_deviation_le {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k + M)
    (hN : 2 ≤ k + M) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (shellLaw (isHermitian_hamiltonian k M Δ) (sector Δ m)).real
        {ψ | δ < (star ψ ⬝ᵥ (blockObservable k M (fun i =>
          if a ≤ |(i : ℝ) - blockMean k M m| then 1 else 0) *ᵥ ψ)).re} ≤
      k / (4 * a ^ 2 * δ) := by
  rw [← div_div]
  refine shellLaw_real_lt_le _ (shellDim_sector_ne_zero hΔ hm)
    (posSemidef_blockObservable fun j => ?_) hδ
    (born_sectorState_deviation_le_div hΔ hk hm hN ha)
  split_ifs <;> norm_num

/-! ### A stationary state out of equilibrium -/

/-- The pure state of a configuration. -/
def basisState (p : Config k M) : Matrix (Config k M) (Config k M) ℂ :=
  diagonal fun q => ((if q = p then 1 else 0 : ℝ) : ℂ)

theorem isDensity_basisState (p : Config k M) : IsDensity (basisState p) := by
  refine isDensity_diagonal.mpr ⟨fun q => ?_, ?_⟩
  · split_ifs <;> norm_num
  · simp

/-- **A configuration is a stationary state.** -/
theorem schrodinger_basisState (Δ ħ t : ℝ) (p : Config k M) :
    schrodinger ħ (hamiltonian k M Δ) t (basisState p) = basisState p :=
  schrodinger_diagonal_diagonal _ ħ t

theorem born_basisState_blockObservable (p : Config k M) (g : ℕ → ℝ) :
    born (basisState p) (blockObservable k M g) = g (excitations p.1) := by
  rw [basisState, blockObservable, born_diagonal_diagonal]
  simp

/-- **The block count of a configuration never changes.** With the whole block excited, the
state stays at the deviation `k - k m / N` from the microcanonical mean for all times. -/
theorem born_schrodinger_basisState (Δ ħ t : ℝ) (p : Config k M) (g : ℕ → ℝ) :
    born (schrodinger ħ (hamiltonian k M Δ) t (basisState p)) (blockObservable k M g) =
      g (excitations p.1) := by
  rw [schrodinger_basisState, born_basisState_blockObservable]

/-- The time average of a configuration is the configuration itself. -/
theorem dephase_basisState (Δ : ℝ) (p : Config k M) :
    dephase (isHermitian_hamiltonian k M Δ) (basisState p) = basisState p := by
  rw [dephase_diagonal]
  ext q r
  by_cases hqr : q = r
  · subst hqr
    simp [basisState]
  · simp [basisState, diagonal_apply_ne _ hqr]

theorem excitations_true (k : ℕ) : excitations (fun _ : Fin k => true) = k := by
  simp [excitations]

/-- The sector contains a configuration whose block is fully excited when `k ≤ m ≤ k + M`. -/
theorem exists_config_block_excited {m : ℕ} (hkm : k ≤ m) (hm : m ≤ k + M) :
    ∃ p : Config k M, totalExcitations p = m ∧ excitations p.1 = k := by
  have hcard : 0 < #{t : Fin M → Bool | excitations t = m - k} := by
    rw [card_excitations_eq]
    exact Nat.choose_pos (by omega)
  obtain ⟨t, ht⟩ := card_pos.mp hcard
  have ht' : excitations t = m - k := (mem_filter.mp ht).2
  refine ⟨(fun _ => true, t), ?_, excitations_true k⟩
  rw [totalExcitations, excitations_true, ht']
  omega

end ProjectAinos.QuantumStatisticalMechanics.Spins
