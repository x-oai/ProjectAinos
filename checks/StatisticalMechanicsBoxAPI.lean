/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos.StatisticalMechanics.BoxOccupancy

/-! Public consumers of the box-occupancy model (research plan, Topic 6; issue #55, statement C):
the exact distribution of the left count, its concentration, equilibrium dominance, the Boltzmann
entropy and its additivity for two independent boxes, the failure of additivity for the total
left count, and positions in a box. Default elaborator options are intentional: these checks must
not rely on the implementation's transparency settings. Every statement is pinned with its
type. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal Finset

namespace ProjectAinos.StatisticalMechanics.BoxOccupancy

/-! ### The model -/

example {N : ℕ} (x : Fin N → Bool) :
    leftCount x = #{i | x i = true} :=
  rfl

example {N : ℕ} (x : Fin N → Bool) :
    leftFraction x = (leftCount x : ℝ) / N :=
  rfl

example (N : ℕ) :
    boxMeasure N = Measure.pi fun _ => uniformOn (univ : Set Bool) :=
  rfl

example (N : ℕ) : IsProbabilityMeasure (boxMeasure N) :=
  isProbabilityMeasure_boxMeasure N

example (N : ℕ) : boxMeasure N = uniformOn univ :=
  boxMeasure_eq_uniformOn N

example (N : ℕ) : boxMeasure N = microcanonical Measure.count univ :=
  boxMeasure_eq_microcanonical N

/-! ### The exact distribution -/

example (N n : ℕ) :
    #{x : Fin N → Bool | leftCount x = n} = N.choose n :=
  card_leftCount_eq N n

example (N n : ℕ) :
    boxMeasure N (macroregion leftCount n) = N.choose n / 2 ^ N :=
  boxMeasure_macroregion N n

example (N n : ℕ) :
    (boxMeasure N).real (macroregion leftCount n) = N.choose n / 2 ^ N :=
  measureReal_macroregion N n

/-! ### Concentration and equilibrium dominance -/

example (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (boxMeasure N).real {x | η ≤ |leftFraction x - 1 / 2|} ≤ 2 * Real.exp (-2 * N * η ^ 2) :=
  measureReal_deviation_le N hη

example (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (boxMeasure N).real {x | η < |leftFraction x - 1 / 2|} ≤ 2 * Real.exp (-2 * N * η ^ 2) :=
  measureReal_nonequilibrium_le N hη

example (N : ℕ) (η : ℝ) :
    equilibriumRegion N η = {x | |leftFraction x - 1 / 2| ≤ η} :=
  rfl

example (N : ℕ) (η : ℝ) :
    (equilibriumRegion N η)ᶜ = {x | η < |leftFraction x - 1 / 2|} :=
  compl_equilibriumRegion N η

example (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * N * η ^ 2) ≤ (boxMeasure N).real (equilibriumRegion N η) :=
  one_sub_le_measureReal_equilibriumRegion N hη

example (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * N * η ^ 2) ≤
      (microcanonical Measure.count univ).real (equilibriumRegion N η) :=
  one_sub_le_microcanonical_equilibriumRegion N hη

/-! ### The Boltzmann entropy -/

example {N n : ℕ} (hn : n ≤ N) :
    0 < (boxMeasure N).real (macroregion leftCount n) :=
  measureReal_macroregion_pos hn

example (k v₀ : ℝ) (N n : ℕ) :
    boltzmannEntropy k v₀ (boxMeasure N) leftCount n =
      k * Real.log (N.choose n / 2 ^ N / v₀) :=
  boltzmannEntropy_leftCount k v₀ N n

example {k v₀ : ℝ} (hk : 0 ≤ k) (hv₀ : 0 < v₀) {N n : ℕ} (hn : n ≤ N) :
    boltzmannEntropy k v₀ (boxMeasure N) leftCount n ≤
      boltzmannEntropy k v₀ (boxMeasure N) leftCount (N / 2) :=
  boltzmannEntropy_leftCount_le_half hk hv₀ hn

/-! ### Two boxes -/

example (k : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) {N₁ N₂ n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N₁)
    (hn₂ : n₂ ≤ N₂) :
    boltzmannEntropy k (v₁ * v₂) ((boxMeasure N₁).prod (boxMeasure N₂))
        (fun x => (leftCount x.1, leftCount x.2)) (n₁, n₂) =
      boltzmannEntropy k v₁ (boxMeasure N₁) leftCount n₁ +
        boltzmannEntropy k v₂ (boxMeasure N₂) leftCount n₂ :=
  boltzmannEntropy_leftCount_prod k hv₁ hv₂ hn₁ hn₂

example {N₁ N₂ : ℕ} (x : (Fin N₁ → Bool) × (Fin N₂ → Bool)) :
    totalLeftCount x = leftCount x.1 + leftCount x.2 :=
  rfl

example (N₁ N₂ n₁ n₂ : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real
        (macroregion (fun x : (Fin N₁ → Bool) × (Fin N₂ → Bool) =>
          (leftCount x.1, leftCount x.2)) (n₁, n₂)) =
      (boxMeasure N₁).real (macroregion leftCount n₁) *
        (boxMeasure N₂).real (macroregion leftCount n₂) :=
  measureReal_macroregion_prod N₁ N₂ n₁ n₂

example (N₁ N₂ n : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real (macroregion totalLeftCount n) =
      ∑ p ∈ Finset.antidiagonal n, (boxMeasure N₁).real (macroregion leftCount p.1) *
        (boxMeasure N₂).real (macroregion leftCount p.2) :=
  measureReal_macroregion_totalLeftCount_eq_sum N₁ N₂ n

example (N₁ N₂ n : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real (macroregion totalLeftCount n) =
      (N₁ + N₂).choose n / 2 ^ (N₁ + N₂) :=
  measureReal_macroregion_totalLeftCount N₁ N₂ n

example {k : ℝ} (hk : 0 < k) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {N₁ N₂ n₁ n₂ m₁ m₂ : ℕ} (hn₁ : n₁ ≤ N₁) (hn₂ : n₂ ≤ N₂) (hm₁ : m₁ ≤ N₁) (hm₂ : m₂ ≤ N₂)
    (hm : m₁ + m₂ = n₁ + n₂) (hne : m₁ ≠ n₁) :
    boltzmannEntropy k v₁ (boxMeasure N₁) leftCount n₁ +
        boltzmannEntropy k v₂ (boxMeasure N₂) leftCount n₂ <
      boltzmannEntropy k (v₁ * v₂) ((boxMeasure N₁).prod (boxMeasure N₂)) totalLeftCount
        (n₁ + n₂) :=
  boltzmannEntropy_add_lt_totalLeftCount hk hv₁ hv₂ hn₁ hn₂ hm₁ hm₂ hm hne

/-- A proved instance of the failure of additivity: one particle in each box, one of them on the
left. The splits `1 + 0` and `0 + 1` are both attainable. -/
example {k : ℝ} (hk : 0 < k) :
    boltzmannEntropy k 1 (boxMeasure 1) leftCount 1 +
        boltzmannEntropy k 1 (boxMeasure 1) leftCount 0 <
      boltzmannEntropy k (1 * 1) ((boxMeasure 1).prod (boxMeasure 1)) totalLeftCount (1 + 0) :=
  boltzmannEntropy_add_lt_totalLeftCount (m₁ := 0) (m₂ := 1) hk one_pos one_pos le_rfl
    (Nat.zero_le 1) (Nat.zero_le 1) le_rfl rfl zero_ne_one

/-! ### Positions in a box -/

section Positions

variable {α : Type*} [MeasurableSpace α]

example (L : Set α) {N : ℕ} (x : Fin N → α) :
    occupation L x = fun i => L.boolIndicator (x i) :=
  rfl

example {L : Set α} (hL : MeasurableSet L) :
    Measurable L.boolIndicator :=
  measurable_boolIndicator hL

example {L : Set α} (hL : MeasurableSet L) (N : ℕ) :
    Measurable (occupation L (N := N)) :=
  measurable_occupation hL N

example {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α} (hL : MeasurableSet L)
    (hhalf : ν L = 2⁻¹) :
    ν.map L.boolIndicator = uniformOn univ :=
  map_boolIndicator hL hhalf

example {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α} (hL : MeasurableSet L)
    (hhalf : ν L = 2⁻¹) (N : ℕ) :
    (Measure.pi fun _ : Fin N => ν).map (occupation L) = boxMeasure N :=
  map_occupation hL hhalf N

example {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α} (hL : MeasurableSet L)
    (hhalf : ν L = 2⁻¹) (N n : ℕ) :
    (Measure.pi fun _ : Fin N => ν) (macroregion (fun x => leftCount (occupation L x)) n) =
      N.choose n / 2 ^ N :=
  pi_macroregion_occupation hL hhalf N n

example {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α} (hL : MeasurableSet L)
    (hhalf : ν L = 2⁻¹) (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin N => ν).real {x | η ≤ |leftFraction (occupation L x) - 1 / 2|} ≤
      2 * Real.exp (-2 * N * η ^ 2) :=
  measureReal_deviation_occupation_le hL hhalf N hη

example (k v₀ : ℝ) {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α} (hL : MeasurableSet L)
    (hhalf : ν L = 2⁻¹) (N n : ℕ) :
    boltzmannEntropy k v₀ (Measure.pi fun _ : Fin N => ν) (fun x => leftCount (occupation L x)) n =
      boltzmannEntropy k v₀ (boxMeasure N) leftCount n :=
  boltzmannEntropy_occupation k v₀ hL hhalf N n

example (N : ℕ) :
    unitBox N = univ.pi fun _ => Icc 0 1 :=
  rfl

example (N : ℕ) :
    microcanonical volume (unitBox N) =
      Measure.pi fun _ : Fin N => volume.restrict (Icc (0 : ℝ) 1) :=
  microcanonical_unitBox N

example (N n : ℕ) :
    microcanonical volume (unitBox N)
        (macroregion (fun x => leftCount (occupation (Iio 2⁻¹) x)) n) =
      N.choose n / 2 ^ N :=
  microcanonical_unitBox_macroregion N n

example (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (microcanonical volume (unitBox N)).real
        {x | η ≤ |leftFraction (occupation (Iio 2⁻¹) x) - 1 / 2|} ≤
      2 * Real.exp (-2 * N * η ^ 2) :=
  microcanonical_unitBox_deviation_le N hη

end Positions

end ProjectAinos.StatisticalMechanics.BoxOccupancy
