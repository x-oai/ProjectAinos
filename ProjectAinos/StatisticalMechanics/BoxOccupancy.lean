/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.StatisticalMechanics.BoltzmannEntropy
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The box-occupancy model

Topic 6.3 of the research plan (issue #55, statement C): a finite demonstration of equilibrium
dominance. Each of `N` particles is in the left or the right half of a box. A microstate is the
occupation pattern `x : Fin N → Bool`, with `x i = true` when particle `i` is in the left half, and
the macrostate is the number `N_L = #{i | x i = true}` of particles in the left half.

The measure `boxMeasure N` carries the two hypotheses of the model explicitly:
* **independence**: it is the product `Measure.pi` of one-particle measures;
* **equal volumes**: each particle is in either half with probability `1/2`.
It is the uniform measure on the `2^N` patterns, the microcanonical measure of the counting
measure on the whole configuration space: the ideal gas has no energy constraint on the positions.
Nothing is claimed for interacting gases, for which neither hypothesis holds.

* `boxMeasure_eq_uniformOn`, `boxMeasure_eq_microcanonical`: the measure is uniform and
  microcanonical.
* `card_leftCount_eq`, `boxMeasure_macroregion`, `measureReal_macroregion`: the exact
  distribution `Pr(N_L = n) = 2^{-N} C(N, n)`.
* `measureReal_deviation_le`, `measureReal_nonequilibrium_le`: the concentration bound
  `Pr(|N_L/N − 1/2| > η) ≤ 2 exp(−2Nη²)` for `η ≥ 0`, from Mathlib's Hoeffding inequality for the
  independent centred occupations.
* `equilibriumRegion`, `one_sub_le_measureReal_equilibriumRegion`,
  `one_sub_le_microcanonical_equilibriumRegion`: **equilibrium dominance**, the equilibrium region
  `{|N_L/N − 1/2| ≤ η}` has measure at least `1 − 2 exp(−2Nη²)`.
* `boltzmannEntropy_leftCount`, `boltzmannEntropy_leftCount_le_half`: the Boltzmann entropy
  `S_B(n) = k log(2^{-N} C(N, n)/v₀)` is largest at the balanced macrostate `n = ⌊N/2⌋`.
* `boltzmannEntropy_leftCount_prod`: for two independent boxes, the product measure and the product
  macrostate, `S_B(n₁, n₂) = S_B(n₁) + S_B(n₂)` for all `n₁ ≤ N₁` and `n₂ ≤ N₂`, an instance of
  `boltzmannEntropy_prod` with its positivity hypotheses discharged.
* `totalLeftCount`, `measureReal_macroregion_prod`, `measureReal_macroregion_totalLeftCount_eq_sum`,
  `measureReal_macroregion_totalLeftCount`, `boltzmannEntropy_add_lt_totalLeftCount`: the total
  left count of the two boxes is not a product macrostate. Its macroregion has volume
  `2^{-(N₁+N₂)} C(N₁ + N₂, n)`, a sum over the splits `n = n₁ + n₂`, and its entropy exceeds
  `S_B(n₁) + S_B(n₂)` as soon as `n` has a second split: additivity fails for it.
* `occupation`, `map_boolIndicator`, `map_occupation`, `pi_macroregion_occupation`,
  `measureReal_deviation_occupation_le`, `boltzmannEntropy_occupation`: positions. For independent
  positions with a common probability measure `ν`, such as a normalized box volume, and a
  measurable left part `L` with `ν(L) = 1/2`, the occupation pattern has the law `boxMeasure N`.
* `unitBox`, `microcanonical_unitBox`, `microcanonical_unitBox_macroregion`,
  `microcanonical_unitBox_deviation_le`: the unit box `[0, 1]^N` with the left half
  `{x_i < 1/2}` and the microcanonical measure of the Lebesgue volume.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset

namespace ProjectAinos.StatisticalMechanics.BoxOccupancy

/-! ### The model and the exact distribution -/

/-- The number `N_L = #{i | x i = true}` of particles in the left half. -/
def leftCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  #{i | x i = true}

/-- The fraction `N_L / N` of particles in the left half. -/
def leftFraction {N : ℕ} (x : Fin N → Bool) : ℝ :=
  leftCount x / N

/-- The measure of `N` independent particles, each in either half with probability `1/2`: the
product of the uniform measures on `Bool`. Independence and the equal volumes of the halves are the
two hypotheses of the model. -/
def boxMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => uniformOn (univ : Set Bool)

/-- The box measure is a probability measure. -/
instance isProbabilityMeasure_boxMeasure (N : ℕ) : IsProbabilityMeasure (boxMeasure N) := by
  unfold boxMeasure
  infer_instance

/-- The product measure is the uniform measure on the `2^N` occupation patterns. -/
theorem boxMeasure_eq_uniformOn (N : ℕ) : boxMeasure N = uniformOn univ := by
  rw [Measure.ext_iff_singleton]
  intro x
  have hx : ({x} : Set (Fin N → Bool)) = univ.pi fun i => {x i} := by
    ext y
    simp [funext_iff]
  rw [boxMeasure, hx, Measure.pi_pi, ← hx]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  simp only [one_div, ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- The product measure is the microcanonical measure of the counting measure on the whole
configuration space. -/
theorem boxMeasure_eq_microcanonical (N : ℕ) :
    boxMeasure N = microcanonical Measure.count univ :=
  boxMeasure_eq_uniformOn N

/-- **Counting**: `C(N, n)` patterns have `n` particles in the left half. -/
theorem card_leftCount_eq (N n : ℕ) :
    #{x : Fin N → Bool | leftCount x = n} = N.choose n := by
  calc #{x : Fin N → Bool | leftCount x = n}
      = #(Finset.powersetCard n (Finset.univ : Finset (Fin N))) := by
        refine Finset.card_nbij' (fun x => ({i | x i = true} : Finset (Fin N)))
          (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          simpa [Finset.mem_powersetCard, leftCount] using hx.2
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [leftCount, hs.2]
        · intro x _
          funext i
          simp
        · intro s _
          ext i
          simp
    _ = N.choose n := by simp

/-- **The exact distribution** `Pr(N_L = n) = 2^{-N} C(N, n)`. -/
theorem boxMeasure_macroregion (N n : ℕ) :
    boxMeasure N (macroregion leftCount n) = N.choose n / 2 ^ N := by
  have h : macroregion leftCount n =
      (({x | leftCount x = n} : Finset (Fin N → Bool)) : Set (Fin N → Bool)) := by
    ext x
    simp [macroregion]
  rw [boxMeasure_eq_uniformOn, uniformOn_univ, h, Measure.count_apply_finset, card_leftCount_eq]
  simp

/-- **The exact distribution** `Pr(N_L = n) = 2^{-N} C(N, n)`, as a real number. -/
theorem measureReal_macroregion (N n : ℕ) :
    (boxMeasure N).real (macroregion leftCount n) = N.choose n / 2 ^ N := by
  rw [measureReal_def, boxMeasure_macroregion, ENNReal.toReal_div]
  simp

/-! ### Concentration -/

/-- The centred occupation `𝟙[b] − 1/2` of one particle. -/
private def centred (b : Bool) : ℝ :=
  (if b = true then 1 else 0) - 1 / 2

private lemma leftCount_sub_half {N : ℕ} (x : Fin N → Bool) :
    (leftCount x : ℝ) - N / 2 = ∑ i, centred (x i) := by
  simp only [centred, Finset.sum_sub_distrib, leftCount, Finset.natCast_card_filter,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Hoeffding's inequality for a function of the occupations with range `[-1/2, 1/2]` and mean
zero. -/
private lemma hoeffding_aux (N : ℕ) (f : Bool → ℝ) (hf : ∀ b, f b ∈ Icc (-(1 / 2)) (1 / 2))
    (h0 : f true + f false = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (boxMeasure N).real {x | ε ≤ ∑ i, f (x i)} ≤ Real.exp (-2 * ε ^ 2 / N) := by
  have hind : iIndepFun (fun i (x : Fin N → Bool) => f (x i)) (boxMeasure N) :=
    iIndepFun_pi (μ := fun _ : Fin N => uniformOn (univ : Set Bool)) (X := fun _ => f)
      fun _ => (measurable_of_countable f).aemeasurable
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun x : Fin N → Bool => f (x i)) ((‖(1 / 2 : ℝ) - -(1 / 2)‖₊ / 2) ^ 2)
        (boxMeasure N) := by
    intro i _
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((measurable_of_countable f).comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun x => hf (x i)) ?_
    rw [boxMeasure, integral_comp_eval (measurable_of_countable f).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, measureReal_def, uniformOn_univ, Measure.count_singleton,
      Fintype.card_bool, smul_eq_mul]
    norm_num
    linarith
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  refine h.trans_eq ?_
  congr 1
  norm_num
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · simp [hN]
  · field_simp
    ring

/-- **Concentration** (Hoeffding): `Pr(|N_L/N − 1/2| ≥ η) ≤ 2 exp(−2Nη²)` for `η ≥ 0`. For
`N = 0` the bound is `2` and holds trivially. -/
theorem measureReal_deviation_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (boxMeasure N).real {x | η ≤ |leftFraction x - 1 / 2|} ≤ 2 * Real.exp (-2 * N * η ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : {x : Fin N → Bool | η ≤ |leftFraction x - 1 / 2|} ⊆
      {x | N * η ≤ ∑ i, centred (x i)} ∪ {x | N * η ≤ ∑ i, -centred (x i)} := by
    intro x hx
    have hx' : η ≤ |leftFraction x - 1 / 2| := hx
    have key : leftFraction x - 1 / 2 = (∑ i, centred (x i)) / N := by
      rw [← leftCount_sub_half, leftFraction]
      field_simp
    rw [key, abs_div, abs_of_pos hN', le_div_iff₀ hN', le_abs] at hx'
    rcases hx' with h | h
    · exact Or.inl (by rw [mul_comm]; exact h)
    · refine Or.inr ?_
      change N * η ≤ ∑ i, -centred (x i)
      rw [Finset.sum_neg_distrib, mul_comm]
      exact h
  have hc : ∀ b, centred b ∈ Icc (-(1 / 2)) (1 / 2) := by
    intro b
    cases b <;> norm_num [centred]
  have hc' : ∀ b, -centred b ∈ Icc (-(1 / 2)) (1 / 2) := by
    intro b
    cases b <;> norm_num [centred]
  have hNη : 0 ≤ N * η := mul_nonneg hN'.le hη
  calc (boxMeasure N).real {x | η ≤ |leftFraction x - 1 / 2|}
      ≤ (boxMeasure N).real
          ({x | N * η ≤ ∑ i, centred (x i)} ∪ {x | N * η ≤ ∑ i, -centred (x i)}) :=
        measureReal_mono hsub
    _ ≤ (boxMeasure N).real {x | N * η ≤ ∑ i, centred (x i)} +
          (boxMeasure N).real {x | N * η ≤ ∑ i, -centred (x i)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (N * η) ^ 2 / N) + Real.exp (-2 * (N * η) ^ 2 / N) :=
        add_le_add (hoeffding_aux N centred hc (by norm_num [centred]) hNη)
          (hoeffding_aux N (fun b => -centred b) hc' (by norm_num [centred]) hNη)
    _ = 2 * Real.exp (-2 * N * η ^ 2) := by
        rw [← two_mul]
        congr 2
        field_simp

/-- **Concentration**, the form of statement C: `Pr(|N_L/N − 1/2| > η) ≤ 2 exp(−2Nη²)` for
`η ≥ 0`. -/
theorem measureReal_nonequilibrium_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (boxMeasure N).real {x | η < |leftFraction x - 1 / 2|} ≤ 2 * Real.exp (-2 * N * η ^ 2) := by
  refine le_trans (measureReal_mono ?_) (measureReal_deviation_le N hη)
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact hx.le

/-! ### Equilibrium dominance -/

/-- The equilibrium region `Γ_eq = {x | |N_L/N − 1/2| ≤ η}` of tolerance `η`. -/
def equilibriumRegion (N : ℕ) (η : ℝ) : Set (Fin N → Bool) :=
  {x | |leftFraction x - 1 / 2| ≤ η}

/-- The complement of the equilibrium region is the deviation event `|N_L/N − 1/2| > η`. -/
theorem compl_equilibriumRegion (N : ℕ) (η : ℝ) :
    (equilibriumRegion N η)ᶜ = {x | η < |leftFraction x - 1 / 2|} := by
  ext x
  simp [equilibriumRegion]

/-- **Equilibrium dominance**: `μ(Γ_eq) ≥ 1 − 2 exp(−2Nη²)` for `η ≥ 0`. -/
theorem one_sub_le_measureReal_equilibriumRegion (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * N * η ^ 2) ≤ (boxMeasure N).real (equilibriumRegion N η) := by
  have h := measureReal_nonequilibrium_le N hη
  rw [← compl_equilibriumRegion, probReal_compl_eq_one_sub .of_discrete] at h
  linarith

/-- **Equilibrium dominance** for the microcanonical measure of the counting measure:
`μ_Γ(Γ_eq) ≥ 1 − 2 exp(−2Nη²)` for `η ≥ 0`. -/
theorem one_sub_le_microcanonical_equilibriumRegion (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * N * η ^ 2) ≤
      (microcanonical Measure.count univ).real (equilibriumRegion N η) := by
  rw [← boxMeasure_eq_microcanonical]
  exact one_sub_le_measureReal_equilibriumRegion N hη

/-! ### Boltzmann entropy -/

/-- The macroregion of an attainable macrostate `n ≤ N` has positive volume. -/
theorem measureReal_macroregion_pos {N n : ℕ} (hn : n ≤ N) :
    0 < (boxMeasure N).real (macroregion leftCount n) := by
  rw [measureReal_macroregion]
  have := Nat.choose_pos hn
  positivity

/-- **The Boltzmann entropy of the box model**: `S_B(n) = k log(2^{-N} C(N, n)/v₀)`. -/
theorem boltzmannEntropy_leftCount (k v₀ : ℝ) (N n : ℕ) :
    boltzmannEntropy k v₀ (boxMeasure N) leftCount n =
      k * Real.log (N.choose n / 2 ^ N / v₀) := by
  rw [boltzmannEntropy, measureReal_macroregion]

/-- **The balanced macrostate maximizes the Boltzmann entropy**: `S_B(n) ≤ S_B(⌊N/2⌋)` for
`k ≥ 0`, `v₀ > 0` and an attainable macrostate `n ≤ N`. For `n > N` the macroregion is empty and
`S_B(n) = k log 0 = 0`, which exceeds `S_B(⌊N/2⌋)` when `v₀ > 2^{-N} C(N, ⌊N/2⌋)`. -/
theorem boltzmannEntropy_leftCount_le_half {k v₀ : ℝ} (hk : 0 ≤ k) (hv₀ : 0 < v₀) {N n : ℕ}
    (hn : n ≤ N) :
    boltzmannEntropy k v₀ (boxMeasure N) leftCount n ≤
      boltzmannEntropy k v₀ (boxMeasure N) leftCount (N / 2) := by
  rw [boltzmannEntropy_leftCount, boltzmannEntropy_leftCount]
  have h1 : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  have h2 : (N.choose n : ℝ) ≤ N.choose (N / 2) := by exact_mod_cast Nat.choose_le_middle n N
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hk
  gcongr

/-! ### Two independent boxes -/

/-- **Additivity for two independent boxes**: with the product measure, the product macrostate
`(N_L⁽¹⁾, N_L⁽²⁾)` and the reference volume `v₁ v₂`, `S_B(n₁, n₂) = S_B(n₁) + S_B(n₂)` for all
attainable `n₁ ≤ N₁` and `n₂ ≤ N₂`. -/
theorem boltzmannEntropy_leftCount_prod (k : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {N₁ N₂ n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N₁) (hn₂ : n₂ ≤ N₂) :
    boltzmannEntropy k (v₁ * v₂) ((boxMeasure N₁).prod (boxMeasure N₂))
        (fun x => (leftCount x.1, leftCount x.2)) (n₁, n₂) =
      boltzmannEntropy k v₁ (boxMeasure N₁) leftCount n₁ +
        boltzmannEntropy k v₂ (boxMeasure N₂) leftCount n₂ :=
  boltzmannEntropy_prod k hv₁ hv₂ (measureReal_macroregion_pos hn₁)
    (measureReal_macroregion_pos hn₂)

/-- The total number `N_L⁽¹⁾ + N_L⁽²⁾` of left particles of two boxes: a macrostate of the
combined system that is not a product macrostate. -/
def totalLeftCount {N₁ N₂ : ℕ} (x : (Fin N₁ → Bool) × (Fin N₂ → Bool)) : ℕ :=
  leftCount x.1 + leftCount x.2

/-- The volume of a product macroregion of two independent boxes is the product of the volumes.
-/
theorem measureReal_macroregion_prod (N₁ N₂ n₁ n₂ : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real
        (macroregion (fun x : (Fin N₁ → Bool) × (Fin N₂ → Bool) =>
          (leftCount x.1, leftCount x.2)) (n₁, n₂)) =
      (boxMeasure N₁).real (macroregion leftCount n₁) *
        (boxMeasure N₂).real (macroregion leftCount n₂) := by
  rw [macroregion_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

/-- The macroregion of the total left count is the disjoint union of the product macroregions of
its splits, so its volume is a sum of products. -/
theorem measureReal_macroregion_totalLeftCount_eq_sum (N₁ N₂ n : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real (macroregion totalLeftCount n) =
      ∑ p ∈ Finset.antidiagonal n, (boxMeasure N₁).real (macroregion leftCount p.1) *
        (boxMeasure N₂).real (macroregion leftCount p.2) := by
  have h : macroregion (totalLeftCount (N₁ := N₁) (N₂ := N₂)) n =
      ⋃ p ∈ Finset.antidiagonal n, macroregion
        (fun x : (Fin N₁ → Bool) × (Fin N₂ → Bool) => (leftCount x.1, leftCount x.2)) p := by
    ext x
    simp [macroregion, totalLeftCount, Finset.mem_antidiagonal]
  rw [h, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun p _ => measureReal_macroregion_prod N₁ N₂ p.1 p.2
  · intro p _ q _ hpq
    exact Set.disjoint_left.2 fun x hp hq => hpq (hp.symm.trans hq)
  · exact fun _ _ => .of_discrete

/-- **The total left count of two boxes**: its macroregion has volume
`2^{-(N₁+N₂)} C(N₁ + N₂, n)` (Vandermonde's identity). -/
theorem measureReal_macroregion_totalLeftCount (N₁ N₂ n : ℕ) :
    ((boxMeasure N₁).prod (boxMeasure N₂)).real (macroregion totalLeftCount n) =
      (N₁ + N₂).choose n / 2 ^ (N₁ + N₂) := by
  rw [measureReal_macroregion_totalLeftCount_eq_sum, Nat.add_choose_eq]
  simp_rw [measureReal_macroregion]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_add]
  field_simp

/-- **Additivity fails for the total left count**: if `n₁ + n₂` has a second attainable split
`m₁ + m₂` with `m₁ ≠ n₁`, then for `k > 0` the entropy of the total left count `n₁ + n₂`, with the
reference volume `v₁ v₂`, strictly exceeds `S_B(n₁) + S_B(n₂)`. The total left count is a coarser,
non-product macrostate, and its macroregion contains the product macroregions of all splits. -/
theorem boltzmannEntropy_add_lt_totalLeftCount {k : ℝ} (hk : 0 < k) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) {N₁ N₂ n₁ n₂ m₁ m₂ : ℕ} (hn₁ : n₁ ≤ N₁) (hn₂ : n₂ ≤ N₂) (hm₁ : m₁ ≤ N₁)
    (hm₂ : m₂ ≤ N₂) (hm : m₁ + m₂ = n₁ + n₂) (hne : m₁ ≠ n₁) :
    boltzmannEntropy k v₁ (boxMeasure N₁) leftCount n₁ +
        boltzmannEntropy k v₂ (boxMeasure N₂) leftCount n₂ <
      boltzmannEntropy k (v₁ * v₂) ((boxMeasure N₁).prod (boxMeasure N₂)) totalLeftCount
        (n₁ + n₂) := by
  rw [← boltzmannEntropy_leftCount_prod k hv₁ hv₂ hn₁ hn₂]
  simp only [boltzmannEntropy]
  have hpos := mul_pos (measureReal_macroregion_pos hn₁) (measureReal_macroregion_pos hn₂)
  have hv := mul_pos hv₁ hv₂
  refine mul_lt_mul_of_pos_left (Real.log_lt_log ?_ ?_) hk
  · rw [measureReal_macroregion_prod]
    positivity
  rw [div_lt_div_iff_of_pos_right hv, measureReal_macroregion_prod,
    measureReal_macroregion_totalLeftCount_eq_sum]
  have hmem : ∀ a b : ℕ, a + b = n₁ + n₂ → (a, b) ∈ Finset.antidiagonal (n₁ + n₂) :=
    fun a b h => Finset.mem_antidiagonal.2 h
  calc (boxMeasure N₁).real (macroregion leftCount n₁) *
        (boxMeasure N₂).real (macroregion leftCount n₂)
      < (boxMeasure N₁).real (macroregion leftCount n₁) *
          (boxMeasure N₂).real (macroregion leftCount n₂) +
        (boxMeasure N₁).real (macroregion leftCount m₁) *
          (boxMeasure N₂).real (macroregion leftCount m₂) :=
        lt_add_of_pos_right _
          (mul_pos (measureReal_macroregion_pos hm₁) (measureReal_macroregion_pos hm₂))
    _ ≤ _ := Finset.add_le_sum (f := fun p : ℕ × ℕ => (boxMeasure N₁).real
          (macroregion leftCount p.1) * (boxMeasure N₂).real (macroregion leftCount p.2))
        (fun _ _ => by positivity) (hmem n₁ n₂ rfl) (hmem m₁ m₂ hm)
        (fun h => hne (congrArg Prod.fst h).symm)

/-! ### Positions in a box -/

section Positions

variable {α : Type*} [MeasurableSpace α]

/-- The occupation pattern of a configuration of positions: `true` for the particles in the left
part `L`. -/
def occupation (L : Set α) {N : ℕ} (x : Fin N → α) : Fin N → Bool :=
  fun i => L.boolIndicator (x i)

/-- The indicator of a measurable set is measurable as a map to `Bool`. -/
theorem measurable_boolIndicator {L : Set α} (hL : MeasurableSet L) :
    Measurable L.boolIndicator := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · rw [Set.preimage_boolIndicator_false]
    exact hL.compl
  · rw [Set.preimage_boolIndicator_true]
    exact hL

/-- The occupation pattern of a measurable left part is measurable. -/
theorem measurable_occupation {L : Set α} (hL : MeasurableSet L) (N : ℕ) :
    Measurable (occupation L (N := N)) :=
  Measurable.of_eval fun i => (measurable_boolIndicator hL).comp (measurable_pi_apply i)

/-- **The equal-volume hypothesis**: if the left part has probability `ν(L) = 1/2`, a particle is
in either part with probability `1/2`. -/
theorem map_boolIndicator {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α}
    (hL : MeasurableSet L) (hhalf : ν L = 2⁻¹) :
    ν.map L.boolIndicator = uniformOn univ := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply (measurable_boolIndicator hL) (measurableSet_singleton b),
    uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
  cases b
  · rw [Set.preimage_boolIndicator_false, prob_compl_eq_one_sub hL, hhalf,
      ENNReal.one_sub_inv_two]
    norm_num
  · rw [Set.preimage_boolIndicator_true, hhalf]
    norm_num

/-- **Positions reduce to occupations**: for `N` independent positions with law `ν` and a left
part with `ν(L) = 1/2`, the occupation pattern has the law `boxMeasure N`. -/
theorem map_occupation {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α}
    (hL : MeasurableSet L) (hhalf : ν L = 2⁻¹) (N : ℕ) :
    (Measure.pi fun _ : Fin N => ν).map (occupation L) = boxMeasure N := by
  have : ∀ _ : Fin N, SigmaFinite (ν.map L.boolIndicator) := fun _ => by
    rw [map_boolIndicator hL hhalf]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin N => ν) (f := fun _ => L.boolIndicator)
    fun _ => (measurable_boolIndicator hL).aemeasurable
  rw [map_boolIndicator hL hhalf] at h
  exact h

/-- **The exact distribution for positions**: the configurations with `n` particles in the left
part have probability `2^{-N} C(N, n)`. -/
theorem pi_macroregion_occupation {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α}
    (hL : MeasurableSet L) (hhalf : ν L = 2⁻¹) (N n : ℕ) :
    (Measure.pi fun _ : Fin N => ν) (macroregion (fun x => leftCount (occupation L x)) n) =
      N.choose n / 2 ^ N := by
  rw [← boxMeasure_macroregion, ← map_occupation hL hhalf N,
    Measure.map_apply (measurable_occupation hL N) .of_discrete]
  rfl

/-- **Concentration for positions**: `Pr(|N_L/N − 1/2| ≥ η) ≤ 2 exp(−2Nη²)` for `η ≥ 0`. -/
theorem measureReal_deviation_occupation_le {ν : Measure α} [IsProbabilityMeasure ν] {L : Set α}
    (hL : MeasurableSet L) (hhalf : ν L = 2⁻¹) (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin N => ν).real {x | η ≤ |leftFraction (occupation L x) - 1 / 2|} ≤
      2 * Real.exp (-2 * N * η ^ 2) := by
  have h := measureReal_deviation_le N hη
  rw [← map_occupation hL hhalf N, map_measureReal_apply (measurable_occupation hL N)
    .of_discrete] at h
  exact h

/-- **The Boltzmann entropy for positions** is that of the occupation model: the coarse-graining
by the left count gives `S_B(n) = k log(2^{-N} C(N, n)/v₀)`. -/
theorem boltzmannEntropy_occupation (k v₀ : ℝ) {ν : Measure α} [IsProbabilityMeasure ν]
    {L : Set α} (hL : MeasurableSet L) (hhalf : ν L = 2⁻¹) (N n : ℕ) :
    boltzmannEntropy k v₀ (Measure.pi fun _ : Fin N => ν) (fun x => leftCount (occupation L x)) n =
      boltzmannEntropy k v₀ (boxMeasure N) leftCount n := by
  simp only [boltzmannEntropy, measureReal_def, pi_macroregion_occupation hL hhalf,
    boxMeasure_macroregion]

/-- The unit box `[0, 1]^N` of the positions of `N` particles on a line. -/
def unitBox (N : ℕ) : Set (Fin N → ℝ) :=
  univ.pi fun _ => Icc 0 1

/-- The microcanonical measure of the unit box is the product of the Lebesgue measures of
`[0, 1]`. -/
theorem microcanonical_unitBox (N : ℕ) :
    microcanonical volume (unitBox N) =
      Measure.pi fun _ : Fin N => volume.restrict (Icc (0 : ℝ) 1) := by
  rw [microcanonical, ProbabilityTheory.cond, unitBox, volume_pi, Measure.restrict_pi_pi,
    Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma volume_restrict_unit_Iio :
    volume.restrict (Icc (0 : ℝ) 1) (Iio 2⁻¹) = 2⁻¹ := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have h : Iio (2⁻¹ : ℝ) ∩ Icc 0 1 = Ico 0 2⁻¹ := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [h, Real.volume_Ico, sub_zero, ENNReal.ofReal_inv_of_pos two_pos]
  norm_num

private lemma isProbabilityMeasure_unit :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- **The exact distribution in the unit box**: under the microcanonical measure of `[0, 1]^N`,
the configurations with `n` particles in the left half `{x_i < 1/2}` have probability
`2^{-N} C(N, n)`. -/
theorem microcanonical_unitBox_macroregion (N n : ℕ) :
    microcanonical volume (unitBox N)
        (macroregion (fun x => leftCount (occupation (Iio 2⁻¹) x)) n) =
      N.choose n / 2 ^ N := by
  have := isProbabilityMeasure_unit
  rw [microcanonical_unitBox]
  exact pi_macroregion_occupation measurableSet_Iio volume_restrict_unit_Iio N n

/-- **Concentration in the unit box**: under the microcanonical measure of `[0, 1]^N`,
`Pr(|N_L/N − 1/2| ≥ η) ≤ 2 exp(−2Nη²)` for `η ≥ 0`. -/
theorem microcanonical_unitBox_deviation_le (N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (microcanonical volume (unitBox N)).real
        {x | η ≤ |leftFraction (occupation (Iio 2⁻¹) x) - 1 / 2|} ≤
      2 * Real.exp (-2 * N * η ^ 2) := by
  have := isProbabilityMeasure_unit
  rw [microcanonical_unitBox]
  exact measureReal_deviation_occupation_le measurableSet_Iio volume_restrict_unit_Iio N hη

end Positions

end ProjectAinos.StatisticalMechanics.BoxOccupancy
