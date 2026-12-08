/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumStatisticalMechanics.Spins
public import ProjectAinos.QuantumMechanics.Finite.Composite

/-! # Block marginals of independent spins and their Gibbs limit

The marginal on the block of the microcanonical state of the `m`-excitation sector of `k + M`
noninteracting two-level sites is diagonal, with weight `C(M, m - j) / C(k + M, m)` on a block
configuration with `j` excitations. When the environment grows and `m / M → ν ∈ (0, 1)` these
weights tend to `ν^j (1 - ν)^{k - j}`: the marginal converges to the product state with excitation
probability `ν` per site. This product state is the Gibbs state of the block Hamiltonian `Δ K`
at the inverse temperature `β` with `e^{-βΔ} = ν / (1 - ν)`, positive exactly when `ν < 1/2`.
-/

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology
open scoped Nat

namespace ProjectAinos.QuantumStatisticalMechanics.Spins

open ProjectAinos.QuantumMechanics.Finite

/-! ### The marginal of the sector state -/

theorem sum_range_choose_ite (M j m : ℕ) :
    ∑ l ∈ range (M + 1), (M.choose l : ℝ) * (if j + l = m then 1 else 0) =
      if j ≤ m then (M.choose (m - j) : ℝ) else 0 := by
  by_cases hj : j ≤ m
  · simp only [hj, ite_true]
    have hcond : ∀ l, (j + l = m) ↔ (l = m - j) := fun l => by omega
    simp_rw [hcond, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by simp at h; omega), Nat.cast_zero]
  · simp only [hj, ite_false]
    refine sum_eq_zero fun l _ => ?_
    have hl : ¬ j + l = m := by omega
    simp [hl]

/-- **The block marginal of the sector state.** -/
theorem partialTraceRight_sectorState {k M : ℕ} {Δ : ℝ} (hΔ : Δ ≠ 0) (m : ℕ) :
    partialTraceRight (sectorState k M Δ m) = diagonal fun s =>
      ((((if excitations s ≤ m then (M.choose (m - excitations s) : ℝ) else 0) /
        (k + M).choose m : ℝ)) : ℂ) := by
  ext s s'
  rw [partialTraceRight_apply, sectorState_eq hΔ]
  by_cases hss : s = s'
  · subst hss
    simp only [diagonal_apply_eq]
    rw [← Complex.ofReal_sum]
    congr 1
    refine (sum_excitations M fun l =>
      (if excitations s + l = m then ((k + M).choose m : ℝ)⁻¹ else 0)).trans ?_
    rw [← sum_range_choose_ite, sum_div]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [div_eq_mul_inv]
  · simp [hss]

/-! ### Ratios of binomial coefficients -/

theorem cast_descFactorial_eq_div {n i : ℕ} (h : i ≤ n) :
    (n.descFactorial i : ℝ) = n ! / (n - i)! := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

/-- The marginal weight as a ratio of descending factorials. -/
theorem choose_div_choose_eq {k M m j : ℕ} (hjm : j ≤ m) (hjk : j ≤ k) (hmM : m ≤ M) :
    (M.choose (m - j) : ℝ) / (k + M).choose m =
      (m.descFactorial j * (k + M - m).descFactorial (k - j) : ℝ) / (k + M).descFactorial k := by
  rw [Nat.cast_choose ℝ (by omega : m - j ≤ M), Nat.cast_choose ℝ (by omega : m ≤ k + M),
    cast_descFactorial_eq_div hjm, cast_descFactorial_eq_div (by omega : k - j ≤ k + M - m),
    cast_descFactorial_eq_div (by omega : k ≤ k + M),
    show k + M - m - (k - j) = M - (m - j) by omega, show k + M - k = M by omega]
  field_simp

theorem tendsto_descFactorial_div_pow {a : ℕ → ℕ} {c : ℝ}
    (ha : Tendsto (fun M : ℕ => (a M : ℝ) / M) atTop (𝓝 c)) (i : ℕ) :
    Tendsto (fun M : ℕ => ((a M).descFactorial i : ℝ) / (M : ℝ) ^ i) atTop (𝓝 (c ^ i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsub : Tendsto (fun M : ℕ => ((a M - i : ℕ) : ℝ) / M) atTop (𝓝 c) := by
      have hlow : Tendsto (fun M : ℕ => (a M : ℝ) / M - i / M) atTop (𝓝 c) := by
        simpa using ha.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow ha (fun M => ?_) (fun M => ?_)
      · rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
        have h : a M ≤ a M - i + i := le_tsub_add
        have h' : (a M : ℝ) ≤ ((a M - i : ℕ) : ℝ) + i := by exact_mod_cast h
        linarith
      · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg M)
    rw [pow_succ']
    refine (hsub.mul ih).congr fun M => ?_
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm]

/-- **The limit of the marginal weights.** When `m / M → ν ∈ (0, 1)`, the weight
`C(M, m - j) / C(k + M, m)` of a block configuration with `j` excitations tends to
`ν^j (1 - ν)^{k - j}`. -/
theorem tendsto_choose_div_choose (k j : ℕ) (hjk : j ≤ k) {m : ℕ → ℕ} {ν : ℝ} (hν0 : 0 < ν)
    (hν1 : ν < 1) (hm : Tendsto (fun M : ℕ => (m M : ℝ) / M) atTop (𝓝 ν)) :
    Tendsto (fun M : ℕ => (if j ≤ m M then (M.choose (m M - j) : ℝ) else 0) /
      (k + M).choose (m M)) atTop (𝓝 (ν ^ j * (1 - ν) ^ (k - j))) := by
  have hM : ∀ᶠ M : ℕ in atTop, 0 < M := eventually_gt_atTop 0
  have htop : Tendsto (fun M : ℕ => (m M : ℝ)) atTop atTop := by
    refine (hm.pos_mul_atTop hν0 tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [hM] with M hM0
    field_simp
  have hj : ∀ᶠ M : ℕ in atTop, j ≤ m M := by
    filter_upwards [htop.eventually_ge_atTop (j : ℝ)] with M hM'
    exact_mod_cast hM'
  have hmM : ∀ᶠ M : ℕ in atTop, m M ≤ M := by
    filter_upwards [hm.eventually (gt_mem_nhds hν1), hM] with M h h0
    rw [div_lt_one (by exact_mod_cast h0)] at h
    exact_mod_cast h.le
  have h1 := tendsto_descFactorial_div_pow hm j
  have hrest : Tendsto (fun M : ℕ => ((k + M - m M : ℕ) : ℝ) / M) atTop (𝓝 (1 - ν)) := by
    have hlim : Tendsto (fun M : ℕ => (k : ℝ) / M + 1 - (m M : ℝ) / M) atTop
        (𝓝 (0 + 1 - ν)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).add tendsto_const_nhds).sub hm
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hmM, hM] with M hle h0
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hall : Tendsto (fun M : ℕ => ((k + M : ℕ) : ℝ) / M) atTop (𝓝 1) := by
    have hlim : Tendsto (fun M : ℕ => (k : ℝ) / M + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).add tendsto_const_nhds
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hM] with M h0
    push_cast
    field_simp
  have h2 := tendsto_descFactorial_div_pow hrest (k - j)
  have h3 := tendsto_descFactorial_div_pow hall k
  rw [one_pow] at h3
  have hlim := (h1.mul h2).div h3 one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hj, hmM, hM] with M hjm hle h0
  simp only [Pi.div_apply, hjm, ↓reduceIte]
  rw [choose_div_choose_eq hjm hjk hle]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hpow : (M : ℝ) ^ k = (M : ℝ) ^ j * (M : ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  rw [hpow]
  field_simp

/-! ### The product state and the Gibbs state of the block -/

/-- The weight `ν` of an excited site and `1 - ν` of a site in its lower level. -/
def siteWeight (ν : ℝ) (b : Bool) : ℝ := if b then ν else 1 - ν

/-- The product state of `k` sites, each excited with probability `ν`. -/
def productState (k : ℕ) (ν : ℝ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  diagonal fun s => ((∏ i, siteWeight ν (s i) : ℝ) : ℂ)

theorem prod_ite_bool {k : ℕ} (a b : ℝ) (s : Fin k → Bool) :
    ∏ i, (if s i then a else b) = a ^ excitations s * b ^ (k - excitations s) := by
  rw [prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) fun i => s i = true
  rw [card_univ, Fintype.card_fin] at h
  rw [excitations, show #{i | ¬s i = true} = k - #{i | s i = true} by omega]

theorem prod_siteWeight {k : ℕ} (ν : ℝ) (s : Fin k → Bool) :
    ∏ i, siteWeight ν (s i) = ν ^ excitations s * (1 - ν) ^ (k - excitations s) :=
  prod_ite_bool ν (1 - ν) s

theorem sum_prod_bool (k : ℕ) (f : Bool → ℝ) :
    ∑ s : Fin k → Bool, ∏ i, f (s i) = (f true + f false) ^ k := by
  have h := sum_prod_piFinset (ι := Fin k) (univ : Finset Bool) fun _ b => f b
  rw [Fintype.piFinset_univ] at h
  rw [h, prod_const, card_univ, Fintype.card_fin, Fintype.sum_bool]

theorem isDensity_productState (k : ℕ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    IsDensity (productState k ν) := by
  refine isDensity_diagonal.mpr ⟨fun s => prod_nonneg fun i _ => ?_, ?_⟩
  · unfold siteWeight
    split_ifs <;> linarith
  · rw [sum_prod_bool]
    simp [siteWeight]

/-- The Hamiltonian `Δ K` of the block. -/
abbrev blockHamiltonian (k : ℕ) (Δ : ℝ) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  diagonal fun s => ((Δ * excitations s : ℝ) : ℂ)

theorem isHermitian_blockHamiltonian (k : ℕ) (Δ : ℝ) : (blockHamiltonian k Δ).IsHermitian :=
  isHermitian_diagonal_ofReal _

/-- **The product state is a Gibbs state** of the block when `e^{-βΔ} = ν / (1 - ν)`. -/
theorem gibbs_blockHamiltonian_eq {k : ℕ} {Δ β ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hβ : Real.exp (-(β * Δ)) = ν / (1 - ν)) :
    gibbs (isHermitian_blockHamiltonian k Δ) β = productState k ν := by
  rw [gibbs_diagonal, productState]
  congr 1
  funext s
  congr 1
  have hexp : ∀ s : Fin k → Bool,
      Real.exp (-β * (Δ * excitations s)) = (ν / (1 - ν)) ^ excitations s := by
    intro s
    rw [← hβ, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hexp]
  have hZ : ∑ s : Fin k → Bool, (ν / (1 - ν)) ^ excitations s = (ν / (1 - ν) + 1) ^ k := by
    have h := sum_prod_bool k fun b => if b then ν / (1 - ν) else 1
    simp only [prod_ite_bool, one_pow, mul_one] at h
    rw [h]
    simp
  have h1 : (1 - ν) ≠ 0 := by linarith
  have hk : (1 - ν) ^ k = (1 - ν) ^ excitations s * (1 - ν) ^ (k - excitations s) := by
    rw [← pow_add, Nat.add_sub_cancel' (excitations_le s)]
  rw [hZ, prod_siteWeight, show ν / (1 - ν) + 1 = (1 - ν)⁻¹ by field_simp; ring, inv_pow,
    div_inv_eq_mul, hk, div_pow]
  field_simp

/-- The inverse temperature `β = log ((1 - ν) / ν) / Δ` with `e^{-βΔ} = ν / (1 - ν)`. -/
def blockInverseTemperature (Δ ν : ℝ) : ℝ := Real.log ((1 - ν) / ν) / Δ

theorem exp_neg_blockInverseTemperature_mul {Δ ν : ℝ} (hΔ : Δ ≠ 0) (hν0 : 0 < ν) (hν1 : ν < 1) :
    Real.exp (-(blockInverseTemperature Δ ν * Δ)) = ν / (1 - ν) := by
  rw [blockInverseTemperature, div_mul_cancel₀ _ hΔ, Real.exp_neg,
    Real.exp_log (div_pos (by linarith) hν0), inv_div]

/-- The inverse temperature is positive exactly when fewer than half of the sites are excited. -/
theorem blockInverseTemperature_pos_iff {Δ ν : ℝ} (hΔ : 0 < Δ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    0 < blockInverseTemperature Δ ν ↔ ν < 1 / 2 := by
  rw [blockInverseTemperature, div_pos_iff_of_pos_right hΔ,
    Real.log_pos_iff (div_pos (by linarith) hν0).le, one_lt_div hν0]
  constructor <;> intro h <;> linarith

/-! ### The limit of the block marginals -/

/-- **The block marginals converge to the product state** when `m / M → ν ∈ (0, 1)`. -/
theorem tendsto_partialTraceRight_sectorState (k : ℕ) {Δ : ℝ} (hΔ : Δ ≠ 0) {m : ℕ → ℕ}
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hm : Tendsto (fun M : ℕ => (m M : ℝ) / M) atTop (𝓝 ν)) :
    Tendsto (fun M : ℕ => partialTraceRight (sectorState k M Δ (m M))) atTop
      (𝓝 (productState k ν)) := by
  simp_rw [partialTraceRight_sectorState hΔ]
  refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun s' => ?_
  by_cases hss : s = s'
  · subst hss
    simp only [diagonal_apply_eq, productState, prod_siteWeight]
    exact (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_choose_div_choose k _ (excitations_le s) hν0 hν1 hm)
  · simp [diagonal_apply_ne _ hss, productState]

/-- **Local Gibbs states of independent spins.** When `m / M → ν ∈ (0, 1)`, the marginal on a
fixed block of the microcanonical state of the `m`-excitation sector converges to the Gibbs state
of the block at the inverse temperature `β = log ((1 - ν) / ν) / Δ`. -/
theorem tendsto_partialTraceRight_sectorState_gibbs (k : ℕ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    {m : ℕ → ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hm : Tendsto (fun M : ℕ => (m M : ℝ) / M) atTop (𝓝 ν)) :
    Tendsto (fun M : ℕ => partialTraceRight (sectorState k M Δ (m M))) atTop
      (𝓝 (gibbs (isHermitian_blockHamiltonian k Δ) (blockInverseTemperature Δ ν))) := by
  rw [gibbs_blockHamiltonian_eq hν0 hν1 (exp_neg_blockInverseTemperature_mul hΔ hν0 hν1)]
  exact tendsto_partialTraceRight_sectorState k hΔ hν0 hν1 hm

end ProjectAinos.QuantumStatisticalMechanics.Spins
