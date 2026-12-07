/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.StatisticalMechanics.Microcanonical
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Macrostates and the Boltzmann entropy

Topic 6.2 of the research plan (issue #55, statements B and E). A measurable macroscopic map
`M : Ω → 𝓜` partitions phase space into the macroregions `Γ_m = M⁻¹{m}`. With a constant
`k > 0` and a reference volume `v₀ > 0`, which makes the logarithm dimensionless, the Boltzmann
entropy of a macrostate is `S_B(m) = k log(λ(Γ_m)/v₀)`, and that of an individual microstate `x`
is `S_B(M x)`. Restricting `λ` to an energy window gives the macroregions of the window.

* `macroregion`, `boltzmannEntropy`, `boltzmannEntropyAt`: the definitions.
* `macroregion_prod`, `boltzmannEntropy_prod`: for independent systems with the product measure,
  the product macrostate and the reference volume `v₀ = v₀₁ v₀₂`, the macroregions factorize and
  the entropies add. Nothing is claimed for interacting systems.
* `measure_le_of_autonomy`, `boltzmannEntropy_le_of_autonomy`: **the conditional approximate
  H-theorem**. If a measure-preserving map carries all but a fraction `δ` of the macroregion
  `Γ_m` into `Γ_{m'}`, then `λ(Γ_{m'}) ≥ (1 − δ) λ(Γ_m)` and
  `S_B(m') ≥ S_B(m) + k log(1 − δ)`. This is an if-then statement: the approximate macroscopic
  autonomy is a hypothesis, to be proved separately for each model.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω]

/-- The macroregion `Γ_m = M⁻¹{m}` of a macrostate `m`. -/
def macroregion (M : Ω → 𝓜) (m : 𝓜) : Set Ω :=
  M ⁻¹' {m}

omit [MeasurableSpace Ω] in
theorem mem_macroregion {M : Ω → 𝓜} {m : 𝓜} {x : Ω} : x ∈ macroregion M m ↔ M x = m :=
  Iff.rfl

theorem measurableSet_macroregion [MeasurableSpace 𝓜] [MeasurableSingletonClass 𝓜]
    {M : Ω → 𝓜} (hM : Measurable M) (m : 𝓜) : MeasurableSet (macroregion M m) :=
  hM (measurableSet_singleton m)

/-- **The Boltzmann entropy of a macrostate** `S_B(m) = k log(λ(Γ_m)/v₀)`, with the constant `k`
and the reference volume `v₀`. -/
def boltzmannEntropy (k v₀ : ℝ) (μ : Measure Ω) (M : Ω → 𝓜) (m : 𝓜) : ℝ :=
  k * Real.log (μ.real (macroregion M m) / v₀)

/-- **The Boltzmann entropy of a microstate** `x`: the entropy `S_B(M x)` of its macrostate. -/
def boltzmannEntropyAt (k v₀ : ℝ) (μ : Measure Ω) (M : Ω → 𝓜) (x : Ω) : ℝ :=
  boltzmannEntropy k v₀ μ M (M x)

section Product

variable {Ω₂ 𝓜₂ : Type*} [MeasurableSpace Ω₂]

omit [MeasurableSpace Ω] [MeasurableSpace Ω₂] in
/-- The macroregion of a product macrostate is the product of the macroregions. -/
theorem macroregion_prod (M₁ : Ω → 𝓜) (M₂ : Ω₂ → 𝓜₂) (m₁ : 𝓜) (m₂ : 𝓜₂) :
    macroregion (fun x : Ω × Ω₂ => (M₁ x.1, M₂ x.2)) (m₁, m₂) =
      macroregion M₁ m₁ ×ˢ macroregion M₂ m₂ := by
  ext x
  simp [macroregion]

/-- **Additivity of the Boltzmann entropy for independent systems**: with the product measure,
the product macrostate and the reference volume `v₀₁ v₀₂`, the entropy of `(m₁, m₂)` is the sum
of the entropies, when both macroregions have finite positive volume. -/
theorem boltzmannEntropy_prod {μ₁ : Measure Ω} {μ₂ : Measure Ω₂} [SFinite μ₂]
    {M₁ : Ω → 𝓜} {M₂ : Ω₂ → 𝓜₂} {m₁ : 𝓜} {m₂ : 𝓜₂} (k : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (h₁ : 0 < μ₁.real (macroregion M₁ m₁))
    (h₂ : 0 < μ₂.real (macroregion M₂ m₂)) :
    boltzmannEntropy k (v₁ * v₂) (μ₁.prod μ₂) (fun x => (M₁ x.1, M₂ x.2)) (m₁, m₂) =
      boltzmannEntropy k v₁ μ₁ M₁ m₁ + boltzmannEntropy k v₂ μ₂ M₂ m₂ := by
  have hprod : (μ₁.prod μ₂).real (macroregion (fun x : Ω × Ω₂ => (M₁ x.1, M₂ x.2)) (m₁, m₂)) =
      μ₁.real (macroregion M₁ m₁) * μ₂.real (macroregion M₂ m₂) := by
    rw [macroregion_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  simp only [boltzmannEntropy]
  rw [hprod, mul_div_mul_comm, Real.log_mul (div_pos h₁ hv₁).ne' (div_pos h₂ hv₂).ne', mul_add]

end Product

section Autonomy

variable {μ : Measure Ω} {M : Ω → 𝓜} {Φ : Ω → Ω}

/-- **The volume form of the conditional H-theorem**: if a measure-preserving map carries the part
`{x ∈ Γ_m | Φ x ∈ Γ_{m'}}` of volume at least `(1 − δ) λ(Γ_m)` into `Γ_{m'}`, then
`λ(Γ_{m'}) ≥ (1 − δ) λ(Γ_m)`. -/
theorem measure_le_of_autonomy (hΦ : MeasurePreserving Φ μ μ) {m m' : 𝓜}
    (hm' : MeasurableSet (macroregion M m')) {c : ℝ≥0∞}
    (h : c ≤ μ (macroregion M m ∩ Φ ⁻¹' macroregion M m')) :
    c ≤ μ (macroregion M m') :=
  (h.trans (measure_mono inter_subset_right)).trans_eq (hΦ.measure_preimage hm'.nullMeasurableSet)

/-- **The conditional approximate H-theorem** (statement E): if a measure-preserving map carries
all but a fraction `δ ∈ [0, 1)` of the macroregion `Γ_m` into `Γ_{m'}`, of finite volume, then
`S_B(m') ≥ S_B(m) + k log(1 − δ)` for `k ≥ 0` and `v₀ > 0`. The approximate autonomy of the
macroscopic evolution `m ↦ m'` is the hypothesis `h`; it does not follow from the invariance of
the volume. -/
theorem boltzmannEntropy_le_of_autonomy (hΦ : MeasurePreserving Φ μ μ) {m m' : 𝓜}
    (hm' : MeasurableSet (macroregion M m')) (hfin : μ (macroregion M m') ≠ ∞) {k v₀ δ : ℝ}
    (hk : 0 ≤ k) (hv₀ : 0 < v₀) (hδ : δ < 1) (hpos : 0 < μ.real (macroregion M m))
    (h : (1 - δ) * μ.real (macroregion M m) ≤
      μ.real (macroregion M m ∩ Φ ⁻¹' macroregion M m')) :
    boltzmannEntropy k v₀ μ M m + k * Real.log (1 - δ) ≤ boltzmannEntropy k v₀ μ M m' := by
  have hpre : μ (Φ ⁻¹' macroregion M m') = μ (macroregion M m') :=
    hΦ.measure_preimage hm'.nullMeasurableSet
  have hle : (1 - δ) * μ.real (macroregion M m) ≤ μ.real (macroregion M m') := by
    refine h.trans ?_
    have he : μ.real (macroregion M m') = μ.real (Φ ⁻¹' macroregion M m') := by
      simp only [measureReal_def, hpre]
    rw [he]
    exact measureReal_mono inter_subset_right (by rw [hpre]; exact hfin)
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ
  have ha : 0 < μ.real (macroregion M m) / v₀ := div_pos hpos hv₀
  simp only [boltzmannEntropy]
  rw [← mul_add, ← Real.log_mul ha.ne' h1.ne']
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos ha h1) ?_) hk
  rw [div_mul_eq_mul_div, mul_comm]
  exact div_le_div_of_nonneg_right hle hv₀.le

end Autonomy

end ProjectAinos.StatisticalMechanics
