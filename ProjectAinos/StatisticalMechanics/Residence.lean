/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.StatisticalMechanics.Microcanonical
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Equilibrium residence without ergodicity

Topic 6.4 of the research plan (issue #55, statement D). A flow `Φ : ℝ → Ω → Ω` is a measurable
measure-preserving flow of `μ` when `(t, x) ↦ Φ t x` is jointly measurable and every `Φ t`
preserves `μ`. The group law `Φ (s + t) = Φ s ∘ Φ t` is not needed and is not assumed. For a
measurable set `B`, the complement of the equilibrium region `Γ_eq`, the residence time of `x` in
`B` up to time `T` is `∫_0^T 1_B(Φ t x) dt`, and the residence fraction is
`f_T(x) = (1/T) ∫_0^T 1_B(Φ t x) dt`.

* `IsMeasurePreservingFlow`, `isMeasurePreservingFlow_id`,
  `isMeasurePreservingFlow_microcanonical`, `isMeasurePreservingFlow_microcanonical_energyWindow`:
  the flows, the identity flow, and the restriction to an invariant region or energy window.
* `residenceTime`, `measurable_residenceTime`, `residenceTime_le`, `lintegral_residenceTime`,
  `measure_le_residenceTime_le`: the residence time in `ℝ≥0∞`; by Tonelli and the invariance of
  `μ`, `∫ (∫_0^T 1_B(Φ t x) dt) dμ(x) = T μ(B)`, and Markov's inequality.
* `residenceFraction`, `residenceFraction_eq_toReal`, `residenceFraction_nonneg`,
  `residenceFraction_le_one`, `integral_residenceFraction`, `integral_residenceFraction_le`,
  `measureReal_lt_residenceFraction_le`: **statement D**. For every `T > 0`,
  `∫ f_T dμ = μ(B)`, so `μ(B) ≤ ε` gives `∫ f_T dμ ≤ ε` and `μ{f_T > η} ≤ ε/η` for `η > 0`.

Most initial states, drawn from `μ`, spend most of the time interval `[0, T]` in equilibrium when
`μ(B)` is small. The theorem needs neither ergodicity nor mixing. It does **not** prove relaxation
from a small nonequilibrium macroregion: an initial state conditioned to lie in `B` is not covered,
and the identity flow (`isMeasurePreservingFlow_id`) satisfies every hypothesis while no state
moves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A measurable measure-preserving flow** `Φ : ℝ → Ω → Ω` of `μ`: the map `(t, x) ↦ Φ t x` is
jointly measurable, and every `Φ t` preserves `μ`. The group law is not part of the definition. -/
structure IsMeasurePreservingFlow (Φ : ℝ → Ω → Ω) (μ : Measure Ω) : Prop where
  /-- The flow is jointly measurable in the time and the point. -/
  measurable : Measurable fun p : ℝ × Ω => Φ p.1 p.2
  /-- The flow at every time preserves the measure. -/
  measurePreserving (t : ℝ) : MeasurePreserving (Φ t) μ μ

/-- The identity flow, under which no state moves, is a measure-preserving flow of every measure.
-/
theorem isMeasurePreservingFlow_id (μ : Measure Ω) : IsMeasurePreservingFlow (fun _ => id) μ :=
  ⟨measurable_snd, fun _ => MeasurePreserving.id μ⟩

/-- A measure-preserving flow that leaves the region `Γ` invariant at every time preserves the
microcanonical measure of `Γ`. -/
theorem isMeasurePreservingFlow_microcanonical {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {Γ : Set Ω}
    (hΦ : IsMeasurePreservingFlow Φ μ) (hΓ : MeasurableSet Γ) (hinv : ∀ t, Φ t ⁻¹' Γ = Γ) :
    IsMeasurePreservingFlow Φ (microcanonical μ Γ) :=
  ⟨hΦ.measurable, fun t => measurePreserving_microcanonical (hΦ.measurePreserving t) hΓ (hinv t)⟩

/-- A measure-preserving flow that conserves the energy preserves the microcanonical measure of
every energy window. -/
theorem isMeasurePreservingFlow_microcanonical_energyWindow {Φ : ℝ → Ω → Ω} {μ : Measure Ω}
    {H : Ω → ℝ} (hΦ : IsMeasurePreservingFlow Φ μ) (hH : Measurable H)
    (hcons : ∀ t x, H (Φ t x) = H x) (E Δ : ℝ) :
    IsMeasurePreservingFlow Φ (microcanonical μ (energyWindow H E Δ)) :=
  isMeasurePreservingFlow_microcanonical hΦ (measurableSet_energyWindow hH E Δ)
    fun t => preimage_energyWindow (hcons t) E Δ

/-- **The residence time** `∫_0^T 1_B(Φ t x) dt` of the trajectory of `x` in the set `B` up to
time `T`, in `ℝ≥0∞`. -/
def residenceTime (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 T, B.indicator 1 (Φ t x)

/-- **The residence fraction** `f_T(x) = (1/T) ∫_0^T 1_B(Φ t x) dt` of the trajectory of `x` in
the set `B` up to time `T`. -/
def residenceFraction (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) : ℝ :=
  T⁻¹ * ∫ t in Ioc 0 T, B.indicator 1 (Φ t x)

section Residence

variable {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω}

/-- The residence time of a jointly measurable flow in a measurable set is measurable in the
initial state. -/
theorem measurable_residenceTime (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) : Measurable (residenceTime Φ B T) := by
  have h : Measurable fun p : Ω × ℝ => B.indicator (1 : Ω → ℝ≥0∞) (Φ p.2 p.1) :=
    (measurable_one.indicator hB).comp (hΦ.comp measurable_swap)
  exact h.lintegral_prod_right'

omit [MeasurableSpace Ω] in
/-- The residence time up to time `T` is at most `T`. -/
theorem residenceTime_le (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) :
    residenceTime Φ B T x ≤ ENNReal.ofReal T := by
  calc residenceTime Φ B T x ≤ ∫⁻ _ in Ioc 0 T, 1 := by
        refine lintegral_mono fun t => ?_
        by_cases h : Φ t x ∈ B <;> simp [h]
    _ = ENNReal.ofReal T := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]

/-- **The mean residence time**: by Tonelli and the invariance of `μ`, the residence time in `B`
up to time `T`, integrated over the initial states, is `T μ(B)`. -/
theorem lintegral_residenceTime [SFinite μ] (hΦ : IsMeasurePreservingFlow Φ μ)
    (hB : MeasurableSet B) (T : ℝ) :
    ∫⁻ x, residenceTime Φ B T x ∂μ = ENNReal.ofReal T * μ B := by
  have h : Measurable (Function.uncurry fun x t => B.indicator (1 : Ω → ℝ≥0∞) (Φ t x)) :=
    (measurable_one.indicator hB).comp (hΦ.measurable.comp measurable_swap)
  have hinner (t : ℝ) : ∫⁻ x, B.indicator 1 (Φ t x) ∂μ = μ B := by
    rw [(hΦ.measurePreserving t).lintegral_comp (measurable_one.indicator hB),
      lintegral_indicator_one hB]
  simp only [residenceTime]
  rw [lintegral_lintegral_swap h.aemeasurable]
  simp only [hinner, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- **Markov's inequality for the residence time**: the initial states whose residence time in
`B` up to time `T` is at least `c` have measure at most `T μ(B)/c`. -/
theorem measure_le_residenceTime_le [SFinite μ] (hΦ : IsMeasurePreservingFlow Φ μ)
    (hB : MeasurableSet B) (T : ℝ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    μ {x | c ≤ residenceTime Φ B T x} ≤ ENNReal.ofReal T * μ B / c := by
  rw [← lintegral_residenceTime hΦ hB T]
  exact meas_ge_le_lintegral_div (measurable_residenceTime hΦ.measurable hB T).aemeasurable hc0 hc

/-- The residence fraction is the residence time divided by `T`. -/
theorem residenceFraction_eq_toReal (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) (x : Ω) :
    residenceFraction Φ B T x = (residenceTime Φ B T x).toReal / T := by
  have hm : Measurable fun t => B.indicator (1 : Ω → ℝ) (Φ t x) :=
    (measurable_one.indicator hB).comp (hΦ.comp measurable_prodMk_right)
  rw [residenceFraction, integral_eq_lintegral_of_nonneg_ae (f := fun t => B.indicator 1 (Φ t x))
    (ae_of_all _ fun t => indicator_nonneg (fun _ _ => zero_le_one) _) hm.aestronglyMeasurable,
    div_eq_inv_mul, residenceTime]
  congr 2
  refine lintegral_congr fun t => ?_
  by_cases h : Φ t x ∈ B <;> simp [h]

/-- The residence fraction up to a time `T ≥ 0` is nonnegative. -/
theorem residenceFraction_nonneg (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) {T : ℝ} (hT : 0 ≤ T) (x : Ω) : 0 ≤ residenceFraction Φ B T x := by
  rw [residenceFraction_eq_toReal hΦ hB]
  exact div_nonneg ENNReal.toReal_nonneg hT

/-- The residence fraction up to a time `T > 0` is at most `1`. -/
theorem residenceFraction_le_one (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) {T : ℝ} (hT : 0 < T) (x : Ω) : residenceFraction Φ B T x ≤ 1 := by
  rw [residenceFraction_eq_toReal hΦ hB, div_le_one hT]
  calc (residenceTime Φ B T x).toReal ≤ (ENNReal.ofReal T).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (residenceTime_le Φ B T x)
    _ = T := ENNReal.toReal_ofReal hT.le

/-- The residence fraction of a jointly measurable flow in a measurable set is measurable in the
initial state. -/
theorem measurable_residenceFraction (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) : Measurable (residenceFraction Φ B T) := by
  rw [funext (residenceFraction_eq_toReal hΦ hB T)]
  exact (measurable_residenceTime hΦ hB T).ennreal_toReal.div_const T

/-- **The mean residence fraction** (statement D): for every `T > 0`, the residence fraction in
`B`, integrated over the initial states, is `μ(B)`. -/
theorem integral_residenceFraction [SFinite μ] (hΦ : IsMeasurePreservingFlow Φ μ)
    (hB : MeasurableSet B) {T : ℝ} (hT : 0 < T) :
    ∫ x, residenceFraction Φ B T x ∂μ = μ.real B := by
  rw [funext (residenceFraction_eq_toReal hΦ.measurable hB T), integral_div,
    integral_toReal (measurable_residenceTime hΦ.measurable hB T).aemeasurable
      (ae_of_all _ fun x => (residenceTime_le Φ B T x).trans_lt ENNReal.ofReal_lt_top),
    lintegral_residenceTime hΦ hB T, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le,
    measureReal_def]
  field_simp

/-- **Equilibrium residence, mean form** (statement D): if the nonequilibrium set `B` has measure
at most `ε`, the residence fraction in `B` up to every time `T > 0` has mean at most `ε`. -/
theorem integral_residenceFraction_le [SFinite μ] (hΦ : IsMeasurePreservingFlow Φ μ)
    (hB : MeasurableSet B) {T ε : ℝ} (hT : 0 < T) (hε : μ.real B ≤ ε) :
    ∫ x, residenceFraction Φ B T x ∂μ ≤ ε :=
  (integral_residenceFraction hΦ hB hT).trans_le hε

/-- **Equilibrium residence without ergodicity** (statement D): if the nonequilibrium set `B` has
measure at most `ε`, then for every `T > 0` and `η > 0` the initial states that spend more than
the fraction `η` of the time interval `[0, T]` in `B` have measure at most `ε/η`. Neither
ergodicity nor mixing is assumed. The statement is about initial states drawn from `μ`; it does not
prove relaxation from a nonequilibrium macroregion of small measure. -/
theorem measureReal_lt_residenceFraction_le [IsFiniteMeasure μ] (hΦ : IsMeasurePreservingFlow Φ μ)
    (hB : MeasurableSet B) {T ε η : ℝ} (hT : 0 < T) (hε : μ.real B ≤ ε) (hη : 0 < η) :
    μ.real {x | η < residenceFraction Φ B T x} ≤ ε / η := by
  have hnn := residenceFraction_nonneg hΦ.measurable hB hT.le
  have hint : Integrable (residenceFraction Φ B T) μ :=
    Integrable.of_bound (measurable_residenceFraction hΦ.measurable hB T).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
        exact residenceFraction_le_one hΦ.measurable hB hT x)
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hint η
  rw [integral_residenceFraction hΦ hB hT] at hM
  rw [le_div_iff₀ hη, mul_comm]
  calc η * μ.real {x | η < residenceFraction Φ B T x}
      ≤ η * μ.real {x | η ≤ residenceFraction Φ B T x} :=
        mul_le_mul_of_nonneg_left (measureReal_mono (ofPred_subset_ofPred.mpr fun _ hx => hx.le))
          hη.le
    _ ≤ μ.real B := hM
    _ ≤ ε := hε

end Residence

end ProjectAinos.StatisticalMechanics
