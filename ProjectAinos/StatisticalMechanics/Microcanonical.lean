/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The microcanonical measure

Topic 6.1 of the research plan (issue #55, statement A). A phase region `Γ` of finite positive
volume `0 < λ(Γ) < ∞` defines the normalized measure `μ_Γ(A) = λ(Γ ∩ A)/λ(Γ)`, the conditional
measure `λ[|Γ]` of Mathlib. It is a probability measure, and it is invariant under every
measure-preserving map that leaves `Γ` invariant. The abstract statement precedes the
Hamiltonian instance: for a conserved energy `H`, the energy window
`Γ_{E,Δ} = {E ≤ H < E + Δ}` is invariant.

* `microcanonical`, `microcanonical_apply`, `isProbabilityMeasure_microcanonical`,
  `microcanonical_compl`: the normalized measure, concentrated on `Γ`.
* `measurePreserving_microcanonical`: its invariance under a measure-preserving map with
  `Φ⁻¹(Γ) = Γ`.
* `energyWindow`, `preimage_energyWindow`, `measurePreserving_microcanonical_energyWindow`: the
  energy window and the invariance of its microcanonical measure under an energy-preserving,
  volume-preserving map.

Exact energy surfaces and their induced measures are not treated: the windows have positive
thickness `Δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The microcanonical measure** `μ_Γ(A) = λ(Γ ∩ A)/λ(Γ)` of a phase region `Γ`: the
conditional measure `λ[|Γ]`. -/
def microcanonical (μ : Measure Ω) (Γ : Set Ω) : Measure Ω :=
  μ[|Γ]

theorem microcanonical_apply (μ : Measure Ω) {Γ : Set Ω} (hΓ : MeasurableSet Γ) (A : Set Ω) :
    microcanonical μ Γ A = (μ Γ)⁻¹ * μ (Γ ∩ A) :=
  cond_apply hΓ μ A

/-- The microcanonical measure of a region of finite positive volume is a probability measure. -/
theorem isProbabilityMeasure_microcanonical {μ : Measure Ω} {Γ : Set Ω} (h0 : μ Γ ≠ 0)
    (hfin : μ Γ ≠ ∞) : IsProbabilityMeasure (microcanonical μ Γ) :=
  cond_isProbabilityMeasure_of_finite h0 hfin

/-- The microcanonical measure is concentrated on `Γ`. -/
theorem microcanonical_compl (μ : Measure Ω) {Γ : Set Ω} (hΓ : MeasurableSet Γ) :
    microcanonical μ Γ Γᶜ = 0 := by
  rw [microcanonical_apply μ hΓ, inter_compl_self, measure_empty, mul_zero]

/-- **Invariance of the microcanonical measure**: a map that preserves `λ` and leaves `Γ`
invariant, `Φ⁻¹(Γ) = Γ`, preserves `μ_Γ`. -/
theorem measurePreserving_microcanonical {μ : Measure Ω} {Γ : Set Ω} {Φ : Ω → Ω}
    (hΦ : MeasurePreserving Φ μ μ) (hΓ : MeasurableSet Γ) (hinv : Φ ⁻¹' Γ = Γ) :
    MeasurePreserving Φ (microcanonical μ Γ) (microcanonical μ Γ) := by
  have h := hΦ.restrict_preimage hΓ
  rw [hinv] at h
  refine ⟨hΦ.measurable, ?_⟩
  rw [microcanonical, ProbabilityTheory.cond, Measure.map_smul, h.map_eq]
  exact h.aemeasurable

/-- **The energy window** `Γ_{E,Δ} = {x | E ≤ H x < E + Δ}` of a Hamiltonian `H`. -/
def energyWindow (H : Ω → ℝ) (E Δ : ℝ) : Set Ω :=
  H ⁻¹' Ico E (E + Δ)

omit [MeasurableSpace Ω] in
theorem mem_energyWindow {H : Ω → ℝ} {E Δ : ℝ} {x : Ω} :
    x ∈ energyWindow H E Δ ↔ E ≤ H x ∧ H x < E + Δ :=
  Iff.rfl

theorem measurableSet_energyWindow {H : Ω → ℝ} (hH : Measurable H) (E Δ : ℝ) :
    MeasurableSet (energyWindow H E Δ) :=
  hH measurableSet_Ico

omit [MeasurableSpace Ω] in
/-- An energy window is invariant under a map that conserves the energy. -/
theorem preimage_energyWindow {H : Ω → ℝ} {Φ : Ω → Ω} (hcons : ∀ x, H (Φ x) = H x) (E Δ : ℝ) :
    Φ ⁻¹' energyWindow H E Δ = energyWindow H E Δ := by
  ext x
  simp [energyWindow, hcons]

/-- **The microcanonical measure of an energy window is invariant** under a volume-preserving map
that conserves the energy. -/
theorem measurePreserving_microcanonical_energyWindow {μ : Measure Ω} {H : Ω → ℝ} {Φ : Ω → Ω}
    (hΦ : MeasurePreserving Φ μ μ) (hH : Measurable H) (hcons : ∀ x, H (Φ x) = H x) (E Δ : ℝ) :
    MeasurePreserving Φ (microcanonical μ (energyWindow H E Δ))
      (microcanonical μ (energyWindow H E Δ)) :=
  measurePreserving_microcanonical hΦ (measurableSet_energyWindow hH E Δ)
    (preimage_energyWindow hcons E Δ)

end ProjectAinos.StatisticalMechanics
