/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos.StatisticalMechanics.BoltzmannEntropy

/-! Public consumers of the microcanonical measure, the macroregions, the Boltzmann entropy and
the conditional H-theorem (research plan, Topic 6; issue #55, statements A, B and E). Default
elaborator options are intentional: these checks must not rely on the implementation's
transparency settings. Every statement is pinned with its type. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω]

/-! ### Statement A: the microcanonical measure -/

example (μ : Measure Ω) (Γ : Set Ω) :
    microcanonical μ Γ = μ[|Γ] :=
  rfl

example (μ : Measure Ω) {Γ : Set Ω} (hΓ : MeasurableSet Γ) (A : Set Ω) :
    microcanonical μ Γ A = (μ Γ)⁻¹ * μ (Γ ∩ A) :=
  microcanonical_apply μ hΓ A

example {μ : Measure Ω} {Γ : Set Ω} (h0 : μ Γ ≠ 0) (hfin : μ Γ ≠ ∞) :
    IsProbabilityMeasure (microcanonical μ Γ) :=
  isProbabilityMeasure_microcanonical h0 hfin

example (μ : Measure Ω) {Γ : Set Ω} (hΓ : MeasurableSet Γ) :
    microcanonical μ Γ Γᶜ = 0 :=
  microcanonical_compl μ hΓ

example {μ : Measure Ω} {Γ : Set Ω} {Φ : Ω → Ω} (hΦ : MeasurePreserving Φ μ μ)
    (hΓ : MeasurableSet Γ) (hinv : Φ ⁻¹' Γ = Γ) :
    MeasurePreserving Φ (microcanonical μ Γ) (microcanonical μ Γ) :=
  measurePreserving_microcanonical hΦ hΓ hinv

example (H : Ω → ℝ) (E Δ : ℝ) :
    energyWindow H E Δ = H ⁻¹' Ico E (E + Δ) :=
  rfl

example {H : Ω → ℝ} {E Δ : ℝ} {x : Ω} :
    x ∈ energyWindow H E Δ ↔ E ≤ H x ∧ H x < E + Δ :=
  mem_energyWindow

example {H : Ω → ℝ} (hH : Measurable H) (E Δ : ℝ) :
    MeasurableSet (energyWindow H E Δ) :=
  measurableSet_energyWindow hH E Δ

example {H : Ω → ℝ} {Φ : Ω → Ω} (hcons : ∀ x, H (Φ x) = H x) (E Δ : ℝ) :
    Φ ⁻¹' energyWindow H E Δ = energyWindow H E Δ :=
  preimage_energyWindow hcons E Δ

example {μ : Measure Ω} {H : Ω → ℝ} {Φ : Ω → Ω} (hΦ : MeasurePreserving Φ μ μ)
    (hH : Measurable H) (hcons : ∀ x, H (Φ x) = H x) (E Δ : ℝ) :
    MeasurePreserving Φ (microcanonical μ (energyWindow H E Δ))
      (microcanonical μ (energyWindow H E Δ)) :=
  measurePreserving_microcanonical_energyWindow hΦ hH hcons E Δ

/-! ### Statement B: macroregions and the Boltzmann entropy -/

example (M : Ω → 𝓜) (m : 𝓜) :
    macroregion M m = M ⁻¹' {m} :=
  rfl

example {M : Ω → 𝓜} {m : 𝓜} {x : Ω} :
    x ∈ macroregion M m ↔ M x = m :=
  mem_macroregion

example [MeasurableSpace 𝓜] [MeasurableSingletonClass 𝓜] {M : Ω → 𝓜} (hM : Measurable M)
    (m : 𝓜) :
    MeasurableSet (macroregion M m) :=
  measurableSet_macroregion hM m

example (k v₀ : ℝ) (μ : Measure Ω) (M : Ω → 𝓜) (m : 𝓜) :
    boltzmannEntropy k v₀ μ M m = k * Real.log (μ.real (macroregion M m) / v₀) :=
  rfl

example (k v₀ : ℝ) (μ : Measure Ω) (M : Ω → 𝓜) (x : Ω) :
    boltzmannEntropyAt k v₀ μ M x = boltzmannEntropy k v₀ μ M (M x) :=
  rfl

example {Ω₂ 𝓜₂ : Type*} (M₁ : Ω → 𝓜) (M₂ : Ω₂ → 𝓜₂) (m₁ : 𝓜) (m₂ : 𝓜₂) :
    macroregion (fun x : Ω × Ω₂ => (M₁ x.1, M₂ x.2)) (m₁, m₂) =
      macroregion M₁ m₁ ×ˢ macroregion M₂ m₂ :=
  macroregion_prod M₁ M₂ m₁ m₂

example {Ω₂ 𝓜₂ : Type*} [MeasurableSpace Ω₂] {μ₁ : Measure Ω} {μ₂ : Measure Ω₂} [SFinite μ₂]
    {M₁ : Ω → 𝓜} {M₂ : Ω₂ → 𝓜₂} {m₁ : 𝓜} {m₂ : 𝓜₂} (k : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (h₁ : 0 < μ₁.real (macroregion M₁ m₁))
    (h₂ : 0 < μ₂.real (macroregion M₂ m₂)) :
    boltzmannEntropy k (v₁ * v₂) (μ₁.prod μ₂) (fun x => (M₁ x.1, M₂ x.2)) (m₁, m₂) =
      boltzmannEntropy k v₁ μ₁ M₁ m₁ + boltzmannEntropy k v₂ μ₂ M₂ m₂ :=
  boltzmannEntropy_prod k hv₁ hv₂ h₁ h₂

/-! ### Statement E: the conditional approximate H-theorem -/

example {μ : Measure Ω} {M : Ω → 𝓜} {Φ : Ω → Ω} (hΦ : MeasurePreserving Φ μ μ) {m m' : 𝓜}
    (hm' : MeasurableSet (macroregion M m')) {c : ℝ≥0∞}
    (h : c ≤ μ (macroregion M m ∩ Φ ⁻¹' macroregion M m')) :
    c ≤ μ (macroregion M m') :=
  measure_le_of_autonomy hΦ hm' h

example {μ : Measure Ω} {M : Ω → 𝓜} {Φ : Ω → Ω} (hΦ : MeasurePreserving Φ μ μ) {m m' : 𝓜}
    (hm' : MeasurableSet (macroregion M m')) (hfin : μ (macroregion M m') ≠ ∞) {k v₀ δ : ℝ}
    (hk : 0 ≤ k) (hv₀ : 0 < v₀) (hδ : δ < 1) (hpos : 0 < μ.real (macroregion M m))
    (h : (1 - δ) * μ.real (macroregion M m) ≤
      μ.real (macroregion M m ∩ Φ ⁻¹' macroregion M m')) :
    boltzmannEntropy k v₀ μ M m + k * Real.log (1 - δ) ≤ boltzmannEntropy k v₀ μ M m' :=
  boltzmannEntropy_le_of_autonomy hΦ hm' hfin hk hv₀ hδ hpos h

end ProjectAinos.StatisticalMechanics
