/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos.StatisticalMechanics.Examples
import ProjectAinos.StatisticalMechanics.Oscillator

/-! Public consumers of the dynamical statements of classical statistical mechanics (research plan,
Topic 6; issue #55): equilibrium residence (statement D), the Gibbs entropy and its invariance
(statement F), the finite counterexample models, and the harmonic-oscillator instance of
statement A. Default elaborator options are intentional: these checks must not rely on the
implementation's transparency settings. Every statement is pinned with its type. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω]

/-! ### Statement D: equilibrium residence without ergodicity -/

example (Φ : ℝ → Ω → Ω) (μ : Measure Ω) :
    IsMeasurePreservingFlow Φ μ ↔
      (Measurable fun p : ℝ × Ω => Φ p.1 p.2) ∧ ∀ t, MeasurePreserving (Φ t) μ μ :=
  ⟨fun h => ⟨h.measurable, h.measurePreserving⟩, fun h => ⟨h.1, h.2⟩⟩

example (μ : Measure Ω) :
    IsMeasurePreservingFlow (fun _ => id) μ :=
  isMeasurePreservingFlow_id μ

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {Γ : Set Ω} (hΦ : IsMeasurePreservingFlow Φ μ)
    (hΓ : MeasurableSet Γ) (hinv : ∀ t, Φ t ⁻¹' Γ = Γ) :
    IsMeasurePreservingFlow Φ (microcanonical μ Γ) :=
  isMeasurePreservingFlow_microcanonical hΦ hΓ hinv

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {H : Ω → ℝ} (hΦ : IsMeasurePreservingFlow Φ μ)
    (hH : Measurable H) (hcons : ∀ t x, H (Φ t x) = H x) (E Δ : ℝ) :
    IsMeasurePreservingFlow Φ (microcanonical μ (energyWindow H E Δ)) :=
  isMeasurePreservingFlow_microcanonical_energyWindow hΦ hH hcons E Δ

example (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) :
    residenceTime Φ B T x = ∫⁻ t in Ioc 0 T, B.indicator 1 (Φ t x) :=
  rfl

example (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) :
    residenceFraction Φ B T x = T⁻¹ * ∫ t in Ioc 0 T, B.indicator 1 (Φ t x) :=
  rfl

example {Φ : ℝ → Ω → Ω} {B : Set Ω} (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) :
    Measurable (residenceTime Φ B T) :=
  measurable_residenceTime hΦ hB T

example (Φ : ℝ → Ω → Ω) (B : Set Ω) (T : ℝ) (x : Ω) :
    residenceTime Φ B T x ≤ ENNReal.ofReal T :=
  residenceTime_le Φ B T x

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω} [SFinite μ]
    (hΦ : IsMeasurePreservingFlow Φ μ) (hB : MeasurableSet B) (T : ℝ) :
    ∫⁻ x, residenceTime Φ B T x ∂μ = ENNReal.ofReal T * μ B :=
  lintegral_residenceTime hΦ hB T

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω} [SFinite μ]
    (hΦ : IsMeasurePreservingFlow Φ μ) (hB : MeasurableSet B) (T : ℝ) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ∞) :
    μ {x | c ≤ residenceTime Φ B T x} ≤ ENNReal.ofReal T * μ B / c :=
  measure_le_residenceTime_le hΦ hB T hc0 hc

example {Φ : ℝ → Ω → Ω} {B : Set Ω} (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) (x : Ω) :
    residenceFraction Φ B T x = (residenceTime Φ B T x).toReal / T :=
  residenceFraction_eq_toReal hΦ hB T x

example {Φ : ℝ → Ω → Ω} {B : Set Ω} (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) {T : ℝ} (hT : 0 ≤ T) (x : Ω) :
    0 ≤ residenceFraction Φ B T x :=
  residenceFraction_nonneg hΦ hB hT x

example {Φ : ℝ → Ω → Ω} {B : Set Ω} (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) {T : ℝ} (hT : 0 < T) (x : Ω) :
    residenceFraction Φ B T x ≤ 1 :=
  residenceFraction_le_one hΦ hB hT x

example {Φ : ℝ → Ω → Ω} {B : Set Ω} (hΦ : Measurable fun p : ℝ × Ω => Φ p.1 p.2)
    (hB : MeasurableSet B) (T : ℝ) :
    Measurable (residenceFraction Φ B T) :=
  measurable_residenceFraction hΦ hB T

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω} [SFinite μ]
    (hΦ : IsMeasurePreservingFlow Φ μ) (hB : MeasurableSet B) {T : ℝ} (hT : 0 < T) :
    ∫ x, residenceFraction Φ B T x ∂μ = μ.real B :=
  integral_residenceFraction hΦ hB hT

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω} [SFinite μ]
    (hΦ : IsMeasurePreservingFlow Φ μ) (hB : MeasurableSet B) {T ε : ℝ} (hT : 0 < T)
    (hε : μ.real B ≤ ε) :
    ∫ x, residenceFraction Φ B T x ∂μ ≤ ε :=
  integral_residenceFraction_le hΦ hB hT hε

example {Φ : ℝ → Ω → Ω} {μ : Measure Ω} {B : Set Ω} [IsFiniteMeasure μ]
    (hΦ : IsMeasurePreservingFlow Φ μ) (hB : MeasurableSet B) {T ε η : ℝ} (hT : 0 < T)
    (hε : μ.real B ≤ ε) (hη : 0 < η) :
    μ.real {x | η < residenceFraction Φ B T x} ≤ ε / η :=
  measureReal_lt_residenceFraction_le hΦ hB hT hε hη

/-! ### Statement F: the Gibbs entropy -/

example (k v₀ : ℝ) (μ : Measure Ω) (ρ : Ω → ℝ) :
    gibbsEntropy k v₀ μ ρ = -k * ∫ x, ρ x * Real.log (ρ x * v₀) ∂μ :=
  rfl

example {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω} (hΦ : MeasurePreserving Φ μ μ) (ρ : Ω → ℝ) :
    (μ.withDensity fun x => ENNReal.ofReal (ρ x)).map Φ =
      μ.withDensity fun x => ENNReal.ofReal (ρ (Φ.symm x)) :=
  map_withDensity_comp_symm hΦ ρ

example {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω} (hΦ : MeasurePreserving Φ μ μ) (k v₀ : ℝ) (ρ : Ω → ℝ) :
    gibbsEntropy k v₀ μ (fun x => ρ (Φ.symm x)) = gibbsEntropy k v₀ μ ρ :=
  gibbsEntropy_comp_symm hΦ k v₀ ρ

example {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω} (hΦ : MeasurePreserving Φ μ μ) (k v₀ : ℝ) (ρ : Ω → ℝ)
    (n : ℕ) :
    gibbsEntropy k v₀ μ (fun x => ρ ((⇑Φ.symm)^[n] x)) = gibbsEntropy k v₀ μ ρ :=
  gibbsEntropy_comp_symm_iterate hΦ k v₀ ρ n

example {μ : Measure Ω} {ρ : Ω → ℝ} (k : ℝ) {v₀ v₁ : ℝ} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hρ : ∫ x, ρ x ∂μ = 1) (hint : Integrable (fun x => ρ x * Real.log (ρ x * v₀)) μ) :
    gibbsEntropy k v₁ μ ρ = gibbsEntropy k v₀ μ ρ - k * Real.log (v₁ / v₀) :=
  gibbsEntropy_reference k hv₀ hv₁ hρ hint

/-! ### Time reversal and the finite models -/

example {k v₀ : ℝ} {μ : Measure Ω} {M : Ω → 𝓜} {Φ R : Ω → Ω} (hM : ∀ x, M (R x) = M x)
    (hrev : ∀ x, Φ (R (Φ x)) = R x) {x : Ω}
    (h : boltzmannEntropyAt k v₀ μ M x < boltzmannEntropyAt k v₀ μ M (Φ x)) :
    boltzmannEntropyAt k v₀ μ M (Φ (R (Φ x))) < boltzmannEntropyAt k v₀ μ M (R (Φ x)) :=
  boltzmannEntropyAt_reversal hM hrev h

namespace Examples

example (n : ℕ) [NeZero n] :
    (microcanonical Measure.count univ).real ({0} : Set (Fin n)) = 1 / n :=
  frozen_measureReal_nonequilibrium n

example (n : ℕ) [NeZero n] :
    (microcanonical Measure.count univ).real ({0}ᶜ : Set (Fin n)) = 1 - 1 / n :=
  frozen_measureReal_equilibrium n

example (n : ℕ) [NeZero n] {T : ℝ} (hT : 0 < T) :
    ∫ x, residenceFraction (fun _ => id) ({0} : Set (Fin n)) T x ∂microcanonical Measure.count univ
      = 1 / n :=
  frozen_integral_residenceFraction n hT

example (n : ℕ) [NeZero n] {T : ℝ} (hT : 0 < T) :
    residenceFraction (fun _ => id) ({0} : Set (Fin n)) T 0 = 1 :=
  frozen_residenceFraction_zero n hT

example (x : Fin 3) :
    rotation x = x + 1 :=
  rotation_apply x

example (x : Fin 3) :
    reflection x = -x :=
  reflection_apply x

example (x : Fin 3) :
    macrostate x = decide (x = 0) :=
  rfl

example :
    MeasurePreserving rotation (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_rotation

example :
    MeasurePreserving rotation.symm (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_rotation_symm

example :
    MeasurePreserving reflection (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_reflection

example :
    (⇑rotation)^[3] = id :=
  rotation_iterate_three

example (x : Fin 3) :
    reflection (rotation (reflection x)) = rotation.symm x :=
  reflection_rotation_reflection x

example (x : Fin 3) :
    macrostate (reflection x) = macrostate x :=
  macrostate_reflection x

example (k v₀ : ℝ) :
    boltzmannEntropyAt k v₀ Measure.count macrostate 0 = k * Real.log (1 / v₀) :=
  boltzmannEntropyAt_zero k v₀

example (k v₀ : ℝ) {x : Fin 3} (hx : x ≠ 0) :
    boltzmannEntropyAt k v₀ Measure.count macrostate x = k * Real.log (2 / v₀) :=
  boltzmannEntropyAt_of_ne_zero k v₀ hx

example {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    boltzmannEntropyAt k v₀ Measure.count macrostate 0 <
      boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 0) :=
  boltzmannEntropyAt_lt_rotation hk hv₀

example {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 2) <
      boltzmannEntropyAt k v₀ Measure.count macrostate 2 :=
  boltzmannEntropyAt_rotation_lt hk hv₀

example {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    ¬Monotone fun n : ℕ => boltzmannEntropyAt k v₀ Measure.count macrostate ((⇑rotation)^[n] 2) :=
  not_monotone_boltzmannEntropyAt_iterate hk hv₀

example (a x : Fin 3) :
    pointDensity a x = if x = a then 1 else 0 :=
  rfl

example (k v₀ : ℝ) (a : Fin 3) :
    gibbsEntropy k v₀ Measure.count (pointDensity a) = -k * Real.log v₀ :=
  gibbsEntropy_pointDensity k v₀ a

example (a : Fin 3) :
    (Measure.count.withDensity fun x => ENNReal.ofReal (pointDensity a x)).map rotation =
      Measure.count.withDensity fun x => ENNReal.ofReal (pointDensity (rotation a) x) :=
  map_withDensity_pointDensity a

example {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    (∀ n : ℕ, gibbsEntropy k v₀ Measure.count (fun x => pointDensity 2 ((⇑rotation.symm)^[n] x)) =
      gibbsEntropy k v₀ Measure.count (pointDensity 2)) ∧
      boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 2) <
        boltzmannEntropyAt k v₀ Measure.count macrostate 2 :=
  gibbsEntropy_const_and_boltzmannEntropyAt_lt hk hv₀

end Examples

/-! ### Statement A for the harmonic oscillator -/

namespace Oscillator

example (m ω : ℝ) (v : Fin 2 → ℝ) :
    energy m ω v = v 1 ^ 2 / (2 * m) + m * ω ^ 2 * v 0 ^ 2 / 2 :=
  rfl

example (m ω t : ℝ) (v : Fin 2 → ℝ) :
    flow m ω t v = Matrix.toLin' (Mechanics.Oscillator.flowMatrix m ω t) v :=
  rfl

example (m ω : ℝ) (v : Fin 2 → ℝ) :
    (Mechanics.Oscillator.hamiltonian (ι := Unit) (fun _ => m) (m * ω ^ 2) :
        (Unit ⊕ Unit → ℝ) → ℝ) (Sum.elim (fun _ => v 0) (fun _ => v 1)) = energy m ω v :=
  hamiltonian_apply m ω v

example (m ω t : ℝ) (v : Fin 2 → ℝ) :
    flow m ω t v = ![Real.cos (ω * t) * v 0 + Real.sin (ω * t) / (m * ω) * v 1,
      -(m * ω * Real.sin (ω * t)) * v 0 + Real.cos (ω * t) * v 1] :=
  flow_apply m ω t v

example {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) (v : Fin 2 → ℝ) :
    energy m ω (flow m ω t v) = energy m ω v :=
  energy_flow hm hω t v

example (m ω : ℝ) :
    Continuous (energy m ω) :=
  continuous_energy m ω

example (m ω : ℝ) :
    Continuous fun p : ℝ × (Fin 2 → ℝ) => flow m ω p.1 p.2 :=
  continuous_flow m ω

example {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) :
    IsMeasurePreservingFlow (flow m ω) (volume : Measure (Fin 2 → ℝ)) :=
  isMeasurePreservingFlow_flow hm hω

example {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) (E Δ : ℝ) :
    volume (energyWindow (energy m ω) E Δ) < ∞ :=
  volume_energyWindow_lt_top hm hω E Δ

example {m E Δ : ℝ} (ω : ℝ) (hm : 0 < m) (hE : 0 ≤ E) (hΔ : 0 < Δ) :
    0 < volume (energyWindow (energy m ω) E Δ) :=
  volume_energyWindow_pos ω hm hE hΔ

example {m ω E Δ : ℝ} (hm : 0 < m) (hω : ω ≠ 0) (hE : 0 ≤ E) (hΔ : 0 < Δ) :
    IsProbabilityMeasure (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  isProbabilityMeasure_microcanonical_energyWindow hm hω hE hΔ

example {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (E Δ t : ℝ) :
    MeasurePreserving (flow m ω t) (microcanonical volume (energyWindow (energy m ω) E Δ))
      (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  measurePreserving_microcanonical_energyWindow_flow hm hω E Δ t

example {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (E Δ : ℝ) :
    IsMeasurePreservingFlow (flow m ω) (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  isMeasurePreservingFlow_microcanonical_energyWindow_flow hm hω E Δ

/-! Statement D applies to the oscillator: on an energy window, the initial states that spend more
than the fraction `η` of `[0, T]` in a measurable set `B` have microcanonical measure at most
`μ(B)/η`. -/

example {m ω E Δ T η : ℝ} (hm : 0 < m) (hω : ω ≠ 0) (hE : 0 ≤ E) (hΔ : 0 < Δ) (hT : 0 < T)
    (hη : 0 < η) {B : Set (Fin 2 → ℝ)} (hB : MeasurableSet B) :
    (microcanonical volume (energyWindow (energy m ω) E Δ)).real
        {x | η < residenceFraction (flow m ω) B T x} ≤
      (microcanonical volume (energyWindow (energy m ω) E Δ)).real B / η :=
  have := isProbabilityMeasure_microcanonical_energyWindow hm hω hE hΔ
  measureReal_lt_residenceFraction_le
    (isMeasurePreservingFlow_microcanonical_energyWindow_flow hm.ne' hω E Δ) hB hT le_rfl hη

end Oscillator

end ProjectAinos.StatisticalMechanics
