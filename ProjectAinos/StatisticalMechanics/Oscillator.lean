/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.Mechanics.Oscillations.PhaseVolume
public import ProjectAinos.StatisticalMechanics.Residence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The microcanonical ensemble of the harmonic oscillator

Topic 6.1 of the research plan (issue #55, the Hamiltonian instance of statement A). On the phase
plane `(q, p) = (v 0, v 1)` with the Lebesgue measure, the oscillator has the energy
`p²/2m + ½ m ω² q²`, the Hamiltonian `Mechanics.Oscillator.hamiltonian` of one degree of freedom
with `k = m ω²`, and the linear flow `Mechanics.Oscillator.flowMatrix`, which preserves the
Lebesgue measure (`Mechanics.Oscillator.measurePreserving_flowMatrix`).

* `energy`, `flow`, `hamiltonian_apply`, `flow_apply`, `energy_flow`: the energy, the flow, the
  evaluation of the Hamiltonian, and the conservation of the energy.
* `isMeasurePreservingFlow_flow`: the flow is a measurable measure-preserving flow of the
  Lebesgue measure.
* `volume_energyWindow_lt_top`, `volume_energyWindow_pos`: for `m > 0`, `ω ≠ 0`, `E ≥ 0` and
  `Δ > 0`, the energy window `{E ≤ H < E + Δ}` has finite positive area.
* `isProbabilityMeasure_microcanonical_energyWindow`,
  `measurePreserving_microcanonical_energyWindow_flow`,
  `isMeasurePreservingFlow_microcanonical_energyWindow_flow`: its microcanonical measure is a
  probability measure, invariant under the flow at every time. Statement D therefore applies to
  the oscillator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics.Oscillator

/-- The energy `p²/2m + ½ m ω² q²` of the oscillator at the point `(q, p) = (v 0, v 1)` of the
phase plane. -/
def energy (m ω : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  v 1 ^ 2 / (2 * m) + m * ω ^ 2 * v 0 ^ 2 / 2

/-- The flow of the oscillator on the phase plane: the matrix `Mechanics.Oscillator.flowMatrix`
acting on `(q, p)`. -/
def flow (m ω t : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Matrix.toLin' (Mechanics.Oscillator.flowMatrix m ω t) v

/-- The energy is the Hamiltonian `Mechanics.Oscillator.hamiltonian` of one degree of freedom
with `k = m ω²`, evaluated at `q = v 0` and `p = v 1`. -/
theorem hamiltonian_apply (m ω : ℝ) (v : Fin 2 → ℝ) :
    (Mechanics.Oscillator.hamiltonian (ι := Unit) (fun _ => m) (m * ω ^ 2) :
        (Unit ⊕ Unit → ℝ) → ℝ) (Sum.elim (fun _ => v 0) (fun _ => v 1)) = energy m ω v := by
  simp [Mechanics.Oscillator.hamiltonian, SmoothAlgebra.PhaseSpace.kineticEnergy,
    SmoothAlgebra.PhaseSpace.oscillatorPotential, SmoothAlgebra.PhaseSpace.p,
    SmoothAlgebra.PhaseSpace.q, SmoothAlgebra.FreeSmoothRing.generator, energy]
  ring

/-- The flow in components: `q ↦ q cos ωt + p sin ωt/(mω)`, `p ↦ -mω q sin ωt + p cos ωt`. -/
theorem flow_apply (m ω t : ℝ) (v : Fin 2 → ℝ) :
    flow m ω t v = ![Real.cos (ω * t) * v 0 + Real.sin (ω * t) / (m * ω) * v 1,
      -(m * ω * Real.sin (ω * t)) * v 0 + Real.cos (ω * t) * v 1] := by
  ext i
  fin_cases i <;>
    simp [flow, Mechanics.Oscillator.flowMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Conservation of the energy** along the flow of the oscillator. -/
theorem energy_flow {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (t : ℝ) (v : Fin 2 → ℝ) :
    energy m ω (flow m ω t v) = energy m ω v := by
  have h := Real.cos_sq_add_sin_sq (ω * t)
  simp only [energy, flow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  linear_combination (v 1 ^ 2 + m ^ 2 * ω ^ 2 * v 0 ^ 2) * h

/-- The energy is continuous on the phase plane. -/
theorem continuous_energy (m ω : ℝ) : Continuous (energy m ω) := by
  unfold energy
  fun_prop

/-- The flow is jointly continuous in the time and the point. -/
theorem continuous_flow (m ω : ℝ) : Continuous fun p : ℝ × (Fin 2 → ℝ) => flow m ω p.1 p.2 := by
  simp only [flow_apply]
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The flow of the oscillator is a measurable measure-preserving flow of the Lebesgue measure. -/
theorem isMeasurePreservingFlow_flow {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) :
    IsMeasurePreservingFlow (flow m ω) (volume : Measure (Fin 2 → ℝ)) :=
  ⟨(continuous_flow m ω).measurable, Mechanics.Oscillator.measurePreserving_flowMatrix hm hω⟩

/-- The energy window of the oscillator has finite area. -/
theorem volume_energyWindow_lt_top {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) (E Δ : ℝ) :
    volume (energyWindow (energy m ω) E Δ) < ∞ := by
  set R := √(2 * (E + Δ) / (m * ω ^ 2)) + √(2 * m * (E + Δ))
  have hR : 0 ≤ R := by positivity
  have hsub : energyWindow (energy m ω) E Δ ⊆ Metric.closedBall 0 R := by
    intro v hv
    have hlt : energy m ω v < E + Δ := (mem_energyWindow.mp hv).2
    have hmω : 0 < m * ω ^ 2 := by positivity
    have h0 : v 0 ^ 2 ≤ 2 * (E + Δ) / (m * ω ^ 2) := by
      rw [le_div_iff₀ hmω]
      have : 0 ≤ v 1 ^ 2 / (2 * m) := by positivity
      simp only [energy] at hlt
      nlinarith
    have h1 : v 1 ^ 2 ≤ 2 * m * (E + Δ) := by
      have : 0 ≤ m * ω ^ 2 * v 0 ^ 2 / 2 := by positivity
      have h2 : v 1 ^ 2 / (2 * m) < E + Δ := by simp only [energy] at hlt; linarith
      rw [div_lt_iff₀ (by positivity)] at h2
      linarith
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    intro i
    fin_cases i
    · exact (Real.abs_le_sqrt h0).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · exact (Real.abs_le_sqrt h1).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  exact (Metric.isBounded_closedBall.subset hsub).measure_lt_top

/-- The energy window `{E ≤ H < E + Δ}` of the oscillator with `E ≥ 0` and `Δ > 0` has positive
area: it contains the nonempty open set `{E < H < E + Δ}`. -/
theorem volume_energyWindow_pos {m E Δ : ℝ} (ω : ℝ) (hm : 0 < m) (hE : 0 ≤ E) (hΔ : 0 < Δ) :
    0 < volume (energyWindow (energy m ω) E Δ) := by
  have hopen : IsOpen (energy m ω ⁻¹' Ioo E (E + Δ)) := isOpen_Ioo.preimage (continuous_energy m ω)
  have hmem : ![0, √(2 * m * (E + Δ / 2))] ∈ energy m ω ⁻¹' Ioo E (E + Δ) := by
    have hs : √(2 * m * (E + Δ / 2)) ^ 2 = 2 * m * (E + Δ / 2) := Real.sq_sqrt (by positivity)
    have he : energy m ω ![0, √(2 * m * (E + Δ / 2))] = E + Δ / 2 := by
      simp only [energy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hs]
      field_simp
      ring
    rw [mem_preimage, he]
    constructor <;> linarith
  exact (hopen.measure_pos volume ⟨_, hmem⟩).trans_le
    (measure_mono fun v hv => mem_Ico_of_Ioo hv)

/-- **The microcanonical measure of the oscillator** on an energy window with `E ≥ 0` and `Δ > 0`
is a probability measure. -/
theorem isProbabilityMeasure_microcanonical_energyWindow {m ω E Δ : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hE : 0 ≤ E) (hΔ : 0 < Δ) :
    IsProbabilityMeasure (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  isProbabilityMeasure_microcanonical (volume_energyWindow_pos ω hm hE hΔ).ne'
    (volume_energyWindow_lt_top hm hω E Δ).ne

/-- **The invariance of the microcanonical measure of the oscillator** under the flow at every
time. -/
theorem measurePreserving_microcanonical_energyWindow_flow {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (E Δ t : ℝ) :
    MeasurePreserving (flow m ω t) (microcanonical volume (energyWindow (energy m ω) E Δ))
      (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  measurePreserving_microcanonical_energyWindow
    (Mechanics.Oscillator.measurePreserving_flowMatrix hm hω t) (continuous_energy m ω).measurable
    (energy_flow hm hω t) E Δ

/-- The flow of the oscillator is a measurable measure-preserving flow of the microcanonical
measure of every energy window, so statement D applies to it. -/
theorem isMeasurePreservingFlow_microcanonical_energyWindow_flow {m ω : ℝ} (hm : m ≠ 0)
    (hω : ω ≠ 0) (E Δ : ℝ) :
    IsMeasurePreservingFlow (flow m ω) (microcanonical volume (energyWindow (energy m ω) E Δ)) :=
  isMeasurePreservingFlow_microcanonical_energyWindow (isMeasurePreservingFlow_flow hm hω)
    (continuous_energy m ω).measurable (energy_flow hm hω) E Δ

end ProjectAinos.StatisticalMechanics.Oscillator
