/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Gibbs entropy and its invariance

Topic 6.2 of the research plan (issue #55, statement F). A probability distribution with density
`ρ` with respect to the phase volume `λ` has the fine-grained Gibbs entropy
`S_G(ρ; v₀) = -k ∫ ρ log(ρ v₀) dλ`, with a constant `k` and a reference volume `v₀ > 0`: the
density `ρ` carries the units of an inverse volume, and `ρ v₀` is dimensionless. Densities are
real valued; the distribution of a density `ρ ≥ 0` is `λ.withDensity (ofReal ∘ ρ)`.

* `gibbsEntropy`: the definition. Mathlib's `Real.log 0 = 0` gives the convention `0 log 0 = 0`.
  The Bochner integral is `0` when the integrand is not integrable, so a theorem that needs the
  entropy to be finite carries an `Integrable` hypothesis.
* `map_withDensity_comp_symm`: a measure-preserving `MeasurableEquiv` `Φ` of `λ` transports the
  distribution of `ρ₀` to the distribution of `ρ_t = ρ₀ ∘ Φ⁻¹`.
* `gibbsEntropy_comp_symm`, `gibbsEntropy_comp_symm_iterate`: **the invariance of the Gibbs
  entropy**, `S_G(ρ₀ ∘ Φ⁻¹) = S_G(ρ₀)`, and along the iterates `ρ₀ ∘ Φ⁻ⁿ`. No integrability
  hypothesis is needed: both integrands are transported together.
* `gibbsEntropy_reference`: **the change of reference volume**. For a density with
  `∫ ρ dλ = 1` and integrable `ρ log(ρ v₀)`,
  `S_G(ρ; v₁) = S_G(ρ; v₀) - k log(v₁/v₀)`. The change of `v₀` shifts the entropy by a constant;
  it is a normalization, not entropy production.

The Gibbs entropy is a functional of a distribution and is constant along the Hamiltonian
evolution, whereas the Boltzmann entropy `boltzmannEntropyAt` of an individual trajectory can
change; `ProjectAinos.StatisticalMechanics.Examples` has a model where both happen.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The fine-grained Gibbs entropy** `S_G(ρ; v₀) = -k ∫ ρ log(ρ v₀) dμ` of a density `ρ` with
respect to the phase volume `μ`, with the constant `k` and the reference volume `v₀`. The
convention `0 log 0 = 0` is Mathlib's `Real.log 0 = 0`; the integral is `0` when the integrand is
not integrable. -/
def gibbsEntropy (k v₀ : ℝ) (μ : Measure Ω) (ρ : Ω → ℝ) : ℝ :=
  -k * ∫ x, ρ x * Real.log (ρ x * v₀) ∂μ

/-- **Transport of a density**: a measure-preserving `MeasurableEquiv` `Φ` of `μ` carries the
distribution with density `ρ₀` to the distribution with density `ρ₀ ∘ Φ⁻¹`. -/
theorem map_withDensity_comp_symm {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω} (hΦ : MeasurePreserving Φ μ μ)
    (ρ : Ω → ℝ) :
    (μ.withDensity fun x => ENNReal.ofReal (ρ x)).map Φ =
      μ.withDensity fun x => ENNReal.ofReal (ρ (Φ.symm x)) := by
  ext s hs
  rw [Measure.map_apply Φ.measurable hs, withDensity_apply _ (Φ.measurable hs),
    withDensity_apply _ hs,
    ← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding
      (fun x => ENNReal.ofReal (ρ (Φ.symm x))) s]
  simp only [MeasurableEquiv.symm_apply_apply]

/-- **The invariance of the Gibbs entropy**: transport by a measure-preserving `MeasurableEquiv`
`Φ` of `μ`, `ρ_t = ρ₀ ∘ Φ⁻¹`, does not change the Gibbs entropy. -/
theorem gibbsEntropy_comp_symm {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω} (hΦ : MeasurePreserving Φ μ μ)
    (k v₀ : ℝ) (ρ : Ω → ℝ) :
    gibbsEntropy k v₀ μ (fun x => ρ (Φ.symm x)) = gibbsEntropy k v₀ μ ρ := by
  simp only [gibbsEntropy]
  rw [(hΦ.symm Φ).integral_comp' fun y => ρ y * Real.log (ρ y * v₀)]

/-- **The invariance of the Gibbs entropy along the iterates**: the density `ρ ∘ Φ⁻ⁿ` transported
by `n` steps of a measure-preserving `MeasurableEquiv` `Φ` of `μ` has the Gibbs entropy of `ρ`. -/
theorem gibbsEntropy_comp_symm_iterate {μ : Measure Ω} {Φ : Ω ≃ᵐ Ω}
    (hΦ : MeasurePreserving Φ μ μ) (k v₀ : ℝ) (ρ : Ω → ℝ) (n : ℕ) :
    gibbsEntropy k v₀ μ (fun x => ρ ((⇑Φ.symm)^[n] x)) = gibbsEntropy k v₀ μ ρ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact (gibbsEntropy_comp_symm hΦ k v₀ fun y => ρ ((⇑Φ.symm)^[n] y)).trans ih

/-- **The change of reference volume** shifts the Gibbs entropy of a normalized density by
`-k log(v₁/v₀)`: `S_G(ρ; v₁) = S_G(ρ; v₀) - k log(v₁/v₀)`. The normalization `∫ ρ dμ = 1`
already makes `ρ` integrable; the integrability of `ρ log(ρ v₀)` makes the entropy finite. -/
theorem gibbsEntropy_reference {μ : Measure Ω} {ρ : Ω → ℝ} (k : ℝ) {v₀ v₁ : ℝ} (hv₀ : v₀ ≠ 0)
    (hv₁ : v₁ ≠ 0) (hρ : ∫ x, ρ x ∂μ = 1)
    (hint : Integrable (fun x => ρ x * Real.log (ρ x * v₀)) μ) :
    gibbsEntropy k v₁ μ ρ = gibbsEntropy k v₀ μ ρ - k * Real.log (v₁ / v₀) := by
  have hρi : Integrable ρ μ := Integrable.of_integral_ne_zero (by rw [hρ]; exact one_ne_zero)
  have hpt (x : Ω) : ρ x * Real.log (ρ x * v₁) =
      ρ x * Real.log (ρ x * v₀) + ρ x * Real.log (v₁ / v₀) := by
    rcases eq_or_ne (ρ x) 0 with h | h
    · simp [h]
    · have he : ρ x * v₁ = ρ x * v₀ * (v₁ / v₀) := by field_simp
      rw [he, Real.log_mul (mul_ne_zero h hv₀) (div_ne_zero hv₁ hv₀), mul_add]
  simp only [gibbsEntropy, hpt]
  rw [integral_add hint (hρi.mul_const _), integral_mul_const, hρ]
  ring

end ProjectAinos.StatisticalMechanics
