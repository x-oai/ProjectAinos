/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.StatisticalMechanics.BoltzmannEntropy
public import ProjectAinos.StatisticalMechanics.GibbsEntropy
public import ProjectAinos.StatisticalMechanics.Residence
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases

/-!
# Counterexamples: nonergodicity, recurrence, time reversal, Gibbs versus Boltzmann

Topic 6.4 of the research plan (issue #55, section 5). Finite models with the counting measure
show what does not follow from the invariance of the phase volume.

* `boltzmannEntropyAt_reversal`: **Loschmidt's reversal**. A time reversal `R` that preserves the
  macrostate and reverses the dynamics, `Φ (R (Φ x)) = R x`, turns every step along which the
  Boltzmann entropy increases into a step along which it decreases.
* **A nonergodic model** (`Examples.frozen_*`): the identity flow on `Fin n` with the uniform
  measure, the microcanonical measure of the counting measure. The equilibrium region `{0}ᶜ` has
  measure `1 - 1/n`, and statement D applies, but the state `0` never enters it: dominance of the
  equilibrium volume does not imply relaxation from every initial state.
* **A reversible, recurrent model** (`Examples.rotation`, `Examples.reflection`,
  `Examples.macrostate`): the rotation `x ↦ x + 1` of `Fin 3` preserves the counting measure,
  returns every point after three steps, and is conjugated to its inverse by the reflection
  `x ↦ -x`, which preserves the macrostate. The macroregions `{0}` and `{1, 2}` have different
  volumes, and the Boltzmann entropy of the trajectory of `2` decreases at the first step, so it
  is not monotone along trajectories.
* **Gibbs versus Boltzmann** (`Examples.pointDensity`,
  `Examples.gibbsEntropy_const_and_boltzmannEntropyAt_lt`): the distribution concentrated at `2`,
  transported by the rotation, keeps its Gibbs entropy at every step, while the Boltzmann entropy
  of the trajectory that carries it decreases.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProjectAinos.StatisticalMechanics

section Reversal

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω]

/-- **Loschmidt's reversal**: if a time reversal `R` preserves the macrostate and reverses the
dynamics, `Φ (R (Φ x)) = R x`, then every step `x ↦ Φ x` along which the Boltzmann entropy
increases gives the step `R (Φ x) ↦ R x` along which it decreases. An increase of the Boltzmann
entropy along every trajectory is therefore not a consequence of reversible microscopic
dynamics. -/
theorem boltzmannEntropyAt_reversal {k v₀ : ℝ} {μ : Measure Ω} {M : Ω → 𝓜} {Φ R : Ω → Ω}
    (hM : ∀ x, M (R x) = M x) (hrev : ∀ x, Φ (R (Φ x)) = R x) {x : Ω}
    (h : boltzmannEntropyAt k v₀ μ M x < boltzmannEntropyAt k v₀ μ M (Φ x)) :
    boltzmannEntropyAt k v₀ μ M (Φ (R (Φ x))) < boltzmannEntropyAt k v₀ μ M (R (Φ x)) := by
  simpa only [boltzmannEntropyAt, hrev, hM] using h

end Reversal

namespace Examples

/-- A bijection of a finite type preserves the counting measure. -/
private theorem measurePreserving_count {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ᵐ α) :
    MeasurePreserving e (Measure.count : Measure α) Measure.count := by
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [e.map_apply, ← e.image_symm, Measure.count_injective_image e.symm.injective]

/-! ### A nonergodic model -/

section Frozen

variable (n : ℕ) [NeZero n]

/-- In the uniform measure on `Fin n`, the nonequilibrium state `0` has measure `1/n`. -/
theorem frozen_measureReal_nonequilibrium :
    (microcanonical Measure.count univ).real ({0} : Set (Fin n)) = 1 / n := by
  have h : microcanonical Measure.count univ = ProbabilityTheory.uniformOn (univ : Set (Fin n)) :=
    rfl
  rw [measureReal_def, h, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

/-- **Dominance of the equilibrium region**: in the uniform measure on `Fin n`, the equilibrium
region `{0}ᶜ` has measure `1 - 1/n`. -/
theorem frozen_measureReal_equilibrium :
    (microcanonical Measure.count univ).real ({0}ᶜ : Set (Fin n)) = 1 - 1 / n := by
  have : IsProbabilityMeasure (microcanonical (Measure.count : Measure (Fin n)) univ) :=
    isProbabilityMeasure_microcanonical (by simp [NeZero.ne n]) (by simp)
  rw [measureReal_compl (measurableSet_singleton 0), probReal_univ,
    frozen_measureReal_nonequilibrium]

/-- **Statement D in the nonergodic model**: under the identity flow, the mean residence fraction
in the nonequilibrium state `0` is `1/n`. -/
theorem frozen_integral_residenceFraction {T : ℝ} (hT : 0 < T) :
    ∫ x, residenceFraction (fun _ => id) ({0} : Set (Fin n)) T x ∂microcanonical Measure.count univ
      = 1 / n := by
  rw [integral_residenceFraction (isMeasurePreservingFlow_id _) (measurableSet_singleton 0) hT,
    frozen_measureReal_nonequilibrium]

/-- **No relaxation from the nonequilibrium state**: the state `0` is fixed by the identity flow
and never enters the equilibrium region `{0}ᶜ`, so its residence fraction in `{0}` up to every
time `T > 0` is `1`, although the mean residence fraction is `1/n`. -/
theorem frozen_residenceFraction_zero {T : ℝ} (hT : 0 < T) :
    residenceFraction (fun _ => id) ({0} : Set (Fin n)) T 0 = 1 := by
  simp only [residenceFraction, id, mem_singleton_iff, indicator_of_mem, Pi.one_apply]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hT.ne']

end Frozen

/-! ### A reversible, recurrent model -/

/-- The rotation `x ↦ x + 1` of `Fin 3`. -/
def rotation : Fin 3 ≃ᵐ Fin 3 where
  toEquiv := finRotate 3
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- The reflection `x ↦ -x` of `Fin 3`, the time reversal of `rotation`. -/
def reflection : Fin 3 ≃ᵐ Fin 3 where
  toEquiv := Equiv.neg (Fin 3)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

/-- The macrostate of the rotation model: `true` on the macroregion `{0}`, `false` on the
macroregion `{1, 2}`. -/
def macrostate (x : Fin 3) : Bool :=
  decide (x = 0)

/-- The rotation adds `1`. -/
theorem rotation_apply (x : Fin 3) : rotation x = x + 1 := by
  fin_cases x <;> rfl

/-- The reflection is the negation. -/
theorem reflection_apply (x : Fin 3) : reflection x = -x :=
  rfl

/-- The rotation preserves the counting measure. -/
theorem measurePreserving_rotation :
    MeasurePreserving rotation (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_count rotation

/-- The inverse rotation, the time-reversed dynamics, also preserves the counting measure. -/
theorem measurePreserving_rotation_symm :
    MeasurePreserving rotation.symm (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_count rotation.symm

/-- The reflection preserves the counting measure. -/
theorem measurePreserving_reflection :
    MeasurePreserving reflection (Measure.count : Measure (Fin 3)) Measure.count :=
  measurePreserving_count reflection

/-- **Recurrence**: every trajectory of the rotation returns after three steps. -/
theorem rotation_iterate_three : (⇑rotation)^[3] = id := by
  funext x
  fin_cases x <;> rfl

/-- **Time reversal**: the reflection conjugates the rotation to its inverse. -/
theorem reflection_rotation_reflection (x : Fin 3) :
    reflection (rotation (reflection x)) = rotation.symm x := by
  fin_cases x <;> rfl

/-- The reflection preserves the macrostate. -/
theorem macrostate_reflection (x : Fin 3) : macrostate (reflection x) = macrostate x := by
  fin_cases x <;> rfl

/-- The Boltzmann entropy of the state `0`, whose macroregion `{0}` has one point. -/
theorem boltzmannEntropyAt_zero (k v₀ : ℝ) :
    boltzmannEntropyAt k v₀ Measure.count macrostate 0 = k * Real.log (1 / v₀) := by
  have h : macroregion macrostate (macrostate 0) = {0} := by
    ext x
    simp [macroregion, macrostate]
  rw [boltzmannEntropyAt, boltzmannEntropy, h, count_real_singleton]

/-- The Boltzmann entropy of a state `x ≠ 0`, whose macroregion `{1, 2}` has two points. -/
theorem boltzmannEntropyAt_of_ne_zero (k v₀ : ℝ) {x : Fin 3} (hx : x ≠ 0) :
    boltzmannEntropyAt k v₀ Measure.count macrostate x = k * Real.log (2 / v₀) := by
  have h : macroregion macrostate (macrostate x) = {1, 2} := by
    ext y
    fin_cases x <;> fin_cases y <;> simp_all [macroregion, macrostate]
  rw [boltzmannEntropyAt, boltzmannEntropy, h, measureReal_def,
    Measure.count_apply_finite _ (toFinite _)]
  norm_num

/-- The Boltzmann entropy increases along the step `0 ↦ 1` of the rotation. -/
theorem boltzmannEntropyAt_lt_rotation {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    boltzmannEntropyAt k v₀ Measure.count macrostate 0 <
      boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 0) := by
  rw [boltzmannEntropyAt_zero, boltzmannEntropyAt_of_ne_zero k v₀ (by decide)]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) hk
  exact div_lt_div_of_pos_right (by norm_num) hv₀

/-- **The Boltzmann entropy decreases** along the step `2 ↦ 0` of the rotation: by
`boltzmannEntropyAt_reversal`, this is the reflection of the increasing step `0 ↦ 1`. -/
theorem boltzmannEntropyAt_rotation_lt {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 2) <
      boltzmannEntropyAt k v₀ Measure.count macrostate 2 := by
  have h := boltzmannEntropyAt_reversal (Φ := rotation) (R := reflection) macrostate_reflection
    (fun x => by fin_cases x <;> rfl) (boltzmannEntropyAt_lt_rotation hk hv₀)
  have h2 : reflection (rotation 0) = 2 := rfl
  rwa [h2] at h

/-- **The Boltzmann entropy is not monotone** along the trajectory of `2`, which returns to `2`
after three steps. -/
theorem not_monotone_boltzmannEntropyAt_iterate {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    ¬Monotone fun n : ℕ => boltzmannEntropyAt k v₀ Measure.count macrostate ((⇑rotation)^[n] 2) :=
  fun h => (h (Nat.zero_le 1)).not_gt (boltzmannEntropyAt_rotation_lt hk hv₀)

/-! ### Gibbs versus Boltzmann -/

/-- The density, with respect to the counting measure, of the distribution concentrated at `a`. -/
def pointDensity (a x : Fin 3) : ℝ :=
  if x = a then 1 else 0

/-- The Gibbs entropy of a distribution concentrated at one point is `-k log v₀`. -/
theorem gibbsEntropy_pointDensity (k v₀ : ℝ) (a : Fin 3) :
    gibbsEntropy k v₀ Measure.count (pointDensity a) = -k * Real.log v₀ := by
  simp [gibbsEntropy, pointDensity, integral_count, ite_mul, Finset.sum_ite_eq']

/-- The rotation carries the distribution concentrated at `a` to the distribution concentrated at
`rotation a`: the transported density is `pointDensity a ∘ rotation⁻¹`. -/
theorem map_withDensity_pointDensity (a : Fin 3) :
    (Measure.count.withDensity fun x => ENNReal.ofReal (pointDensity a x)).map rotation =
      Measure.count.withDensity fun x => ENNReal.ofReal (pointDensity (rotation a) x) := by
  rw [map_withDensity_comp_symm measurePreserving_rotation]
  congr 1
  funext x
  simp only [pointDensity, rotation.symm_apply_eq]

/-- **Gibbs versus Boltzmann**: the distribution concentrated at `2`, transported by `n` steps of
the rotation, has the Gibbs entropy of the initial distribution at every step, while the Boltzmann
entropy of the trajectory of `2`, which carries the distribution, decreases at the first step. The
fine-grained Gibbs entropy is a functional of the distribution; the Boltzmann entropy is a function
of the individual state. -/
theorem gibbsEntropy_const_and_boltzmannEntropyAt_lt {k v₀ : ℝ} (hk : 0 < k) (hv₀ : 0 < v₀) :
    (∀ n : ℕ, gibbsEntropy k v₀ Measure.count (fun x => pointDensity 2 ((⇑rotation.symm)^[n] x)) =
      gibbsEntropy k v₀ Measure.count (pointDensity 2)) ∧
      boltzmannEntropyAt k v₀ Measure.count macrostate (rotation 2) <
        boltzmannEntropyAt k v₀ Measure.count macrostate 2 :=
  ⟨gibbsEntropy_comp_symm_iterate measurePreserving_rotation k v₀ (pointDensity 2),
    boltzmannEntropyAt_rotation_lt hk hv₀⟩

end Examples

end ProjectAinos.StatisticalMechanics
