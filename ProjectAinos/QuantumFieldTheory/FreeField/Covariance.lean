/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.FreeField.TwoPoint
public import ProjectAinos.SmoothGeometry.Minkowski.Matrix

/-! # Covariance, spectrum and the field equation of the two-point function

* `twoPoint_translate`, `twoPoint_lorentz`: the two-point function is invariant under the
  translations and the orthochronous Lorentz transformations of both tests, which act on the
  Fourier transform by a phase and by `f̃ ↦ f̃ ∘ L⁻¹` (`fourier_translate`, `fourier_lorentz`).
* `twoPoint_eq_zero_of_futureCausal`: the **spectral condition**. The two-point function only
  sees the Fourier transforms on the future mass shell, which lies in the forward cone.
* `twoPoint_kleinGordon_right`: the **Klein–Gordon equation**
  `W(f, (□ + m²) g) = 0` with `□ = ∂₀² − ∂₁² − ∂₂² − ∂₃²`, because the Fourier transform of
  `(□ + m²) g` is `(m² − p²) g̃` (`fourier_kleinGordon`).
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace ProjectAinos.QuantumFieldTheory.FreeField

open SpecialRelativity SmoothGeometry.Minkowski

/-! ### Translations -/

/-- The translation `f ↦ f(· − a)` of a test. -/
def translate (a : Spacetime) : Test →L[ℂ] Test := compSubConstCLM ℂ a

theorem translate_apply (a : Spacetime) (f : Test) (x : Spacetime) :
    translate a f x = f (x - a) := rfl

/-- A translation multiplies the Fourier transform by the phase `e^{i a·p}`. -/
theorem fourier_translate (a : Spacetime) (f : Test) (p : Spacetime) :
    fourier (translate a f) p = cexp (pair a p * I) * fourier f p := by
  rw [fourier_apply, fourier_apply, ← integral_const_mul,
    ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [translate_apply, add_sub_cancel_right, map_add, add_apply,
    ofReal_add, add_mul, Complex.exp_add]
  ring

theorem star_cexp_mul_cexp (θ : ℝ) : star (cexp (θ * I)) * cexp (θ * I) = 1 := by
  have h : star (cexp (θ * I)) = cexp (-(θ * I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [h, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

variable (m : ℝ) [Fact (0 < m)]

/-- **The two-point function is invariant under translations.** -/
theorem twoPoint_translate (a : Spacetime) (f g : Test) :
    twoPoint m (translate a f) (translate a g) = twoPoint m f g := by
  rw [twoPoint_eq_integral, twoPoint_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
  simp only [fourier_translate, star_mul]
  calc star (fourier f (shellPoint m π)) * star (cexp (pair a (shellPoint m π) * I)) *
        (cexp (pair a (shellPoint m π) * I) * fourier g (shellPoint m π))
      = (star (cexp (pair a (shellPoint m π) * I)) * cexp (pair a (shellPoint m π) * I)) *
          (star (fourier f (shellPoint m π)) * fourier g (shellPoint m π)) := by ring
    _ = _ := by rw [star_cexp_mul_cexp, one_mul]

/-! ### Lorentz transformations -/

/-- A Lorentz transformation preserves the volume of spacetime. -/
theorem measurePreserving_lorentz (L : LorentzGroup 3) :
    MeasurePreserving L.val (volume : Measure Spacetime) volume := by
  have hdet : LinearMap.det (L.val : Spacetime →ₗ[ℝ] Spacetime) = 1 ∨
      LinearMap.det (L.val : Spacetime →ₗ[ℝ] Spacetime) = -1 := by
    rw [← LinearMap.det_toMatrix']
    exact LorentzGroup.matrix_det_eq_one_or_neg_one L
  have hne : LinearMap.det (L.val : Spacetime →ₗ[ℝ] Spacetime) ≠ 0 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  refine ⟨(LorentzGroup.toContinuousLinearEquiv L).continuous.measurable, ?_⟩
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hne
  have habs : ENNReal.ofReal |(LinearMap.det (L.val : Spacetime →ₗ[ℝ] Spacetime))⁻¹| = 1 := by
    rcases hdet with h | h <;> rw [h] <;> norm_num
  rw [habs, one_smul] at h
  exact h

/-- The action `f ↦ f ∘ L⁻¹` of a Lorentz transformation on the tests. -/
def lorentz (L : LorentzGroup 3) : Test →L[ℂ] Test :=
  compCLMOfContinuousLinearEquiv ℂ (LorentzGroup.toContinuousLinearEquiv L⁻¹)

theorem lorentz_apply (L : LorentzGroup 3) (f : Test) (x : Spacetime) :
    lorentz L f x = f ((L⁻¹).val x) := rfl

/-- A Lorentz transformation acts on the Fourier transform by `f̃ ↦ f̃ ∘ L⁻¹`. -/
theorem fourier_lorentz (L : LorentzGroup 3) (f : Test) (p : Spacetime) :
    fourier (lorentz L f) p = fourier f ((L⁻¹).val p) := by
  rw [fourier_apply, fourier_apply]
  have h := (measurePreserving_lorentz L).integral_comp
    (LorentzGroup.toContinuousLinearEquiv L).toHomeomorph.measurableEmbedding
    (fun x => cexp (pair x p * I) * lorentz L f x)
  refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have hx : (L⁻¹).val (L.val x) = x := by
    change (L⁻¹ * L).val x = x
    rw [inv_mul_cancel]
    rfl
  have hp : pair (L.val x) p = pair x ((L⁻¹).val p) := by
    rw [← LorentzGroup.preserves_pair L⁻¹ (L.val x) p, hx]
  simp only [lorentz_apply, hx, hp]

theorem shellPoint_action (L : orthochronousLorentzGroup 3) (π : Fin 3 → ℝ) :
    L.val.val (shellPoint m π) = shellPoint m (FutureShell.action m L π) :=
  (FutureShell.point_action L (by
    rw [FutureShell.domain_eq_univ (Fact.out : 0 < m).ne']; trivial)).symm

/-- **The two-point function is invariant under the orthochronous Lorentz group.** -/
theorem twoPoint_lorentz (L : orthochronousLorentzGroup 3) (f g : Test) :
    twoPoint m (lorentz L.val f) (lorentz L.val g) = twoPoint m f g := by
  rw [twoPoint_eq_integral, twoPoint_eq_integral]
  simp only [fourier_lorentz]
  have hL : ∀ π, (L.val⁻¹).val (shellPoint m π) = shellPoint m (FutureShell.action m L⁻¹ π) :=
    fun π => shellPoint_action m L⁻¹ π
  simp only [hL]
  exact FutureShell.integral_comp_action L⁻¹
    (fun π => star (fourier f (shellPoint m π)) * fourier g (shellPoint m π))
    ((continuous_star.comp ((fourier f).continuous.comp FutureShell.continuous_point)).mul
      ((fourier g).continuous.comp FutureShell.continuous_point)).aestronglyMeasurable

/-! ### The spectral condition -/

theorem shellPoint_mem (π : Fin 3 → ℝ) : shellPoint m π ∈ FutureShell.shell 3 m :=
  FutureShell.point_mem (by rw [FutureShell.domain_eq_univ (Fact.out : 0 < m).ne']; trivial)

/-- A test whose Fourier transform vanishes on the mass shell creates no particle. -/
theorem oneParticle_eq_zero {g : Test} (hg : ∀ p ∈ FutureShell.shell 3 m, fourier g p = 0) :
    oneParticle m g = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [oneParticle_apply m g] with π hπ
  rw [hπ, hg _ (shellPoint_mem m π)]
  rfl

/-- **The spectral condition.** The two-point function vanishes when the Fourier transform of
the second test vanishes on the forward cone. -/
theorem twoPoint_eq_zero_of_futureCausal {g : Test} (hg : ∀ p, FutureCausal p → fourier g p = 0)
    (f : Test) : twoPoint m f g = 0 := by
  rw [twoPoint_def, oneParticle_eq_zero m fun p hp => hg p (FutureShell.futureCausal_of_mem hp),
    inner_zero_right]

theorem twoPoint_eq_zero_of_futureCausal_left {f : Test}
    (hf : ∀ p, FutureCausal p → fourier f p = 0) (g : Test) : twoPoint m f g = 0 := by
  rw [twoPoint_def, oneParticle_eq_zero m fun p hp => hf p (FutureShell.futureCausal_of_mem hp),
    inner_zero_left]

/-! ### The Klein–Gordon equation -/

/-- The unit vector of the coordinate `μ`. -/
def unitVector (μ : Fin 4) : Spacetime := Pi.single μ 1

/-- A derivative multiplies the Fourier transform by `−i v·p`. -/
theorem fourier_lineDeriv (v : Spacetime) (f : Test) (p : Spacetime) :
    fourier (∂_{v} f) p = -(pair v p * I) * fourier f p := by
  have hcomp : compCLMOfContinuousLinearEquiv ℂ euclidEquiv (∂_{v} f) =
      ∂_{euclidEquiv.symm v} (compCLMOfContinuousLinearEquiv ℂ euclidEquiv f) := by
    rw [lineDerivOp_compCLMOfContinuousLinearEquiv, ContinuousLinearEquiv.apply_symm_apply]
  have hinner : ⟪frequencyEquiv p, euclidEquiv.symm v⟫_ℝ = -(2 * Real.pi)⁻¹ * pair v p := by
    rw [real_inner_comm]
    have h := inner_frequencyEquiv (euclidEquiv.symm v) p
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    field_simp
    linarith
  have htg : (fun x : EuclideanSpacetime => ⟪x, euclidEquiv.symm v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (euclidEquiv.symm v)).hasTemperateGrowth
  simp only [fourier, ContinuousLinearMap.coe_comp, Function.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, fourierTransformCLM_apply]
  rw [hcomp, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply htg,
    hinner]
  simp only [smul_eq_mul, real_smul]
  push_cast
  field_simp

theorem pair_unitVector_zero (p : Spacetime) : pair (unitVector 0) p = p 0 := by
  simp [pair_apply, unitVector, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem pair_unitVector_succ (i : Fin 3) (p : Spacetime) :
    pair (unitVector i.succ) p = -p i.succ := by
  simp [pair_apply, unitVector, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.single_apply]

/-- The Klein–Gordon operator `□ + m²`, with `□ = ∂₀² − ∂₁² − ∂₂² − ∂₃²`. -/
def kleinGordon (g : Test) : Test :=
  ∂_{unitVector 0} (∂_{unitVector 0} g) -
    ∑ i : Fin 3, ∂_{unitVector i.succ} (∂_{unitVector i.succ} g) + ((m ^ 2 : ℝ) : ℂ) • g

omit [Fact (0 < m)] in
/-- The Fourier transform of `(□ + m²) g` is `(m² − p²) g̃`. -/
theorem fourier_kleinGordon (g : Test) (p : Spacetime) :
    fourier (kleinGordon m g) p = ((m ^ 2 - pair p p : ℝ) : ℂ) * fourier g p := by
  simp only [kleinGordon, map_add, map_sub, map_sum, map_smul, add_apply,
    sub_apply, sum_apply, smul_apply, fourier_lineDeriv,
    pair_unitVector_zero, pair_unitVector_succ, smul_eq_mul]
  rw [pair_apply]
  simp only [time_apply, space_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, star_trivial]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

/-- **A solution of the Klein–Gordon equation creates no particle.** -/
theorem oneParticle_kleinGordon (g : Test) : oneParticle m (kleinGordon m g) = 0 := by
  refine oneParticle_eq_zero m fun p hp => ?_
  rw [fourier_kleinGordon]
  have h : pair p p = m ^ 2 := hp.1
  rw [h, sub_self, ofReal_zero, zero_mul]

/-- **The Klein–Gordon equation** in the second test. -/
theorem twoPoint_kleinGordon_right (f g : Test) : twoPoint m f (kleinGordon m g) = 0 := by
  rw [twoPoint_def, oneParticle_kleinGordon, inner_zero_right]

/-- **The Klein–Gordon equation** in the first test. -/
theorem twoPoint_kleinGordon_left (f g : Test) : twoPoint m (kleinGordon m f) g = 0 := by
  rw [twoPoint_def, oneParticle_kleinGordon, inner_zero_left]

end ProjectAinos.QuantumFieldTheory.FreeField
