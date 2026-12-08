/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.SmearedField
public import ProjectAinos.SpecialRelativity.ShellMeasure
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The two-point function of the free scalar field

The tests are the complex Schwartz functions on time-first Minkowski spacetime, with the pairing
`p·x = p₀x₀ − p⃗·x⃗`. Their Fourier transform is `f̃(p) = ∫ e^{i p·x} f(x) d⁴x`
(`fourier_apply`), Mathlib's transform at the frequency `(2π)⁻¹(−p₀, p⃗)`.

For a mass `m > 0` the one-particle map `oneParticle m` restricts `f̃` to the future mass shell
`p = (E(π), π)`, `E(π) = √(m² + |π|²)`, and is a continuous linear map from the tests to
`L²(dπ/E)` (`FutureShell.measure 3 m`). The two-point function is the inner product

`W(f, g) = ⟨T f, T g⟩ = ∫ conj f̃(p) g̃(p) dπ/E` (`twoPoint_eq_integral`),

a continuous Hermitian form, conjugate-linear in `f`, that is positive: `W(f, f) ≥ 0`. For a
field `φ` on Fock space with the one-particle vectors `φ(g)Ω = T g`, `W(f, g)` is
`⟨φ(f)Ω, φ(g)Ω⟩`, and the Wightman function `⟨Ω, φ(f)φ(g)Ω⟩` is `W(f̄, g)` because
`φ(f)* = φ(f̄)`. Fock space is not constructed here.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap FourierTransform InnerProductSpace ENNReal ComplexOrder

namespace ProjectAinos.QuantumFieldTheory.FreeField

open SpecialRelativity SmoothGeometry.Minkowski

/-! ### The Fourier transform with the Minkowski pairing -/

/-- The Euclidean copy of spacetime, on which Mathlib's Fourier transform acts. -/
abbrev EuclideanSpacetime := EuclideanSpace ℝ (Fin 4)

/-- The identification of the Euclidean copy with spacetime. -/
abbrev euclidEquiv : EuclideanSpacetime ≃L[ℝ] Spacetime := EuclideanSpace.equiv (Fin 4) ℝ

/-- The sign `−1` of the time coordinate and `+1` of the space coordinates. -/
def flipSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

theorem flipSign_mul_self (i : Fin 4) : flipSign i * flipSign i = 1 := by
  unfold flipSign; split_ifs <;> norm_num

/-- The frequency `(2π)⁻¹ (−p₀, p₁, p₂, p₃)` of Mathlib's transform, at which its phase is
`e^{i p·x}`. -/
def frequencyLinear : Spacetime ≃ₗ[ℝ] EuclideanSpacetime where
  toFun p := WithLp.toLp 2 fun i => (2 * Real.pi)⁻¹ * (flipSign i * p i)
  invFun ξ := fun i => 2 * Real.pi * (flipSign i * ξ i)
  map_add' p q := by ext i; simp only [Pi.add_apply, PiLp.add_apply]; ring
  map_smul' c p := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]; ring
  left_inv p := by
    ext i
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    calc _ = (2 * Real.pi * (2 * Real.pi)⁻¹) * (flipSign i * flipSign i) * p i := by ring
      _ = p i := by rw [mul_inv_cancel₀ h2, flipSign_mul_self, one_mul, one_mul]
  right_inv ξ := by
    ext i
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    calc _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (flipSign i * flipSign i) * ξ i := by ring
      _ = ξ i := by rw [inv_mul_cancel₀ h2, flipSign_mul_self, one_mul, one_mul]

/-- `frequencyLinear` as a continuous linear equivalence. -/
def frequencyEquiv : Spacetime ≃L[ℝ] EuclideanSpacetime :=
  frequencyLinear.toContinuousLinearEquiv

theorem frequencyEquiv_apply (p : Spacetime) (i : Fin 4) :
    frequencyEquiv p i = (2 * Real.pi)⁻¹ * (flipSign i * p i) := rfl

/-- The Euclidean inner product with the frequency of `p` is the Minkowski pairing. -/
theorem inner_frequencyEquiv (x : EuclideanSpacetime) (p : Spacetime) :
    -2 * Real.pi * ⟪x, frequencyEquiv p⟫_ℝ = pair (euclidEquiv x) p := by
  rw [pair_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_four, frequencyEquiv_apply, flipSign, star_trivial,
    time_apply, EuclideanSpace.inner_eq_star_dotProduct, space_apply]
  simp [Fin.sum_univ_three]
  field_simp
  ring

/-- The Fourier transform `f̃(p) = ∫ e^{i p·x} f(x) d⁴x` of a test. -/
def fourier : Test →L[ℂ] Test :=
  compCLMOfContinuousLinearEquiv ℂ frequencyEquiv ∘L fourierTransformCLM ℂ ∘L
    compCLMOfContinuousLinearEquiv ℂ euclidEquiv

/-- **The Fourier transform with the Minkowski pairing.** -/
theorem fourier_apply (f : Test) (p : Spacetime) :
    fourier f p = ∫ x, cexp (pair x p * I) * f x := by
  simp only [fourier, ContinuousLinearMap.coe_comp, Function.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, fourierTransformCLM_apply, fourier_coe]
  rw [Real.fourier_eq']
  simp_rw [inner_frequencyEquiv, smul_eq_mul]
  exact (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurableEmbedding
    (fun x : Spacetime => cexp (pair x p * I) * f x)

/-! ### Restriction to the mass shell -/

variable (m : ℝ) [hm : Fact (0 < m)]

/-- The invariant measure `dπ/E(π)` of the future mass shell, on the space momenta. -/
abbrev shellMeasure : Measure (Fin 3 → ℝ) := FutureShell.measure 3 m

/-- The point `(E(π), π)` of the future mass shell over the space momentum `π`. -/
abbrev shellPoint (π : Fin 3 → ℝ) : Spacetime := FutureShell.point m π

omit hm in
theorem norm_le_norm_shellPoint (π : Fin 3 → ℝ) : ‖π‖ ≤ ‖shellPoint m π‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa [shellPoint, FutureShell.point] using norm_le_pi_norm (shellPoint m π) i.succ

theorem le_energy (π : Fin 3 → ℝ) : m ≤ FutureShell.energy m π := by
  rw [FutureShell.energy, Real.le_sqrt' hm.out]
  have : 0 ≤ ∑ i, π i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- The measure of the shell is at most `m⁻¹` times the Lebesgue measure. -/
theorem shellMeasure_le : shellMeasure m ≤ ENNReal.ofReal m⁻¹ • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [shellMeasure, FutureShell.measure, withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ π in s, ENNReal.ofReal (FutureShell.energy m π)⁻¹ ∂volume.restrict _
      ≤ ∫⁻ _ in s, ENNReal.ofReal m⁻¹ ∂volume.restrict (FutureShell.domain 3 m) :=
        lintegral_mono fun π => ENNReal.ofReal_le_ofReal (inv_anti₀ hm.out (le_energy m π))
    _ = ENNReal.ofReal m⁻¹ * (volume.restrict (FutureShell.domain 3 m)) s := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal m⁻¹ * volume s := by gcongr; exact Measure.restrict_le_self

/-- The weight `(1 + |π|)⁻⁴`. -/
def decay (π : Fin 3 → ℝ) : ℝ := ((1 + ‖π‖) ^ 4)⁻¹

omit hm in
theorem continuous_decay : Continuous decay := by
  unfold decay
  exact ((continuous_const.add continuous_norm).pow 4).inv₀ fun π =>
    pow_ne_zero 4 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg π)).ne'

/-- The weight is square integrable for the measure of the shell. -/
theorem memLp_decay : MemLp decay 2 (shellMeasure m) := by
  have hvol : MemLp decay 2 (volume : Measure (Fin 3 → ℝ)) := by
    refine (memLp_two_iff_integrable_sq continuous_decay.aestronglyMeasurable).2 ?_
    have h := integrable_one_add_norm (E := Fin 3 → ℝ) (μ := volume) (r := 8)
      (by simp only [Module.finrank_fin_fun]; norm_num)
    refine h.congr (Filter.Eventually.of_forall fun π => ?_)
    have hpos : 0 < 1 + ‖π‖ := by positivity
    simp only [decay, inv_pow, ← pow_mul]
    rw [Real.rpow_neg hpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hvol.of_measure_le_smul ENNReal.ofReal_ne_top (shellMeasure_le m)

omit hm in
/-- A test decays on the shell like `(1 + |π|)⁻⁴`, with a Schwartz seminorm as constant. -/
theorem norm_le_decay (Φ : Test) (π : Fin 3 → ℝ) :
    ‖Φ (shellPoint m π)‖ ≤
      2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) Φ * decay π := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (4, 0)) (k := 4) (n := 0) le_rfl
    le_rfl Φ (shellPoint m π)
  rw [norm_iteratedFDeriv_zero] at h
  have hle : (1 + ‖π‖) ^ 4 ≤ (1 + ‖shellPoint m π‖) ^ 4 := by
    gcongr; exact norm_le_norm_shellPoint m π
  rw [decay, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖Φ (shellPoint m π)‖ * (1 + ‖π‖) ^ 4
      ≤ ‖Φ (shellPoint m π)‖ * (1 + ‖shellPoint m π‖) ^ 4 := by gcongr
    _ = (1 + ‖shellPoint m π‖) ^ 4 * ‖Φ (shellPoint m π)‖ := mul_comm _ _
    _ ≤ _ := h

theorem memLp_shell (Φ : Test) : MemLp (fun π => Φ (shellPoint m π)) 2 (shellMeasure m) := by
  refine ((memLp_decay m).const_mul
    (2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) Φ)).of_le
    (Φ.continuous.comp FutureShell.continuous_point).aestronglyMeasurable
    (Filter.Eventually.of_forall fun π => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold decay; positivity)]
  exact norm_le_decay m Φ π

/-- The restriction of a test to the future mass shell, in `L²(dπ/E)`. -/
def shellRestrict : Test →L[ℂ] Lp ℂ 2 (shellMeasure m) :=
  mkCLMtoNormedSpace (fun Φ => (memLp_shell m Φ).toLp _)
    (fun Φ Ψ => MemLp.toLp_add (memLp_shell m Φ) (memLp_shell m Ψ))
    (fun c Φ => MemLp.toLp_const_smul c (memLp_shell m Φ))
    ⟨Finset.Iic (4, 0), 2 ^ 4 * (eLpNorm decay 2 (shellMeasure m)).toReal, by positivity,
      fun Φ => by
        set C := (2 : ℝ) ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) Φ
        have hC : 0 ≤ C := by positivity
        rw [Lp.norm_toLp]
        have h1 : eLpNorm (fun π => Φ (shellPoint m π)) 2 (shellMeasure m) ≤
            eLpNorm (C • decay) 2 (shellMeasure m) := by
          refine eLpNorm_mono
            (Φ.continuous.comp FutureShell.continuous_point).aestronglyMeasurable fun π => ?_
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hC (by unfold decay; positivity))]
          exact norm_le_decay m Φ π
        rw [eLpNorm_const_smul] at h1
        have hfin : eLpNorm decay 2 (shellMeasure m) ≠ ⊤ := (memLp_decay m).eLpNorm_ne_top
        calc (eLpNorm (fun π => Φ (shellPoint m π)) 2 (shellMeasure m)).toReal
            ≤ (‖C‖ₑ * eLpNorm decay 2 (shellMeasure m)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hfin) h1
          _ = C * (eLpNorm decay 2 (shellMeasure m)).toReal := by
              rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, abs_of_nonneg hC]
          _ = _ := by simp only [C]; ring⟩

theorem shellRestrict_apply (Φ : Test) :
    shellRestrict m Φ =ᵐ[shellMeasure m] fun π => Φ (shellPoint m π) :=
  (memLp_shell m Φ).coeFn_toLp

/-! ### The one-particle map and the two-point function -/

/-- The one-particle map `f ↦ f̃|_{shell}` of the free field of mass `m`. -/
def oneParticle : Test →L[ℂ] Lp ℂ 2 (shellMeasure m) := shellRestrict m ∘L fourier

theorem oneParticle_apply (f : Test) :
    oneParticle m f =ᵐ[shellMeasure m] fun π => fourier f (shellPoint m π) :=
  shellRestrict_apply m (fourier f)

/-- The two-point function `W(f, g) = ⟨T f, T g⟩` of the free field of mass `m`. -/
def twoPoint (f g : Test) : ℂ := ⟪oneParticle m f, oneParticle m g⟫_ℂ

theorem twoPoint_def (f g : Test) : twoPoint m f g = ⟪oneParticle m f, oneParticle m g⟫_ℂ := rfl

/-- **The two-point function in momentum space.** -/
theorem twoPoint_eq_integral (f g : Test) :
    twoPoint m f g =
      ∫ π, star (fourier f (shellPoint m π)) * fourier g (shellPoint m π) ∂shellMeasure m := by
  rw [twoPoint_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneParticle_apply m f, oneParticle_apply m g] with π hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]
  rfl

/-- The two-point function is jointly continuous. -/
theorem continuous_twoPoint : Continuous fun p : Test × Test => twoPoint m p.1 p.2 :=
  ((oneParticle m).continuous.comp continuous_fst).inner
    ((oneParticle m).continuous.comp continuous_snd)

theorem twoPoint_add_left (f₁ f₂ g : Test) :
    twoPoint m (f₁ + f₂) g = twoPoint m f₁ g + twoPoint m f₂ g := by
  simp [twoPoint, inner_add_left]

theorem twoPoint_add_right (f g₁ g₂ : Test) :
    twoPoint m f (g₁ + g₂) = twoPoint m f g₁ + twoPoint m f g₂ := by
  simp [twoPoint, inner_add_right]

theorem twoPoint_smul_left (c : ℂ) (f g : Test) :
    twoPoint m (c • f) g = star c * twoPoint m f g := by
  simp [twoPoint, inner_smul_left]

theorem twoPoint_smul_right (c : ℂ) (f g : Test) :
    twoPoint m f (c • g) = c * twoPoint m f g := by
  simp [twoPoint, inner_smul_right]

/-- **The two-point function is Hermitian.** -/
theorem star_twoPoint (f g : Test) : star (twoPoint m f g) = twoPoint m g f := by
  rw [twoPoint_def, twoPoint_def]
  exact inner_conj_symm _ _

theorem twoPoint_self (f : Test) : twoPoint m f f = (‖oneParticle m f‖ ^ 2 : ℝ) := by
  rw [twoPoint_def, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The two-point function is positive.** -/
theorem twoPoint_self_nonneg (f : Test) : 0 ≤ twoPoint m f f := by
  rw [twoPoint_self]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

end ProjectAinos.QuantumFieldTheory.FreeField
