/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.FreeField.Locality
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Liouville

/-!
# Complex boosts and locality in opposite wedges

Real tests `f`, `g` supported in the closed wedges `|x₀| ≤ x₁` and `|x₀| ≤ −x₁` commute:
`W(f, g) = W(g, f)` (`twoPoint_comm_of_wedge`). The proof continues the two-point function
analytically in a complex boost along the first space axis, as Bisognano and Wichmann do, and
needs neither the Paley–Wiener–Schwartz theorem nor the finite propagation speed of the
Klein–Gordon equation.

* `boostForm θ p x = x·Λ(θ)p`: the pairing of a point with a momentum boosted by the complex
  rapidity `θ`. Its imaginary part is nonnegative for `x` in the left wedge, `p` in the closed
  future cone and `0 ≤ Im θ ≤ π` (`boostForm_im_nonneg`).
* `boostTransform h θ p = ∫ e^{i x·Λ(θ)p} h(x) d⁴x`, the Fourier transform at `θ = 0`
  (`boostTransform_zero`). Two integrations by parts give the uniform decay
  `(1 + ‖p‖)² ‖boostTransform h θ p‖ ≤ decayConst h` for `|Re θ| ≤ 1`
  (`boostTransform_decay`). The transform is holomorphic on the open box
  `(−1, 1) × i(0, π)` and continuous on its closure (`differentiableOn_boostTransform`,
  `continuousOn_boostTransform`).
* `wedgeFunction m f g θ = ∫ f̂_θ ĝ_θ dπ/E` over the mass shell, for tests in the left wedge.
  It is holomorphic on the box (`differentiableAt_wedgeFunction`, with Cauchy estimates for the
  dominating bound of the derivative) and invariant under real shifts of `θ`, which are real
  boosts of the shell (`wedgeFunction_add_ofReal`). Hence its derivative vanishes, and it takes
  the same value at `0` and `iπ` (`wedgeFunction_zero_eq_pi_I`).
* After the point reflection `x ↦ −x` of `f`, the value at `0` is `W(f, g)`
  (`wedgeFunction_zero`). The boost by `iπ` is the reflection `(p₀, p₁, p₂, p₃) ↦
  (−p₀, −p₁, p₂, p₃)`; with the half-turn about the first axis it becomes `p ↦ −p`, so the
  value at `iπ` is `W(g, f)` for real `g` (`wedgeFunction_pi_I`).

`SpacelikeLocality` reduces spacelike separated supports to this case.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap LineDeriv

namespace ProjectAinos.QuantumFieldTheory.FreeField

open SpecialRelativity SmoothGeometry.Minkowski

/-- The Minkowski pairing in coordinates. -/
theorem pair_coord (x p : Spacetime) :
    pair x p = x 0 * p 0 - x 1 * p 1 - x 2 * p 2 - x 3 * p 3 := by
  rw [pair_apply]
  simp only [time_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, space_apply, star_trivial]
  simp
  ring

/-- The pairing `x·Λ(θ)p` of a point with a momentum boosted along the first space axis by the
complex rapidity `θ`, as a real-linear function of the point. -/
def boostForm (θ : ℂ) (p : Spacetime) : Spacetime →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj 0 : Spacetime →L[ℝ] ℝ).smulRight
      (cosh θ * p 0 + sinh θ * p 1) +
    (ContinuousLinearMap.proj 1 : Spacetime →L[ℝ] ℝ).smulRight
      (-(sinh θ * p 0 + cosh θ * p 1)) +
    (ContinuousLinearMap.proj 2 : Spacetime →L[ℝ] ℝ).smulRight (-(p 2 : ℂ)) +
    (ContinuousLinearMap.proj 3 : Spacetime →L[ℝ] ℝ).smulRight (-(p 3 : ℂ))

theorem boostForm_apply (θ : ℂ) (p x : Spacetime) :
    boostForm θ p x = (x 0 * p 0 - x 1 * p 1 : ℝ) * cosh θ +
      (x 0 * p 1 - x 1 * p 0 : ℝ) * sinh θ - (x 2 * p 2 + x 3 * p 3 : ℝ) := by
  simp only [boostForm, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Complex.real_smul]
  push_cast
  ring

theorem boostForm_zero (p x : Spacetime) : boostForm 0 p x = pair x p := by
  rw [boostForm_apply, pair_coord, Complex.cosh_zero, Complex.sinh_zero]
  push_cast
  ring

/-! ### The wedges and the strip -/

/-- The closed left wedge `|x₀| ≤ −x₁`. -/
def leftWedge : Set Spacetime := {x | |x 0| ≤ -x 1}

/-- The closed right wedge `|x₀| ≤ x₁`. -/
def rightWedge : Set Spacetime := {x | |x 0| ≤ x 1}

theorem isClosed_leftWedge : IsClosed leftWedge :=
  isClosed_le (continuous_apply 0).abs (continuous_apply 1).neg

theorem isClosed_rightWedge : IsClosed rightWedge :=
  isClosed_le (continuous_apply 0).abs (continuous_apply 1)

theorem cosh_eq_re_im (θ : ℂ) :
    cosh θ = (Real.cosh θ.re * Real.cos θ.im : ℝ) + (Real.sinh θ.re * Real.sin θ.im : ℝ) * I := by
  conv_lhs => rw [← Complex.re_add_im θ]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem sinh_eq_re_im (θ : ℂ) :
    sinh θ = (Real.sinh θ.re * Real.cos θ.im : ℝ) + (Real.cosh θ.re * Real.sin θ.im : ℝ) * I := by
  conv_lhs => rw [← Complex.re_add_im θ]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem boostForm_im (θ : ℂ) (p x : Spacetime) :
    (boostForm θ p x).im = Real.sin θ.im *
      (x 0 * (Real.sinh θ.re * p 0 + Real.cosh θ.re * p 1) -
        x 1 * (Real.cosh θ.re * p 0 + Real.sinh θ.re * p 1)) := by
  rw [boostForm_apply, cosh_eq_re_im, sinh_eq_re_im]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]
  ring

/-- A boost of a momentum in the closed forward cone of the first two coordinates stays there. -/
theorem abs_boost_le {p : Spacetime} (hp : |p 1| ≤ p 0) (s : ℝ) :
    |Real.sinh s * p 0 + Real.cosh s * p 1| ≤ Real.cosh s * p 0 + Real.sinh s * p 1 := by
  have h1 : 0 ≤ Real.exp s * (p 0 + p 1) :=
    mul_nonneg (Real.exp_pos s).le (by linarith [neg_abs_le (p 1)])
  have h2 : 0 ≤ Real.exp (-s) * (p 0 - p 1) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [le_abs_self (p 1)])
  rw [← Real.cosh_add_sinh] at h1
  rw [← Real.cosh_sub_sinh] at h2
  rw [abs_le]
  constructor <;> nlinarith

/-- **The phase is damped in the left wedge**: for `0 ≤ Im θ ≤ π` and a momentum in the closed
forward cone of the first two coordinates, `Im (x·Λ(θ)p) ≥ 0` on the left wedge. -/
theorem boostForm_im_nonneg {θ : ℂ} (hθ : 0 ≤ θ.im ∧ θ.im ≤ Real.pi) {p : Spacetime}
    (hp : |p 1| ≤ p 0) {x : Spacetime} (hx : x ∈ leftWedge) : 0 ≤ (boostForm θ p x).im := by
  rw [boostForm_im]
  refine mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) ?_
  have hq := abs_boost_le hp θ.re
  set q₀ := Real.cosh θ.re * p 0 + Real.sinh θ.re * p 1
  set q₁ := Real.sinh θ.re * p 0 + Real.cosh θ.re * p 1
  have hx' : |x 0| ≤ -x 1 := hx
  have h1 : 0 ≤ (-x 1 - |x 0|) * q₀ := mul_nonneg (by linarith) ((abs_nonneg _).trans hq)
  have h2 : 0 ≤ |x 0| * (q₀ - |q₁|) := mul_nonneg (abs_nonneg _) (by linarith)
  have h3 : 0 ≤ |x 0| * |q₁| + x 0 * q₁ := by
    rw [← abs_mul]; linarith [neg_abs_le (x 0 * q₁)]
  nlinarith

theorem abs_one_le_of_futureCausal {p : Spacetime} (hp : FutureCausal p) : |p 1| ≤ p 0 := by
  have h := PiLp.norm_apply_le (space p) 0
  rw [Real.norm_eq_abs] at h
  exact h.trans hp

/-! ### Bounds on the hyperbolic functions -/

theorem norm_cosh_le {θ : ℂ} (hθ : |θ.re| ≤ 1) : ‖cosh θ‖ ≤ 3 := by
  have h2 : ‖2 * cosh θ‖ ≤ ‖cexp θ‖ + ‖cexp (-θ)‖ := by rw [Complex.two_cosh]; exact norm_add_le _ _
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h2
  have he1 : Real.exp θ.re ≤ Real.exp 1 := Real.exp_le_exp.2 (le_of_abs_le hθ)
  have he2 : Real.exp (-θ.re) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [neg_abs_le θ.re])
  have h3 := Real.exp_one_lt_three
  norm_num at h2
  linarith

theorem norm_sinh_le {θ : ℂ} (hθ : |θ.re| ≤ 1) : ‖sinh θ‖ ≤ 3 := by
  have h2 : ‖2 * sinh θ‖ ≤ ‖cexp θ‖ + ‖cexp (-θ)‖ := by rw [Complex.two_sinh]; exact norm_sub_le _ _
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h2
  have he1 : Real.exp θ.re ≤ Real.exp 1 := Real.exp_le_exp.2 (le_of_abs_le hθ)
  have he2 : Real.exp (-θ.re) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [neg_abs_le θ.re])
  have h3 := Real.exp_one_lt_three
  norm_num at h2
  linarith

/-! ### The coefficients of the boosted pairing -/

theorem boostForm_unitVector_zero (θ : ℂ) (p : Spacetime) :
    boostForm θ p (unitVector 0) = cosh θ * p 0 + sinh θ * p 1 := by
  rw [boostForm_apply]; simp [unitVector]; ring

theorem boostForm_unitVector_one (θ : ℂ) (p : Spacetime) :
    boostForm θ p (unitVector 1) = -(sinh θ * p 0 + cosh θ * p 1) := by
  rw [boostForm_apply]; simp [unitVector]; ring

theorem boostForm_unitVector_two (θ : ℂ) (p : Spacetime) :
    boostForm θ p (unitVector 2) = -(p 2 : ℂ) := by
  rw [boostForm_apply]; simp [unitVector]

theorem boostForm_unitVector_three (θ : ℂ) (p : Spacetime) :
    boostForm θ p (unitVector 3) = -(p 3 : ℂ) := by
  rw [boostForm_apply]; simp [unitVector]

/-- The momentum is bounded by the coefficients of the boosted pairing. -/
theorem norm_sq_le_sum_boostForm {θ : ℂ} (hθ : |θ.re| ≤ 1) (p : Spacetime) :
    ‖p‖ ^ 2 ≤ 18 * ∑ j : Fin 4, ‖boostForm θ p (unitVector j)‖ ^ 2 := by
  set c := fun j : Fin 4 => ‖boostForm θ p (unitVector j)‖
  have hS : ∑ j : Fin 4, c j ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := Fin.sum_univ_four _
  have hc := Complex.cosh_sq_sub_sinh_sq θ
  have hch := norm_cosh_le hθ
  have hsh := norm_sinh_le hθ
  have h0 : ((p 0 : ℝ) : ℂ) = cosh θ * boostForm θ p (unitVector 0) +
      sinh θ * boostForm θ p (unitVector 1) := by
    rw [boostForm_unitVector_zero, boostForm_unitVector_one]
    linear_combination (↑(p 0) : ℂ) * hc.symm
  have h1 : ((p 1 : ℝ) : ℂ) = -(sinh θ * boostForm θ p (unitVector 0) +
      cosh θ * boostForm θ p (unitVector 1)) := by
    rw [boostForm_unitVector_zero, boostForm_unitVector_one]
    linear_combination (↑(p 1) : ℂ) * hc.symm
  have hb : ∀ a b : ℂ, ‖a‖ ≤ 3 → ‖b‖ ≤ 3 →
      ‖a * boostForm θ p (unitVector 0) + b * boostForm θ p (unitVector 1)‖ ≤ 3 * (c 0 + c 1) := by
    intro a b ha hb
    calc _ ≤ ‖a‖ * c 0 + ‖b‖ * c 1 := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 3 * c 0 + 3 * c 1 := by gcongr
      _ = 3 * (c 0 + c 1) := by ring
  have hp0 : |p 0| ≤ 3 * (c 0 + c 1) := by
    have e : |p 0| = ‖((p 0 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e, h0]
    exact hb _ _ hch hsh
  have hp1 : |p 1| ≤ 3 * (c 0 + c 1) := by
    have e : |p 1| = ‖((p 1 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e, h1, norm_neg]
    exact hb _ _ hsh hch
  have hp2 : |p 2| = c 2 := by
    simp only [c, boostForm_unitVector_two, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hp3 : |p 3| = c 3 := by
    simp only [c, boostForm_unitVector_three, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hc0 : 0 ≤ c 0 := norm_nonneg _
  have hc1 : 0 ≤ c 1 := norm_nonneg _
  have hc2 : 0 ≤ c 2 := norm_nonneg _
  have hc3 : 0 ≤ c 3 := norm_nonneg _
  have hT : 0 ≤ 18 * ∑ j : Fin 4, c j ^ 2 := by positivity
  have q0 : p 0 ^ 2 ≤ 18 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) := by
    have : p 0 ^ 2 ≤ (3 * (c 0 + c 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp0 2
    nlinarith [sq_nonneg (c 0 - c 1)]
  have q1 : p 1 ^ 2 ≤ 18 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) := by
    have : p 1 ^ 2 ≤ (3 * (c 0 + c 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp1 2
    nlinarith [sq_nonneg (c 0 - c 1)]
  have q2 : p 2 ^ 2 ≤ 18 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) := by
    rw [← sq_abs, hp2]; nlinarith
  have q3 : p 3 ^ 2 ≤ 18 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) := by
    rw [← sq_abs, hp3]; nlinarith
  have hnorm : ‖p‖ ≤ Real.sqrt (18 * ∑ j : Fin 4, c j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hT, hS, sq_abs]
    fin_cases i
    · exact q0
    · exact q1
    · exact q2
    · exact q3
  calc ‖p‖ ^ 2 ≤ Real.sqrt (18 * ∑ j : Fin 4, c j ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hT

/-! ### The transform along the complex boost -/

/-- The transform `∫ e^{i x·Λ(θ)p} h(x) d⁴x` of a test along the complex boost of rapidity
`θ`. At `θ = 0` it is the Fourier transform (`boostTransform_zero`). -/
def boostTransform (h : Test) (θ : ℂ) (p : Spacetime) : ℂ :=
  ∫ x, cexp (boostForm θ p x * I) * h x

theorem boostTransform_zero (h : Test) (p : Spacetime) : boostTransform h 0 p = fourier h p := by
  rw [boostTransform, fourier_apply]
  simp only [boostForm_zero]

/-- The phase of the transform is bounded on the support of the test. -/
def Damped (θ : ℂ) (p : Spacetime) (h : Test) : Prop :=
  ∀ x ∈ tsupport h, 0 ≤ (boostForm θ p x).im

theorem damped_of_leftWedge {θ : ℂ} (hθ : 0 ≤ θ.im ∧ θ.im ≤ Real.pi) {p : Spacetime}
    (hp : |p 1| ≤ p 0) {h : Test} (hh : tsupport h ⊆ leftWedge) : Damped θ p h :=
  fun _ hx => boostForm_im_nonneg hθ hp (hh hx)

theorem Damped.lineDeriv {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h)
    (v : Spacetime) : Damped θ p (∂_{v} h) := by
  intro x hx
  refine hD x (tsupport_fderiv_apply_subset ℝ v ?_)
  have e : (fun y => fderiv ℝ h y v) = fun y => (∂_{v} h : Test) y := by
    funext y; exact (lineDerivOp_apply_eq_fderiv v h y).symm
  rw [e]
  exact hx

theorem norm_cexp_boostForm_le {θ : ℂ} {p x : Spacetime} (hx : 0 ≤ (boostForm θ p x).im) :
    ‖cexp (boostForm θ p x * I)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
  linarith

theorem norm_boostIntegrand_le {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h)
    (x : Spacetime) : ‖cexp (boostForm θ p x * I) * h x‖ ≤ ‖h x‖ := by
  by_cases hx : x ∈ tsupport h
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_boostForm_le (hD x hx))
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem continuous_boostIntegrand (θ : ℂ) (p : Spacetime) (h : Test) :
    Continuous fun x => cexp (boostForm θ p x * I) * h x :=
  (Complex.continuous_exp.comp ((boostForm θ p).continuous.mul continuous_const)).mul
    h.continuous

theorem integrable_boostIntegrand {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h) :
    Integrable fun x => cexp (boostForm θ p x * I) * h x :=
  h.integrable.norm.mono' (continuous_boostIntegrand θ p h).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_boostIntegrand_le hD))

theorem norm_boostTransform_le {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h) :
    ‖boostTransform h θ p‖ ≤ ∫ x, ‖h x‖ :=
  norm_integral_le_of_norm_le h.integrable.norm
    (Filter.Eventually.of_forall (norm_boostIntegrand_le hD))

/-- **Integration by parts**: a derivative of the test multiplies the transform by
`−i v·Λ(θ)p`. -/
theorem boostTransform_lineDeriv {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h)
    (v : Spacetime) :
    boostTransform (∂_{v} h) θ p = -(I * boostForm θ p v) * boostTransform h θ p := by
  set ℓ := boostForm θ p
  have hexp : ∀ x, HasLineDerivAt ℝ (fun y => cexp (ℓ y * I))
      (cexp (ℓ x * I) * (I * ℓ v)) x v := by
    intro x
    have h1 : HasFDerivAt (fun y => ℓ y * I) (I • ℓ) x := ℓ.hasFDerivAt.mul_const I
    have h3 := h1.cexp.hasLineDerivAt v
    simpa [smul_eq_mul] using h3
  have hh : ∀ x, HasLineDerivAt ℝ h (∂_{v} h x) x v := by
    intro x
    rw [lineDerivOp_apply_eq_fderiv]
    exact h.differentiableAt.hasFDerivAt.hasLineDerivAt v
  have hint := integrable_boostIntegrand hD
  let g' : Spacetime → ℂ := fun x => ∂_{v} h x
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun y => cexp (ℓ y * I)) (f' := fun x => cexp (ℓ x * I) * (I * ℓ v))
    (g := h) (g' := g') (v := v) ?_ ?_ ?_ (fun x _ => hexp x)
    (fun x _ => hh x)
  · simp only [ContinuousLinearMap.mul_apply'] at key
    rw [boostTransform, key, boostTransform, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  · simp only [ContinuousLinearMap.mul_apply']
    refine (hint.const_mul (I * ℓ v)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  · simpa only [ContinuousLinearMap.mul_apply'] using integrable_boostIntegrand (hD.lineDeriv v)
  · simpa only [ContinuousLinearMap.mul_apply'] using hint

theorem boostTransform_lineDeriv_two {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h)
    (v : Spacetime) :
    boostTransform (∂_{v} (∂_{v} h)) θ p = -(boostForm θ p v) ^ 2 * boostTransform h θ p := by
  rw [boostTransform_lineDeriv (hD.lineDeriv v), boostTransform_lineDeriv hD]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_sq_mul_boostTransform_le {θ : ℂ} {p : Spacetime} {h : Test} (hD : Damped θ p h)
    (v : Spacetime) :
    ‖boostForm θ p v‖ ^ 2 * ‖boostTransform h θ p‖ ≤ ∫ x, ‖∂_{v} (∂_{v} h) x‖ := by
  have e := boostTransform_lineDeriv_two hD v
  have hn := norm_boostTransform_le ((hD.lineDeriv v).lineDeriv v)
  rw [e, norm_mul, norm_neg, norm_pow] at hn
  exact hn

/-- The constant of the decay of the transform: the `L¹` norms of the test and of its second
derivatives along the coordinate axes. -/
def decayConst (h : Test) : ℝ :=
  2 * (∫ x, ‖h x‖) + 36 * ∑ j : Fin 4, ∫ x, ‖∂_{unitVector j} (∂_{unitVector j} h) x‖

/-- **The transform decays like `(1 + |p|)⁻²`** for `|Re θ| ≤ 1`, uniformly in `θ`. -/
theorem boostTransform_decay {θ : ℂ} (hθ : |θ.re| ≤ 1) {p : Spacetime} {h : Test}
    (hD : Damped θ p h) : (1 + ‖p‖) ^ 2 * ‖boostTransform h θ p‖ ≤ decayConst h := by
  have hA := norm_boostTransform_le hD
  have hp := norm_sq_le_sum_boostForm hθ p
  have hj : ∀ j : Fin 4, ‖boostForm θ p (unitVector j)‖ ^ 2 * ‖boostTransform h θ p‖ ≤
      ∫ x, ‖∂_{unitVector j} (∂_{unitVector j} h) x‖ :=
    fun j => norm_sq_mul_boostTransform_le hD _
  have hsum : (∑ j : Fin 4, ‖boostForm θ p (unitVector j)‖ ^ 2) * ‖boostTransform h θ p‖ ≤
      ∑ j : Fin 4, ∫ x, ‖∂_{unitVector j} (∂_{unitVector j} h) x‖ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hj j
  have h1 : (1 + ‖p‖) ^ 2 ≤ 2 + 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖p‖)]
  have hA0 := norm_nonneg (boostTransform h θ p)
  calc (1 + ‖p‖) ^ 2 * ‖boostTransform h θ p‖
      ≤ (2 + 2 * ‖p‖ ^ 2) * ‖boostTransform h θ p‖ := by gcongr
    _ ≤ (2 + 36 * ∑ j : Fin 4, ‖boostForm θ p (unitVector j)‖ ^ 2) *
          ‖boostTransform h θ p‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hA0; linarith
    _ = 2 * ‖boostTransform h θ p‖ +
          36 * ((∑ j : Fin 4, ‖boostForm θ p (unitVector j)‖ ^ 2) *
            ‖boostTransform h θ p‖) := by ring
    _ ≤ decayConst h := by unfold decayConst; linarith

theorem decayConst_nonneg (h : Test) : 0 ≤ decayConst h := by
  have h1 : 0 ≤ ∫ x, ‖h x‖ := integral_nonneg fun x => norm_nonneg _
  have h2 : 0 ≤ ∑ j : Fin 4, ∫ x, ‖∂_{unitVector j} (∂_{unitVector j} h) x‖ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => norm_nonneg _
  unfold decayConst
  positivity

/-! ### Holomorphy in the rapidity -/

/-- The open rectangle `|Re θ| < 1`, `0 < Im θ < π` of rapidities. -/
def box : Set ℂ := Set.Ioo (-1) 1 ×ℂ Set.Ioo 0 Real.pi

/-- The closed rectangle `|Re θ| ≤ 1`, `0 ≤ Im θ ≤ π`. -/
def closedBox : Set ℂ := Set.Icc (-1) 1 ×ℂ Set.Icc 0 Real.pi

theorem isOpen_box : IsOpen box := isOpen_Ioo.reProdIm isOpen_Ioo

theorem closure_box : closure box = closedBox := by
  rw [box, closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo Real.pi_pos.ne]
  rfl

theorem box_subset_closedBox : box ⊆ closedBox := closure_box ▸ subset_closure

theorem isPreconnected_box : IsPreconnected box :=
  (((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo 0 Real.pi).linear_preimage Complex.imLm)).isPreconnected

/-- The derivative of the boosted pairing in the rapidity. -/
def boostFormDeriv (θ : ℂ) (p x : Spacetime) : ℂ :=
  (x 0 * p 0 - x 1 * p 1 : ℝ) * sinh θ + (x 0 * p 1 - x 1 * p 0 : ℝ) * cosh θ

theorem hasDerivAt_boostForm (θ : ℂ) (p x : Spacetime) :
    HasDerivAt (fun θ => boostForm θ p x) (boostFormDeriv θ p x) θ := by
  have h := (((Complex.hasDerivAt_cosh θ).const_mul ((x 0 * p 0 - x 1 * p 1 : ℝ) : ℂ)).add
    ((Complex.hasDerivAt_sinh θ).const_mul ((x 0 * p 1 - x 1 * p 0 : ℝ) : ℂ))).sub_const
    ((x 2 * p 2 + x 3 * p 3 : ℝ) : ℂ)
  simp only [boostForm_apply]
  exact h

theorem continuous_boostForm_rapidity (p x : Spacetime) : Continuous fun θ => boostForm θ p x :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_boostForm θ p x).continuousAt

theorem continuous_boostForm_momentum (θ : ℂ) (x : Spacetime) :
    Continuous fun p => boostForm θ p x := by
  simp only [boostForm_apply]
  fun_prop

theorem continuous_boostFormDeriv (θ : ℂ) (p : Spacetime) :
    Continuous fun x => boostFormDeriv θ p x := by
  unfold boostFormDeriv
  fun_prop

theorem norm_boostFormDeriv_le {θ : ℂ} (hθ : |θ.re| ≤ 1) (p x : Spacetime) :
    ‖boostFormDeriv θ p x‖ ≤ 12 * ‖p‖ * ‖x‖ := by
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa using norm_le_pi_norm x i
  have hp : ∀ i, |p i| ≤ ‖p‖ := fun i => by simpa using norm_le_pi_norm p i
  have hm : ∀ i j, |x i * p j| ≤ ‖x‖ * ‖p‖ := fun i j => by
    rw [abs_mul]; exact mul_le_mul (hx i) (hp j) (abs_nonneg _) (norm_nonneg _)
  have hα : |x 0 * p 0 - x 1 * p 1| ≤ 2 * (‖x‖ * ‖p‖) :=
    (abs_sub _ _).trans (by linarith [hm 0 0, hm 1 1])
  have hβ : |x 0 * p 1 - x 1 * p 0| ≤ 2 * (‖x‖ * ‖p‖) :=
    (abs_sub _ _).trans (by linarith [hm 0 1, hm 1 0])
  have hch := norm_cosh_le hθ
  have hsh := norm_sinh_le hθ
  have hxp : 0 ≤ ‖x‖ * ‖p‖ := by positivity
  unfold boostFormDeriv
  calc _ ≤ |x 0 * p 0 - x 1 * p 1| * ‖sinh θ‖ + |x 0 * p 1 - x 1 * p 0| * ‖cosh θ‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 2 * (‖x‖ * ‖p‖) * 3 + 2 * (‖x‖ * ‖p‖) * 3 := by gcongr
    _ = 12 * ‖p‖ * ‖x‖ := by ring

theorem hasDerivAt_boostIntegrand (θ : ℂ) (p x : Spacetime) (h : Test) :
    HasDerivAt (fun θ => cexp (boostForm θ p x * I) * h x)
      (cexp (boostForm θ p x * I) * (boostFormDeriv θ p x * I) * h x) θ :=
  (((hasDerivAt_boostForm θ p x).mul_const I).cexp).mul_const (h x)

theorem mem_closedBox_iff {θ : ℂ} :
    θ ∈ closedBox ↔ |θ.re| ≤ 1 ∧ 0 ≤ θ.im ∧ θ.im ≤ Real.pi := by
  rw [abs_le]
  exact Iff.rfl

/-- **The transform is holomorphic in the rapidity** on the open rectangle, for a test in the
left wedge and a momentum in the forward cone of the first two coordinates. -/
theorem hasDerivAt_boostTransform {θ₀ : ℂ} (hθ₀ : θ₀ ∈ box) {p : Spacetime}
    (hp : |p 1| ≤ p 0) {h : Test} (hh : tsupport h ⊆ leftWedge) :
    HasDerivAt (fun θ => boostTransform h θ p)
      (∫ x, cexp (boostForm θ₀ p x * I) * (boostFormDeriv θ₀ p x * I) * h x) θ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_box θ₀ hθ₀
  have hmem : ∀ θ ∈ Metric.ball θ₀ r, θ ∈ closedBox :=
    fun θ hθ => box_subset_closedBox (hball hθ)
  have hD : ∀ θ ∈ Metric.ball θ₀ r, Damped θ p h :=
    fun θ hθ => damped_of_leftWedge (mem_closedBox_iff.1 (hmem θ hθ)).2 hp hh
  have hbound_int : Integrable (fun x => 12 * ‖p‖ * (‖x‖ * ‖h x‖)) := by
    have := (h.integrable_pow_mul volume 1).const_mul (12 * ‖p‖)
    simpa only [pow_one] using this
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun θ x => cexp (boostForm θ p x * I) * h x)
    (F' := fun θ x => cexp (boostForm θ p x * I) * (boostFormDeriv θ p x * I) * h x)
    (bound := fun x => 12 * ‖p‖ * (‖x‖ * ‖h x‖)) (Metric.ball_mem_nhds θ₀ hr)
    (Filter.Eventually.of_forall fun θ => (continuous_boostIntegrand θ p h).aestronglyMeasurable)
    (integrable_boostIntegrand (hD θ₀ (Metric.mem_ball_self hr)))
    (((Complex.continuous_exp.comp ((boostForm θ₀ p).continuous.mul continuous_const)).mul
      ((continuous_boostFormDeriv θ₀ p).mul continuous_const)).mul
        h.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x θ hθ => ?_) hbound_int
    (Filter.Eventually.of_forall fun x θ _ => hasDerivAt_boostIntegrand θ p x h)
  · exact key.2
  · by_cases hx : x ∈ tsupport h
    · have he := norm_cexp_boostForm_le (hD θ hθ x hx)
      have hd := norm_boostFormDeriv_le (mem_closedBox_iff.1 (hmem θ hθ)).1 p x
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
      calc ‖cexp (boostForm θ p x * I)‖ * ‖boostFormDeriv θ p x‖ * ‖h x‖
          ≤ 1 * (12 * ‖p‖ * ‖x‖) * ‖h x‖ := by gcongr
        _ = 12 * ‖p‖ * (‖x‖ * ‖h x‖) := by ring
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
      positivity

theorem differentiableOn_boostTransform {p : Spacetime} (hp : |p 1| ≤ p 0) {h : Test}
    (hh : tsupport h ⊆ leftWedge) : DifferentiableOn ℂ (fun θ => boostTransform h θ p) box :=
  fun _ hθ => (hasDerivAt_boostTransform hθ hp hh).differentiableAt.differentiableWithinAt

theorem continuousOn_boostTransform {p : Spacetime} (hp : |p 1| ≤ p 0) {h : Test}
    (hh : tsupport h ⊆ leftWedge) : ContinuousOn (fun θ => boostTransform h θ p) closedBox :=
  continuousOn_of_dominated (bound := fun x => ‖h x‖)
    (fun _ _ => (continuous_boostIntegrand _ p h).aestronglyMeasurable)
    (fun _ hθ => Filter.Eventually.of_forall
      (norm_boostIntegrand_le (damped_of_leftWedge (mem_closedBox_iff.1 hθ).2 hp hh)))
    h.integrable.norm
    (Filter.Eventually.of_forall fun x =>
      ((Complex.continuous_exp.comp ((continuous_boostForm_rapidity p x).mul
        continuous_const)).mul continuous_const).continuousOn)

/-! ### Three Lorentz transformations -/

/-- A Lorentz transformation that fixes the time coordinate is orthochronous. -/
theorem futureCausal_iff_of_time {L : LorentzGroup 3} (hL : ∀ v, time (L.val v) = time v)
    (v : Spacetime) : FutureCausal (L.val v) ↔ FutureCausal v := by
  rw [futureCausal_iff, futureCausal_iff, hL]
  simp only [Causal, LorentzGroup.preserves_interval]

/-- The boost of rapidity `s` along the first space axis,
`(p₀, p₁) ↦ (cosh s p₀ + sinh s p₁, sinh s p₀ + cosh s p₁)`. -/
def rapidityLinear (s : ℝ) : Spacetime ≃ₗ[ℝ] Spacetime where
  toFun p := ![Real.cosh s * p 0 + Real.sinh s * p 1, Real.sinh s * p 0 + Real.cosh s * p 1,
    p 2, p 3]
  invFun p := ![Real.cosh s * p 0 - Real.sinh s * p 1, -(Real.sinh s * p 0) + Real.cosh s * p 1,
    p 2, p 3]
  map_add' p q := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by funext i; fin_cases i <;> simp <;> ring
  left_inv p := by
    have hc := Real.cosh_sq s
    funext i; fin_cases i <;> simp
    · linear_combination (p 0) * hc
    · linear_combination (p 1) * hc
  right_inv p := by
    have hc := Real.cosh_sq s
    funext i; fin_cases i <;> simp
    · linear_combination (p 0) * hc
    · linear_combination (p 1) * hc

theorem rapidityLinear_zero (s : ℝ) (p : Spacetime) :
    rapidityLinear s p 0 = Real.cosh s * p 0 + Real.sinh s * p 1 := rfl

theorem rapidityLinear_one (s : ℝ) (p : Spacetime) :
    rapidityLinear s p 1 = Real.sinh s * p 0 + Real.cosh s * p 1 := rfl

theorem rapidityLinear_two (s : ℝ) (p : Spacetime) : rapidityLinear s p 2 = p 2 := rfl

theorem rapidityLinear_three (s : ℝ) (p : Spacetime) : rapidityLinear s p 3 = p 3 := rfl

theorem pair_rapidityLinear (s : ℝ) (v w : Spacetime) :
    pair (rapidityLinear s v) (rapidityLinear s w) = pair v w := by
  rw [pair_coord, pair_coord, rapidityLinear_zero, rapidityLinear_zero, rapidityLinear_one,
    rapidityLinear_one, rapidityLinear_two, rapidityLinear_two, rapidityLinear_three,
    rapidityLinear_three]
  linear_combination (v 0 * w 0 - v 1 * w 1) * Real.cosh_sq s

theorem rapidityLinear_neg_apply (s : ℝ) (v : Spacetime) :
    rapidityLinear (-s) (rapidityLinear s v) = v := by
  have hc := Real.cosh_sq s
  funext i
  fin_cases i
  · change Real.cosh (-s) * (Real.cosh s * v 0 + Real.sinh s * v 1) +
      Real.sinh (-s) * (Real.sinh s * v 0 + Real.cosh s * v 1) = v 0
    rw [Real.cosh_neg, Real.sinh_neg]
    linear_combination (v 0) * hc
  · change Real.sinh (-s) * (Real.cosh s * v 0 + Real.sinh s * v 1) +
      Real.cosh (-s) * (Real.sinh s * v 0 + Real.cosh s * v 1) = v 1
    rw [Real.cosh_neg, Real.sinh_neg]
    linear_combination (v 1) * hc
  · rfl
  · rfl

theorem futureCausal_rapidityLinear (s : ℝ) {v : Spacetime} (hv : FutureCausal v) :
    FutureCausal (rapidityLinear s v) := by
  rw [futureCausal_iff] at hv ⊢
  refine ⟨?_, ?_⟩
  · have h := hv.1
    simp only [Causal, intervalQuadratic_apply] at h ⊢
    rwa [pair_rapidityLinear]
  · have hb := abs_boost_le (abs_one_le_of_futureCausal ((futureCausal_iff v).2 hv)) s
    change 0 ≤ Real.cosh s * v 0 + Real.sinh s * v 1
    exact (abs_nonneg _).trans hb

/-- The boost of rapidity `s` along the first space axis, an orthochronous Lorentz
transformation. -/
def rapidityBoost (s : ℝ) : orthochronousLorentzGroup 3 :=
  ⟨⟨rapidityLinear s, pair_rapidityLinear s⟩, fun v => by
    refine ⟨fun h => ?_, futureCausal_rapidityLinear s⟩
    have h' := futureCausal_rapidityLinear (-s) h
    change FutureCausal (rapidityLinear (-s) (rapidityLinear s v)) at h'
    rwa [rapidityLinear_neg_apply] at h'⟩

theorem rapidityBoost_apply (s : ℝ) (p : Spacetime) :
    (rapidityBoost s).val.val p = rapidityLinear s p := rfl

/-- A real shift of the rapidity is a real boost of the momentum. -/
theorem boostForm_add_ofReal (θ : ℂ) (s : ℝ) (p x : Spacetime) :
    boostForm (θ + s) p x = boostForm θ ((rapidityBoost s).val.val p) x := by
  rw [boostForm_apply, boostForm_apply, rapidityBoost_apply, rapidityLinear_zero,
    rapidityLinear_one, rapidityLinear_two, rapidityLinear_three, Complex.cosh_add,
    Complex.sinh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

/-- The rotation by `π` about the first space axis, `(p₂, p₃) ↦ (−p₂, −p₃)`. -/
def halfTurnLinear : Spacetime ≃ₗ[ℝ] Spacetime where
  toFun p := ![p 0, p 1, -p 2, -p 3]
  invFun p := ![p 0, p 1, -p 2, -p 3]
  map_add' p q := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by funext i; fin_cases i <;> simp
  left_inv p := by funext i; fin_cases i <;> simp
  right_inv p := by funext i; fin_cases i <;> simp

theorem pair_halfTurnLinear (v w : Spacetime) :
    pair (halfTurnLinear v) (halfTurnLinear w) = pair v w := by
  rw [pair_coord, pair_coord]
  change v 0 * w 0 - v 1 * w 1 - (-v 2) * (-w 2) - (-v 3) * (-w 3) = _
  ring

/-- The half turn about the first space axis, an orthochronous Lorentz transformation. -/
def halfTurn : orthochronousLorentzGroup 3 :=
  ⟨⟨halfTurnLinear, pair_halfTurnLinear⟩,
    futureCausal_iff_of_time (L := ⟨halfTurnLinear, pair_halfTurnLinear⟩) (fun _ => rfl)⟩

theorem halfTurn_apply (p : Spacetime) : halfTurn.val.val p = ![p 0, p 1, -p 2, -p 3] := rfl

/-- The point reflection `x ↦ −x`. -/
def pointReflection : LorentzGroup 3 :=
  ⟨LinearEquiv.neg ℝ, fun v w => by simp⟩

theorem pointReflection_inv : pointReflection⁻¹ = pointReflection :=
  inv_eq_of_mul_eq_one_right (Subtype.ext (LinearEquiv.ext fun v => by
    change -(-v) = v
    exact neg_neg v))

theorem lorentz_pointReflection_apply (f : Test) (x : Spacetime) :
    lorentz pointReflection f x = f (-x) := by
  rw [lorentz_apply, pointReflection_inv]
  rfl

theorem fourier_pointReflection (f : Test) (p : Spacetime) :
    fourier (lorentz pointReflection f) p = fourier f (-p) := by
  rw [fourier_lorentz, pointReflection_inv]
  rfl

/-- At the rapidity `iπ` the boost is the rotation by `π` in the plane of the time and the first
space axis. -/
theorem boostForm_pi_I (p x : Spacetime) :
    boostForm (Real.pi * I) p x = pair x (-(halfTurn.val.val p)) := by
  have hc : cosh (Real.pi * I) = -1 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi]; push_cast; ring
  have hs : sinh (Real.pi * I) = 0 := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]; push_cast; ring
  rw [boostForm_apply, hc, hs, pair_coord, halfTurn_apply]
  simp
  ring

theorem boostTransform_pi_I (h : Test) (p : Spacetime) :
    boostTransform h (Real.pi * I) p = fourier h (-(halfTurn.val.val p)) := by
  rw [boostTransform, fourier_apply]
  simp only [boostForm_pi_I]

/-! ### The wedge function on the mass shell -/

section Shell

variable (m : ℝ) [Fact (0 < m)]

theorem abs_shellPoint_le (π : Fin 3 → ℝ) : |shellPoint m π 1| ≤ shellPoint m π 0 :=
  abs_one_le_of_futureCausal (FutureShell.futureCausal_of_mem (shellPoint_mem m π))

/-- The weight `(1 + |π|)⁻⁴` is integrable for the measure of the shell. -/
theorem integrable_decay : Integrable decay (shellMeasure m) := by
  have hvol : Integrable decay (volume : Measure (Fin 3 → ℝ)) := by
    have h := integrable_one_add_norm (E := Fin 3 → ℝ) (μ := volume) (r := 4)
      (by simp only [Module.finrank_fin_fun]; norm_num)
    refine h.congr (Filter.Eventually.of_forall fun π => ?_)
    have hpos : 0 < 1 + ‖π‖ := by positivity
    simp only [decay]
    rw [Real.rpow_neg hpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hvol.of_measure_le_smul ENNReal.ofReal_ne_top (shellMeasure_le m)

theorem continuous_boostTransform_shell {θ : ℂ} (hθ : θ ∈ closedBox) {h : Test}
    (hh : tsupport h ⊆ leftWedge) : Continuous fun π => boostTransform h θ (shellPoint m π) :=
  continuous_of_dominated (bound := fun x => ‖h x‖)
    (fun _ => (continuous_boostIntegrand θ _ h).aestronglyMeasurable)
    (fun π => Filter.Eventually.of_forall (norm_boostIntegrand_le
      (damped_of_leftWedge (mem_closedBox_iff.1 hθ).2 (abs_shellPoint_le m π) hh)))
    h.integrable.norm
    (Filter.Eventually.of_forall fun x => (Complex.continuous_exp.comp
      (((continuous_boostForm_momentum θ x).comp FutureShell.continuous_point).mul
        continuous_const)).mul continuous_const)

theorem norm_boostTransform_shell_le {θ : ℂ} (hθ : θ ∈ closedBox) {h : Test}
    (hh : tsupport h ⊆ leftWedge) (π : Fin 3 → ℝ) :
    ‖boostTransform h θ (shellPoint m π)‖ ≤ decayConst h * ((1 + ‖π‖) ^ 2)⁻¹ := by
  have hd := boostTransform_decay (mem_closedBox_iff.1 hθ).1
    (damped_of_leftWedge (mem_closedBox_iff.1 hθ).2 (abs_shellPoint_le m π) hh)
  have hle : (1 + ‖π‖) ^ 2 ≤ (1 + ‖shellPoint m π‖) ^ 2 := by
    gcongr; exact norm_le_norm_shellPoint m π
  have hpos : 0 < (1 + ‖π‖) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖boostTransform h θ (shellPoint m π)‖ * (1 + ‖π‖) ^ 2
      = (1 + ‖π‖) ^ 2 * ‖boostTransform h θ (shellPoint m π)‖ := mul_comm _ _
    _ ≤ (1 + ‖shellPoint m π‖) ^ 2 * ‖boostTransform h θ (shellPoint m π)‖ := by gcongr
    _ ≤ decayConst h := hd

/-- The integrand `f̂_θ(p) ĝ_θ(p)` of the wedge function at the point `p` of the shell. -/
def wedgeIntegrand (f g : Test) (θ : ℂ) (π : Fin 3 → ℝ) : ℂ :=
  boostTransform f θ (shellPoint m π) * boostTransform g θ (shellPoint m π)

/-- The wedge function `G(θ) = ∫ f̂_θ(p) ĝ_θ(p) dπ/E` of two tests in the left wedge. -/
def wedgeFunction (f g : Test) (θ : ℂ) : ℂ := ∫ π, wedgeIntegrand m f g θ π ∂shellMeasure m

variable {m} {f g : Test} (hf : tsupport f ⊆ leftWedge) (hg : tsupport g ⊆ leftWedge)
include hf hg

theorem continuous_wedgeIntegrand {θ : ℂ} (hθ : θ ∈ closedBox) :
    Continuous (wedgeIntegrand m f g θ) :=
  (continuous_boostTransform_shell m hθ hf).mul (continuous_boostTransform_shell m hθ hg)

theorem norm_wedgeIntegrand_le {θ : ℂ} (hθ : θ ∈ closedBox) (π : Fin 3 → ℝ) :
    ‖wedgeIntegrand m f g θ π‖ ≤ decayConst f * decayConst g * decay π := by
  rw [wedgeIntegrand, norm_mul]
  have h1 := norm_boostTransform_shell_le m hθ hf π
  have h2 := norm_boostTransform_shell_le m hθ hg π
  have hw : ((1 + ‖π‖) ^ 2)⁻¹ * ((1 + ‖π‖) ^ 2)⁻¹ = decay π := by
    rw [decay, ← mul_inv, ← pow_add]
  have hf0 := decayConst_nonneg f
  calc _ ≤ (decayConst f * ((1 + ‖π‖) ^ 2)⁻¹) * (decayConst g * ((1 + ‖π‖) ^ 2)⁻¹) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = decayConst f * decayConst g * (((1 + ‖π‖) ^ 2)⁻¹ * ((1 + ‖π‖) ^ 2)⁻¹) := by ring
    _ = _ := by rw [hw]

theorem integrable_wedgeIntegrand {θ : ℂ} (hθ : θ ∈ closedBox) :
    Integrable (wedgeIntegrand m f g θ) (shellMeasure m) :=
  ((integrable_decay m).const_mul (decayConst f * decayConst g)).mono'
    (continuous_wedgeIntegrand hf hg hθ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_wedgeIntegrand_le hf hg hθ))

theorem continuousOn_wedgeFunction : ContinuousOn (wedgeFunction m f g) closedBox :=
  continuousOn_of_dominated (bound := fun π => decayConst f * decayConst g * decay π)
    (fun _ hθ => (continuous_wedgeIntegrand hf hg hθ).aestronglyMeasurable)
    (fun _ hθ => Filter.Eventually.of_forall (norm_wedgeIntegrand_le hf hg hθ))
    ((integrable_decay m).const_mul _)
    (Filter.Eventually.of_forall fun π =>
      (continuousOn_boostTransform (abs_shellPoint_le m π) hf).mul
        (continuousOn_boostTransform (abs_shellPoint_le m π) hg))

theorem differentiableOn_wedgeIntegrand (π : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun θ => wedgeIntegrand m f g θ π) box :=
  (differentiableOn_boostTransform (abs_shellPoint_le m π) hf).mul
    (differentiableOn_boostTransform (abs_shellPoint_le m π) hg)

theorem differentiableAt_wedgeFunction {θ₀ : ℂ} (hθ₀ : θ₀ ∈ box) :
    DifferentiableAt ℂ (wedgeFunction m f g) θ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_box θ₀ hθ₀
  set F := fun θ π => wedgeIntegrand m f g θ π
  set K := decayConst f * decayConst g
  have hdiff := differentiableOn_wedgeIntegrand (m := m) hf hg
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : ∀ θ ∈ Metric.ball θ₀ (r / 2), Metric.closedBall θ (r / 2) ⊆ box := by
    intro θ hθ z hz
    refine hball ?_
    rw [Metric.mem_ball] at hθ ⊢
    rw [Metric.mem_closedBall] at hz
    linarith [dist_triangle z θ θ₀]
  -- the Cauchy estimate bounds the derivative by the decay
  have hcauchy : ∀ π, ∀ θ ∈ Metric.ball θ₀ (r / 2),
      ‖deriv (fun θ => F θ π) θ‖ ≤ K * decay π / (r / 2) := by
    intro π θ hθ
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      ((hdiff π).diffContOnCl_ball (hsub θ hθ)) fun z hz => ?_
    exact norm_wedgeIntegrand_le (m := m) hf hg
      (box_subset_closedBox (hsub θ hθ (Metric.sphere_subset_closedBall hz))) π
  have hderiv : ∀ π, ∀ θ ∈ box, HasDerivAt (fun θ => F θ π) (deriv (fun θ => F θ π) θ) θ :=
    fun π θ hθ => ((hdiff π).differentiableAt (isOpen_box.mem_nhds hθ)).hasDerivAt
  -- the derivative is measurable as a limit of difference quotients
  have hF'_meas : AEStronglyMeasurable (fun π => deriv (fun θ => F θ π) θ₀) (shellMeasure m) := by
    set t : ℕ → ℂ := fun n => ((r / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
    have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2))
      rw [mul_zero] at h
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
      rwa [Complex.ofReal_zero] at h2
    have hpos : ∀ n : ℕ, 0 < r / 2 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
    have htne : ∀ n, t n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hpos n).ne'
    have htball : ∀ n, θ₀ + t n ∈ box := by
      intro n
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hpos n)]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      nlinarith
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n π => (t n)⁻¹ • (F (θ₀ + t n) π - F θ₀ π)) (fun n => ?_)
      (Filter.Eventually.of_forall fun π => ?_)
    · exact ((continuous_const (y := (t n)⁻¹)).smul
        ((continuous_wedgeIntegrand (m := m) hf hg (box_subset_closedBox (htball n))).sub
          (continuous_wedgeIntegrand (m := m) hf hg
            (box_subset_closedBox hθ₀)))).aestronglyMeasurable
    · have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hderiv π θ₀ hθ₀)
      exact hs.comp (tendsto_nhdsWithin_iff.2 ⟨ht0, Filter.Eventually.of_forall htne⟩)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := shellMeasure m)
    (F := F) (F' := fun θ π => deriv (fun θ => F θ π) θ)
    (bound := fun π => K * decay π / (r / 2)) (Metric.ball_mem_nhds θ₀ hr2)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hr) fun θ hθ =>
      (continuous_wedgeIntegrand (m := m) hf hg
        (box_subset_closedBox (hball hθ))).aestronglyMeasurable)
    (integrable_wedgeIntegrand (m := m) hf hg (box_subset_closedBox hθ₀)) hF'_meas
    (Filter.Eventually.of_forall fun π θ hθ => hcauchy π θ hθ)
    (((integrable_decay m).const_mul K).div_const _)
    (Filter.Eventually.of_forall fun π θ hθ =>
      hderiv π θ (hsub θ hθ (Metric.mem_closedBall_self hr2.le)))
  exact key.2.differentiableAt

/-- **The wedge function is invariant under real shifts of the rapidity**, by the invariance of
the measure of the shell under boosts. -/
theorem wedgeFunction_add_ofReal {θ : ℂ} (hθ : θ ∈ closedBox) (s : ℝ) :
    wedgeFunction m f g (θ + s) = wedgeFunction m f g θ := by
  have h := FutureShell.integral_comp_action (m := m) (rapidityBoost s) (wedgeIntegrand m f g θ)
    (continuous_wedgeIntegrand (m := m) hf hg hθ).aestronglyMeasurable
  rw [wedgeFunction, wedgeFunction, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
  simp only [wedgeIntegrand, boostTransform, boostForm_add_ofReal, shellPoint_action]

theorem deriv_wedgeFunction {θ₀ : ℂ} (hθ₀ : θ₀ ∈ box) : deriv (wedgeFunction m f g) θ₀ = 0 := by
  have hd := (differentiableAt_wedgeFunction (m := m) hf hg hθ₀).hasDerivAt
  have hd' : HasDerivAt (wedgeFunction m f g) (deriv (wedgeFunction m f g) θ₀) (θ₀ + 0) := by
    rw [add_zero]; exact hd
  have hadd : HasDerivAt (fun z : ℂ => θ₀ + z) 1 0 := (hasDerivAt_id 0).const_add θ₀
  have h1 := hd'.comp (0 : ℂ) hadd
  rw [mul_one] at h1
  have h1' : HasDerivAt (fun z => wedgeFunction m f g (θ₀ + z))
      (deriv (wedgeFunction m f g) θ₀) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact h1
  have h2 := h1'.comp_ofReal
  have h3 : (fun y : ℝ => wedgeFunction m f g (θ₀ + y)) = fun _ => wedgeFunction m f g θ₀ :=
    funext fun y => wedgeFunction_add_ofReal hf hg (box_subset_closedBox hθ₀) y
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- **The wedge function takes the same value at the rapidities `0` and `iπ`.** -/
theorem wedgeFunction_zero_eq_pi_I :
    wedgeFunction m f g 0 = wedgeFunction m f g (Real.pi * I) := by
  have hmid : (Real.pi / 2 : ℝ) * I ∈ box := by
    refine ⟨?_, ?_⟩
    · simp
    · simp only [Set.mem_preimage, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, Set.mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
  have hc : Set.EqOn (wedgeFunction m f g) (fun _ => wedgeFunction m f g ((Real.pi / 2 : ℝ) * I))
      box := fun θ hθ =>
    isOpen_box.is_const_of_deriv_eq_zero isPreconnected_box
      (fun θ hθ => (differentiableAt_wedgeFunction (m := m) hf hg hθ).differentiableWithinAt)
      (fun θ hθ => deriv_wedgeFunction (m := m) hf hg hθ) hθ hmid
  have heq := hc.of_subset_closure (continuousOn_wedgeFunction (m := m) hf hg)
    continuousOn_const
    box_subset_closedBox (closure_box ▸ subset_rfl)
  have h0 : (0 : ℂ) ∈ closedBox := mem_closedBox_iff.2 (by simp [Real.pi_pos.le])
  have hπ : (Real.pi * I : ℂ) ∈ closedBox := mem_closedBox_iff.2 (by simp [Real.pi_pos.le])
  rw [heq h0, heq hπ]

end Shell

/-! ### Locality in opposite wedges -/

section Wedges

variable (m : ℝ) [Fact (0 < m)]

theorem tsupport_pointReflection_subset {f : Test} (hf : tsupport f ⊆ rightWedge) :
    tsupport (lorentz pointReflection f) ⊆ leftWedge := by
  refine closure_minimal (fun x hx => ?_) isClosed_leftWedge
  have hx' : f (-x) ≠ 0 := by
    rwa [Function.mem_support, lorentz_pointReflection_apply] at hx
  have h : |(-x) 0| ≤ (-x) 1 := hf (subset_tsupport f hx')
  change |x 0| ≤ -x 1
  simpa using h

/-- At the rapidity `0` the wedge function is the two-point function `W(f, g)`. -/
theorem wedgeFunction_zero {f : Test} (hf : conjugate f = f) (g : Test) :
    wedgeFunction m (lorentz pointReflection f) g 0 = twoPoint m f g := by
  rw [wedgeFunction, twoPoint_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
  simp only [wedgeIntegrand, boostTransform_zero, fourier_pointReflection, fourier_neg hf]

/-- At the rapidity `iπ` the wedge function is the two-point function `W(g, f)`. -/
theorem wedgeFunction_pi_I (f : Test) {g : Test} (hg : conjugate g = g) :
    wedgeFunction m (lorentz pointReflection f) g (Real.pi * I) = twoPoint m g f := by
  rw [wedgeFunction, twoPoint_eq_integral]
  have h := FutureShell.integral_comp_action (m := m) halfTurn
    (fun π => fourier f (shellPoint m π) * star (fourier g (shellPoint m π)))
    (((fourier f).continuous.comp FutureShell.continuous_point).mul
      (continuous_star.comp
        ((fourier g).continuous.comp FutureShell.continuous_point))).aestronglyMeasurable
  have e : ∀ π, wedgeIntegrand m (lorentz pointReflection f) g (Real.pi * I) π =
      fourier f (shellPoint m (FutureShell.action m halfTurn π)) *
        star (fourier g (shellPoint m (FutureShell.action m halfTurn π))) := by
    intro π
    rw [wedgeIntegrand, boostTransform_pi_I, boostTransform_pi_I, fourier_pointReflection,
      neg_neg, fourier_neg hg, shellPoint_action]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
  exact mul_comm _ _

/-- **Locality in opposite wedges.** Real tests supported in the closed right and left wedges
`|x₀| ≤ x₁` and `|x₀| ≤ −x₁` commute: `W(f, g) = W(g, f)`. The wedge function interpolates
between the two orders along the complex boost `θ ∈ [0, iπ]`, and it is constant in the strip
because it is holomorphic and invariant under real boosts. -/
theorem twoPoint_comm_of_wedge {f g : Test} (hf : conjugate f = f) (hg : conjugate g = g)
    (hfW : tsupport f ⊆ rightWedge) (hgW : tsupport g ⊆ leftWedge) :
    twoPoint m f g = twoPoint m g f := by
  rw [← wedgeFunction_zero m hf g, ← wedgeFunction_pi_I m f hg]
  exact wedgeFunction_zero_eq_pi_I (tsupport_pointReflection_subset hfW) hgW

theorem commutator_eq_zero_of_wedge {f g : Test} (hf : conjugate f = f) (hg : conjugate g = g)
    (hfW : tsupport f ⊆ rightWedge) (hgW : tsupport g ⊆ leftWedge) : commutator m f g = 0 := by
  rw [commutator, twoPoint_comm_of_wedge m hf hg hfW hgW, sub_self]

end Wedges

end ProjectAinos.QuantumFieldTheory.FreeField
