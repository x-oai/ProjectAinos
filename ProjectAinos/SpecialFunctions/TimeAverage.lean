/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Cesàro averages of oscillating exponentials

The Cesàro average of `f` over `[0, T]` is `T⁻¹ ∫₀ᵀ f`. For the oscillation `e^{iωt}` with real
frequency `ω` it tends, as `T → ∞`, to `1` when `ω = 0` and to `0` otherwise: the integral of a
nonzero frequency stays bounded by `2 / |ω|`.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace ProjectAinos.SpecialFunctions

/-- The Cesàro average `T⁻¹ ∫₀ᵀ f` of a complex function over `[0, T]`. -/
def cesaroAverage (f : ℝ → ℂ) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f t

theorem cesaroAverage_const (c : ℂ) {T : ℝ} (hT : T ≠ 0) :
    cesaroAverage (fun _ => c) T = c := by
  rw [cesaroAverage, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hT), one_mul]

/-- The Cesàro average is linear over finite sums of continuous functions. -/
theorem cesaroAverage_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (T : ℝ) :
    cesaroAverage (fun t => ∑ i ∈ s, f i t) T = ∑ i ∈ s, cesaroAverage (f i) T := by
  rw [cesaroAverage, intervalIntegral.integral_finsetSum
    (fun i hi => (hf i hi).intervalIntegrable _ _), Finset.mul_sum]
  rfl

theorem cesaroAverage_mul_const (f : ℝ → ℂ) (c : ℂ) (T : ℝ) :
    cesaroAverage (fun t => f t * c) T = cesaroAverage f T * c := by
  rw [cesaroAverage, cesaroAverage, intervalIntegral.integral_mul_const, mul_assoc]

/-- The integral of a nonzero frequency over `[0, T]`. -/
theorem integral_exp_I_mul {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t) =
      (Complex.exp (Complex.I * ω * T) - 1) / (Complex.I * ω) := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω)
  rw [integral_exp_mul_complex hc]
  simp

theorem norm_integral_exp_I_mul_le {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)‖ ≤ 2 / |ω| := by
  rw [integral_exp_I_mul hω, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  gcongr
  calc ‖Complex.exp (Complex.I * ω * T) - 1‖ ≤ ‖Complex.exp (Complex.I * ω * T)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by
      rw [show Complex.I * (ω : ℂ) * T = ((ω * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_one]
      norm_num

/-- **Cesàro averages of oscillations.** As `T → ∞` the average of `e^{iωt}` over `[0, T]`
tends to `1` for `ω = 0` and to `0` for `ω ≠ 0`. -/
theorem tendsto_cesaroAverage_exp (ω : ℝ) :
    Tendsto (cesaroAverage fun t => Complex.exp (Complex.I * ω * t)) atTop
      (𝓝 (if ω = 0 then 1 else 0)) := by
  split_ifs with hω
  · subst hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact (cesaroAverage_const 1 hT.ne').symm
  · refine squeeze_zero_norm' ?_ ((tendsto_inv_atTop_zero.const_mul (2 / |ω|)).trans
      (by rw [mul_zero]))
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [cesaroAverage, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_integral_exp_I_mul_le hω T) (inv_nonneg.mpr hT.le)

end ProjectAinos.SpecialFunctions
