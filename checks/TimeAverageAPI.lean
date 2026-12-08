/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ProjectAinos.SpecialFunctions.TimeAverage

/-! Public API of the Cesàro averages of oscillating exponentials, shared by the equilibration
of Topic 9. -/

open Matrix
open scoped ComplexOrder Kronecker
open ProjectAinos.SpecialFunctions

universe u_1

noncomputable example :
    (ℝ → ℂ) → ℝ → ℂ :=
  @ProjectAinos.SpecialFunctions.cesaroAverage

example :
    ∀ (c : ℂ) {T : ℝ}, T ≠ (0 : ℝ) → cesaroAverage (fun _ => c) T = c :=
  @ProjectAinos.SpecialFunctions.cesaroAverage_const

example :
    ∀ (f : ℝ → ℂ) (c : ℂ) (T : ℝ), cesaroAverage (fun t => f t * c) T = cesaroAverage f T * c :=
  @ProjectAinos.SpecialFunctions.cesaroAverage_mul_const

example :
    ∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, Continuous (f i)) →
        ∀ (T : ℝ), cesaroAverage (fun t => ∑ i ∈ s, f i t) T = ∑ i ∈ s, cesaroAverage (f i) T :=
  @ProjectAinos.SpecialFunctions.cesaroAverage_sum

example :
    ∀ {ω : ℝ},
      ω ≠ (0 : ℝ) →
        ∀ (T : ℝ),
          ∫ (t : ℝ) in (0 : ℝ)..T, Complex.exp (Complex.I * (↑ω : ℂ) * (↑t : ℂ)) =
            (Complex.exp (Complex.I * (↑ω : ℂ) * (↑T : ℂ)) - (1 : ℂ)) / (Complex.I * (↑ω : ℂ)) :=
  @ProjectAinos.SpecialFunctions.integral_exp_I_mul

example :
    ∀ {ω : ℝ},
      ω ≠ (0 : ℝ) →
        ∀ (T : ℝ),
          ‖∫ (t : ℝ) in (0 : ℝ)..T, Complex.exp (Complex.I * (↑ω : ℂ) * (↑t : ℂ))‖ ≤
            (2 : ℝ) / |ω| :=
  @ProjectAinos.SpecialFunctions.norm_integral_exp_I_mul_le

example :
    ∀ (ω : ℝ),
      Filter.Tendsto (cesaroAverage fun t => Complex.exp (Complex.I * (↑ω : ℂ) * (↑t : ℂ)))
        Filter.atTop (nhds (if ω = (0 : ℝ) then (1 : ℂ) else (0 : ℂ))) :=
  @ProjectAinos.SpecialFunctions.tendsto_cesaroAverage_exp
