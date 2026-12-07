/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients of the Kerr metric

The functions and coefficients of the Kerr metric in the Boyer–Lindquist co-ordinates
`(t, r, χ, φ)` with `χ = cos θ` (Landau–Lifshitz, §104, (104.1)), as rational functions of `r`
and `χ` with the mass `M` and the parameter `a`:
`Σ = r² + a²χ²` (`sig`), `Δ = r² − 2Mr + a²` (`del`), the radius `r₊ = M + √(M² − a²)` of the
outer horizon (`horizon`), and `g_tt` (`gtt`), `g_tφ` (`gtp`), `g_rr` (`grr`), `g_χχ` (`gcc`),
`g_φφ` (`gpp`).

* `sig_pos`, `del_pos`, `del_horizon`, `le_horizon`: `Σ > 0` for `r > 0`, `Δ > 0` outside the
  outer horizon, where it vanishes.
* `gtt_mul_gpp_sub_sq`, `gpp_pos`: `g_tt g_φφ − g_tφ² = −Δ(1 − χ²)` and `g_φφ > 0`.

The metric, its certified Christoffel symbols and the vacuum equations are in `Kerr.lean`, which
imports this module. A consumer of the formulas alone, such as the stationary far field
(`StationaryFarField.lean`), imports this module and does not depend on the generated
certificate. The coefficients are generated with the certificate by the scripts in
`experiments/kerr_certificate`.
-/

@[expose] public section

noncomputable section

namespace ProjectAinos.GeneralRelativity.Kerr

variable {M a : ℝ}

/-! ### The functions `Σ`, `Δ` and the outer horizon -/

/-- The function `Σ = r² + a²χ²` of the Kerr metric. -/
def sig (a r c : ℝ) : ℝ := r ^ 2 + a ^ 2 * c ^ 2

/-- The function `Δ = r² − 2Mr + a²` of the Kerr metric. -/
def del (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The radius `r₊ = M + √(M² − a²)` of the outer horizon. -/
def horizon (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- `Σ > 0` for `r > 0`. -/
theorem sig_pos (a c : ℝ) {r : ℝ} (hr : 0 < r) : 0 < sig a r c := by
  unfold sig
  positivity

/-- `Δ` vanishes at the outer horizon. -/
theorem del_horizon (ha : a ^ 2 ≤ M ^ 2) : del M a (horizon M a) = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by linarith)
  unfold del horizon
  linear_combination h

/-- The outer horizon lies outside `r = M`. -/
theorem le_horizon (M a : ℝ) : M ≤ horizon M a :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- `Δ > 0` outside the outer horizon: `Δ = (r − r₊)(r − r₋)` with `r₋ ≤ r₊`. -/
theorem del_pos (ha : a ^ 2 ≤ M ^ 2) {r : ℝ} (hr : horizon M a < r) : 0 < del M a r := by
  have h := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 by linarith)
  have hs := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  unfold horizon at hr
  have e : del M a r =
      (r - M - Real.sqrt (M ^ 2 - a ^ 2)) * (r - M + Real.sqrt (M ^ 2 - a ^ 2)) := by
    unfold del
    linear_combination h
  rw [e]
  exact mul_pos (by linarith) (by linarith)

/-! ### The coefficients -/

/-- The coefficient `g_tt = −(1 − 2Mr/Σ)` of the Kerr metric. -/
def gtt (M a r c : ℝ) : ℝ :=
  -(1 - 2 * M * r / sig a r c)

/-- The coefficient `g_tφ = −2Mar(1 − χ²)/Σ` of the Kerr metric. -/
def gtp (M a r c : ℝ) : ℝ :=
  -(2 * M * a * r * (1 - c ^ 2) / sig a r c)

/-- The coefficient `g_rr = Σ/Δ` of the Kerr metric. -/
def grr (M a r c : ℝ) : ℝ :=
  sig a r c / del M a r

/-- The coefficient `g_χχ = Σ/(1 − χ²)` of the Kerr metric. -/
def gcc (a r c : ℝ) : ℝ :=
  sig a r c / (1 - c ^ 2)

/-- The coefficient `g_φφ = (r² + a² + 2Ma²r(1 − χ²)/Σ)(1 − χ²)` of the Kerr metric. -/
def gpp (M a r c : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * (1 - c ^ 2) / sig a r c) * (1 - c ^ 2)

/-- `g_tt g_φφ − g_tφ² = −Δ(1 − χ²)`. -/
theorem gtt_mul_gpp_sub_sq {r c : ℝ} (hS : sig a r c ≠ 0) :
    gtt M a r c * gpp M a r c - gtp M a r c ^ 2 = -(del M a r * (1 - c ^ 2)) := by
  unfold gtt gpp gtp del
  field_simp
  unfold sig
  ring

/-- `g_φφ > 0` for `M ≥ 0`, `r > 0` and `χ² < 1`. -/
theorem gpp_pos (hM : 0 ≤ M) {r c : ℝ} (hr : 0 < r) (hc : 0 < 1 - c ^ 2) :
    0 < gpp M a r c := by
  have hS := sig_pos a c hr
  have h : 0 ≤ 2 * M * a ^ 2 * r * (1 - c ^ 2) / sig a r c :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg a))
      hr.le) hc.le) hS.le
  have h2 := pow_pos hr 2
  have h3 := sq_nonneg a
  unfold gpp
  exact mul_pos (by linarith) hc

end ProjectAinos.GeneralRelativity.Kerr
