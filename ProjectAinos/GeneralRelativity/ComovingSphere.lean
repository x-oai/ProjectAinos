/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.SmoothGeometry.Lorentzian.DiagonalMetric
public import ProjectAinos.SmoothGeometry.Lorentzian.OrthogonalSlicing
public import ProjectAinos.SmoothGeometry.Lorentzian.Synchronous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Centrally symmetric metrics in a comoving synchronous frame

Landau–Lifshitz, (103.1): in the co-ordinates `(τ, R, θ, φ)` the metric
`ds² = −dτ² + A(τ, R) dR² + r(τ, R)² (dθ² + sin²θ dφ²)` with coefficients that are functions of
the time and the shell label only.

* `Data`: an open set `S` of `(τ, R)` and the coefficients `A = g_RR` and the areal radius `r`,
  smooth and positive on `S`; `domain`: `(τ, R) ∈ S`, `0 < θ < π`.
* `metric`: the diagonal Lorentz metric `diag(−1, A, r², r² sin²θ)` on the domain;
  `coefficient_metric`, `metric_form_apply`, `isSynchronous`, `isOrthogonalSlicing`.
* `coefficients_eq_of_eq`, `coefficients_three`: **the spherical contract**: the coefficients at
  two points with the same `(τ, R, θ)` agree, and the angular part is `r²` times the round metric.

`Tolman.Data` specializes this metric with `A = e^λ` and the additional condition `∂_R r > 0`;
`Collapse.ComovingData` is the broader class of shell data whose coefficients may depend on all
four co-ordinates, and `Collapse.ComovingData.ofSphere` embeds `Data` into it.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped ContDiff

namespace ProjectAinos.GeneralRelativity.ComovingSphere

open SmoothGeometry CoordinateMetric

local notation "E" => MinkowskiModel 3

/-- **The data of a centrally symmetric metric in a comoving synchronous frame**: an open set
`S` of co-ordinates `(τ, R)` and two functions `A(τ, R) = g_RR` and `r(τ, R)`, smooth and
positive on `S`. -/
structure Data where
  /-- The open set of co-ordinates `(τ, R)`. -/
  S : Set (ℝ × ℝ)
  /-- The radial coefficient `A(τ, R) = g_RR`. -/
  A : ℝ → ℝ → ℝ
  /-- The areal radius `r(τ, R)`. -/
  r : ℝ → ℝ → ℝ
  /-- The set of co-ordinates is open. -/
  isOpen_S : IsOpen S
  /-- `A` is smooth on `S`. -/
  contDiffOn_A : ContDiffOn ℝ ∞ (Function.uncurry A) S
  /-- `r` is smooth on `S`. -/
  contDiffOn_r : ContDiffOn ℝ ∞ (Function.uncurry r) S
  /-- The radial coefficient is positive on `S`. -/
  A_pos : ∀ p ∈ S, 0 < A p.1 p.2
  /-- The areal radius is positive on `S`. -/
  r_pos : ∀ p ∈ S, 0 < r p.1 p.2

namespace Data

variable (D : Data)

/-- The domain `(τ, R) ∈ S`, `0 < θ < π` in the co-ordinates `(τ, R, θ, φ)`. -/
def domain : Opens E :=
  ⟨{x | (x 0, x 1) ∈ D.S ∧ 0 < x 2 ∧ x 2 < Real.pi},
    (D.isOpen_S.preimage ((continuous_apply 0).prodMk (continuous_apply 1))).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const))⟩

variable {D} {x : E}

/-- The co-ordinates `(τ, R)` of a point of the domain lie in `S`. -/
theorem mem_S (hx : x ∈ D.domain) : (x 0, x 1) ∈ D.S := hx.1

/-- `sin θ > 0` on the domain. -/
theorem sin_pos_of_mem (hx : x ∈ D.domain) : 0 < Real.sin (x 2) :=
  Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2

/-- A smooth function of `(τ, R)` on `S` is smooth on the domain. -/
theorem contDiffOn_lift {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) D.S) :
    ContDiffOn ℝ ∞ (fun z : E => f (z 0) (z 1)) D.domain := by
  have hπ : ContDiff ℝ ∞ fun z : E => ((z 0, z 1) : ℝ × ℝ) :=
    (contDiff_apply ℝ (fun _ => ℝ) 0).prodMk (contDiff_apply ℝ (fun _ => ℝ) 1)
  exact hf.comp hπ.contDiffOn fun z hz => mem_S hz

variable (D) in
/-- The diagonal coefficients `(−1, A, r², r² sin²θ)`. -/
def coefficients (x : E) : Fin 4 → ℝ :=
  ![-1, D.A (x 0) (x 1), D.r (x 0) (x 1) ^ 2, D.r (x 0) (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/-- The coefficients are smooth on the domain. -/
theorem contDiffOn_coefficients (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => D.coefficients x i) D.domain := by
  have hθ : ContDiff ℝ ∞ fun x : E => x 2 := contDiff_apply ℝ (fun _ => ℝ) 2
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_lift D.contDiffOn_A
  · exact (contDiffOn_lift D.contDiffOn_r).pow 2
  · exact ((contDiffOn_lift D.contDiffOn_r).pow 2).mul (hθ.sin.pow 2).contDiffOn

variable (D) in
/-- **The comoving metric** `ds² = −dτ² + A dR² + r² (dθ² + sin²θ dφ²)` on the domain. -/
def metric : CoordinateMetric .timeNegative 3 D.domain :=
  ofDiagonal D.coefficients contDiffOn_coefficients
    (fun x _ => by
      simp only [coefficients, LorentzConvention.timeSign_timeNegative, Matrix.cons_val_zero]
      norm_num)
    (fun x hx α => by
      have hA := D.A_pos _ (mem_S hx)
      have hr := D.r_pos _ (mem_S hx)
      have hs := sin_pos_of_mem hx
      fin_cases α <;> simp [coefficients] <;> positivity)

variable (D) in
/-- The matrix of coefficients of the metric is `diag(−1, A, r², r² sin²θ)`. -/
theorem coefficient_metric (y : E) :
    D.metric.coefficient y = Matrix.diagonal (D.coefficients y) :=
  coefficient_ofDiagonal _ _ _ _ y

variable (D) in
/-- The form of the metric: `g(v, w) = −v⁰w⁰ + A v¹w¹ + r² v²w² + r² sin²θ v³w³`. -/
theorem metric_form_apply (y v w : E) :
    D.metric.form y v w = -(v 0 * w 0) + D.A (y 0) (y 1) * (v 1 * w 1) +
      D.r (y 0) (y 1) ^ 2 * (v 2 * w 2) +
        D.r (y 0) (y 1) ^ 2 * Real.sin (y 2) ^ 2 * (v 3 * w 3) := by
  have h4 (f : Fin (3 + 1) → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  rw [metric, ofDiagonal_form, diagonalForm_apply, h4]
  simp [coefficients]
  ring

variable (D) in
/-- **The frame is synchronous**: `g₀₀ = −1` and `g₀α = 0`. -/
theorem isSynchronous : D.metric.IsSynchronous := by
  intro z _
  refine ⟨?_, fun α => ?_⟩
  · rw [coefficient_metric, Matrix.diagonal_apply_eq]
    rfl
  · rw [coefficient_metric, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero α).symm]

variable (D) in
/-- The shells `R = const` are an orthogonal slicing. -/
theorem isOrthogonalSlicing : D.metric.IsOrthogonalSlicing 1 :=
  isOrthogonalSlicing_ofDiagonal _ _ _ _ 1

variable (D) in
/-- **The spherical contract**: the coefficients depend on `(τ, R, θ)` only, not on `φ`. -/
theorem coefficients_eq_of_eq {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    D.coefficients x = D.coefficients y := by
  simp [coefficients, h0, h1, h2]

variable (D) in
/-- The angular part is `r²` times the round metric `dθ² + sin²θ dφ²`. -/
theorem coefficients_three (x : E) :
    D.coefficients x 3 = D.coefficients x 2 * Real.sin (x 2) ^ 2 := by
  simp [coefficients]

end Data

end ProjectAinos.GeneralRelativity.ComovingSphere
