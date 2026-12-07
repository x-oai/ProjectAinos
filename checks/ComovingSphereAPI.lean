/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import ProjectAinos.GeneralRelativity.ComovingSphere

/-! Public consumers of the common comoving metric of a centrally symmetric field
(Landau–Lifshitz, (103.1)): the data `A(τ, R)` and `r(τ, R)`, the domain, the diagonal metric with
its synchronous and orthogonal-slicing identities, and the spherical contract, exercised with flat
space in comoving spherical co-ordinates. Default elaborator options are intentional: these checks
must not rely on the implementation's transparency settings. Every statement is pinned with its
type. -/

noncomputable section

open Set TopologicalSpace

open scoped ContDiff

namespace ProjectAinos.GeneralRelativity.ComovingSphere

open SmoothGeometry CoordinateMetric

local notation "E" => MinkowskiModel 3

namespace Data

variable (D : Data)

example :
    Opens E :=
  D.domain

example {x : E} (hx : x ∈ D.domain) :
    (x 0, x 1) ∈ D.S :=
  mem_S hx

example {x : E} (hx : x ∈ D.domain) :
    0 < Real.sin (x 2) :=
  sin_pos_of_mem hx

example {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) D.S) :
    ContDiffOn ℝ ∞ (fun z : E => f (z 0) (z 1)) D.domain :=
  contDiffOn_lift hf

example (x : E) :
    D.coefficients x =
      ![-1, D.A (x 0) (x 1), D.r (x 0) (x 1) ^ 2, D.r (x 0) (x 1) ^ 2 * Real.sin (x 2) ^ 2] :=
  rfl

example (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => D.coefficients x i) D.domain :=
  contDiffOn_coefficients i

example :
    CoordinateMetric .timeNegative 3 D.domain :=
  D.metric

example (y : E) :
    D.metric.coefficient y = Matrix.diagonal (D.coefficients y) :=
  D.coefficient_metric y

example (y v w : E) :
    D.metric.form y v w = -(v 0 * w 0) + D.A (y 0) (y 1) * (v 1 * w 1) +
      D.r (y 0) (y 1) ^ 2 * (v 2 * w 2) +
        D.r (y 0) (y 1) ^ 2 * Real.sin (y 2) ^ 2 * (v 3 * w 3) :=
  D.metric_form_apply y v w

example :
    D.metric.IsSynchronous :=
  D.isSynchronous

example :
    D.metric.IsOrthogonalSlicing 1 :=
  D.isOrthogonalSlicing

example {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    D.coefficients x = D.coefficients y :=
  D.coefficients_eq_of_eq h0 h1 h2

example (x : E) :
    D.coefficients x 3 = D.coefficients x 2 * Real.sin (x 2) ^ 2 :=
  D.coefficients_three x

end Data

/-- Flat space in comoving spherical co-ordinates: `A = 1` and `r = R` on `R > 0`. -/
def flat : Data where
  S := {p | 0 < p.2}
  A _ _ := 1
  r _ R := R
  isOpen_S := isOpen_lt continuous_const continuous_snd
  contDiffOn_A := contDiffOn_const
  contDiffOn_r := contDiff_snd.contDiffOn
  A_pos _ _ := one_pos
  r_pos _ hp := hp

example :
    (![0, 1, Real.pi / 2, 0] : E) ∈ flat.domain :=
  ⟨show (0 : ℝ) < 1 from one_pos, by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩

-- The contract with concrete data: `ds² = −dτ² + dR² + R² (dθ² + sin²θ dφ²)`.
example (y v w : E) :
    flat.metric.form y v w = -(v 0 * w 0) + v 1 * w 1 + y 1 ^ 2 * (v 2 * w 2) +
      y 1 ^ 2 * Real.sin (y 2) ^ 2 * (v 3 * w 3) := by
  rw [flat.metric_form_apply]
  simp [flat]

example (x : E) (φ : ℝ) :
    flat.coefficients x = flat.coefficients (Function.update x 3 φ) :=
  flat.coefficients_eq_of_eq (by simp) (by simp) (by simp)

example :
    flat.metric.IsSynchronous ∧ flat.metric.IsOrthogonalSlicing 1 :=
  ⟨flat.isSynchronous, flat.isOrthogonalSlicing⟩

end ProjectAinos.GeneralRelativity.ComovingSphere
