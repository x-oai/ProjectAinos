/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Unit charge profiles

The profile `η` of a rigid charge distribution `e η(x − r)` on `ℝ³` (Landau–Lifshitz, *The
Classical Theory of Fields*, §§65, 75) enters the point limit of the interaction of Darwin and the
self-force of a rigid charge through the same properties: smoothness, nonnegativity, evenness, a
support in a ball and the total charge one. `UnitProfile b η` bundles them, with the radius `b` of
the ball.

* `UnitProfile.continuous`, `UnitProfile.hasCompactSupport`: the consequences used by the
  kernel integrals.
* `UnitProfile.radius_nonneg`: the radius of a unit profile is nonnegative, since a profile that
  vanishes everywhere has the total charge zero.
* `UnitProfile.exists_pos`: a unit profile is positive somewhere.

Isotropy, the invariance `η (f x) = η x` under the linear isometries `f` of space, is not part of
the structure: the results that use it, such as the isotropic mass tensor of a rigid charge, take
it as an additional hypothesis. The instances are the normalized bumps of the electrodynamics
development (`Electrodynamics.unitProfile_pointBump`,
`Electrodynamics.RadiationReaction.unitProfile_radialBump`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ProjectAinos.SmoothGeometry.Wave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **A unit charge profile of radius `b`** on `ℝ³`: a smooth, nonnegative, even function that
vanishes outside the closed ball of radius `b` and has the total charge one. -/
structure UnitProfile (b : ℝ) (η : E3 → ℝ) : Prop where
  /-- The profile is smooth. -/
  contDiff : ContDiff ℝ ∞ η
  /-- The profile is nonnegative. -/
  nonneg : ∀ z, 0 ≤ η z
  /-- The profile vanishes outside the closed ball of radius `b`. -/
  eq_zero : ∀ z : E3, b < ‖z‖ → η z = 0
  /-- The profile is even. -/
  even : ∀ z, η (-z) = η z
  /-- The total charge is one. -/
  integral_eq_one : ∫ z, η z = 1

namespace UnitProfile

variable {b : ℝ} {η : E3 → ℝ}

theorem continuous (hη : UnitProfile b η) : Continuous η :=
  hη.contDiff.continuous

theorem hasCompactSupport (hη : UnitProfile b η) : HasCompactSupport η :=
  HasCompactSupport.intro (isCompact_closedBall 0 b) fun z hz =>
    hη.eq_zero z (by simpa using hz)

/-- The radius of a unit profile is nonnegative: for `b < 0` the profile vanishes everywhere. -/
theorem radius_nonneg (hη : UnitProfile b η) : 0 ≤ b := by
  by_contra hb
  have h0 : η = 0 := funext fun z => hη.eq_zero z (by linarith [norm_nonneg z])
  have h1 := hη.integral_eq_one
  simp [h0] at h1

/-- A unit profile is positive somewhere. -/
theorem exists_pos (hη : UnitProfile b η) : ∃ x, 0 < η x := by
  by_contra h
  push Not at h
  have h0 : η = 0 := funext fun z => le_antisymm (h z) (hη.nonneg z)
  have h1 := hη.integral_eq_one
  simp [h0] at h1

end UnitProfile

end ProjectAinos.SmoothGeometry.Wave
