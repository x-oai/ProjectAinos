/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-!
# Truncation of Schwartz functions

On a finite-dimensional real normed space `E`, a Schwartz function `f` is the limit in the
Schwartz topology of the compactly supported smooth functions
`truncate n f x = χ(x / (n + 1)) • f x`, where `χ` is a smooth bump equal to `1` on the closed
unit ball and to `0` outside the ball of radius `2` (`tendsto_truncate`). Mathlib's
`SchwartzMap.denseRange_toLpCLM` is the density of Schwartz functions in `Lᵖ`; this file gives
the density of compactly supported smooth functions in the Schwartz space, in the sequential
form that a continuous functional needs.

* `scaledBump n x = χ(x / (n + 1))` equals `1` for `‖x‖ ≤ n + 1` (`scaledBump_eq_one`), and its
  derivatives are bounded uniformly in `n` (`norm_iteratedFDeriv_scaledBump_le`).
* `truncate n f` has a compact support (`hasCompactSupport_truncate`) inside the support of `f`
  (`tsupport_truncate_subset`).
* `seminorm_truncate_sub_le`: each Schwartz seminorm of `truncate n f - f` is at most
  `C / (n + 1)`. The difference vanishes near the ball of radius `n + 1`; outside it the Leibniz
  rule bounds the derivatives, and one power of `‖x‖ ≥ n + 1` gives the factor `1 / (n + 1)`.
-/

@[expose] public section
noncomputable section

open Filter Topology SchwartzMap
open scoped ContDiff

namespace ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E) in
/-- The smooth bump equal to `1` on the closed unit ball and to `0` outside the ball of
radius `2`. -/
def unitBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
variable (E) in
theorem unitBump_rIn : (unitBump E).rIn = 1 := rfl

variable (E) in
/-- Each derivative of the unit bump is bounded. -/
theorem exists_bound_iteratedFDeriv_unitBump (i : ℕ) :
    ∃ B, ∀ x, ‖iteratedFDeriv ℝ i (unitBump E) x‖ ≤ B := by
  have hc : Continuous fun x => ‖iteratedFDeriv ℝ i (unitBump E) x‖ :=
    ((unitBump E).contDiff (n := i)).continuous_iteratedFDeriv'.norm
  obtain ⟨x₀, hx₀⟩ :=
    hc.exists_forall_ge_of_hasCompactSupport ((unitBump E).hasCompactSupport.iteratedFDeriv i).norm
  exact ⟨_, hx₀⟩

/-- The bump at the scale `n + 1`: `x ↦ χ(x / (n + 1))`. -/
def scaledBump (n : ℕ) (x : E) : ℝ := unitBump E (((n : ℝ) + 1)⁻¹ • x)

theorem scaledBump_eq_comp (n : ℕ) :
    (scaledBump n : E → ℝ) =
      unitBump E ∘ (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) := rfl

theorem contDiff_scaledBump (n : ℕ) : ContDiff ℝ ∞ (scaledBump n : E → ℝ) := by
  rw [scaledBump_eq_comp]
  exact (unitBump E).contDiff.comp (ContinuousLinearMap.contDiff _)

theorem hasCompactSupport_scaledBump (n : ℕ) : HasCompactSupport (scaledBump n : E → ℝ) :=
  (unitBump E).hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

theorem scaledBump_eq_one (n : ℕ) {x : E} (hx : ‖x‖ ≤ (n : ℝ) + 1) : scaledBump n x = 1 := by
  apply (unitBump E).one_of_mem_closedBall
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [mem_closedBall_zero_iff, unitBump_rIn, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
    inv_mul_le_iff₀ hn, mul_one]
  exact hx

/-- The derivatives of `scaledBump n` are bounded by those of the unit bump. -/
theorem norm_iteratedFDeriv_scaledBump_le (n i : ℕ) {B : ℝ}
    (hB : ∀ y, ‖iteratedFDeriv ℝ i (unitBump E) y‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ i (scaledBump n) x‖ ≤ B := by
  set L : E →L[ℝ] E := ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hL : ‖L‖ ≤ 1 := by
    calc ‖L‖ ≤ ‖((n : ℝ) + 1)⁻¹‖ * ‖ContinuousLinearMap.id ℝ E‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · rw [norm_inv, Real.norm_of_nonneg hn.le]
            exact inv_le_one_of_one_le₀ (by simp)
          · exact ContinuousLinearMap.norm_id_le
      _ = 1 := one_mul 1
  rw [scaledBump_eq_comp, L.iteratedFDeriv_comp_right ((unitBump E).contDiff (n := i)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ i (unitBump E) (L x)‖ * ‖L‖ ^ i ≤ B * 1 :=
        mul_le_mul (hB _) (pow_le_one₀ (norm_nonneg _) hL) (by positivity)
          ((norm_nonneg _).trans (hB 0))
    _ = B := mul_one B

/-- The truncation of a Schwartz function at the radius `n + 1`. -/
def truncate (n : ℕ) (f : 𝓢(E, F)) : 𝓢(E, F) :=
  ((hasCompactSupport_scaledBump n).smul_right (f' := f)).toSchwartzMap
    ((contDiff_scaledBump n).smul (f.smooth ⊤))

theorem truncate_apply (n : ℕ) (f : 𝓢(E, F)) (x : E) :
    truncate n f x = scaledBump n x • f x := rfl

theorem hasCompactSupport_truncate (n : ℕ) (f : 𝓢(E, F)) :
    HasCompactSupport (truncate n f) :=
  (hasCompactSupport_scaledBump n).smul_right

theorem tsupport_truncate_subset (n : ℕ) (f : 𝓢(E, F)) :
    tsupport (truncate n f) ⊆ tsupport f :=
  tsupport_smul_subset_right (scaledBump n) f

/-- The truncation agrees with the function near each point of the open ball of radius
`n + 1`. -/
theorem truncate_sub_eventuallyEq (n : ℕ) (f : 𝓢(E, F)) {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    ⇑(truncate n f - f) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  rw [sub_apply, truncate_apply, scaledBump_eq_one n (mem_ball_zero_iff.1 hy).le, one_smul,
    sub_self, Pi.zero_apply]

/-- **Each Schwartz seminorm of `truncate n f - f` is `O(1 / (n + 1))`.** -/
theorem seminorm_truncate_sub_le (k l : ℕ) (f : 𝓢(E, F)) :
    ∃ C, ∀ n : ℕ, SchwartzMap.seminorm ℝ k l (truncate n f - f) ≤ C / ((n : ℝ) + 1) := by
  choose B hB using exists_bound_iteratedFDeriv_unitBump E
  set S : ℕ → ℝ := fun j => SchwartzMap.seminorm ℝ (k + 1) j f with hSdef
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
  have hS0 : ∀ j, 0 ≤ S j := fun j => apply_nonneg _ _
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B i * S (l - i) + S l :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hB0 i))
      (hS0 _)) (hS0 l)
  refine ⟨∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B i * S (l - i) + S l, fun n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine seminorm_le_bound ℝ k l _ (div_nonneg hC0 hn.le) fun x => ?_
  rcases lt_or_ge ‖x‖ ((n : ℝ) + 1) with hx | hx
  · rw [((truncate_sub_eventuallyEq n f hx).iteratedFDeriv ℝ l).eq_of_nhds]
    simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact div_nonneg hC0 hn.le
  have hj : ∀ j, ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ S j / ((n : ℝ) + 1) := by
    intro j
    rw [le_div_iff₀ hn]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ * ((n : ℝ) + 1)
        ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ * ‖x‖ := by gcongr
      _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ j f x‖ := by ring
      _ ≤ S j := le_seminorm ℝ (k + 1) j f x
  have hsm : ∀ g : 𝓢(E, F), ContDiffAt ℝ l g x := fun g =>
    ((g.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
  have hsub : iteratedFDeriv ℝ l ⇑(truncate n f - f) x =
      iteratedFDeriv ℝ l (fun y => scaledBump n y • f y) x - iteratedFDeriv ℝ l f x :=
    iteratedFDeriv_sub_apply (hsm (truncate n f)) (hsm f)
  have hleib := norm_iteratedFDeriv_smul_le (contDiff_scaledBump n) (f.smooth ⊤) x
    (n := l) (by exact_mod_cast le_top)
  have hsum : ‖iteratedFDeriv ℝ l (fun y => scaledBump n y • f y) x‖ ≤
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (l - i) f x‖ := by
    refine hleib.trans (Finset.sum_le_sum fun i _ => ?_)
    gcongr
    exact norm_iteratedFDeriv_scaledBump_le n i (hB i) x
  rw [hsub]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun y => scaledBump n y • f y) x -
        iteratedFDeriv ℝ l f x‖
      ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * B i * ‖iteratedFDeriv ℝ (l - i) f x‖ +
          ‖iteratedFDeriv ℝ l f x‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hsum le_rfl)
    _ = ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * B i * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (l - i) f x‖) +
          ‖x‖ ^ k * ‖iteratedFDeriv ℝ l f x‖ := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B i * (S (l - i) / ((n : ℝ) + 1)) +
          S l / ((n : ℝ) + 1) := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (hj l)
        exact mul_le_mul_of_nonneg_left (hj _) (mul_nonneg (by positivity) (hB0 i))
    _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B i * S (l - i) + S l) /
          ((n : ℝ) + 1) := by
        rw [add_div, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring

/-- **Compactly supported truncations converge to a Schwartz function in the Schwartz
topology.** -/
theorem tendsto_truncate (f : 𝓢(E, F)) :
    Tendsto (fun n : ℕ => truncate n f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, l⟩ ε hε
  obtain ⟨C, hC⟩ := seminorm_truncate_sub_le k l f
  have h0 : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  filter_upwards [h0.eventually (eventually_lt_nhds (by rwa [mul_zero]))] with n hn
  rw [schwartzSeminormFamily_apply]
  exact (hC n).trans_lt (by rwa [mul_one_div] at hn)

end ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation
