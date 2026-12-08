/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.FreeField.Covariance
public import ProjectAinos.QuantumFieldTheory.LocalityExamples
public import ProjectAinos.SmoothGeometry.Minkowski.Reflection

/-! # The commutator of the free field under reflections

The commutator `C(f, g) = W(f, g) − W(g, f)` of the two-point function is `2i Im W(f, g)`
(`commutator_eq`). It is invariant under translations and orthochronous Lorentz transformations
of both tests, and for real tests it is **odd under time reversal**
`Θ (x₀, x⃗) = (−x₀, x⃗)` (`commutator_timeReversal`): the Fourier transform of a real test
satisfies `f̃(−p) = conj f̃(p)`, time reversal maps the future shell to the past shell, and the
parity `x⃗ ↦ −x⃗` preserves the measure of the shell.

Hence the commutator of two real tests vanishes when both tests are invariant under the same
time reflection, in any Lorentz frame and about any point (`commutator_eq_zero_of_timeReversal`,
`commutator_translate_lorentz`). Two even bump tests at equal times and spacelike separation
are an instance (`commutator_evenBump_spacePoint`).

The commutator of two spacelike separated real tests without a common reflection symmetry also
vanishes (`commutator_eq_zero_of_spacelikeSeparated` in `SpacelikeLocality`). That proof
continues the two-point function in a complex boost (`Wedge`) and needs neither the
Paley–Wiener–Schwartz theorem nor the finite propagation speed of the Klein–Gordon equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap InnerProductSpace

namespace ProjectAinos.QuantumFieldTheory.FreeField

open SpecialRelativity SmoothGeometry.Minkowski

/-! ### Time reversal and parity -/

theorem intervalQuadratic_unitVector_zero : intervalQuadratic (unitVector 0) = 1 := by
  rw [intervalQuadratic_apply, pair_unitVector_zero]
  simp [unitVector]

/-- Time reversal `(x₀, x⃗) ↦ (−x₀, x⃗)`, the reflection in the time direction. -/
def timeReversal : LorentzGroup 3 :=
  reflection (unitVector 0) (by rw [intervalQuadratic_unitVector_zero]; exact one_ne_zero)

theorem timeReversal_apply (x : Spacetime) (i : Fin 4) :
    timeReversal.val x i = flipSign i * x i := by
  change reflectionLinear (unitVector 0) x i = _
  rw [reflectionLinear_apply, intervalQuadratic_unitVector_zero, pair_unitVector_zero]
  by_cases hi : i = 0
  · subst hi; simp [unitVector, flipSign]; ring
  · simp [unitVector, flipSign, hi]

theorem timeReversal_mul_self : timeReversal * timeReversal = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  funext i
  change timeReversal.val (timeReversal.val x) i = x i
  rw [timeReversal_apply, timeReversal_apply, ← mul_assoc, flipSign_mul_self, one_mul]

theorem timeReversal_inv : timeReversal⁻¹ = timeReversal :=
  inv_eq_of_mul_eq_one_right timeReversal_mul_self

/-- The parity `(x₀, x⃗) ↦ (x₀, −x⃗)` as a linear map. -/
def parityLinear : Spacetime ≃ₗ[ℝ] Spacetime where
  toFun x i := -flipSign i * x i
  invFun x i := -flipSign i * x i
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by
    funext i
    change -flipSign i * (-flipSign i * x i) = x i
    rw [show -flipSign i * (-flipSign i * x i) = (flipSign i * flipSign i) * x i by ring,
      flipSign_mul_self, one_mul]
  right_inv x := by
    funext i
    change -flipSign i * (-flipSign i * x i) = x i
    rw [show -flipSign i * (-flipSign i * x i) = (flipSign i * flipSign i) * x i by ring,
      flipSign_mul_self, one_mul]

theorem time_parityLinear (x : Spacetime) : time (parityLinear x) = time x := by
  change -flipSign 0 * x 0 = x 0
  simp [flipSign]

theorem space_parityLinear (x : Spacetime) : space (parityLinear x) = -space x := by
  ext i
  change -flipSign i.succ * x i.succ = -x i.succ
  simp [flipSign, Fin.succ_ne_zero]

/-- The parity, an orthochronous Lorentz transformation. -/
def parity : orthochronousLorentzGroup 3 :=
  ⟨⟨parityLinear, fun v w => by
      rw [pair_apply, pair_apply, time_parityLinear, time_parityLinear, space_parityLinear,
        space_parityLinear, inner_neg_neg]⟩,
    fun v => by
      change ‖space (parityLinear v)‖ ≤ time (parityLinear v) ↔ ‖space v‖ ≤ time v
      rw [time_parityLinear, space_parityLinear, norm_neg]⟩

/-- The parity acts on the space momenta of the shell by `π ↦ −π`. -/
theorem action_parity (m : ℝ) (π : Fin 3 → ℝ) : FutureShell.action m parity π = -π := by
  funext i
  simp [FutureShell.action, FutureShell.spaceMomentum, parity, parityLinear,
    FutureShell.point, flipSign, Fin.succ_ne_zero]

/-! ### Real tests -/

/-- The Fourier transform of a real test satisfies `f̃(−p) = conj f̃(p)`. -/
theorem fourier_neg {f : Test} (hf : conjugate f = f) (p : Spacetime) :
    fourier f (-p) = star (fourier f p) := by
  rw [fourier_apply, fourier_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : star (f x) = f x := by rw [← conjugate_apply, hf]
  simp only [map_neg, map_mul, ← Complex.exp_conj, conj_ofReal, conj_I]
  rw [← Complex.star_def, hx]
  congr 2
  push_cast
  ring

theorem conjugate_translate (a : Spacetime) (f : Test) :
    conjugate (translate a f) = translate a (conjugate f) := by
  ext x; rfl

theorem conjugate_lorentz (L : LorentzGroup 3) (f : Test) :
    conjugate (lorentz L f) = lorentz L (conjugate f) := by
  ext x; rfl

/-! ### The commutator -/

variable (m : ℝ) [Fact (0 < m)]

/-- The commutator `C(f, g) = W(f, g) − W(g, f)` of the two-point function. -/
def commutator (f g : Test) : ℂ := twoPoint m f g - twoPoint m g f

/-- The commutator is `2i Im W(f, g)`. -/
theorem commutator_eq (f g : Test) : commutator m f g = 2 * I * (twoPoint m f g).im := by
  rw [commutator, ← star_twoPoint m f g]
  apply Complex.ext <;> simp
  ring

theorem commutator_translate (a : Spacetime) (f g : Test) :
    commutator m (translate a f) (translate a g) = commutator m f g := by
  simp only [commutator, twoPoint_translate]

theorem commutator_lorentz (L : orthochronousLorentzGroup 3) (f g : Test) :
    commutator m (lorentz L.val f) (lorentz L.val g) = commutator m f g := by
  simp only [commutator, twoPoint_lorentz]

omit [Fact (0 < m)] in
theorem shellPoint_neg (π : Fin 3 → ℝ) :
    timeReversal.val (shellPoint m π) = -shellPoint m (-π) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [timeReversal_apply]
    simp [shellPoint, FutureShell.point, FutureShell.energy, flipSign]
  · rw [timeReversal_apply]
    simp [shellPoint, FutureShell.point, flipSign, Fin.succ_ne_zero]

/-- **Time reversal exchanges the tests** of the two-point function of real tests. -/
theorem twoPoint_timeReversal {f g : Test} (hf : conjugate f = f) (hg : conjugate g = g) :
    twoPoint m (lorentz timeReversal f) (lorentz timeReversal g) = twoPoint m g f := by
  rw [twoPoint_eq_integral, twoPoint_eq_integral]
  simp only [fourier_lorentz, timeReversal_inv, shellPoint_neg, fourier_neg hf, fourier_neg hg,
    star_star]
  have h := FutureShell.integral_comp_action (m := m) parity
    (fun π => star (fourier g (shellPoint m π)) * fourier f (shellPoint m π))
    ((continuous_star.comp ((fourier g).continuous.comp FutureShell.continuous_point)).mul
      ((fourier f).continuous.comp FutureShell.continuous_point)).aestronglyMeasurable
  simp only [action_parity] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
  exact mul_comm _ _

/-- **The commutator of real tests is odd under time reversal.** -/
theorem commutator_timeReversal {f g : Test} (hf : conjugate f = f) (hg : conjugate g = g) :
    commutator m (lorentz timeReversal f) (lorentz timeReversal g) = -commutator m f g := by
  rw [commutator, commutator, twoPoint_timeReversal m hf hg, twoPoint_timeReversal m hg hf,
    neg_sub]

/-- Real tests that are both invariant under time reversal commute. -/
theorem commutator_eq_zero_of_timeReversal {f g : Test} (hf : conjugate f = f)
    (hg : conjugate g = g) (hΘf : lorentz timeReversal f = f)
    (hΘg : lorentz timeReversal g = g) : commutator m f g = 0 := by
  have h := commutator_timeReversal m hf hg
  rw [hΘf, hΘg] at h
  have h2 : (2 : ℂ) * commutator m f g = 0 := by rw [two_mul]; nth_rewrite 1 [h]; ring
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **In any frame and about any point**: real tests that are invariant under the same time
reflection commute. The tests are `a + L f₀` and `a + L g₀` for real `f₀`, `g₀` invariant under
time reversal. -/
theorem commutator_translate_lorentz (a : Spacetime) (L : orthochronousLorentzGroup 3)
    {f g : Test} (hf : conjugate f = f) (hg : conjugate g = g)
    (hΘf : lorentz timeReversal f = f) (hΘg : lorentz timeReversal g = g) :
    commutator m (translate a (lorentz L.val f)) (translate a (lorentz L.val g)) = 0 := by
  rw [commutator_translate, commutator_lorentz]
  exact commutator_eq_zero_of_timeReversal m hf hg hΘf hΘg

/-! ### Even bump tests at spacelike separation -/

/-- The even part `(f + f ∘ Θ)/2` of a test under time reversal. -/
def evenPart (f : Test) : Test := (1 / 2 : ℂ) • (f + lorentz timeReversal f)

theorem evenPart_apply (f : Test) (x : Spacetime) :
    evenPart f x = (1 / 2 : ℂ) * (f x + f (timeReversal.val x)) := by
  simp [evenPart, lorentz_apply, timeReversal_inv]
  ring

theorem conjugate_evenPart {f : Test} (hf : conjugate f = f) :
    conjugate (evenPart f) = evenPart f := by
  ext x
  rw [conjugate_apply, evenPart_apply, star_mul, star_add,
    ← conjugate_apply, ← conjugate_apply, hf]
  simp [mul_comm]

theorem timeReversal_timeReversal (x : Spacetime) :
    timeReversal.val (timeReversal.val x) = x := by
  change (timeReversal * timeReversal).val x = x
  rw [timeReversal_mul_self]
  rfl

theorem lorentz_timeReversal_evenPart (f : Test) :
    lorentz timeReversal (evenPart f) = evenPart f := by
  ext x
  rw [lorentz_apply, timeReversal_inv, evenPart_apply, evenPart_apply,
    timeReversal_timeReversal, add_comm (f (timeReversal.val x))]

theorem norm_timeReversal (x : Spacetime) : ‖timeReversal.val x‖ = ‖x‖ := by
  simp only [Pi.norm_def, timeReversal_apply]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  ext
  simp [flipSign]
  split_ifs <;> simp

/-- The even part of a bump test at time zero is supported in the same ball. -/
theorem tsupport_evenPart_bump {p : Spacetime} (hp : p 0 = 0) (r : ℝ) (hr : 0 < r) :
    tsupport (evenPart (bump p r hr)) ⊆ Metric.closedBall p r := by
  have hΘp : timeReversal.val p = p := by
    funext i
    rw [timeReversal_apply]
    by_cases hi : i = 0
    · subst hi; simp [flipSign, hp]
    · simp [flipSign, hi]
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hxb
  apply hx
  have hΘx : timeReversal.val x ∉ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← hΘp, ← map_sub, norm_timeReversal,
      ← dist_eq_norm]
    exact hxb
  rw [evenPart_apply, bump_eq_zero hr hxb, bump_eq_zero hr hΘx]
  simp

theorem conjugate_bump (p : Spacetime) (r : ℝ) (hr : 0 < r) :
    conjugate (bump p r hr) = bump p r hr := by
  ext x
  rw [conjugate_apply, bump_apply]
  exact Complex.conj_ofReal _

theorem spacePoint_zero (a : ℝ) : spacePoint a 0 = 0 := by
  simp [spacePoint]

/-- The even bump tests at the origin and at five units along a spatial axis are spacelike
separated. -/
theorem evenBump_spacePoint_spacelikeSeparated :
    SpacelikeSeparated (evenPart (bump 0 1 one_pos)) (evenPart (bump (spacePoint 5) 1 one_pos)) :=
  fun x hx y hy => bump_spacePoint_spacelikeSeparated x
    (by rw [tsupport_bump]; exact tsupport_evenPart_bump rfl 1 one_pos hx) y
    (by rw [tsupport_bump]; exact tsupport_evenPart_bump (spacePoint_zero 5) 1 one_pos hy)

theorem evenPart_bump_self {p : Spacetime} (hp : p 0 = 0) (r : ℝ) (hr : 0 < r) :
    evenPart (bump p r hr) p = 1 := by
  have hΘp : timeReversal.val p = p := by
    funext i
    rw [timeReversal_apply]
    by_cases hi : i = 0
    · subst hi; simp [flipSign, hp]
    · simp [flipSign, hi]
  rw [evenPart_apply, hΘp, bump_self]
  norm_num

/-- **A spacelike separated pair of nonzero real tests that commute.** -/
theorem commutator_evenBump_spacePoint :
    commutator m (evenPart (bump 0 1 one_pos)) (evenPart (bump (spacePoint 5) 1 one_pos)) = 0 :=
  commutator_eq_zero_of_timeReversal m (conjugate_evenPart (conjugate_bump _ _ _))
    (conjugate_evenPart (conjugate_bump _ _ _)) (lorentz_timeReversal_evenPart _)
    (lorentz_timeReversal_evenPart _)

end ProjectAinos.QuantumFieldTheory.FreeField
