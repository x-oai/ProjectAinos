/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.RingTheory.Complex
public import ProjectAinos.SmoothAlgebra.FreeCalculus
public import ProjectAinos.SmoothAlgebra.Poisson.Free
public import ProjectAinos.QuantumMechanics.Finite.Dynamics

/-! # The qubit projective space in an affine chart

The ray of `ψ = (1, z)` with `z = x + i y` is a point of the affine chart of `ℂP¹`. The chart
ring is the free C∞-ring on `x` and `y`, that is the smooth functions on `ℝ²`. On it:

* `fubiniStudy ħ` is the Poisson structure with `{x, y} = (1 + x² + y²)² / (2ħ)`, the Fubini–Study
  structure with its scale and sign fixed by quantum mechanics;
* `expectation A` is `⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩` for a Hermitian `A`;
* `{f_A, f_B} = f_{[A, B]/(iħ)}`: the bracket of expectations is the expectation of the
  commutator;
* for any curve with `iħ v' = H v` and `v₀ ≠ 0`, the chart point `v₁ / v₀` follows the
  Hamiltonian vector field of `f_H`;
* the transition `w = 1 / z` to the other chart preserves the Fubini–Study area density.
-/

@[expose] public section
noncomputable section

open Matrix

namespace ProjectAinos.QuantumMechanics.Finite.ProjectiveChart

open SmoothAlgebra SmoothAlgebra.FreeSmoothRing SmoothAlgebra.SmoothRing

/-- The ring of smooth functions on the affine chart `ℝ² ≅ ℂ`. -/
abbrev Chart := FreeSmoothRing (Fin 2)

/-- The coordinate `x = Re z`. -/
def cx : Chart := generator 0

/-- The coordinate `y = Im z`. -/
def cy : Chart := generator 1

/-- `1 + x² + y² = ⟨ψ, ψ⟩`. -/
def rsq : Chart := 1 + cx * cx + cy * cy

theorem one_add_mul_self_pos (s t : ℝ) : 0 < 1 + s * s + t * t :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg s))
    (mul_self_nonneg t)

/-- The smooth operation `(s, t) ↦ (1 + s² + t²)⁻¹`. -/
def invRsqOp : SmoothOperation 2 :=
  SmoothOperation.ofContDiff (fun w : Fin 2 → ℝ => (1 + w 0 * w 0 + w 1 * w 1)⁻¹)
    (ContDiff.inv (by fun_prop) fun w => (one_add_mul_self_pos (w 0) (w 1)).ne')

/-- The smooth function `(1 + x² + y²)⁻¹`. -/
def invRsq : Chart := op invRsqOp fun i => generator i

@[simp] theorem cx_val (p : Fin 2 → ℝ) : (cx : (Fin 2 → ℝ) → ℝ) p = p 0 := rfl

@[simp] theorem cy_val (p : Fin 2 → ℝ) : (cy : (Fin 2 → ℝ) → ℝ) p = p 1 := rfl

@[simp] theorem invRsq_val (p : Fin 2 → ℝ) :
    (invRsq : (Fin 2 → ℝ) → ℝ) p = (1 + p 0 * p 0 + p 1 * p 1)⁻¹ := rfl

@[simp] theorem algebraMap_val (r : ℝ) (p : Fin 2 → ℝ) :
    (algebraMap ℝ Chart r : (Fin 2 → ℝ) → ℝ) p = r := rfl

theorem invRsq_mul_rsq : invRsq * rsq = 1 := by
  apply Subtype.ext
  funext p
  have h := one_add_mul_self_pos (p 0) (p 1)
  simp only [rsq, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one, Pi.mul_apply,
    Pi.add_apply, Pi.one_apply, invRsq_val, cx_val, cy_val]
  field_simp

theorem partialDerivation_rsq (a : Fin 2) :
    partialDerivation a rsq = algebraMap ℝ Chart 2 *
      (cx * partialDerivation a cx + cy * partialDerivation a cy) := by
  simp only [rsq, SmoothDerivation.map_add, SmoothDerivation.map_mul, SmoothDerivation.map_one,
    smul_eq_mul, map_ofNat]
  ring

theorem partialDerivation_invRsq (a : Fin 2) :
    partialDerivation a invRsq = -(invRsq * invRsq * partialDerivation a rsq) := by
  have h := congrArg (partialDerivation a) invRsq_mul_rsq
  rw [SmoothDerivation.map_mul, SmoothDerivation.map_one, smul_eq_mul, smul_eq_mul] at h
  have h2 : partialDerivation a invRsq =
      partialDerivation a invRsq * (invRsq * rsq) := by rw [invRsq_mul_rsq, mul_one]
  rw [h2]
  linear_combination invRsq * h

/-- The Fubini–Study bracket of the coordinates, `{x, y} = (1 + x² + y²)² / (2ħ)`. -/
def fsBracketXY (ħ : ℝ) : Chart := algebraMap ℝ Chart (2 * ħ)⁻¹ * (rsq * rsq)

/-- The Fubini–Study bivector in the chart. -/
def fsBivector (ħ : ℝ) : Fin 2 → Fin 2 → Chart := ![![0, fsBracketXY ħ], ![-fsBracketXY ħ, 0]]

theorem fsBivector_skew (ħ : ℝ) (a b : Fin 2) : fsBivector ħ a b = -fsBivector ħ b a := by
  fin_cases a <;> fin_cases b <;> simp [fsBivector]

/-- **The Fubini–Study Poisson structure** on the chart, `{x, y} = (1 + x² + y²)² / (2ħ)`. -/
def fubiniStudy (ħ : ℝ) : PoissonStructure Chart :=
  poissonOfCoordinates (fsBivector ħ) (fsBivector_skew ħ) fun a b c => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [fsBivector, AlmostPoissonStructure.bracket_neg_left]

theorem fubiniStudy_bracket (ħ : ℝ) (f g : Chart) :
    (fubiniStudy ħ).bracket f g = fsBracketXY ħ *
      (partialDerivation 0 f * partialDerivation 1 g -
        partialDerivation 1 f * partialDerivation 0 g) := by
  change (almostPoisson (fsBivector ħ) (fsBivector_skew ħ)).bracket f g = _
  rw [almostPoisson_bracket]
  simp [Fin.sum_univ_two, fsBivector]
  ring

/-- The expectation `⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩` at `ψ = (1, x + i y)`, written with the entries of `A` on
and above the diagonal. For a Hermitian `A` it is the quantum expectation
(`expectation_val`). -/
def expectation (A : Matrix (Fin 2) (Fin 2) ℂ) : Chart :=
  (algebraMap ℝ Chart (A 0 0).re + algebraMap ℝ Chart (2 * (A 0 1).re) * cx -
    algebraMap ℝ Chart (2 * (A 0 1).im) * cy +
    algebraMap ℝ Chart (A 1 1).re * (cx * cx + cy * cy)) * invRsq

/-- The vector `ψ = (1, x + i y)` of a chart point. -/
def chartKet (p : Fin 2 → ℝ) : Fin 2 → ℂ := ![1, (p 0 : ℂ) + (p 1 : ℂ) * Complex.I]

/-- A Hermitian `2 × 2` matrix in terms of four real numbers. -/
theorem exists_eq_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃ a b₁ b₂ d : ℝ, A = !![(a : ℂ), b₁ + b₂ * Complex.I; b₁ - b₂ * Complex.I, d] := by
  have h10 : A 1 0 = star (A 0 1) := (hA.apply 1 0).symm
  have h00 : (A 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hA.apply 0 0)
  have h11 : (A 1 1).im = 0 := Complex.conj_eq_iff_im.mp (hA.apply 1 1)
  refine ⟨(A 0 0).re, (A 0 1).re, (A 0 1).im, (A 1 1).re, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h00, h10, h11]

/-- **The chart function is the quantum expectation.** -/
theorem expectation_val {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (p : Fin 2 → ℝ) :
    (expectation A : (Fin 2 → ℝ) → ℝ) p =
      (star (chartKet p) ⬝ᵥ (A *ᵥ chartKet p)).re / (star (chartKet p) ⬝ᵥ chartKet p).re := by
  obtain ⟨a, b₁, b₂, d, rfl⟩ := exists_eq_of_isHermitian hA
  simp [expectation, chartKet, dotProduct, mulVec, Fin.sum_univ_two]
  ring

@[simp] theorem partialDerivation_zero_cx : partialDerivation 0 cx = 1 :=
  partialDerivation_generator_self 0

@[simp] theorem partialDerivation_one_cx : partialDerivation 1 cx = 0 :=
  partialDerivation_generator_of_ne (by decide)

@[simp] theorem partialDerivation_zero_cy : partialDerivation 0 cy = 0 :=
  partialDerivation_generator_of_ne (by decide)

@[simp] theorem partialDerivation_one_cy : partialDerivation 1 cy = 1 :=
  partialDerivation_generator_self 1

/-- **Brackets of expectations.** For Hermitian `A` and `B`,
`{f_A, f_B} = f_{[A, B] / (iħ)}`. -/
theorem bracket_expectation {ħ : ℝ} (hħ : ħ ≠ 0) {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (fubiniStudy ħ).bracket (expectation A) (expectation B) =
      expectation ((Complex.I * ħ)⁻¹ • (A * B - B * A)) := by
  obtain ⟨a, b₁, b₂, d, rfl⟩ := exists_eq_of_isHermitian hA
  obtain ⟨e, c₁, c₂, f, rfl⟩ := exists_eq_of_isHermitian hB
  rw [fubiniStudy_bracket]
  simp only [expectation, map_add, map_sub, SmoothDerivation.map_mul,
    SmoothDerivation.map_algebraMap, partialDerivation_invRsq, partialDerivation_rsq,
    partialDerivation_zero_cx, partialDerivation_one_cx, partialDerivation_zero_cy,
    partialDerivation_one_cy, smul_eq_mul]
  apply Subtype.ext
  funext p
  have hq := one_add_mul_self_pos (p 0) (p 1)
  simp [rsq, fsBracketXY, Matrix.smul_apply, Complex.mul_re, Complex.mul_im, Complex.inv_re,
    Complex.inv_im, Complex.normSq_apply]
  field_simp
  ring

/-- The chart point `(Re z, Im z)` of `z ∈ ℂ`. -/
def chartPoint (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

/-- The chart coordinate `z = v₁ / v₀` moves by the projected Schrödinger equation. -/
theorem hasDerivAt_chart {ħ : ℝ} {H : Matrix (Fin 2) (Fin 2) ℂ} {v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hv : HasDerivAt v (-(Complex.I / ħ) • (H *ᵥ v t)) t) (h0 : v t 0 ≠ 0) :
    HasDerivAt (fun s => v s 1 / v s 0)
      (-(Complex.I / ħ) * (H 1 0 + (H 1 1 - H 0 0) * (v t 1 / v t 0) -
        H 0 1 * (v t 1 / v t 0) ^ 2)) t := by
  have hz := (hasDerivAt_pi.mp hv 1).div (hasDerivAt_pi.mp hv 0) h0
  convert hz using 1
  simp only [Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
  field_simp
  ring

/-- **The projective Schrödinger flow is Hamiltonian, `x` component.** Along a curve with
`iħ v' = H v` and `v₀ ≠ 0`, the coordinate `x = Re (v₁ / v₀)` moves by `ẋ = {x, f_H}`. -/
theorem hasDerivAt_re_chart {ħ : ℝ} (hħ : ħ ≠ 0) {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) {v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hv : HasDerivAt v (-(Complex.I / ħ) • (H *ᵥ v t)) t) (h0 : v t 0 ≠ 0) :
    HasDerivAt (fun s => (v s 1 / v s 0).re)
      (((fubiniStudy ħ).bracket cx (expectation H) : (Fin 2 → ℝ) → ℝ)
        (chartPoint (v t 1 / v t 0))) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_chart hv h0)
  refine hre.congr_deriv ?_
  obtain ⟨a, b₁, b₂, d, rfl⟩ := exists_eq_of_isHermitian hH
  generalize v t 1 / v t 0 = z
  rw [fubiniStudy_bracket]
  simp only [expectation, map_add, map_sub, SmoothDerivation.map_mul,
    SmoothDerivation.map_algebraMap, partialDerivation_invRsq, partialDerivation_rsq,
    partialDerivation_zero_cx, partialDerivation_one_cx, partialDerivation_zero_cy,
    partialDerivation_one_cy, smul_eq_mul]
  have hq := one_add_mul_self_pos z.re z.im
  simp [rsq, fsBracketXY, chartPoint, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, pow_two]
  field_simp
  ring

/-- **The projective Schrödinger flow is Hamiltonian, `y` component.** -/
theorem hasDerivAt_im_chart {ħ : ℝ} (hħ : ħ ≠ 0) {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : H.IsHermitian) {v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hv : HasDerivAt v (-(Complex.I / ħ) • (H *ᵥ v t)) t) (h0 : v t 0 ≠ 0) :
    HasDerivAt (fun s => (v s 1 / v s 0).im)
      (((fubiniStudy ħ).bracket cy (expectation H) : (Fin 2 → ℝ) → ℝ)
        (chartPoint (v t 1 / v t 0))) t := by
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_chart hv h0)
  refine him.congr_deriv ?_
  obtain ⟨a, b₁, b₂, d, rfl⟩ := exists_eq_of_isHermitian hH
  generalize v t 1 / v t 0 = z
  rw [fubiniStudy_bracket]
  simp only [expectation, map_add, map_sub, SmoothDerivation.map_mul,
    SmoothDerivation.map_algebraMap, partialDerivation_invRsq, partialDerivation_rsq,
    partialDerivation_zero_cx, partialDerivation_one_cx, partialDerivation_zero_cy,
    partialDerivation_one_cy, smul_eq_mul]
  have hq := one_add_mul_self_pos z.re z.im
  simp [rsq, fsBracketXY, chartPoint, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.div_im, pow_two]
  field_simp
  ring

/-- The Schrödinger curves `t ↦ U(t) v` satisfy `iħ v' = H v`. -/
theorem hasDerivAt_evolution_mulVec {ħ : ℝ} {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (v : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => evolution ħ H s *ᵥ v)
      (-(Complex.I / ħ) • (H *ᵥ (evolution ħ H t *ᵥ v))) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_evolution hH ħ t i j).mul_const (v j)
  have h' : HasDerivAt (fun s => (evolution ħ H s *ᵥ v) i)
      (∑ j, (-(Complex.I / ħ) • (H * evolution ħ H t)) i j * v j) t := h
  convert h' using 1
  rw [mulVec_mulVec, ← smul_mulVec]
  rfl

/-- The Fubini–Study area density `2ħ / (1 + |z|²)²`, the reciprocal of `{x, y}`. -/
def fsDensity (ħ : ℝ) (z : ℂ) : ℝ := 2 * ħ / (1 + Complex.normSq z) ^ 2

theorem fsBracketXY_mul_fsDensity {ħ : ℝ} (hħ : ħ ≠ 0) (z : ℂ) :
    (fsBracketXY ħ : (Fin 2 → ℝ) → ℝ) (chartPoint z) * fsDensity ħ z = 1 := by
  have hq := one_add_mul_self_pos z.re z.im
  simp [fsBracketXY, rsq, chartPoint, fsDensity, Complex.normSq_apply]
  field_simp
  ring

/-- **The chart transition preserves the Fubini–Study area.** On the overlap `z ≠ 0`, the
transition `w = 1 / z` to the other affine chart has real Jacobian `J` with
`ρ(1 / z) · det J = ρ(z)`. -/
theorem fsDensity_transition (ħ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ J : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w : ℂ => w⁻¹) J z ∧
      fsDensity ħ z⁻¹ * LinearMap.det (J : ℂ →ₗ[ℝ] ℂ) = fsDensity ħ z := by
  refine ⟨-(z ^ 2)⁻¹ • (1 : ℂ →L[ℝ] ℂ), (hasDerivAt_inv hz).complexToReal_fderiv, ?_⟩
  have hJ : ((-(z ^ 2)⁻¹ • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ (-(z ^ 2)⁻¹) := by
    ext w
    simp
  rw [hJ, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  have hn : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  simp only [fsDensity, map_inv₀, map_pow, Complex.normSq_neg]
  field_simp
  ring

end ProjectAinos.QuantumMechanics.Finite.ProjectiveChart
