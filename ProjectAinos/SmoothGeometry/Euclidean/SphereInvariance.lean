/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Invariance of the sphere measure

In a finite-dimensional real inner product space `E`, the measure `volume.toSphere` on the unit
sphere is invariant under every linear isometry of `E`. This generalizes the case of `ℝ³` in
`SphereIntegral`: the measure of a set of the sphere is the volume of the cone over it, and a
linear isometry maps cones to cones and preserves the volume. The normalized measure
`uniformSphere E` is a probability measure when `E` is nontrivial.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped Pointwise

namespace ProjectAinos.SmoothGeometry.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The restriction of a linear isometry `L` to the unit sphere, as a measurable equivalence. -/
def sphereEquiv (L : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun n := ⟨L n, by simp⟩
  invFun n := ⟨L.symm n, by simp⟩
  left_inv n := by ext1; simp
  right_inv n := by ext1; simp
  measurable_toFun := by
    refine Measurable.subtype_mk ?_
    exact L.continuous.measurable.comp measurable_subtype_coe
  measurable_invFun := by
    refine Measurable.subtype_mk ?_
    exact L.symm.continuous.measurable.comp measurable_subtype_coe

omit [FiniteDimensional ℝ E] in
@[simp]
theorem sphereEquiv_apply (L : E ≃ₗᵢ[ℝ] E) (n : sphere (0 : E) 1) :
    (sphereEquiv L n : E) = L n := rfl

/-- **A linear isometry preserves the sphere measure.** -/
theorem measurePreserving_sphereEquiv (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereEquiv L) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(sphereEquiv L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv L).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv L).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have himage : ((↑) '' (sphereEquiv L ⁻¹' s) : Set E) = L ⁻¹' ((↑) '' s) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨sphereEquiv L n, hn, rfl⟩
    · rintro ⟨m, hm, hmx⟩
      have hx : x ∈ sphere (0 : E) 1 := by
        have : ‖L x‖ = 1 := by rw [← hmx]; simp
        simpa using this
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : sphereEquiv L ⟨x, hx⟩ = m := by ext1; exact hmx.symm
      simpa [this] using hm
  have hcone : Ioo (0 : ℝ) 1 • (L ⁻¹' ((↑) '' s) : Set E) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, y, hy, rfl⟩
      exact ⟨r, hr, L y, hy, by simp⟩
    · rintro ⟨r, hr, y, hy, hx⟩
      refine ⟨r, hr, L.symm y, by simpa using hy, ?_⟩
      apply L.injective
      simp [hx]
  rw [himage, hcone]
  exact (show MeasurePreserving L.toMeasurableEquiv volume volume from
    L.measurePreserving).measure_preimage_equiv _

/-- Integrals over the sphere are invariant under the linear isometries of `E`. -/
theorem integral_sphere_comp_linearIsometryEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E ≃ₗᵢ[ℝ] E) (f : E → G) :
    ∫ n : sphere (0 : E) 1, f (L n) ∂(volume : Measure E).toSphere =
      ∫ n : sphere (0 : E) 1, f n ∂(volume : Measure E).toSphere :=
  (measurePreserving_sphereEquiv L).integral_comp' (fun n : sphere (0 : E) 1 => f n)

/-- The uniform probability measure on the unit sphere. -/
def uniformSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- Integrals for the uniform measure are invariant under the linear isometries of `E`. -/
theorem integral_uniformSphere_comp_linearIsometryEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E ≃ₗᵢ[ℝ] E) (f : E → G) :
    ∫ n : sphere (0 : E) 1, f (L n) ∂uniformSphere E =
      ∫ n : sphere (0 : E) 1, f n ∂uniformSphere E := by
  rw [uniformSphere, integral_smul_measure, integral_smul_measure,
    integral_sphere_comp_linearIsometryEquiv]

theorem toSphere_univ_pos [Nontrivial E] : 0 < (volume : Measure E).toSphere univ := by
  rw [Measure.toSphere_apply_univ]
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hb : 0 < (volume : Measure E) (ball 0 1) := measure_ball_pos _ _ one_pos
  positivity

theorem toSphere_univ_ne_top : (volume : Measure E).toSphere univ ≠ ⊤ := by
  rw [Measure.toSphere_apply_univ]
  exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne

instance : IsFiniteMeasure (uniformSphere E) := by
  constructor
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  by_cases h : (volume : Measure E).toSphere univ = 0
  · simp [h]
  · exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr h).lt_top toSphere_univ_ne_top.lt_top

instance [Nontrivial E] : IsProbabilityMeasure (uniformSphere E) := by
  constructor
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel toSphere_univ_pos.ne' toSphere_univ_ne_top

/-- A continuous function on the sphere is integrable for the uniform measure. -/
theorem integrable_uniformSphere_of_continuous {G : Type*} [NormedAddCommGroup G]
    {f : sphere (0 : E) 1 → G} (hf : Continuous f) : Integrable f (uniformSphere E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear isometry of `EuclideanSpace ℝ ι` that negates the coordinate `a`. -/
def negCoord (a : ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem negCoord_apply (a : ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    negCoord a x i = if i = a then -x i else x i := by
  simp only [negCoord, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> simp

/-- The linear isometry of `EuclideanSpace ℝ ι` that swaps the coordinates `a` and `b`. -/
def swapCoord (a b : ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)

theorem swapCoord_apply (a b : ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    swapCoord a b x i = x (Equiv.swap a b i) := by
  simp [swapCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

omit [DecidableEq ι] in
theorem sum_sq_coord_of_mem_sphere (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i, (x : EuclideanSpace ℝ ι) i ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

omit [DecidableEq ι] in
theorem abs_coord_le_one (x : sphere (0 : EuclideanSpace ℝ ι) 1) (i : ι) :
    |(x : EuclideanSpace ℝ ι) i| ≤ 1 := by
  have h := PiLp.norm_apply_le (x : EuclideanSpace ℝ ι) i
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at h
  exact h

omit [DecidableEq ι] in
theorem integrable_coord_mul_coord (a b : ι) :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 =>
      (x : EuclideanSpace ℝ ι) a * (x : EuclideanSpace ℝ ι) b) (uniformSphere _) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_coord_le_one x a) (abs_coord_le_one x b) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **Second moments of the uniform sphere measure.** The coordinates of a uniformly
distributed unit vector of `ℝ^ι` are uncorrelated, and each has mean square `1 / card ι`. -/
theorem integral_coord_mul_coord [Nonempty ι] (a b : ι) :
    ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        (x : EuclideanSpace ℝ ι) a * (x : EuclideanSpace ℝ ι) b ∂uniformSphere _ =
      if a = b then ((Fintype.card ι : ℝ))⁻¹ else 0 := by
  split_ifs with hab
  · subst hab
    have hswap : ∀ c : ι, ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        (x : EuclideanSpace ℝ ι) c * (x : EuclideanSpace ℝ ι) c ∂uniformSphere _ =
        ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        (x : EuclideanSpace ℝ ι) a * (x : EuclideanSpace ℝ ι) a ∂uniformSphere _ := by
      intro c
      have h := integral_uniformSphere_comp_linearIsometryEquiv (swapCoord a c)
        (fun x : EuclideanSpace ℝ ι => x a * x a)
      simp only [swapCoord_apply, Equiv.swap_apply_left] at h
      exact h
    have hsum : ∑ c : ι, ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        (x : EuclideanSpace ℝ ι) c * (x : EuclideanSpace ℝ ι) c ∂uniformSphere _ = 1 := by
      rw [← integral_finsetSum _ fun c _ => integrable_coord_mul_coord c c]
      simp_rw [← sq, sum_sq_coord_of_mem_sphere]
      simp
    simp_rw [hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact eq_inv_of_mul_eq_one_right hsum
  · have h := integral_uniformSphere_comp_linearIsometryEquiv (negCoord a)
      (fun x : EuclideanSpace ℝ ι => x a * x b)
    simp only [negCoord_apply, ↓reduceIte, Ne.symm hab, neg_mul, integral_neg] at h
    linarith

end Coordinates

end ProjectAinos.SmoothGeometry.Sphere
