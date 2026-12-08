/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ProjectAinos.SmoothGeometry.Euclidean.SphereInvariance

/-! Public API of the isometry invariance and the second moments of the uniform sphere measure,
shared by the typicality of Topic 9. -/

open Matrix
open scoped ComplexOrder Kronecker
open ProjectAinos.SmoothGeometry.Sphere

universe u_1 u_2

example :
    ∀ {ι : Type u_2} [Fintype ι]
      (x : (↑(Metric.sphere (0 : EuclideanSpace ℝ ι) (1 : ℝ)) : Type u_2)) (i : ι),
      |(↑x : EuclideanSpace ℝ ι).ofLp i| ≤ (1 : ℝ) :=
  @ProjectAinos.SmoothGeometry.Sphere.abs_coord_le_one

example :
    ∀ {ι : Type u_2} [Fintype ι] (a b : ι),
      MeasureTheory.Integrable
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 =>
          (↑x : EuclideanSpace ℝ ι).ofLp a * (↑x : EuclideanSpace ℝ ι).ofLp b)
        (uniformSphere (EuclideanSpace ℝ ι)) :=
  @ProjectAinos.SmoothGeometry.Sphere.integrable_coord_mul_coord

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {G : Type u_2} [NormedAddCommGroup G]
      {f : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) → G},
      Continuous f → MeasureTheory.Integrable f (uniformSphere E) :=
  @ProjectAinos.SmoothGeometry.Sphere.integrable_uniformSphere_of_continuous

example :
    ∀ {ι : Type u_2} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a b : ι),
      ∫ (x : (↑(Metric.sphere (0 : EuclideanSpace ℝ ι) (1 : ℝ)) : Type u_2)),
          (↑x : EuclideanSpace ℝ ι).ofLp a *
            (↑x : EuclideanSpace ℝ ι).ofLp b ∂uniformSphere (EuclideanSpace ℝ ι) =
        if a = b then (↑(Fintype.card ι) : ℝ)⁻¹ else (0 : ℝ) :=
  @ProjectAinos.SmoothGeometry.Sphere.integral_coord_mul_coord

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {G : Type u_2} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E ≃ₗᵢ[ℝ] E)
      (f : E → G),
      ∫ (n : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1)),
          f ((L : E → E) (↑n : E)) ∂MeasureTheory.volume.toSphere =
        ∫ (n : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1)),
          f (↑n : E) ∂MeasureTheory.volume.toSphere :=
  @ProjectAinos.SmoothGeometry.Sphere.integral_sphere_comp_linearIsometryEquiv

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {G : Type u_2} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E ≃ₗᵢ[ℝ] E)
      (f : E → G),
      ∫ (n : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1)),
          f ((L : E → E) (↑n : E)) ∂uniformSphere E =
        ∫ (n : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1)), f (↑n : E) ∂uniformSphere E :=
  @ProjectAinos.SmoothGeometry.Sphere.integral_uniformSphere_comp_linearIsometryEquiv

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (L : E ≃ₗᵢ[ℝ] E),
      MeasureTheory.MeasurePreserving
        (⇑(sphereEquiv L) :
          (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) →
            (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1))
        MeasureTheory.volume.toSphere MeasureTheory.volume.toSphere :=
  @ProjectAinos.SmoothGeometry.Sphere.measurePreserving_sphereEquiv

noncomputable example :
    {ι : Type u_2} →
      [Fintype ι] → [DecidableEq ι] → ι → EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  @ProjectAinos.SmoothGeometry.Sphere.negCoord

example :
    ∀ {ι : Type u_2} [Fintype ι] [DecidableEq ι] (a : ι)
      (x : EuclideanSpace ℝ ι) (i : ι),
      ((negCoord a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x).ofLp i =
        if i = a then -x.ofLp i else x.ofLp i :=
  @ProjectAinos.SmoothGeometry.Sphere.negCoord_apply

noncomputable example :
    {E : Type u_1} →
      [NormedAddCommGroup E] →
        [InnerProductSpace ℝ E] →
          [MeasurableSpace E] →
            [BorelSpace E] →
              (E ≃ₗᵢ[ℝ] E) →
                (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) ≃ᵐ
                  (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) :=
  @ProjectAinos.SmoothGeometry.Sphere.sphereEquiv

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (L : E ≃ₗᵢ[ℝ] E)
      (n : (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1)),
      (↑((sphereEquiv L :
                (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) →
                  (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1))
              n) :
          E) =
        (L : E → E) (↑n : E) :=
  @ProjectAinos.SmoothGeometry.Sphere.sphereEquiv_apply

example :
    ∀ {ι : Type u_2} [Fintype ι]
      (x : (↑(Metric.sphere (0 : EuclideanSpace ℝ ι) (1 : ℝ)) : Type u_2)),
      ∑ i, (↑x : EuclideanSpace ℝ ι).ofLp i ^ (2 : ℕ) = (1 : ℝ) :=
  @ProjectAinos.SmoothGeometry.Sphere.sum_sq_coord_of_mem_sphere

noncomputable example :
    {ι : Type u_2} →
      [Fintype ι] →
        [DecidableEq ι] → ι → ι → EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  @ProjectAinos.SmoothGeometry.Sphere.swapCoord

example :
    ∀ {ι : Type u_2} [Fintype ι] [DecidableEq ι] (a b : ι)
      (x : EuclideanSpace ℝ ι) (i : ι),
      ((swapCoord a b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x).ofLp i =
        x.ofLp ((Equiv.swap a b : ι → ι) i) :=
  @ProjectAinos.SmoothGeometry.Sphere.swapCoord_apply

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      (MeasureTheory.volume.toSphere :
            Set (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) → ENNReal)
          Set.univ ≠
        ⊤ :=
  @ProjectAinos.SmoothGeometry.Sphere.toSphere_univ_ne_top

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [Nontrivial E],
      (0 : ENNReal) <
        (MeasureTheory.volume.toSphere :
            Set (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_1) → ENNReal)
          Set.univ :=
  @ProjectAinos.SmoothGeometry.Sphere.toSphere_univ_pos

noncomputable example :
    (E : Type u_2) →
      [NormedAddCommGroup E] →
        [InnerProductSpace ℝ E] →
          [FiniteDimensional ℝ E] →
            [MeasurableSpace E] →
              [BorelSpace E] →
                MeasureTheory.Measure (↑(Metric.sphere (0 : E) (1 : ℝ)) : Type u_2) :=
  @ProjectAinos.SmoothGeometry.Sphere.uniformSphere

example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : MeasureTheory.IsFiniteMeasure (uniformSphere E) :=
  inferInstance

example (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    MeasureTheory.IsProbabilityMeasure (uniformSphere E) :=
  inferInstance
