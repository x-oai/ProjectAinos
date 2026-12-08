/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumStatisticalMechanics.Ensembles
public import ProjectAinos.QuantumMechanics.Finite.Measurement
public import ProjectAinos.SmoothGeometry.Euclidean.SphereInvariance

/-! # Typical pure states of an energy shell

The energy shell `I` of a Hermitian `H` is spanned by the eigenvectors with eigenvalue in `I`;
they are the columns of an isometry `V : ℂ^D → ℂⁿ` with `V V* = P_I`. A uniformly distributed
unit vector of the shell is `ψ = V φ`, where the real and imaginary parts of `φ ∈ ℂ^D` form a
uniformly distributed unit vector of `ℝ^{2D}`.

* `integral_shellLaw_mul_star`: the mean of `|ψ⟩⟨ψ|` is the microcanonical state `P_I / D`;
* `shellLaw_real_lt_le`: **typicality**. If an observable `Q ≥ 0` has microcanonical mean at most
  `ε`, then `⟨ψ, Q ψ⟩ > δ` has probability at most `ε / δ`.

The second moments of `φ` come from the invariance of the sphere measure under the coordinate
reflections and permutations of `ℝ^{2D}`.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Metric
open scoped ComplexOrder

namespace ProjectAinos.QuantumStatisticalMechanics

open ProjectAinos.QuantumMechanics.Finite ProjectAinos.SmoothGeometry.Sphere

/-! ### Complex coordinates on a real sphere -/

/-- The complex vector with real parts `x (k, 0)` and imaginary parts `x (k, 1)`. -/
def complexify {ι : Type} (x : EuclideanSpace ℝ (ι × Fin 2)) : ι → ℂ :=
  fun k => (x (k, 0) : ℂ) + (x (k, 1) : ℂ) * Complex.I

theorem continuous_complexify {ι : Type} : Continuous (complexify (ι := ι)) := by
  unfold complexify
  fun_prop

theorem complexify_mul_star {ι : Type} (x : EuclideanSpace ℝ (ι × Fin 2)) (k l : ι) :
    complexify x k * star (complexify x l) =
      ((x (k, 0) * x (l, 0) + x (k, 1) * x (l, 1) : ℝ) : ℂ) +
        ((x (k, 1) * x (l, 0) - x (k, 0) * x (l, 1) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [complexify]; ring

/-- **Second moments of a uniformly distributed unit vector of `ℂ^ι`.** -/
theorem integral_complexify_mul_star {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k l : ι) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (ι × Fin 2)) 1,
        complexify (x : EuclideanSpace ℝ (ι × Fin 2)) k *
          star (complexify (x : EuclideanSpace ℝ (ι × Fin 2)) l) ∂uniformSphere _ =
      if k = l then ((Fintype.card ι : ℂ))⁻¹ else 0 := by
  have hint : ∀ a b : ι × Fin 2, Integrable (fun x : sphere (0 : EuclideanSpace ℝ (ι × Fin 2)) 1 =>
      (x : EuclideanSpace ℝ (ι × Fin 2)) a * (x : EuclideanSpace ℝ (ι × Fin 2)) b)
      (uniformSphere _) := fun a b => integrable_coord_mul_coord a b
  simp_rw [complexify_mul_star]
  rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hint _ _) (hint _ _), integral_sub (hint _ _) (hint _ _)]
  · simp only [integral_coord_mul_coord, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin,
      and_true]
    by_cases hkl : k = l
    · subst hkl
      simp
      ring
    · simp [hkl]
  · exact ((hint _ _).add (hint _ _)).ofReal
  · exact (((hint _ _).sub (hint _ _)).ofReal).mul_const _

/-! ### The energy shell as the range of an isometry -/

variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The indices of the eigenvectors of the energy shell `I`. -/
abbrev ShellIndex (hH : H.IsHermitian) (I : Set ℝ) : Type := {i : n // hH.eigenvalues i ∈ I}

instance (hH : H.IsHermitian) (I : Set ℝ) : Fintype (ShellIndex hH I) := Fintype.ofFinite _

theorem card_shellIndex (hH : H.IsHermitian) (I : Set ℝ) :
    Fintype.card (ShellIndex hH I) = shellDim hH I := by
  rw [shellDim, Nat.card_eq_fintype_card]

/-- The isometry from `ℂ^D` onto the energy shell: the eigenvectors of the shell as columns. -/
def shellIsometry (hH : H.IsHermitian) (I : Set ℝ) : Matrix n (ShellIndex hH I) ℂ :=
  of fun i k => (hH.eigenvectorUnitary : Matrix n n ℂ) i k

theorem sum_shellIndex (hH : H.IsHermitian) (I : Set ℝ) (f : n → ℂ) :
    ∑ k : ShellIndex hH I, f k = ∑ i, I.indicator (1 : ℝ → ℂ) (hH.eigenvalues i) * f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => hH.eigenvalues i ∈ I)
    (by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : hH.eigenvalues i ∈ I <;> simp [hi]

theorem shellIsometry_mul_conjTranspose (hH : H.IsHermitian) (I : Set ℝ) :
    shellIsometry hH I * (shellIsometry hH I)ᴴ = shellProjection hH I := by
  ext i j
  rw [shellProjection, spectralFunction, unitaryConj_apply, mul_apply, mul_apply]
  simp only [mul_diagonal, shellIsometry, of_apply, conjTranspose_apply, star_apply]
  rw [sum_shellIndex hH I fun k => (hH.eigenvectorUnitary : Matrix n n ℂ) i k *
    star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem conjTranspose_shellIsometry_mul (hH : H.IsHermitian) (I : Set ℝ) :
    (shellIsometry hH I)ᴴ * shellIsometry hH I = 1 := by
  ext k l
  have h : (star (hH.eigenvectorUnitary : Matrix n n ℂ) * hH.eigenvectorUnitary) k l =
      (1 : Matrix n n ℂ) k l := by
    rw [Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2]
  rw [mul_apply, one_apply] at h
  simp only [star_apply] at h
  simp only [mul_apply, shellIsometry, of_apply, conjTranspose_apply, one_apply]
  rw [h]
  simp [Subtype.ext_iff]

theorem shellProjection_mul_shellIsometry (hH : H.IsHermitian) (I : Set ℝ) :
    shellProjection hH I * shellIsometry hH I = shellIsometry hH I := by
  rw [← shellIsometry_mul_conjTranspose, Matrix.mul_assoc, conjTranspose_shellIsometry_mul,
    Matrix.mul_one]

/-! ### Uniformly distributed unit vectors of the shell -/

/-- The real unit sphere of dimension `2D` that parametrizes the unit vectors of the shell. -/
abbrev ShellSphere (hH : H.IsHermitian) (I : Set ℝ) : Type :=
  sphere (0 : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) 1

/-- The unit vector `V φ` of the shell for a point `φ` of the real sphere. -/
def shellVector (hH : H.IsHermitian) (I : Set ℝ) (x : ShellSphere hH I) : n → ℂ :=
  shellIsometry hH I *ᵥ complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2))

theorem continuous_shellVector (hH : H.IsHermitian) (I : Set ℝ) :
    Continuous (shellVector hH I) :=
  continuous_const.matrix_mulVec (continuous_complexify.comp continuous_subtype_val)

theorem star_complexify_dotProduct {ι : Type} [Fintype ι]
    (x : sphere (0 : EuclideanSpace ℝ (ι × Fin 2)) 1) :
    star (complexify (x : EuclideanSpace ℝ (ι × Fin 2))) ⬝ᵥ
      complexify (x : EuclideanSpace ℝ (ι × Fin 2)) = 1 := by
  have h := sum_sq_coord_of_mem_sphere x
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_two] at h
  rw [dotProduct]
  have : ∀ k, star (complexify (x : EuclideanSpace ℝ (ι × Fin 2)) k) *
      complexify (x : EuclideanSpace ℝ (ι × Fin 2)) k =
      (((x : EuclideanSpace ℝ (ι × Fin 2)) (k, 0) * (x : EuclideanSpace ℝ (ι × Fin 2)) (k, 0) +
        (x : EuclideanSpace ℝ (ι × Fin 2)) (k, 1) * (x : EuclideanSpace ℝ (ι × Fin 2)) (k, 1) :
          ℝ) : ℂ) := by
    intro k
    apply Complex.ext <;> simp [complexify]; ring
  simp_rw [Pi.star_apply, this]
  simp only [← sq]
  exact_mod_cast h

/-- The shell vectors are unit vectors. -/
theorem star_shellVector_dotProduct (hH : H.IsHermitian) (I : Set ℝ) (x : ShellSphere hH I) :
    star (shellVector hH I x) ⬝ᵥ shellVector hH I x = 1 := by
  rw [shellVector, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    conjTranspose_shellIsometry_mul, vecMul_one, star_complexify_dotProduct]

/-- The shell vectors lie in the shell. -/
theorem shellProjection_mulVec_shellVector (hH : H.IsHermitian) (I : Set ℝ)
    (x : ShellSphere hH I) : shellProjection hH I *ᵥ shellVector hH I x = shellVector hH I x := by
  rw [shellVector, mulVec_mulVec, shellProjection_mul_shellIsometry]

/-- The uniform distribution of the unit vectors of the energy shell. -/
def shellLaw (hH : H.IsHermitian) (I : Set ℝ) : Measure (n → ℂ) :=
  (uniformSphere (EuclideanSpace ℝ (ShellIndex hH I × Fin 2))).map (shellVector hH I)

theorem nonempty_shellIndex (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0) :
    Nonempty (ShellIndex hH I) :=
  Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ((card_shellIndex hH I).trans_ne hD))

/-- **The mean projector of a typical pure state is microcanonical**, on the sphere. -/
theorem integral_shellVector_mul_star (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0)
    (i j : n) :
    ∫ x : ShellSphere hH I, shellVector hH I x i * star (shellVector hH I x j)
      ∂uniformSphere _ = microcanonical hH I i j := by
  have := nonempty_shellIndex hH hD
  set V := shellIsometry hH I
  have hexp : ∀ x : ShellSphere hH I, shellVector hH I x i * star (shellVector hH I x j) =
      ∑ k, ∑ l, (V i k * star (V j l)) *
        (complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) k *
          star (complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) l)) := by
    intro x
    simp only [shellVector, mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hint : ∀ k l : ShellIndex hH I, Integrable (fun x : ShellSphere hH I =>
      complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) k *
        star (complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) l))
      (uniformSphere _) := fun k l =>
    integrable_uniformSphere_of_continuous (by
      have hc : Continuous fun x : ShellSphere hH I =>
          complexify (x : EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) :=
        continuous_complexify.comp continuous_subtype_val
      exact ((continuous_apply k).comp hc).mul
        (continuous_star.comp ((continuous_apply l).comp hc)))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hint _ l).const_mul _, integral_const_mul,
    integral_complexify_mul_star, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [microcanonical, ← shellIsometry_mul_conjTranspose, Matrix.smul_apply, mul_apply, smul_eq_mul,
    Finset.mul_sum, card_shellIndex]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply]
  ring

/-- **The mean projector of a typical pure state is microcanonical**: for a uniformly
distributed unit vector `ψ` of the shell, `E [ψ ψ*] = P_I / D`. -/
theorem integral_shellLaw_mul_star (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0)
    (i j : n) : ∫ ψ, ψ i * star (ψ j) ∂shellLaw hH I = microcanonical hH I i j := by
  rw [shellLaw, integral_map (continuous_shellVector hH I).aemeasurable
    (by fun_prop : Continuous fun ψ : n → ℂ => ψ i * star (ψ j)).aestronglyMeasurable]
  exact integral_shellVector_mul_star hH hD i j

theorem isProbabilityMeasure_shellLaw (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0) :
    IsProbabilityMeasure (shellLaw hH I) := by
  have := nonempty_shellIndex hH hD
  rw [shellLaw]
  infer_instance

/-- The shell law is carried by the unit vectors of the shell. -/
theorem ae_shellLaw (hH : H.IsHermitian) (I : Set ℝ) :
    ∀ᵐ ψ ∂shellLaw hH I, star ψ ⬝ᵥ ψ = 1 ∧ shellProjection hH I *ᵥ ψ = ψ := by
  have hclosed : IsClosed {ψ : n → ℂ | star ψ ⬝ᵥ ψ = 1 ∧ shellProjection hH I *ᵥ ψ = ψ} :=
    (isClosed_eq (continuous_star.dotProduct continuous_id) continuous_const).inter
      (isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id)
  rw [shellLaw, ae_map_iff (continuous_shellVector hH I).aemeasurable hclosed.measurableSet]
  exact Filter.Eventually.of_forall fun x =>
    ⟨star_shellVector_dotProduct hH I x, shellProjection_mulVec_shellVector hH I x⟩

/-- The mean of the quadratic form `⟨ψ, Q ψ⟩` is the microcanonical mean `tr (ρ_mc Q)`. -/
theorem integral_shellVector_quadratic (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0)
    (Q : Matrix n n ℂ) :
    ∫ x : ShellSphere hH I, star (shellVector hH I x) ⬝ᵥ (Q *ᵥ shellVector hH I x)
      ∂uniformSphere _ = (microcanonical hH I * Q).trace := by
  have hexp : ∀ x : ShellSphere hH I, star (shellVector hH I x) ⬝ᵥ (Q *ᵥ shellVector hH I x) =
      ∑ i, ∑ j, Q i j * (shellVector hH I x j * star (shellVector hH I x i)) := by
    intro x
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ i j : n, Integrable (fun x : ShellSphere hH I =>
      shellVector hH I x j * star (shellVector hH I x i)) (uniformSphere _) := fun i j =>
    integrable_uniformSphere_of_continuous
      (((continuous_apply j).comp (continuous_shellVector hH I)).mul
        (continuous_star.comp ((continuous_apply i).comp (continuous_shellVector hH I))))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).const_mul (Q i j)]
  have hinner : ∀ i, ∫ x : ShellSphere hH I,
      ∑ j, Q i j * (shellVector hH I x j * star (shellVector hH I x i)) ∂uniformSphere _ =
      ∑ j, Q i j * microcanonical hH I j i := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul (Q i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_shellVector_mul_star hH hD]
  simp_rw [hinner]
  rw [trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Typicality.** If an observable `Q ≥ 0` has microcanonical mean at most `ε`, then a uniformly
distributed unit vector `ψ` of the shell has `⟨ψ, Q ψ⟩ > δ` with probability at most `ε / δ`. -/
theorem shellLaw_real_lt_le (hH : H.IsHermitian) {I : Set ℝ} (hD : shellDim hH I ≠ 0)
    {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) {ε δ : ℝ} (hδ : 0 < δ)
    (hε : born (microcanonical hH I) Q ≤ ε) :
    (shellLaw hH I).real {ψ | δ < (star ψ ⬝ᵥ (Q *ᵥ ψ)).re} ≤ ε / δ := by
  have := nonempty_shellIndex hH hD
  set f : (n → ℂ) → ℝ := fun ψ => (star ψ ⬝ᵥ (Q *ᵥ ψ)).re with hf_def
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_star.dotProduct (continuous_const.matrix_mulVec
      continuous_id))
  have hS : MeasurableSet {ψ | δ < f ψ} := (isOpen_lt continuous_const hf).measurableSet
  rw [shellLaw, map_measureReal_apply (continuous_shellVector hH I).measurable hS]
  have hg : Continuous (f ∘ shellVector hH I) := hf.comp (continuous_shellVector hH I)
  have hg_nonneg : 0 ≤ᵐ[uniformSphere (EuclideanSpace ℝ (ShellIndex hH I × Fin 2))]
      f ∘ shellVector hH I :=
    Filter.Eventually.of_forall fun x => (Complex.le_def.mp (hQ.dotProduct_mulVec_nonneg _)).1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nonneg
    (integrable_uniformSphere_of_continuous hg) δ
  have hmean : ∫ x, (f ∘ shellVector hH I) x
      ∂uniformSphere (EuclideanSpace ℝ (ShellIndex hH I × Fin 2)) =
      born (microcanonical hH I) Q := by
    have hF : Continuous fun x : ShellSphere hH I =>
        star (shellVector hH I x) ⬝ᵥ (Q *ᵥ shellVector hH I x) :=
      (continuous_star.comp (continuous_shellVector hH I)).dotProduct
        (continuous_const.matrix_mulVec (continuous_shellVector hH I))
    rw [born, ← integral_shellVector_quadratic hH hD Q]
    exact integral_re (integrable_uniformSphere_of_continuous hF)
  have hsub : (uniformSphere (EuclideanSpace ℝ (ShellIndex hH I × Fin 2))).real
      (shellVector hH I ⁻¹' {ψ | δ < f ψ}) ≤
      (uniformSphere (EuclideanSpace ℝ (ShellIndex hH I × Fin 2))).real
        {x | δ ≤ (f ∘ shellVector hH I) x} :=
    measureReal_mono (fun x hx => show δ ≤ f (shellVector hH I x) from le_of_lt hx)
  rw [le_div_iff₀ hδ]
  nlinarith

end ProjectAinos.QuantumStatisticalMechanics
