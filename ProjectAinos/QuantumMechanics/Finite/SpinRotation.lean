/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ProjectAinos.QuantumMechanics.Finite.State
public import ProjectAinos.QuantumMechanics.Pauli

/-! # The double cover `SU(2) → SO(3)`

A vector `x ∈ ℝ³` gives the traceless Hermitian matrix `x · σ = Σₐ xₐ σₐ`, and every traceless
Hermitian `2 × 2` matrix arises from exactly one `x`. A unitary `U` acts by
`x · σ ↦ U (x · σ) U*`; this is a linear isometry of `ℝ³` of determinant one, because
`(x · σ)² = ‖x‖² · 1` and `tr ((x · σ)(y · σ)(z · σ)) = 2i det [x y z]`.

* `spinHom : unitaryGroup (Fin 2) ℂ →* (ℝ³ ≃ₗᵢ ℝ³)` is a group homomorphism into `SO(3)`.
* On `SU(2)` its kernel is `{1, -1}`.
* It maps `SU(2)` onto `SO(3)`: by the Cartan–Dieudonné theorem a rotation is a product of
  reflections, and `x ↦ (u · σ) x (u · σ)` is minus the reflection in `u⊥` for a unit `u`.
-/

@[expose] public section
noncomputable section

open Matrix

namespace ProjectAinos.QuantumMechanics.Finite.SpinRotation

open Qubit

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Pauli matrix `x · σ = Σₐ xₐ σₐ` of a vector. -/
def pauliVec (x : E3) : Matrix (Fin 2) (Fin 2) ℂ := ∑ a, (x a : ℂ) • pauli a

theorem pauliVec_eq (x : E3) :
    pauliVec x = !![(x 2 : ℂ), x 0 - Complex.I * x 1; x 0 + Complex.I * x 1, -(x 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliVec, pauli, Fin.sum_univ_three] <;> ring

theorem pauliVec_add (x y : E3) : pauliVec (x + y) = pauliVec x + pauliVec y := by
  simp [pauliVec, add_smul, Finset.sum_add_distrib]

theorem pauliVec_smul (r : ℝ) (x : E3) : pauliVec (r • x) = (r : ℂ) • pauliVec x := by
  simp only [pauliVec, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- `x ↦ x · σ` as a real-linear map. -/
def pauliVecLin : E3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := pauliVec
  map_add' := pauliVec_add
  map_smul' r x := by rw [pauliVec_smul, Complex.coe_smul]; rfl

theorem pauliVec_isHermitian (x : E3) : (pauliVec x).IsHermitian := by
  rw [pauliVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, sub_eq_add_neg]

theorem trace_pauliVec (x : E3) : (pauliVec x).trace = 0 := by
  simp [pauliVec_eq, trace, Fin.sum_univ_two]

theorem pauliVec_mul_self (x : E3) : pauliVec x * pauliVec x = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, pauliVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring_nf <;>
    simp [Complex.I_sq]

theorem det_pauliVec (x : E3) : (pauliVec x).det = -((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.real_norm_sq_eq, pauliVec_eq, det_fin_two_of]
  simp [Fin.sum_univ_three]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The coordinates `xₐ = Re (tr (M σₐ) / 2)` of a matrix. -/
def coords (M : Matrix (Fin 2) (Fin 2) ℂ) : E3 :=
  WithLp.toLp 2 fun a => ((M * pauli a).trace / 2).re

theorem coords_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    coords M a = ((M * pauli a).trace / 2).re := rfl

/-- The coordinates as a real-linear map. -/
def coordsLin : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] E3 where
  toFun := coords
  map_add' M N := by
    ext a
    simp [coords_apply, add_mul, trace_add, add_div]
  map_smul' r M := by
    ext a
    simp [coords_apply, ← Complex.coe_smul, trace_smul, mul_div_assoc]

theorem coords_pauliVec (x : E3) : coords (pauliVec x) = x := by
  ext a
  rw [coords_apply, pauliVec_eq]
  fin_cases a <;> simp [pauli, trace, Fin.sum_univ_two]

theorem pauliVec_injective : Function.Injective pauliVec :=
  Function.LeftInverse.injective coords_pauliVec

/-- Every traceless Hermitian matrix is `x · σ` for its coordinates `x`. -/
theorem pauliVec_coords {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (htr : M.trace = 0) : pauliVec (coords M) = M := by
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have h00 : (M 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hM.apply 0 0)
  have h11 : M 1 1 = -M 0 0 := by
    rw [trace, Fin.sum_univ_two] at htr
    simpa [eq_neg_iff_add_eq_zero, add_comm] using htr
  rw [pauliVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coords_apply, pauli, trace, diag_apply, mul_apply, Fin.sum_univ_two, h10, h11] <;>
    apply Complex.ext <;> simp [h00, h10, h11]

/-- `(u · σ)(x · σ)(u · σ) = (2 ⟨u, x⟩ u - ‖u‖² x) · σ`. -/
theorem pauliVec_mul_mul_self (u x : E3) :
    pauliVec u * pauliVec x * pauliVec u =
      pauliVec ((2 * inner ℝ u x) • u - (‖u‖ ^ 2) • x) := by
  rw [EuclideanSpace.real_norm_sq_eq, pauliVec_eq, pauliVec_eq, pauliVec_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The determinant `det [x y z]` of the matrix with columns `x`, `y`, `z`. -/
def triple (x y z : E3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) + z 0 * (x 1 * y 2 - x 2 * y 1)

/-- `tr ((x · σ)(y · σ)(z · σ)) = 2i det [x y z]`. -/
theorem trace_pauliVec_mul_mul (x y z : E3) :
    (pauliVec x * pauliVec y * pauliVec z).trace = 2 * Complex.I * triple x y z := by
  rw [pauliVec_eq, pauliVec_eq, pauliVec_eq, triple]
  simp [trace, Fin.sum_univ_two]
  ring_nf

/-- A linear map of `ℝ³` has the determinant of the images of the standard basis. -/
theorem det_eq_triple (f : E3 →ₗ[ℝ] E3) :
    LinearMap.det f = triple (f (EuclideanSpace.single 0 1)) (f (EuclideanSpace.single 1 1))
      (f (EuclideanSpace.single 2 1)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, det_fin_three]
  simp [LinearMap.toMatrix_apply, triple]
  ring

theorem star_mul_mul_cancel (U : unitaryGroup (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star (U : Matrix (Fin 2) (Fin 2) ℂ) * ((U : Matrix (Fin 2) (Fin 2) ℂ) * M) = M := by
  rw [← mul_assoc, star_mul_unitary, one_mul]

/-- Conjugation `M ↦ U M U*` as a real-linear map. -/
def conjLin (U : unitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := (U : Matrix (Fin 2) (Fin 2) ℂ) * M * star (U : Matrix (Fin 2) (Fin 2) ℂ)
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by simp

/-- The rotation `x ↦ U (x · σ) U*` of `ℝ³` as a linear map. -/
def rotationLin (U : unitaryGroup (Fin 2) ℂ) : E3 →ₗ[ℝ] E3 :=
  coordsLin ∘ₗ conjLin U ∘ₗ pauliVecLin

theorem rotationLin_apply (U : unitaryGroup (Fin 2) ℂ) (x : E3) :
    rotationLin U x = coords ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauliVec x *
      star (U : Matrix (Fin 2) (Fin 2) ℂ)) := rfl

theorem pauliVec_rotationLin (U : unitaryGroup (Fin 2) ℂ) (x : E3) :
    pauliVec (rotationLin U x) = (U : Matrix (Fin 2) (Fin 2) ℂ) * pauliVec x *
      star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [rotationLin_apply]
  refine pauliVec_coords ?_ ?_
  · simpa [star_eq_conjTranspose] using
      isHermitian_mul_mul_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) (pauliVec_isHermitian x)
  · rw [trace_mul_cycle, star_mul_unitary, one_mul, trace_pauliVec]

theorem norm_rotationLin (U : unitaryGroup (Fin 2) ℂ) (x : E3) :
    ‖rotationLin U x‖ = ‖x‖ := by
  have h : pauliVec (rotationLin U x) * pauliVec (rotationLin U x) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [pauliVec_rotationLin]
    simp only [mul_assoc, star_mul_mul_cancel]
    rw [← mul_assoc (pauliVec x), pauliVec_mul_self, smul_mul_assoc, one_mul, mul_smul_comm,
      unitary_mul_star]
  rw [pauliVec_mul_self] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h00
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h00)

/-- The rotation of `ℝ³` induced by a unitary. -/
def rotation (U : unitaryGroup (Fin 2) ℂ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := rotationLin U, norm_map' := norm_rotationLin U } rfl

theorem rotation_apply (U : unitaryGroup (Fin 2) ℂ) (x : E3) :
    rotation U x = rotationLin U x := rfl

theorem pauliVec_rotation (U : unitaryGroup (Fin 2) ℂ) (x : E3) :
    pauliVec (rotation U x) = (U : Matrix (Fin 2) (Fin 2) ℂ) * pauliVec x *
      star (U : Matrix (Fin 2) (Fin 2) ℂ) :=
  pauliVec_rotationLin U x

theorem rotation_one : rotation 1 = 1 :=
  LinearIsometryEquiv.ext fun x => pauliVec_injective (by simp [pauliVec_rotation])

theorem rotation_mul (U V : unitaryGroup (Fin 2) ℂ) :
    rotation (U * V) = rotation U * rotation V :=
  LinearIsometryEquiv.ext fun x => pauliVec_injective (by
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, pauliVec_rotation,
      Submonoid.coe_mul, star_mul, mul_assoc])

/-- **The spin homomorphism** `U(2) → O(3)`, `U ↦ (x · σ ↦ U (x · σ) U*)`. -/
def spinHom : unitaryGroup (Fin 2) ℂ →* (E3 ≃ₗᵢ[ℝ] E3) where
  toFun := rotation
  map_one' := rotation_one
  map_mul' := rotation_mul

theorem spinHom_apply (U : unitaryGroup (Fin 2) ℂ) : spinHom U = rotation U := rfl

theorem triple_rotation (U : unitaryGroup (Fin 2) ℂ) (x y z : E3) :
    triple (rotation U x) (rotation U y) (rotation U z) = triple x y z := by
  have h := trace_pauliVec_mul_mul (rotation U x) (rotation U y) (rotation U z)
  rw [pauliVec_rotation, pauliVec_rotation, pauliVec_rotation] at h
  simp only [mul_assoc, star_mul_mul_cancel] at h
  have key : ((U : Matrix (Fin 2) (Fin 2) ℂ) * (pauliVec x * (pauliVec y *
      (pauliVec z * star (U : Matrix (Fin 2) (Fin 2) ℂ))))).trace =
      (pauliVec x * pauliVec y * pauliVec z).trace := by
    rw [trace_mul_comm]
    simp only [mul_assoc, star_mul_unitary, mul_one]
  rw [key, trace_pauliVec_mul_mul, mul_assoc] at h
  have h' := mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ two_ne_zero h)
  exact_mod_cast h'.symm

/-- **Rotations have determinant one.** -/
theorem det_rotation (U : unitaryGroup (Fin 2) ℂ) :
    LinearMap.det (rotation U).toLinearMap = 1 := by
  rw [det_eq_triple]
  change triple (rotation U _) (rotation U _) (rotation U _) = 1
  rw [triple_rotation]
  simp [triple]

theorem pauliVec_single (a : Fin 3) : pauliVec (EuclideanSpace.single a 1) = pauli a := by
  simp [pauliVec, PiLp.single_apply]

/-- **Kernel on `U(2)`.** A unitary acts trivially exactly when it is a scalar. -/
theorem rotation_eq_one_iff (U : unitaryGroup (Fin 2) ℂ) :
    rotation U = 1 ↔ ∃ c : ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
  constructor
  · intro h
    have hc : ∀ a, (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli a = pauli a * U := by
      intro a
      have h1 : pauliVec (rotation U (EuclideanSpace.single a 1)) =
          pauliVec (EuclideanSpace.single a 1) := by rw [h]; rfl
      rw [pauliVec_rotation, pauliVec_single] at h1
      calc (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli a
          = (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli a *
            (star (U : Matrix (Fin 2) (Fin 2) ℂ) * U) := by rw [star_mul_unitary, mul_one]
        _ = (U * pauli a * star (U : Matrix (Fin 2) (Fin 2) ℂ)) * U := by simp only [mul_assoc]
        _ = pauli a * U := by rw [h1]
    have hz01 := congrFun (congrFun (hc 2) 0) 1
    have hz10 := congrFun (congrFun (hc 2) 1) 0
    have hx01 := congrFun (congrFun (hc 0) 0) 1
    simp [pauli, mul_apply, Fin.sum_univ_two] at hz01 hz10 hx01
    have h01 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * hz01
    have h10 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * hz10
    refine ⟨(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hx01.symm]
  · rintro ⟨c, hc⟩
    refine LinearIsometryEquiv.ext fun x => pauliVec_injective ?_
    have hcomm : (U : Matrix (Fin 2) (Fin 2) ℂ) * pauliVec x = pauliVec x * U := by
      rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [pauliVec_rotation, hcomm, mul_assoc, unitary_mul_star, mul_one]
    rfl

/-- The spin homomorphism on `SU(2)`. -/
def suHom : specialUnitaryGroup (Fin 2) ℂ →* (E3 ≃ₗᵢ[ℝ] E3) :=
  spinHom.comp (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

theorem suHom_apply (U : specialUnitaryGroup (Fin 2) ℂ) :
    suHom U = rotation ⟨U, specialUnitaryGroup_le_unitaryGroup U.2⟩ := rfl

/-- **The kernel of `SU(2) → SO(3)` is `{1, -1}`.** -/
theorem suHom_eq_one_iff (U : specialUnitaryGroup (Fin 2) ℂ) :
    suHom U = 1 ↔ (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [suHom_apply, rotation_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (mem_specialUnitaryGroup_iff.mp U.2).2
    change (U : Matrix (Fin 2) (Fin 2) ℂ) = c • 1 at hc
    rw [hc, det_smul, det_one, Fintype.card_fin, mul_one] at hdet
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hfac with h | h
    · left
      rw [hc, sub_eq_zero.mp h, one_smul]
    · right
      rw [hc, eq_neg_of_add_eq_zero_left h, neg_smul, one_smul]
  · rintro (h | h)
    · exact ⟨1, by rw [one_smul]; exact h⟩
    · exact ⟨-1, by rw [neg_smul, one_smul]; exact h⟩

theorem pauliVec_mem_unitaryGroup {u : E3} (hu : ‖u‖ = 1) :
    pauliVec u ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, (pauliVec_isHermitian u).eq,
    pauliVec_mul_self, hu]
  simp

/-- For a unit vector `u`, conjugation by `u · σ` is `y ↦ 2 ⟨u, y⟩ u - y`, the rotation by `π`
about `u`. -/
theorem rotation_pauliVec {u : E3} (hu : ‖u‖ = 1) (y : E3) :
    rotation ⟨pauliVec u, pauliVec_mem_unitaryGroup hu⟩ y = (2 * inner ℝ u y) • u - y := by
  apply pauliVec_injective
  rw [pauliVec_rotation]
  change pauliVec u * pauliVec y * star (pauliVec u) = _
  rw [star_eq_conjTranspose, (pauliVec_isHermitian u).eq, pauliVec_mul_mul_self, hu, one_pow,
    one_smul]

theorem norm_inv_norm_smul {v : E3} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- For `v ≠ 0`, conjugation by `v̂ · σ` is minus the reflection in the plane `v⊥`. -/
theorem rotation_pauliVec_eq_neg_reflection {v : E3} (hv : v ≠ 0) (y : E3) :
    rotation ⟨pauliVec (‖v‖⁻¹ • v), pauliVec_mem_unitaryGroup (norm_inv_norm_smul hv)⟩ y =
      -((Submodule.span ℝ {v})ᗮ.reflection y) := by
  rw [rotation_pauliVec (norm_inv_norm_smul hv), Submodule.reflection_orthogonal_apply, neg_neg,
    Submodule.reflection_singleton_apply, real_inner_smul_left]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [smul_smul, two_smul, ← add_smul]
  congr 2
  field_simp
  ring

/-- A product of reflections of `ℝ³` is, up to the sign `(-1)ᵏ`, the rotation of a unitary of
determinant `(-1)ᵏ`. -/
theorem exists_unitary_of_reflections (l : List E3) :
    ∃ (W : unitaryGroup (Fin 2) ℂ) (k : ℕ), (W : Matrix (Fin 2) (Fin 2) ℂ).det = (-1) ^ k ∧
      ∀ y, rotation W y =
        ((-1 : ℝ) ^ k) • (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod y := by
  induction l with
  | nil => exact ⟨1, 0, by simp, fun y => by simp [rotation_one]⟩
  | cons v l ih =>
    obtain ⟨W, k, hdet, hW⟩ := ih
    by_cases hv : v = 0
    · refine ⟨W, k, hdet, fun y => ?_⟩
      subst hv
      rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Submodule.reflection_mem_subspace_eq_self, hW]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_zero_left _)
    · let Wv : unitaryGroup (Fin 2) ℂ :=
        ⟨pauliVec (‖v‖⁻¹ • v), pauliVec_mem_unitaryGroup (norm_inv_norm_smul hv)⟩
      refine ⟨Wv * W, k + 1, ?_, fun y => ?_⟩
      · rw [Submonoid.coe_mul, det_mul, hdet, pow_succ]
        change (pauliVec (‖v‖⁻¹ • v)).det * _ = _
        rw [det_pauliVec, norm_inv_norm_smul hv]
        push_cast
        ring
      · rw [rotation_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hW,
          LinearIsometryEquiv.map_smul, rotation_pauliVec_eq_neg_reflection hv, List.map_cons,
          List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, pow_succ]
        module

/-- **`SU(2)` maps onto `SO(3)`.** Every rotation of `ℝ³` of determinant one is `suHom U`. -/
theorem exists_suHom_eq (φ : E3 ≃ₗᵢ[ℝ] E3) (hφ : LinearMap.det φ.toLinearMap = 1) :
    ∃ U : specialUnitaryGroup (Fin 2) ℂ, suHom U = φ := by
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  obtain ⟨W, k, hdet, hW⟩ := exists_unitary_of_reflections l
  have hlin : (rotation W).toLinearMap = ((-1 : ℝ) ^ k) • φ.toLinearMap :=
    LinearMap.ext fun y => by rw [hl]; exact hW y
  have hk3 : ((-1 : ℝ) ^ k) ^ 3 = 1 := by
    have h := congrArg LinearMap.det hlin
    rwa [det_rotation, LinearMap.det_smul, hφ, finrank_euclideanSpace_fin, mul_one,
      eq_comm] at h
  have hk : (-1 : ℝ) ^ k = 1 := by
    rcases neg_one_pow_eq_or ℝ k with h | h
    · exact h
    · rw [h] at hk3
      norm_num at hk3
  have hdet1 : (W : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [hdet]
    exact_mod_cast hk
  refine ⟨⟨W, mem_specialUnitaryGroup_iff.mpr ⟨W.2, hdet1⟩⟩, ?_⟩
  refine LinearIsometryEquiv.ext fun y => ?_
  change rotation W y = φ y
  rw [hW, hk, one_smul, ← hl]

/-- **The image of `SU(2)` is `SO(3)`.** -/
theorem range_suHom : Set.range suHom = {φ | LinearMap.det φ.toLinearMap = 1} := by
  ext φ
  constructor
  · rintro ⟨U, rfl⟩
    exact det_rotation _
  · exact exists_suHom_eq φ

end ProjectAinos.QuantumMechanics.Finite.SpinRotation
