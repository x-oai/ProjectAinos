/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-! # States of a finite quantum system

A state of the full matrix algebra `M_n(ℂ)` is a positive normalized complex-linear
functional. This file proves that every state is the trace pairing with a unique density
matrix, that is a positive semidefinite matrix of trace one, and that the extreme states are
exactly those whose density matrix has rank one.

The index type `n` is any finite type. The qubit types of `QuantumMechanics.Qubit` are the
case `n = Fin 2`; the comparison is in `QuantumMechanics.Finite.QubitBridge`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite

/-- Positive normalized complex-linear functionals on the full matrix algebra. Positivity is
taken on Mathlib's cone of positive semidefinite matrices. -/
structure State (n : Type) [Fintype n] [DecidableEq n] where
  functional : Matrix n n ℂ →ₗ[ℂ] ℂ
  normalized : functional 1 = 1
  positive : ∀ A : Matrix n n ℂ, A.PosSemidef → 0 ≤ functional A

variable {n : Type} [Fintype n] [DecidableEq n]

@[ext] theorem State.ext {s t : State n} (h : s.functional = t.functional) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The convex set of density matrices, as a subset of the real vector space of matrices. -/
def densitySet (n : Type) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ) :=
  {ρ | IsDensity ρ}

/-- Density matrices as a type. -/
abbrev DensityMatrix (n : Type) [Fintype n] [DecidableEq n] := {ρ : Matrix n n ℂ // IsDensity ρ}

/-- The trace pairing `A ↦ tr (ρ A)`. -/
def traceFunctional (ρ : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun A := (ρ * A).trace
  map_add' A B := by simp [mul_add]
  map_smul' c A := by simp

@[simp] theorem traceFunctional_apply (ρ A : Matrix n n ℂ) :
    traceFunctional ρ A = (ρ * A).trace := rfl

/-- The matrix of a functional for the trace pairing: its entries are the values on the
matrix units. -/
def densityOf (ω : Matrix n n ℂ →ₗ[ℂ] ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ω (single j i 1)

theorem trace_densityOf_mul (ω : Matrix n n ℂ →ₗ[ℂ] ℂ) (A : Matrix n n ℂ) :
    (densityOf ω * A).trace = ω A := by
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, trace, diag_apply, mul_apply, densityOf, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul,
    mul_one], map_smul, smul_eq_mul, mul_comm]

theorem densityOf_traceFunctional (ρ : Matrix n n ℂ) : densityOf (traceFunctional ρ) = ρ := by
  ext i j
  simp [densityOf, trace_mul_single]

theorem traceFunctional_densityOf (ω : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    traceFunctional (densityOf ω) = ω :=
  LinearMap.ext (trace_densityOf_mul ω)

/-- The trace pairing identifies matrices with complex-linear functionals. -/
def tracePairing (n : Type) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ ≃ₗ[ℂ] (Matrix n n ℂ →ₗ[ℂ] ℂ) where
  toFun := traceFunctional
  invFun := densityOf
  map_add' ρ σ := LinearMap.ext fun A => by simp [add_mul]
  map_smul' c ρ := LinearMap.ext fun A => by simp
  left_inv := densityOf_traceFunctional
  right_inv := traceFunctional_densityOf

@[simp] theorem tracePairing_apply (ρ : Matrix n n ℂ) :
    tracePairing n ρ = traceFunctional ρ := rfl

omit [DecidableEq n] in
theorem trace_mul_vecMulVec_star (ρ : Matrix n n ℂ) (v : n → ℂ) :
    (ρ * vecMulVec v (star v)).trace = star v ⬝ᵥ (ρ *ᵥ v) := by
  simp only [trace, diag_apply, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]
  ring

theorem dotProduct_densityOf_mulVec (ω : Matrix n n ℂ →ₗ[ℂ] ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (densityOf ω *ᵥ v) = ω (vecMulVec v (star v)) := by
  rw [← trace_mul_vecMulVec_star, trace_densityOf_mul]

/-- A complex matrix whose quadratic form is real is Hermitian. -/
theorem isHermitian_of_forall_im_eq_zero {ρ : Matrix n n ℂ}
    (h : ∀ v : n → ℂ, (star v ⬝ᵥ (ρ *ᵥ v)).im = 0) : ρ.IsHermitian := by
  rw [← isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  apply Complex.conj_eq_iff_im.mpr
  have key : (inner ℂ (toEuclideanLin ρ v) v : ℂ) = star (star v.ofLp ⬝ᵥ (ρ *ᵥ v.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v.ofLp ⬝ᵥ star (ρ *ᵥ v.ofLp) = _
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  rw [key, Complex.star_def, Complex.conj_im, h v.ofLp, neg_zero]

theorem State.densityOf_isHermitian (s : State n) : (densityOf s.functional).IsHermitian :=
  isHermitian_of_forall_im_eq_zero fun v => by
    rw [dotProduct_densityOf_mulVec]
    exact (Complex.nonneg_iff.mp (s.positive _ (posSemidef_vecMulVec_self_star v))).2.symm

theorem State.densityOf_posSemidef (s : State n) : (densityOf s.functional).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg s.densityOf_isHermitian fun v => by
    rw [dotProduct_densityOf_mulVec]
    exact s.positive _ (posSemidef_vecMulVec_self_star v)

theorem State.trace_densityOf (s : State n) : (densityOf s.functional).trace = 1 := by
  simpa [s.normalized] using trace_densityOf_mul s.functional 1

theorem State.isDensity (s : State n) : IsDensity (densityOf s.functional) :=
  ⟨s.densityOf_posSemidef, s.trace_densityOf⟩

omit [DecidableEq n] in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {ρ A : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (ρ * A).trace := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hA
  rw [Finset.mul_sum, trace_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [trace_mul_vecMulVec_star]
    exact hρ.dotProduct_mulVec_nonneg _

/-- The state of a density matrix. -/
def traceState (ρ : DensityMatrix n) : State n where
  functional := traceFunctional ρ.1
  normalized := by simpa using ρ.2.2
  positive A hA := trace_mul_nonneg ρ.2.1 hA

@[simp] theorem traceState_functional (ρ : DensityMatrix n) :
    (traceState ρ).functional = traceFunctional ρ.1 := rfl

/-- **Trace representation of states.** States and density matrices correspond through the
trace pairing. -/
def densityEquiv (n : Type) [Fintype n] [DecidableEq n] : State n ≃ DensityMatrix n where
  toFun s := ⟨densityOf s.functional, s.isDensity⟩
  invFun := traceState
  left_inv s := State.ext (traceFunctional_densityOf s.functional)
  right_inv ρ := Subtype.ext (densityOf_traceFunctional ρ.1)

theorem densityEquiv_apply (s : State n) :
    (densityEquiv n s : Matrix n n ℂ) = densityOf s.functional := rfl

theorem State.functional_eq_trace (s : State n) (A : Matrix n n ℂ) :
    s.functional A = ((densityEquiv n s : Matrix n n ℂ) * A).trace :=
  (trace_densityOf_mul s.functional A).symm

/-- Every state has exactly one density matrix. -/
theorem State.existsUnique_density (s : State n) :
    ∃! ρ : Matrix n n ℂ, IsDensity ρ ∧ ∀ A, s.functional A = (ρ * A).trace := by
  refine ⟨densityOf s.functional, ⟨s.isDensity, s.functional_eq_trace⟩, ?_⟩
  rintro ρ ⟨-, hρ⟩
  rw [← densityOf_traceFunctional ρ]
  exact congrArg densityOf (LinearMap.ext fun A => (hρ A).symm)

/-! ### Unitary conjugation and the spectral form -/

theorem star_mul_unitary (U : unitaryGroup n ℂ) :
    star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
  Unitary.star_mul_self_of_mem U.2

theorem unitary_mul_star (U : unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
  Unitary.mul_star_self_of_mem U.2

/-- Conjugation by a unitary matrix preserves density matrices. -/
theorem IsDensity.conj {X : Matrix n n ℂ} (hX : IsDensity X) (U : unitaryGroup n ℂ) :
    IsDensity ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) := by
  refine ⟨?_, ?_⟩
  · simpa [star_eq_conjTranspose] using hX.1.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  · rw [trace_mul_cycle, star_mul_unitary, one_mul, hX.2]

/-- A diagonal matrix is a density matrix exactly when its entries form a probability
vector. -/
theorem isDensity_diagonal {d : n → ℝ} :
    IsDensity (diagonal fun i => (d i : ℂ)) ↔ (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 1 := by
  simp only [IsDensity, posSemidef_diagonal_iff, trace_diagonal, Complex.zero_le_real]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨h₁, ?_⟩
  · exact_mod_cast h₂
  · exact_mod_cast h₂

theorem eq_unitary_conj_of_isHermitian {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ρ = (hρ.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
      star (hρ.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hρ.spectral_theorem]
  rfl

/-- Undo a unitary conjugation. -/
theorem star_mul_conj_mul (U : unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
      (U : Matrix n n ℂ) = X := by
  simp only [← mul_assoc, star_mul_unitary, one_mul]
  rw [mul_assoc, star_mul_unitary, mul_one]

theorem conj_star_mul_mul (U : unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)) *
      star (U : Matrix n n ℂ) = X := by
  simp only [← mul_assoc, unitary_mul_star, one_mul]
  rw [mul_assoc, unitary_mul_star, mul_one]

/-- The spectral data of a density matrix: a unitary, a probability vector of eigenvalues,
and the rank as the number of nonzero eigenvalues. -/
theorem IsDensity.exists_spectral {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    ∃ (U : unitaryGroup n ℂ) (e : n → ℝ),
      ρ = (U : Matrix n n ℂ) * diagonal (fun i => (e i : ℂ)) * star (U : Matrix n n ℂ) ∧
      (∀ i, 0 ≤ e i) ∧ ∑ i, e i = 1 ∧ ρ.rank = Fintype.card {i // e i ≠ 0} := by
  set H := hρ.1.isHermitian
  refine ⟨H.eigenvectorUnitary, H.eigenvalues, eq_unitary_conj_of_isHermitian H,
    hρ.1.eigenvalues_nonneg, ?_, H.rank_eq_card_non_zero_eigs⟩
  have h₁ : ρ.trace = ∑ i, (H.eigenvalues i : ℂ) := H.trace_eq_sum_eigenvalues
  have h₂ : ((∑ i, H.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h₁]
    exact hρ.2
  exact_mod_cast h₂

/-! ### Extreme states -/

theorem convex_densitySet : Convex ℝ (densitySet n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hxa := hx.1.smul (show (0 : ℂ) ≤ (a : ℂ) from Complex.zero_le_real.mpr ha)
    have hyb := hy.1.smul (show (0 : ℂ) ≤ (b : ℂ) from Complex.zero_le_real.mpr hb)
    simpa [← Complex.coe_smul] using hxa.add hyb
  · rw [trace_add, trace_smul, trace_smul, hx.2, hy.2, ← add_smul, hab, one_smul]

/-- A density matrix of rank one is not a proper mixture. -/
theorem IsDensity.eq_of_rank_eq_one {ρ σ₁ σ₂ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hr : ρ.rank = 1) (h₁ : IsDensity σ₁) (h₂ : IsDensity σ₂) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a • σ₁ + b • σ₂ = ρ) : σ₁ = ρ := by
  obtain ⟨U, e, hspec, -, hsum, hrank⟩ := hρ.exists_spectral
  set V : Matrix n n ℂ := (U : Matrix n n ℂ)
  rw [hrank, Fintype.card_eq_one_iff] at hr
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := hr
  have hzero : ∀ j, j ≠ i₀ → e j = 0 := fun j hj => by
    by_contra h
    exact hj (congrArg Subtype.val (huniq ⟨j, h⟩))
  have he₀ : e i₀ = 1 := by
    rw [← hsum, Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
  set τ₁ := star V * σ₁ * V
  set τ₂ := star V * σ₂ * V
  have hτ : a • τ₁ + b • τ₂ = diagonal (fun i => (e i : ℂ)) := by
    rw [← star_mul_conj_mul U (diagonal fun i => (e i : ℂ)), ← hspec, ← hab]
    simp only [τ₁, τ₂, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, V]
  have hτ₁ : τ₁.PosSemidef := by
    simpa [τ₁, star_eq_conjTranspose] using h₁.1.conjTranspose_mul_mul_same V
  have hτ₂ : τ₂.PosSemidef := by
    simpa [τ₂, star_eq_conjTranspose] using h₂.1.conjTranspose_mul_mul_same V
  have hdiag : ∀ j, j ≠ i₀ → τ₁ j j = 0 := by
    intro j hj
    have hjj := congrFun (congrFun hτ j) j
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, hzero j hj,
      Complex.ofReal_zero, Complex.real_smul] at hjj
    have n₁ : 0 ≤ (a : ℂ) * τ₁ j j :=
      mul_nonneg (Complex.zero_le_real.mpr ha.le) hτ₁.diag_nonneg
    have n₂ : 0 ≤ (b : ℂ) * τ₂ j j :=
      mul_nonneg (Complex.zero_le_real.mpr hb.le) hτ₂.diag_nonneg
    have := ((add_eq_zero_iff_of_nonneg n₁ n₂).mp hjj).1
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast ha.ne')
  have hcol : ∀ i j, j ≠ i₀ → τ₁ i j = 0 := by
    intro i j hj
    have hv : τ₁ *ᵥ Pi.single j 1 = 0 := by
      apply hτ₁.dotProduct_mulVec_zero_iff.mp
      simpa [mulVec_single_one, dotProduct_single] using hdiag j hj
    have := congrFun hv i
    simpa [mulVec_single_one] using this
  have hrow : ∀ i j, i ≠ i₀ → τ₁ i j = 0 := by
    intro i j hi
    rw [← hτ₁.isHermitian.apply i j, hcol j i hi, star_zero]
  have htr : τ₁ i₀ i₀ = 1 := by
    have htrace : τ₁.trace = 1 := by
      simp only [τ₁]
      rw [trace_mul_cycle, unitary_mul_star, one_mul, h₁.2]
    have hdiag₀ : τ₁.trace = τ₁ i₀ i₀ :=
      Finset.sum_eq_single i₀ (fun j _ hj => hrow j j hj) (fun h => absurd (Finset.mem_univ _) h)
    rw [← hdiag₀, htrace]
  have hτD : τ₁ = diagonal (fun i => (e i : ℂ)) := by
    ext i j
    by_cases hi : i = i₀
    · by_cases hj : j = i₀
      · subst hi hj
        simp [htr, he₀]
      · rw [hcol i j hj, diagonal_apply_ne _ (fun h => hj (h.symm.trans hi))]
    · rw [hrow i j hi]
      by_cases hij : i = j
      · subst hij
        simp [hzero i hi]
      · rw [diagonal_apply_ne _ hij]
  calc σ₁ = V * τ₁ * star V := (conj_star_mul_mul U σ₁).symm
    _ = ρ := by rw [hτD, hspec]

/-- A density matrix of rank one is a projection. -/
theorem IsDensity.mul_self_of_rank_eq_one {ρ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hr : ρ.rank = 1) : ρ * ρ = ρ := by
  obtain ⟨U, e, hspec, -, hsum, hrank⟩ := hρ.exists_spectral
  rw [hrank, Fintype.card_eq_one_iff] at hr
  obtain ⟨⟨i₀, _hi₀⟩, huniq⟩ := hr
  have hzero : ∀ j, j ≠ i₀ → e j = 0 := fun j hj => by
    by_contra h
    exact hj (congrArg Subtype.val (huniq ⟨j, h⟩))
  have he₀ : e i₀ = 1 := by
    rw [← hsum, Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
  have hD : diagonal (fun i => (e i : ℂ)) * diagonal (fun i => (e i : ℂ)) =
      diagonal (fun i => (e i : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp [he₀]
    · simp [hzero i hi]
  rw [hspec]
  calc _ = (U : Matrix n n ℂ) * (diagonal (fun i => (e i : ℂ)) *
        (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * diagonal (fun i => (e i : ℂ))) *
        star (U : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = _ := by rw [star_mul_unitary, mul_one, hD]

/-- An extreme density matrix has rank one. -/
theorem rank_eq_one_of_mem_extremePoints {ρ : Matrix n n ℂ}
    (h : ρ ∈ (densitySet n).extremePoints ℝ) : ρ.rank = 1 := by
  obtain ⟨hρ, hext⟩ := h
  have hρ' : IsDensity ρ := hρ
  obtain ⟨U, e, hspec, hnn, hsum, hrank⟩ := hρ'.exists_spectral
  rw [hrank]
  by_contra hne
  have hex : ∃ i, e i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    simp [h] at hsum
  obtain ⟨i, hi⟩ := hex
  have hlt : 1 < Fintype.card {i // e i ≠ 0} :=
    lt_of_le_of_ne (Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩) (Ne.symm hne)
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, hne'⟩ := Fintype.one_lt_card_iff.mp hlt
  have hij : i₀ ≠ j₀ := fun h => hne' (Subtype.ext h)
  set t := e i₀
  have ht0 : 0 < t := lt_of_le_of_ne (hnn i₀) (Ne.symm hi₀)
  have hj0 : 0 < e j₀ := lt_of_le_of_ne (hnn j₀) (Ne.symm hj₀)
  have hpair : t + e j₀ ≤ 1 := by
    rw [← hsum, ← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ht1 : 0 < 1 - t := by linarith
  set μ : n → ℝ := fun j => if j = i₀ then 0 else e j / (1 - t)
  set V : Matrix n n ℂ := (U : Matrix n n ℂ)
  set P : Matrix n n ℂ := V * diagonal (fun j => ((Pi.single i₀ 1 : n → ℝ) j : ℂ)) * star V
  set σ : Matrix n n ℂ := V * diagonal (fun j => (μ j : ℂ)) * star V
  have hP : P ∈ densitySet n := by
    refine IsDensity.conj (isDensity_diagonal.mpr ⟨fun j => ?_, ?_⟩) U
    · by_cases hj : j = i₀ <;> simp [hj]
    · simp
  have hσ : σ ∈ densitySet n := by
    refine IsDensity.conj (isDensity_diagonal.mpr ⟨fun j => ?_, ?_⟩) U
    · by_cases hj : j = i₀
      · simp [μ, hj]
      · simpa [μ, hj] using div_nonneg (hnn j) ht1.le
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, e j = 1 - t := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        ring
      rw [Finset.sum_congr rfl fun j hj => (show μ j = e j / (1 - t) by
        simp [μ, Finset.ne_of_mem_erase hj]), ← Finset.sum_div, hrest, div_self ht1.ne']
      simp [μ]
  have hD : t • diagonal (fun j => ((Pi.single i₀ 1 : n → ℝ) j : ℂ)) +
      (1 - t) • diagonal (fun j => (μ j : ℂ)) = diagonal (fun i => (e i : ℂ)) := by
    ext i j
    by_cases hij' : i = j
    · subst hij'
      by_cases hi : i = i₀
      · subst hi
        simp [μ, t]
      · simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, Pi.single_apply, hi,
          ite_false, μ, Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_add]
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp
    · simp [diagonal_apply_ne _ hij']
  have hmix : t • P + (1 - t) • σ = ρ := by
    rw [hspec, ← hD]
    simp only [P, σ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hPρ : P = ρ := hext hP hσ ⟨t, 1 - t, ht0, ht1, by ring, hmix⟩
  have hDD : diagonal (fun j => ((Pi.single i₀ 1 : n → ℝ) j : ℂ)) =
      diagonal (fun i => (e i : ℂ)) := by
    have h := congrArg (fun X => star V * X * V) (hPρ.trans hspec)
    simpa only [P, V, star_mul_conj_mul] using h
  have := congrFun (congrFun hDD j₀) j₀
  simp [Pi.single_apply, hij.symm] at this
  exact hj₀ (by exact_mod_cast this.symm)

/-- **Purity classification.** A density matrix is an extreme point of the convex set of
density matrices exactly when it has rank one. -/
theorem mem_extremePoints_densitySet {ρ : Matrix n n ℂ} :
    ρ ∈ (densitySet n).extremePoints ℝ ↔ IsDensity ρ ∧ ρ.rank = 1 := by
  refine ⟨fun h => ⟨h.1, rank_eq_one_of_mem_extremePoints h⟩, fun ⟨hρ, hr⟩ => ⟨hρ, ?_⟩⟩
  rintro σ₁ hσ₁ σ₂ hσ₂ ⟨a, b, ha, hb, -, hab⟩
  exact hρ.eq_of_rank_eq_one hr hσ₁ hσ₂ ha hb hab

/-- The states as a convex set of complex-linear functionals. -/
def stateSet (n : Type) [Fintype n] [DecidableEq n] : Set (Matrix n n ℂ →ₗ[ℂ] ℂ) :=
  {f | f 1 = 1 ∧ ∀ A : Matrix n n ℂ, A.PosSemidef → 0 ≤ f A}

theorem State.functional_mem_stateSet (s : State n) : s.functional ∈ stateSet n :=
  ⟨s.normalized, s.positive⟩

theorem image_tracePairing_densitySet : tracePairing n '' densitySet n = stateSet n := by
  ext f
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact (traceState ⟨ρ, hρ⟩).functional_mem_stateSet
  · intro hf
    let s : State n := ⟨f, hf.1, hf.2⟩
    exact ⟨densityOf f, s.isDensity, traceFunctional_densityOf f⟩

theorem extremePoints_stateSet :
    (stateSet n).extremePoints ℝ = tracePairing n '' (densitySet n).extremePoints ℝ := by
  rw [← image_tracePairing_densitySet]
  exact (image_extremePoints ((tracePairing n).restrictScalars ℝ) (densitySet n)).symm

/-- **Extreme states.** A state is extreme exactly when its density matrix has rank one. -/
theorem State.mem_extremePoints_iff (s : State n) :
    s.functional ∈ (stateSet n).extremePoints ℝ ↔ (densityOf s.functional).rank = 1 := by
  rw [extremePoints_stateSet]
  constructor
  · rintro ⟨ρ, hρ, hρs⟩
    have : densityOf s.functional = ρ := by
      rw [← hρs, tracePairing_apply, densityOf_traceFunctional]
    rw [this]
    exact (mem_extremePoints_densitySet.mp hρ).2
  · intro hr
    exact ⟨densityOf s.functional, mem_extremePoints_densitySet.mpr ⟨s.isDensity, hr⟩,
      traceFunctional_densityOf s.functional⟩

end ProjectAinos.QuantumMechanics.Finite
