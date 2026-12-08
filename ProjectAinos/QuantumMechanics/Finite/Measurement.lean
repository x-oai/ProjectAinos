/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.Spectral
public import ProjectAinos.QuantumMechanics.Finite.State

/-! # Projective measurements and the Born rule

A projective measurement is a finite family of orthogonal projections that sum to the
identity. The Born probability of an outcome with projection `P` in the state `ρ` is
`Re tr (ρ P)`. The probabilities are nonnegative and sum to one, and the normalized Lüders
update `P ρ P / p` is a density matrix whenever `p > 0`. When `p = 0` the unnormalized update
`P ρ P` vanishes, so no post-measurement state is defined.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Finite

variable {n : Type} [Fintype n] [DecidableEq n]

/-- An orthogonal projection. -/
def IsProjection (P : Matrix n n ℂ) : Prop := P.IsHermitian ∧ P * P = P

omit [DecidableEq n] in
theorem IsProjection.posSemidef {P : Matrix n n ℂ} (h : IsProjection P) : P.PosSemidef := by
  simpa only [h.1.eq, h.2] using posSemidef_conjTranspose_mul_self P

theorem IsProjection.complement {P : Matrix n n ℂ} (h : IsProjection P) :
    IsProjection (1 - P) := by
  refine ⟨isHermitian_one.sub h.1, ?_⟩
  simp [mul_sub, sub_mul, h.2]

/-- The rank of an idempotent matrix is its trace. -/
theorem rank_eq_trace_of_mul_self {P : Matrix n n ℂ} (h : P * P = P) :
    (P.rank : ℂ) = P.trace := by
  have he : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
    rw [← mulVecLin_mul, h]
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply',
    (LinearMap.IsIdempotentElem.isProj_range _ he).trace]
  rfl

theorem isProjection_eigenProjection {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : ℝ) :
    IsProjection (eigenProjection hA x) :=
  ⟨eigenProjection_isHermitian hA x, eigenProjection_mul_self hA x⟩

/-- A projective measurement with the finite outcome type `ι`. -/
structure ProjectiveMeasurement (ι : Type) [Fintype ι] (n : Type) [Fintype n]
    [DecidableEq n] where
  proj : ι → Matrix n n ℂ
  isProjection : ∀ i, IsProjection (proj i)
  sum_eq_one : ∑ i, proj i = 1

/-- The Born probability of the outcome with projection `P` in the state `ρ`. -/
def born (ρ P : Matrix n n ℂ) : ℝ := (ρ * P).trace.re

omit [DecidableEq n] in
theorem born_nonneg {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P) :
    0 ≤ born ρ P :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg hρ.1 hP.posSemidef)).1

omit [DecidableEq n] in
theorem ofReal_born {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P) :
    ((born ρ P : ℝ) : ℂ) = (ρ * P).trace := by
  have h := Complex.nonneg_iff.mp (trace_mul_nonneg hρ.1 hP.posSemidef)
  apply Complex.ext
  · simp [born]
  · simp [h.2]

/-- **Born normalization.** The outcome probabilities of a projective measurement sum to
one. -/
theorem sum_born {ι : Type} [Fintype ι] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (M : ProjectiveMeasurement ι n) : ∑ i, born ρ (M.proj i) = 1 := by
  simp only [born, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, M.sum_eq_one, mul_one,
    hρ.2, Complex.one_re]

theorem born_le_one {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P) :
    born ρ P ≤ 1 := by
  have h₁ := born_nonneg hρ hP.complement
  have h₂ : born ρ (1 - P) = 1 - born ρ P := by
    simp [born, mul_sub, trace_sub, hρ.2]
  linarith

omit [DecidableEq n] in
theorem trace_projection_mul_mul {ρ P : Matrix n n ℂ} (hP : IsProjection P) :
    (P * ρ * P).trace = (ρ * P).trace := by
  rw [trace_mul_cycle, hP.2, trace_mul_comm]

omit [DecidableEq n] in
theorem posSemidef_projection_mul_mul {ρ P : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hP : IsProjection P) : (P * ρ * P).PosSemidef := by
  have h := hρ.mul_mul_conjTranspose_same P
  rwa [hP.1.eq] at h

/-- The normalized Lüders update after the outcome with projection `P`. -/
def luders (ρ P : Matrix n n ℂ) : Matrix n n ℂ := ((born ρ P : ℝ) : ℂ)⁻¹ • (P * ρ * P)

omit [DecidableEq n] in
/-- **Lüders update.** After an outcome of positive probability the normalized update is a
density matrix. -/
theorem isDensity_luders {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P)
    (hp : 0 < born ρ P) : IsDensity (luders ρ P) := by
  refine ⟨(posSemidef_projection_mul_mul hρ.1 hP).smul ?_, ?_⟩
  · exact inv_nonneg.mpr (Complex.zero_le_real.mpr hp.le)
  · rw [luders, trace_smul, trace_projection_mul_mul hP, ← ofReal_born hρ hP, smul_eq_mul,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne')]

omit [DecidableEq n] in
/-- **Zero-probability outcomes.** An outcome has probability zero exactly when the
unnormalized update vanishes. -/
theorem born_eq_zero_iff {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P) :
    born ρ P = 0 ↔ P * ρ * P = 0 := by
  constructor
  · intro h
    apply (posSemidef_projection_mul_mul hρ.1 hP).trace_eq_zero_iff.mp
    rw [trace_projection_mul_mul hP, ← ofReal_born hρ hP, h, Complex.ofReal_zero]
  · intro h
    rw [born, ← trace_projection_mul_mul hP, h, trace_zero, Complex.zero_re]

omit [DecidableEq n] in
/-- The update after a zero-probability outcome is not a state. -/
theorem not_isDensity_luders {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P)
    (hp : born ρ P = 0) : ¬ IsDensity (luders ρ P) := by
  rintro ⟨-, htr⟩
  rw [luders, (born_eq_zero_iff hρ hP).mp hp, smul_zero, trace_zero] at htr
  exact zero_ne_one htr

/-- **Repeatability.** Repeating the measurement after an outcome gives the same outcome with
certainty. -/
theorem born_luders {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hP : IsProjection P)
    (hp : 0 < born ρ P) : born (luders ρ P) P = 1 := by
  have hPP : luders ρ P * P = luders ρ P := by
    rw [luders, smul_mul_assoc, mul_assoc (P * ρ), hP.2]
  rw [born, hPP, (isDensity_luders hρ hP hp).2, Complex.one_re]

/-- The spectral measurement of a Hermitian observable. -/
def spectralMeasurement {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ProjectiveMeasurement (spectrumSet hA) n where
  proj x := eigenProjection hA x
  isProjection x := isProjection_eigenProjection hA x
  sum_eq_one := by
    rw [Finset.sum_coe_sort (spectrumSet hA) (eigenProjection hA), sum_eigenProjection]

/-- The expectation of an observable is the mean of its spectral values under the Born
probabilities. -/
theorem trace_mul_re_eq_sum_born {ρ A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (ρ * A).trace.re = ∑ x ∈ spectrumSet hA, x * born ρ (eigenProjection hA x) := by
  conv_lhs => rw [← sum_smul_eigenProjection_eq hA]
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul, born]

end ProjectAinos.QuantumMechanics.Finite
