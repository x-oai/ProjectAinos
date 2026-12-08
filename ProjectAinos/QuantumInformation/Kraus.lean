/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumInformation.Channel
public import ProjectAinos.QuantumMechanics.Finite.Measurement

/-! # Kraus maps and instruments

A Kraus map `X ↦ ∑ᵢ Kᵢ X Kᵢᴴ` is completely positive: its amplification by `k` is the Kraus
map of the operators `1 ⊗ Kᵢ`. It is trace preserving when `∑ᵢ Kᵢᴴ Kᵢ = 1`. The unitary
conjugations and the partial traces are Kraus channels. An instrument is a family of
completely positive maps, indexed by the outcomes, whose sum preserves the trace; the Lüders
instrument of a projection has the two outcomes `P` and `1 - P`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumInformation

open ProjectAinos.QuantumMechanics.Finite

variable {m n : Type}

/-- The Kraus map of a finite family of operators. -/
def krausMap {ι : Type} [Fintype ι] [Fintype m] (K : ι → Matrix n m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ i, K i * X * (K i)ᴴ
  map_add' X Y := by
    change ∑ i, K i * (X + Y) * (K i)ᴴ = ∑ i, K i * X * (K i)ᴴ + ∑ i, K i * Y * (K i)ᴴ
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    change ∑ i, K i * (c • X) * (K i)ᴴ = c • ∑ i, K i * X * (K i)ᴴ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem krausMap_apply {ι : Type} [Fintype ι] [Fintype m] (K : ι → Matrix n m ℂ)
    (X : Matrix m m ℂ) : krausMap K X = ∑ i, K i * X * (K i)ᴴ := rfl

/-- The amplification of a Kraus map is the Kraus map of `1 ⊗ Kᵢ`. -/
theorem amplify_krausMap {ι : Type} [Fintype ι] [Fintype m] (k : Type) [Fintype k]
    [DecidableEq k] (K : ι → Matrix n m ℂ) (X : Matrix (k × m) (k × m) ℂ) :
    amplify k (krausMap K) X =
      ∑ i, ((1 : Matrix k k ℂ) ⊗ₖ K i) * X * ((1 : Matrix k k ℂ) ⊗ₖ K i)ᴴ := by
  ext ⟨a, p⟩ ⟨b, q⟩
  simp [amplify_apply, krausMap_apply, block, Matrix.sum_apply, mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, one_apply, ite_mul,
    Finset.sum_mul, apply_ite (starRingEnd ℂ), mul_ite]

/-- **Kraus maps are completely positive.** -/
theorem isCompletelyPositive_krausMap {ι : Type} [Fintype ι] [Fintype m] [Fintype n]
    (K : ι → Matrix n m ℂ) : IsCompletelyPositive (krausMap K) := by
  intro k _ _ X hX
  rw [amplify_krausMap]
  exact posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same _

theorem isTracePreserving_krausMap {ι : Type} [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] (K : ι → Matrix n m ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    IsTracePreserving (krausMap K) := by
  intro X
  rw [krausMap_apply, trace_sum]
  simp_rw [trace_mul_cycle (K _), ← trace_sum, ← Finset.sum_mul, hK, one_mul]

/-- The Kraus channel of a family with `∑ᵢ Kᵢᴴ Kᵢ = 1`. -/
def krausChannel {ι : Type} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m]
    (K : ι → Matrix n m ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) : Channel m n where
  toLinearMap := krausMap K
  completelyPositive := isCompletelyPositive_krausMap K
  tracePreserving := isTracePreserving_krausMap K hK

/-- The unitary channel `X ↦ U X Uᴴ`. -/
def unitaryChannel [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) : Channel n n :=
  krausChannel (fun _ : Unit => (U : Matrix n n ℂ)) <| by
    simp [← star_eq_conjTranspose]

theorem unitaryChannel_apply [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ)
    (X : Matrix n n ℂ) :
    (unitaryChannel U).toLinearMap X = (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ := by
  simp [unitaryChannel, krausChannel, krausMap_apply]

theorem sum_braRight_conjTranspose_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ k : n, (braRight m k)ᴴ * braRight m k = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.sum_apply, mul_apply, braRight, conjTranspose_apply, one_apply, Prod.ext_iff,
    apply_ite (star : ℂ → ℂ), ite_and]

theorem sum_braLeft_conjTranspose_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i : m, (braLeft n i)ᴴ * braLeft n i = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.sum_apply, mul_apply, braLeft, conjTranspose_apply, one_apply, Prod.ext_iff,
    apply_ite (star : ℂ → ℂ), ite_and]

/-- The partial trace over the second factor is a channel. -/
def partialTraceRightChannel (m n : Type) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : Channel (m × n) m :=
  krausChannel (fun k : n => braRight m k) sum_braRight_conjTranspose_mul

theorem partialTraceRightChannel_apply [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRightChannel m n).toLinearMap X = partialTraceRight X := by
  rw [partialTraceRight_eq_sum]
  rfl

/-- The partial trace over the first factor is a channel. -/
def partialTraceLeftChannel (m n : Type) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : Channel (m × n) n :=
  krausChannel (fun i : m => braLeft n i) sum_braLeft_conjTranspose_mul

theorem partialTraceLeftChannel_apply [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeftChannel m n).toLinearMap X = partialTraceLeft X := by
  rw [partialTraceLeft_eq_sum]; rfl

/-! ## Instruments -/

/-- An instrument with outcomes `o`: completely positive maps whose sum preserves the trace. -/
structure Instrument (o m n : Type) [Fintype o] [Fintype m] [Fintype n] where
  /-- The operation of each outcome. -/
  op : o → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ
  completelyPositive : ∀ x, IsCompletelyPositive (op x)
  tracePreserving : IsTracePreserving (∑ x, op x)

namespace Instrument

variable {o : Type} [Fintype o] [Fintype m] [Fintype n]

/-- The channel that forgets the outcome. -/
def channel (I : Instrument o m n) : Channel m n where
  toLinearMap := ∑ x, I.op x
  completelyPositive := by
    intro k _ _ X hX
    have : amplify k (∑ x, I.op x) X = ∑ x, amplify k (I.op x) X := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [amplify_apply, Matrix.sum_apply, LinearMap.sum_apply]
    rw [this]
    exact posSemidef_sum _ fun x _ => I.completelyPositive x k X hX
  tracePreserving := I.tracePreserving

/-- The probability of an outcome. -/
def prob (I : Instrument o m n) (ρ : Matrix m m ℂ) (x : o) : ℝ := ((I.op x ρ).trace).re

theorem sum_prob (I : Instrument o m n) {ρ : Matrix m m ℂ} (hρ : IsDensity ρ) :
    ∑ x, I.prob ρ x = 1 := by
  have h := I.tracePreserving ρ
  rw [hρ.2, LinearMap.sum_apply, trace_sum] at h
  simp only [prob]
  rw [← Complex.re_sum, h, Complex.one_re]

theorem prob_nonneg [DecidableEq m] (I : Instrument o m n) {ρ : Matrix m m ℂ}
    (hρ : IsDensity ρ) (x : o) : 0 ≤ I.prob ρ x :=
  (Complex.nonneg_iff.mp ((I.completelyPositive x).posSemidef hρ.1).trace_nonneg).1

end Instrument

/-- The Lüders instrument of a projection `P`: the outcome `true` applies `X ↦ P X P` and the
outcome `false` applies `X ↦ (1 - P) X (1 - P)`. -/
def ludersInstrument [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (hP : IsProjection P) :
    Instrument Bool n n where
  op b := krausMap (fun _ : Unit => if b then P else 1 - P)
  completelyPositive _ := isCompletelyPositive_krausMap _
  tracePreserving := by
    have h : (∑ b : Bool, krausMap (fun _ : Unit => if b then P else 1 - P)) =
        krausMap (fun b : Bool => if b then P else 1 - P) := by
      ext X : 1
      simp [krausMap_apply]
    rw [h]
    refine isTracePreserving_krausMap _ ?_
    have h1 : Pᴴ = P := hP.1
    have h2 : P * P = P := hP.2
    have h3 : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, mul_sub, mul_one, h2, sub_self, sub_zero]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, conjTranspose_sub,
      conjTranspose_one, h1, h2, h3]
    abel

end ProjectAinos.QuantumInformation
