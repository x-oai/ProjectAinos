/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumInformation.Kraus
public import ProjectAinos.QuantumMechanics.Finite.Examples

/-! # The three-qubit repetition code

Three qubits are indexed by bit strings `s : Fin 3 → Fin 2`. The code encodes a qubit by
`|b⟩ ↦ |b b b⟩`. The error `X_k` flips the bit `k`, and the syndrome `(s₀ + s₁, s₁ + s₂)` of a
bit string names the flipped bit. The recovery measures the syndrome and flips the named bit
back; it is a channel with the Kraus operators `X_{c(σ)} Π_σ`.

The recovery undoes each error of `{I, X₁, X₂, X₃}` exactly on every encoded state. It does not
undo the phase flip `Z₁`: on the code space `Z₁` acts as the logical `Z`, which has syndrome
zero, so the recovery leaves it in place. The bit-string identities behind the recovery are
finite and are checked by `decide`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumInformation.RepetitionCode

open ProjectAinos.QuantumMechanics.Finite

/-- Bit strings of length three, the basis of three qubits. -/
abbrev Bits := Fin 3 → Fin 2

/-- No flip (`none`) or the flip of one bit (`some k`). -/
def flipOpt : Option (Fin 3) → Bits → Bits
  | none, s => s
  | some k, s => Function.update s k (s k + 1)

/-- The syndrome `(s₀ + s₁, s₁ + s₂)` of a bit string. -/
def syndrome (s : Bits) : Fin 2 × Fin 2 := (s 0 + s 1, s 1 + s 2)

/-- The flip that the recovery applies for a syndrome. -/
def correctionOf (σ : Fin 2 × Fin 2) : Option (Fin 3) :=
  if σ = (1, 0) then some 0 else if σ = (1, 1) then some 1 else if σ = (0, 1) then some 2
  else none

/-- The syndrome of an error. -/
def errSyndrome (e : Option (Fin 3)) : Fin 2 × Fin 2 := syndrome (flipOpt e fun _ => 0)

theorem flipOpt_flipOpt : ∀ (e : Option (Fin 3)) (s : Bits), flipOpt e (flipOpt e s) = s := by
  decide

theorem flipOpt_injective (e : Option (Fin 3)) : Function.Injective (flipOpt e) :=
  Function.LeftInverse.injective (flipOpt_flipOpt e)

/-- The table of the recovery: after the correction of syndrome `σ`, the error `e` leaves a
code word exactly when `σ` is the syndrome of `e` and the string was a code word. -/
theorem recovery_table : ∀ (e : Option (Fin 3)) (σ : Fin 2 × Fin 2) (s : Bits) (b : Fin 2),
    (syndrome (flipOpt (correctionOf σ) s) = σ ∧
        flipOpt e (flipOpt (correctionOf σ) s) = fun _ => b) ↔
      (σ = errSyndrome e ∧ s = fun _ => b) := by
  decide

theorem const_eq_const_iff : ∀ a b : Fin 2, ((fun _ : Fin 3 => a) = fun _ => b) ↔ a = b := by
  decide

/-- The operator of an error: `none` is the identity and `some k` is the bit flip `X_k`. -/
def errorOp (e : Option (Fin 3)) : Matrix Bits Bits ℂ :=
  Matrix.of fun s t => if t = flipOpt e s then 1 else 0

theorem errorOp_mul {l : Type} (e : Option (Fin 3)) (M : Matrix Bits l ℂ) (s : Bits) (j : l) :
    (errorOp e * M) s j = M (flipOpt e s) j := by
  simp [errorOp, mul_apply]

theorem errorOp_none : errorOp none = 1 := by
  ext s t
  simp [errorOp, flipOpt, one_apply, eq_comm]

theorem errorOp_conjTranspose_mul_self (e : Option (Fin 3)) : (errorOp e)ᴴ * errorOp e = 1 := by
  have h : ∀ s u : Bits, (s = flipOpt e u) ↔ (u = flipOpt e s) := by
    intro s u
    constructor <;> rintro rfl <;> rw [flipOpt_flipOpt]
  ext s t
  simp only [errorOp, mul_apply, conjTranspose_apply, of_apply, apply_ite (star : ℂ → ℂ),
    star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp_rw [h t, h s]
  simp [(flipOpt_injective e).eq_iff, one_apply]

/-- The encoding isometry `|b⟩ ↦ |b b b⟩`. -/
def encode : Matrix Bits (Fin 2) ℂ := Matrix.of fun s b => if s = (fun _ => b) then 1 else 0

theorem encode_conjTranspose_mul : encodeᴴ * encode = 1 := by
  ext a b
  simp [encode, mul_apply, conjTranspose_apply, apply_ite (star : ℂ → ℂ), one_apply,
    const_eq_const_iff]
  exact if_congr eq_comm rfl rfl

/-- Encoded states are states. -/
theorem isDensity_encode {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensity ρ) :
    IsDensity (encode * ρ * encodeᴴ) :=
  ⟨hρ.1.mul_mul_conjTranspose_same _, by
    rw [trace_mul_cycle, encode_conjTranspose_mul, Matrix.one_mul, hρ.2]⟩

/-- The syndrome projection `Π_σ`. -/
def synProj (σ : Fin 2 × Fin 2) : Matrix Bits Bits ℂ :=
  diagonal fun s => if syndrome s = σ then 1 else 0

/-- The Kraus operator `X_{c(σ)} Π_σ` of the recovery. -/
def recoveryKraus (σ : Fin 2 × Fin 2) : Matrix Bits Bits ℂ :=
  errorOp (correctionOf σ) * synProj σ

theorem sum_recoveryKraus : ∑ σ, (recoveryKraus σ)ᴴ * recoveryKraus σ = 1 := by
  have h : ∀ σ, (recoveryKraus σ)ᴴ * recoveryKraus σ = synProj σ := by
    intro σ
    rw [recoveryKraus, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (errorOp _)ᴴ,
      errorOp_conjTranspose_mul_self, Matrix.one_mul, synProj, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    congr 1
    ext s
    split_ifs <;> simp_all
  simp_rw [h, synProj]
  ext s t
  by_cases hst : s = t <;> simp [Matrix.sum_apply, hst, one_apply]

/-- The recovery channel: measure the syndrome and flip the named bit back. -/
def recovery : Channel Bits Bits := krausChannel recoveryKraus sum_recoveryKraus

theorem recoveryKraus_mul_errorOp_mul_encode (e : Option (Fin 3)) (σ : Fin 2 × Fin 2) :
    recoveryKraus σ * errorOp e * encode = if σ = errSyndrome e then encode else 0 := by
  ext s b
  rw [recoveryKraus, Matrix.mul_assoc, Matrix.mul_assoc, errorOp_mul, synProj, diagonal_mul,
    errorOp_mul]
  simp only [encode, of_apply, ite_zero_mul_ite_zero, mul_one]
  rw [if_congr (recovery_table e σ s b) rfl rfl]
  by_cases hσ : σ = errSyndrome e <;> simp [hσ]

/-- **The repetition code corrects every single bit flip**: on every encoded state, the recovery
undoes each error of `{I, X₁, X₂, X₃}` exactly. -/
theorem recovery_errorOp (e : Option (Fin 3)) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    recovery.toLinearMap (errorOp e * (encode * ρ * encodeᴴ) * (errorOp e)ᴴ) =
      encode * ρ * encodeᴴ := by
  have h : ∀ σ, recoveryKraus σ * (errorOp e * (encode * ρ * encodeᴴ) * (errorOp e)ᴴ) *
      (recoveryKraus σ)ᴴ =
      (recoveryKraus σ * errorOp e * encode) * ρ * (recoveryKraus σ * errorOp e * encode)ᴴ := by
    intro σ
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [recovery, krausChannel, krausMap_apply, h, recoveryKraus_mul_errorOp_mul_encode]
  simp [apply_ite (fun M : Matrix Bits (Fin 2) ℂ => M * ρ * Mᴴ)]

/-! ## The phase flip is not corrected -/

/-- The phase flip `Z_k`. -/
def phaseFlip (k : Fin 3) : Matrix Bits Bits ℂ := diagonal fun s => (-1) ^ (s k).val

/-- The logical `Z = diag(1, -1)`. -/
def logicalZ : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun b => (-1) ^ b.val

/-- On the code space, every phase flip acts as the logical `Z`. -/
theorem phaseFlip_mul_encode (k : Fin 3) : phaseFlip k * encode = encode * logicalZ := by
  ext s b
  simp only [phaseFlip, logicalZ, encode, diagonal_mul, mul_diagonal, of_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- The recovery maps a phase-flipped code state to the code state with the logical `Z`
applied. -/
theorem recovery_phaseFlip (k : Fin 3) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    recovery.toLinearMap (phaseFlip k * (encode * ρ * encodeᴴ) * (phaseFlip k)ᴴ) =
      encode * (logicalZ * ρ * logicalZᴴ) * encodeᴴ := by
  have h : phaseFlip k * (encode * ρ * encodeᴴ) * (phaseFlip k)ᴴ =
      errorOp none * (encode * (logicalZ * ρ * logicalZᴴ) * encodeᴴ) * (errorOp none)ᴴ := by
    have h1 := phaseFlip_mul_encode k
    rw [errorOp_none, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    calc phaseFlip k * (encode * ρ * encodeᴴ) * (phaseFlip k)ᴴ
        = (phaseFlip k * encode) * ρ * (phaseFlip k * encode)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = encode * (logicalZ * ρ * logicalZᴴ) * encodeᴴ := by
          rw [h1, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  rw [h, recovery_errorOp]

/-- **The phase flip `Z₁` is not corrected**: on the encoded `|+⟩`, the recovery does not
return the encoded state. -/
theorem recovery_phaseFlip_ne :
    recovery.toLinearMap
        (phaseFlip 0 * (encode * Examples.xPlus * encodeᴴ) * (phaseFlip 0)ᴴ) ≠
      encode * Examples.xPlus * encodeᴴ := by
  rw [recovery_phaseFlip]
  intro h
  have h' := congrArg (fun M => encodeᴴ * M * encode) h
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc encodeᴴ encode,
    encode_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one] at h'
  have h01 := congrFun (congrFun h' 0) 1
  rw [logicalZ, diagonal_conjTranspose, diagonal_mul, mul_diagonal] at h01
  simp [Examples.xPlus] at h01
  norm_num at h01

end ProjectAinos.QuantumInformation.RepetitionCode
