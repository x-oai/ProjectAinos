/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumInformation.Entanglement
public import ProjectAinos.QuantumInformation.Kraus

/-! # Quantum teleportation

The protocol has three qubits: the input `A`, and Alice's half `A'` and Bob's half `B` of a
Bell pair. It is the composite of two channels.

1. `appendChannel bellState` adjoins the Bell pair: `ρ ↦ ρ ⊗ ω`.
2. `teleportInstrument` measures `A A'` in the Bell basis `|β_{x z}⟩`, applies the Pauli
   correction `Z^z X^x` to `B` and discards `A A'`. Its outcome `(x, z)` is the classical
   record.

Forgetting the record, the composite is the identity channel on `A`, and so is its
amplification by every reference system `R`: an input entangled with `R` is teleported with its
entanglement. Each outcome has probability `1/4` whatever the input. The proof shows that each
Kraus operator of the composite is `½·1`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumInformation

open ProjectAinos.QuantumMechanics.Finite

/-! ## Adjoining a state -/

/-- The linear map `X ↦ X ⊗ σ`. -/
def appendMap (m : Type) {l : Type} (σ : Matrix l l ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix (m × l) (m × l) ℂ where
  toFun X := X ⊗ₖ σ
  map_add' X Y := add_kronecker X Y σ
  map_smul' c X := smul_kronecker c X σ

theorem appendMap_apply {m l : Type} (σ : Matrix l l ℂ) (X : Matrix m m ℂ) :
    appendMap m σ X = X ⊗ₖ σ := rfl

/-- Adjoining a state is a channel. -/
def appendChannel (m : Type) {l : Type} [Fintype m] [Fintype l] [DecidableEq l]
    (σ : Matrix l l ℂ) (hσ : IsDensity σ) : Channel m (m × l) where
  toLinearMap := appendMap m σ
  completelyPositive := by
    intro k _ _ X hX
    have : amplify k (appendMap m σ) X =
        (X ⊗ₖ σ).submatrix (Equiv.prodAssoc k m l).symm (Equiv.prodAssoc k m l).symm := by
      ext ⟨a, i, c⟩ ⟨b, j, d⟩
      rfl
    rw [this]
    exact (hX.kronecker hσ.1).submatrix _
  tracePreserving X := by
    rw [appendMap_apply, trace_kronecker, hσ.2, mul_one]

/-! ## The Bell measurement with corrections -/

/-- The unnormalized Bell vector `|β_{x z}⟩ = ∑ₐ (-1)^{z a} |a, a + x⟩`. -/
def bellVec (o : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.2 = p.1 + o.1 then (-1) ^ (o.2.val * p.1.val) else 0

/-- The Pauli correction `Z^z X^x` of outcome `(x, z)`. -/
def correction (o : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b c => if c = b + o.1 then (-1) ^ (o.2.val * b.val) else 0

/-- The operator `⟨β_{x z}|_{A A'} ⊗ 1_B` from `A × (A' × B)` to `B`. -/
def bellBra (o : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun b p => if p.2.2 = b then star (bellVec o (p.1, p.2.1)) else 0

/-- The Kraus operator of outcome `(x, z)`, up to the factor `1/√2`. -/
def teleportKraus (o : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  correction o * bellBra o

/-- The isometry `|a⟩ ↦ |a⟩ ⊗ (|00⟩ + |11⟩)` that adjoins the unnormalized Bell pair. -/
def bellEmbed : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2) ℂ :=
  Matrix.of fun p a => if p.1 = a ∧ p.2.1 = p.2.2 then 1 else 0

theorem kronecker_bellState (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ⊗ₖ bellState = (2 : ℂ)⁻¹ • (bellEmbed * X * bellEmbedᴴ) := by
  ext ⟨a, c, d⟩ ⟨b, c', d'⟩
  simp [kroneckerMap_apply, maxEntangled_apply, bellEmbed, mul_apply, conjTranspose_apply,
    apply_ite (star : ℂ → ℂ), ite_and]
  split_ifs <;> ring

/-- **Each Kraus operator of the protocol is a multiple of the identity.** -/
theorem teleportKraus_mul_bellEmbed (o : Fin 2 × Fin 2) : teleportKraus o * bellEmbed = 1 := by
  obtain ⟨x, z⟩ := o
  ext b a
  fin_cases x <;> fin_cases z <;> fin_cases b <;> fin_cases a <;>
    simp [teleportKraus, correction, bellBra, bellVec, bellEmbed, mul_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type, one_apply]

/-- The Bell vectors form an orthogonal basis of norm `√2`. -/
theorem sum_bellVec (p q : Fin 2 × Fin 2) :
    ∑ o, bellVec o p * star (bellVec o q) = if p = q then 2 else 0 := by
  obtain ⟨a, a'⟩ := p
  obtain ⟨b, b'⟩ := q
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [bellVec, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem sum_teleportKraus : ∑ o, (teleportKraus o)ᴴ * teleportKraus o = (2 : ℂ) • 1 := by
  have hC : ∀ o, (correction o)ᴴ * correction o = 1 := by
    intro o
    obtain ⟨x, z⟩ := o
    ext b c
    fin_cases x <;> fin_cases z <;> fin_cases b <;> fin_cases c <;>
      simp [correction, mul_apply, Fin.sum_univ_two, conjTranspose_apply, one_apply]
  have h : ∀ o, (teleportKraus o)ᴴ * teleportKraus o = (bellBra o)ᴴ * bellBra o := by
    intro o
    rw [teleportKraus, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (correction o)ᴴ,
      hC, Matrix.one_mul]
  simp_rw [h]
  ext ⟨a, c, d⟩ ⟨b, c', d'⟩
  have hs := sum_bellVec (a, c) (b, c')
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, bellBra, of_apply,
    apply_ite (star : ℂ → ℂ), star_star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.smul_apply,
    one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hd : d = d'
  · subst hd
    simp only [Prod.mk.injEq] at hs
    simpa using hs
  · simp [hd]

/-- The Bell measurement on `A A'` with Pauli corrections on `B`: the outcome `(x, z)` applies
`Y ↦ ½ K Y Kᴴ` with `K = (Z^z X^x)(⟨β_{x z}| ⊗ 1)`. -/
def teleportInstrument : Instrument (Fin 2 × Fin 2) (Fin 2 × (Fin 2 × Fin 2)) (Fin 2) where
  op o := (2 : ℂ)⁻¹ • krausMap (fun _ : Unit => teleportKraus o)
  completelyPositive o := (isCompletelyPositive_krausMap _).smul <| by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by norm_num)
  tracePreserving := by
    intro Y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, trace_sum,
      trace_smul, krausMap_apply, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    simp_rw [trace_mul_cycle (teleportKraus _)]
    rw [← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul, sum_teleportKraus, smul_mul_assoc,
      Matrix.one_mul, trace_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero,
      one_mul]

/-- The teleportation channel: adjoin the Bell pair, measure, correct and forget the record. -/
def teleportation : Channel (Fin 2) (Fin 2) :=
  teleportInstrument.channel.comp (appendChannel (Fin 2) bellState isDensity_maxEntangled)

theorem teleportInstrument_op_append (o : Fin 2 × Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    teleportInstrument.op o (X ⊗ₖ bellState) = (4 : ℂ)⁻¹ • X := by
  have h := teleportKraus_mul_bellEmbed o
  simp only [teleportInstrument, LinearMap.smul_apply, krausMap_apply, Finset.univ_unique,
    Finset.sum_singleton, kronecker_bellState, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have : teleportKraus o * (bellEmbed * X * bellEmbedᴴ) * (teleportKraus o)ᴴ = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc,
      ← conjTranspose_mul, h, conjTranspose_one, Matrix.mul_one]
  rw [this]
  norm_num

/-- **Teleportation is the identity channel.** -/
theorem teleportation_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    teleportation.toLinearMap X = X := by
  change (∑ o, teleportInstrument.op o) (X ⊗ₖ bellState) = X
  simp only [LinearMap.sum_apply, teleportInstrument_op_append,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem teleportation_eq_id : teleportation.toLinearMap = LinearMap.id :=
  LinearMap.ext teleportation_apply

/-- **Teleportation preserves entanglement with a reference system**: its amplification by
every reference system is the identity. -/
theorem amplify_teleportation (k : Type) (Y : Matrix (k × Fin 2) (k × Fin 2) ℂ) :
    amplify k teleportation.toLinearMap Y = Y := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [amplify_apply, teleportation_apply]
  rfl

/-- Every outcome of the Bell measurement has probability `1/4`, whatever the input. -/
theorem teleport_prob (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensity ρ) (o : Fin 2 × Fin 2) :
    teleportInstrument.prob (ρ ⊗ₖ bellState) o = 1 / 4 := by
  rw [Instrument.prob, teleportInstrument_op_append, trace_smul, hρ.2, smul_eq_mul, mul_one]
  norm_num

end ProjectAinos.QuantumInformation
