/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.Composite

/-! # The maximally entangled state

The maximally entangled state of two copies of a `d`-level system is the pure state
`ω = (1/d) ∑ᵢⱼ |i i⟩⟨j j|`. Both of its marginals are the maximally mixed state `(1/d)·1`,
which is not pure when `d ≥ 2`: the whole is pure and the parts are not. The Bell state is the
case `d = 2`, with marginals `½·1`.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumInformation

open ProjectAinos.QuantumMechanics.Finite

variable (n : Type) [Fintype n] [DecidableEq n]

/-- The unnormalized maximally entangled vector `∑ᵢ |i i⟩`. -/
def entangledKet : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The maximally entangled state `(1/d) ∑ᵢⱼ |i i⟩⟨j j|`. -/
def maxEntangled : Matrix (n × n) (n × n) ℂ :=
  (Fintype.card n : ℂ)⁻¹ • vecMulVec (entangledKet n) (star (entangledKet n))

variable {n}

theorem maxEntangled_apply (p q : n × n) :
    maxEntangled n p q =
      (Fintype.card n : ℂ)⁻¹ * ((if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0)) := by
  simp [maxEntangled, entangledKet, vecMulVec_apply, apply_ite (star : ℂ → ℂ)]

theorem dotProduct_star_entangledKet :
    star (entangledKet n) ⬝ᵥ entangledKet n = Fintype.card n := by
  simp [dotProduct, entangledKet, Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ)]

theorem isDensity_maxEntangled [Nonempty n] : IsDensity (maxEntangled n) := by
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(posSemidef_vecMulVec_self_star _).smul ?_, ?_⟩
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  · rw [maxEntangled, trace_smul, trace_vecMulVec, dotProduct_comm,
      dotProduct_star_entangledKet, smul_eq_mul, inv_mul_cancel₀ hc]

/-- The maximally entangled state is pure. -/
theorem maxEntangled_mul_self [Nonempty n] : maxEntangled n * maxEntangled n = maxEntangled n := by
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [maxEntangled, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, dotProduct_star_entangledKet]
  ext p q
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The marginals of the maximally entangled state are maximally mixed.** -/
theorem partialTraceRight_maxEntangled :
    partialTraceRight (maxEntangled n) = (Fintype.card n : ℂ)⁻¹ • 1 := by
  ext i j
  simp [partialTraceRight_apply, maxEntangled_apply, one_apply]

theorem partialTraceLeft_maxEntangled :
    partialTraceLeft (maxEntangled n) = (Fintype.card n : ℂ)⁻¹ • 1 := by
  ext a b
  simp [partialTraceLeft_apply, maxEntangled_apply, one_apply]
  exact if_congr eq_comm rfl rfl

/-- The maximally mixed state is not pure when `d ≥ 2`. -/
theorem maxMixed_mul_self_ne (hn : 1 < Fintype.card n) :
    ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) * ((Fintype.card n : ℂ)⁻¹ • 1) ≠
      (Fintype.card n : ℂ)⁻¹ • 1 := by
  have hpos : 0 < Fintype.card n := by omega
  obtain ⟨i⟩ : Nonempty n := Fintype.card_pos_iff.mp hpos
  intro h
  have h' := congrFun (congrFun h i) i
  simp only [smul_mul_smul_comm, mul_one, Matrix.smul_apply, one_apply_eq, smul_eq_mul] at h'
  have hc : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc1 : (Fintype.card n : ℂ) ≠ 1 := by exact_mod_cast hn.ne'
  have h2 : (Fintype.card n : ℂ)⁻¹ * ((Fintype.card n : ℂ)⁻¹ - 1) = 0 := by
    rw [mul_sub, h', mul_one, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hc (inv_eq_zero.mp h3)
  · exact hc1 (inv_eq_one.mp (sub_eq_zero.mp h3))

/-- The Bell state `(|00⟩ + |11⟩)/√2` as a density matrix. -/
abbrev bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := maxEntangled (Fin 2)

theorem partialTraceRight_bellState : partialTraceRight bellState = (2 : ℂ)⁻¹ • 1 := by
  rw [partialTraceRight_maxEntangled, Fintype.card_fin, Nat.cast_ofNat]

theorem partialTraceLeft_bellState : partialTraceLeft bellState = (2 : ℂ)⁻¹ • 1 := by
  rw [partialTraceLeft_maxEntangled, Fintype.card_fin, Nat.cast_ofNat]

end ProjectAinos.QuantumInformation
