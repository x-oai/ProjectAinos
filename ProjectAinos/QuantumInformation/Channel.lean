/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.Composite

/-! # Quantum channels

A linear map `Φ : Mₘ(ℂ) → Mₙ(ℂ)` is completely positive when every amplification
`id_k ⊗ Φ`, by an arbitrary finite reference system `k`, maps positive semidefinite matrices to
positive semidefinite matrices. A channel is a completely positive, trace-preserving map.
The amplification acts blockwise, so it needs no tensor product of linear maps: the block
`(a, b)` of `(id_k ⊗ Φ) X` is `Φ` of the block `(a, b)` of `X`.

Kraus maps `X ↦ ∑ᵢ Kᵢ X Kᵢᴴ` are completely positive, and trace preserving when
`∑ᵢ Kᵢᴴ Kᵢ = 1`. Channels compose, and their tensor products are channels; the tensor product
is `(id ⊗ Ψ) ∘ (Φ ⊗ id)`, and `Φ ⊗ id` is `id ⊗ Φ` conjugated by a reindexing.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace ProjectAinos.QuantumInformation

open ProjectAinos.QuantumMechanics.Finite

variable {m n l : Type}

/-- The block `(a, b)` of a matrix indexed by `k × m`. -/
def block {k : Type} (X : Matrix (k × m) (k × m) ℂ) (a b : k) : Matrix m m ℂ :=
  Matrix.of fun i j => X (a, i) (b, j)

/-- The block `(a, b)` of a matrix indexed by `m × l`, the second factor fixed. -/
def blockRight {l : Type} (X : Matrix (m × l) (m × l) ℂ) (a b : l) : Matrix m m ℂ :=
  Matrix.of fun i j => X (i, a) (j, b)

/-- The amplification `id_k ⊗ Φ`, acting blockwise. -/
def amplify (k : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (k × m) (k × m) ℂ →ₗ[ℂ] Matrix (k × n) (k × n) ℂ where
  toFun X := Matrix.of fun p q => Φ (block X p.1 q.1) p.2 q.2
  map_add' X Y := by
    ext p q
    have : block (X + Y) p.1 q.1 = block X p.1 q.1 + block Y p.1 q.1 := by
      ext i j; rfl
    simp [this]
  map_smul' c X := by
    ext p q
    have : block (c • X) p.1 q.1 = c • block X p.1 q.1 := by
      ext i j; rfl
    simp [this]

theorem amplify_apply (k : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k × m) (k × m) ℂ) (a b : k) (i j : n) :
    amplify k Φ X (a, i) (b, j) = Φ (block X a b) i j := rfl

/-- The amplification `Φ ⊗ id_l`, acting blockwise on the first factor. -/
def amplifyRight (l : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (m × l) (m × l) ℂ →ₗ[ℂ] Matrix (n × l) (n × l) ℂ where
  toFun X := Matrix.of fun p q => Φ (blockRight X p.2 q.2) p.1 q.1
  map_add' X Y := by
    ext p q
    have : blockRight (X + Y) p.2 q.2 = blockRight X p.2 q.2 + blockRight Y p.2 q.2 := by
      ext i j; rfl
    simp [this]
  map_smul' c X := by
    ext p q
    have : blockRight (c • X) p.2 q.2 = c • blockRight X p.2 q.2 := by
      ext i j; rfl
    simp [this]

theorem amplifyRight_apply (l : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (m × l) (m × l) ℂ) (i j : n) (a b : l) :
    amplifyRight l Φ X (i, a) (j, b) = Φ (blockRight X a b) i j := rfl

/-- **Complete positivity**: every amplification by a finite reference system preserves
positive semidefiniteness. -/
def IsCompletelyPositive (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ (k : Type) [Fintype k] [DecidableEq k] (X : Matrix (k × m) (k × m) ℂ),
    X.PosSemidef → (amplify k Φ X).PosSemidef

/-- Trace preservation. -/
def IsTracePreserving [Fintype m] [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A completely positive map is positive. -/
theorem IsCompletelyPositive.posSemidef [Fintype m] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsCompletelyPositive Φ)
    {X : Matrix m m ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have h := hΦ Unit (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have : Φ X = (amplify Unit Φ (X.submatrix Prod.snd Prod.snd)).submatrix
      (fun i => ((), i)) (fun i => ((), i)) := by
    ext i j
    rw [submatrix_apply, amplify_apply]
    congr 2
  rw [this]
  exact h.submatrix _

/-- A nonnegative multiple of a completely positive map is completely positive. -/
theorem IsCompletelyPositive.smul {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) {c : ℂ} (hc : 0 ≤ c) : IsCompletelyPositive (c • Φ) := by
  intro k _ _ X hX
  have : amplify k (c • Φ) X = c • amplify k Φ X := by
    ext p q
    rfl
  rw [this]
  exact (hΦ k X hX).smul hc

/-! ## Composition and tensor products -/

theorem amplify_comp (k : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ) :
    amplify k (Ψ ∘ₗ Φ) = amplify k Ψ ∘ₗ amplify k Φ := by
  ext X p q
  rfl

theorem IsCompletelyPositive.comp {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ} (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (Ψ ∘ₗ Φ) := by
  intro k _ _ X hX
  rw [amplify_comp]
  exact hΨ k _ (hΦ k X hX)

theorem IsTracePreserving.comp [Fintype m] [Fintype n] [Fintype l]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) : IsTracePreserving (Ψ ∘ₗ Φ) :=
  fun X => (hΨ _).trans (hΦ X)

/-- The reindexing `k × (m × l) ≃ (k × l) × m` that moves the second factor of a right
amplification to the reference system. -/
def assocSwap (k m l : Type) : k × (m × l) ≃ (k × l) × m where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, (p.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The amplification of `Φ ⊗ id_l` by `k` is the amplification of `Φ` by `k × l`,
reindexed. -/
theorem amplify_amplifyRight (k l : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (k × (m × l)) (k × (m × l)) ℂ) :
    amplify k (amplifyRight l Φ) X =
      (amplify (k × l) Φ (X.submatrix (assocSwap k m l).symm (assocSwap k m l).symm)).submatrix
        (assocSwap k n l) (assocSwap k n l) := by
  ext ⟨a, i, c⟩ ⟨b, j, d⟩
  rfl

theorem IsCompletelyPositive.amplifyRight {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) (l : Type) [Fintype l] [DecidableEq l] :
    IsCompletelyPositive (amplifyRight l Φ) := by
  intro k _ _ X hX
  rw [amplify_amplifyRight]
  exact (hΦ (k × l) _ (hX.submatrix _)).submatrix _

theorem IsCompletelyPositive.amplify {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsCompletelyPositive Φ) (j : Type) [Fintype j] [DecidableEq j] :
    IsCompletelyPositive (amplify j Φ) := by
  intro k _ _ X hX
  have : QuantumInformation.amplify k (QuantumInformation.amplify j Φ) X =
      (QuantumInformation.amplify (k × j) Φ (X.submatrix (Equiv.prodAssoc k j m)
        (Equiv.prodAssoc k j m))).submatrix (Equiv.prodAssoc k j n).symm
        (Equiv.prodAssoc k j n).symm := by
    ext ⟨a, c, i⟩ ⟨b, d, j'⟩
    rfl
  rw [this]
  exact (hΦ (k × j) _ (hX.submatrix _)).submatrix _

/-- The tensor product `Φ ⊗ Ψ = (id ⊗ Ψ) ∘ (Φ ⊗ id)` of maps between different dimensions. -/
def tensor {m' n' : Type} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ) :
    Matrix (m × m') (m × m') ℂ →ₗ[ℂ] Matrix (n × n') (n × n') ℂ :=
  amplify n Ψ ∘ₗ amplifyRight m' Φ

theorem tensor_kronecker [Fintype m] [DecidableEq m] {m' n' : Type} [Fintype m']
    [DecidableEq m'] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ) (A : Matrix m m ℂ) (B : Matrix m' m' ℂ) :
    tensor Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  have h1 : ∀ a b : m', blockRight (A ⊗ₖ B) a b = B a b • A := by
    intro a b; ext i j; simp [blockRight, kroneckerMap_apply, mul_comm]
  have h2 : ∀ i j : n, block (amplifyRight m' Φ (A ⊗ₖ B)) i j = Φ A i j • B := by
    intro i j; ext a b
    simp [block, amplifyRight_apply, h1, mul_comm]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [tensor, amplify_apply, h2, kroneckerMap_apply]

theorem IsCompletelyPositive.tensor {m' n' : Type} [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    {Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ} (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (tensor Φ Ψ) :=
  (hΦ.amplifyRight m').comp (hΨ.amplify n)

theorem IsTracePreserving.amplify [Fintype m] [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsTracePreserving Φ) (k : Type) [Fintype k] : IsTracePreserving (amplify k Φ) := by
  intro X
  simp only [trace, diag_apply, Fintype.sum_prod_type, amplify_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hΦ (block X a a)
  simpa [trace, block] using this

theorem IsTracePreserving.amplifyRight [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsTracePreserving Φ) (l : Type) [Fintype l] :
    IsTracePreserving (amplifyRight l Φ) := by
  intro X
  simp only [trace, diag_apply, Fintype.sum_prod_type, amplifyRight_apply]
  rw [Finset.sum_comm, Finset.sum_comm (γ := m)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hΦ (blockRight X a a)
  simpa [trace, blockRight] using this

theorem IsTracePreserving.tensor {m' n' : Type} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    {Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ} (hΦ : IsTracePreserving Φ)
    (hΨ : IsTracePreserving Ψ) : IsTracePreserving (tensor Φ Ψ) :=
  (hΦ.amplifyRight m').comp (hΨ.amplify n)

/-! ## Channels -/

/-- A quantum channel: a completely positive, trace-preserving linear map. -/
structure Channel (m n : Type) [Fintype m] [Fintype n] where
  /-- The underlying linear map. -/
  toLinearMap : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ
  completelyPositive : IsCompletelyPositive toLinearMap
  tracePreserving : IsTracePreserving toLinearMap

namespace Channel

variable [Fintype m] [Fintype n] [Fintype l]

/-- Channels map states to states. -/
theorem isDensity [DecidableEq m] (Φ : Channel m n) {ρ : Matrix m m ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ.toLinearMap ρ) :=
  ⟨Φ.completelyPositive.posSemidef hρ.1, by rw [Φ.tracePreserving, hρ.2]⟩

/-- The composite channel. -/
def comp (Ψ : Channel n l) (Φ : Channel m n) : Channel m l where
  toLinearMap := Ψ.toLinearMap ∘ₗ Φ.toLinearMap
  completelyPositive := Φ.completelyPositive.comp Ψ.completelyPositive
  tracePreserving := Φ.tracePreserving.comp Ψ.tracePreserving

/-- The tensor product of channels between different dimensions. -/
def tensor [DecidableEq n] {m' n' : Type} [Fintype m'] [DecidableEq m'] [Fintype n']
    (Φ : Channel m n) (Ψ : Channel m' n') : Channel (m × m') (n × n') where
  toLinearMap := QuantumInformation.tensor Φ.toLinearMap Ψ.toLinearMap
  completelyPositive := Φ.completelyPositive.tensor Ψ.completelyPositive
  tracePreserving := Φ.tracePreserving.tensor Ψ.tracePreserving

end Channel

end ProjectAinos.QuantumInformation
