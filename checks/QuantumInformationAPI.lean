module

import ProjectAinos.QuantumInformation.BernsteinVazirani
import ProjectAinos.QuantumInformation.Fourier
import ProjectAinos.QuantumInformation.NoCloning
import ProjectAinos.QuantumInformation.RepetitionCode
import ProjectAinos.QuantumInformation.Teleportation
import Lean.Util.CollectAxioms

/-! Public API and transitive axiom audit for finite-dimensional quantum information
(Topic 10, rows 10A–10E), with the composite systems and partial traces that Topic 9 shares. -/

open Matrix
open scoped ComplexOrder Kronecker
open ProjectAinos.QuantumMechanics.Finite
open ProjectAinos.QuantumInformation

/-! ### Composite systems and partial traces (10A, shared with Topic 9) -/

noncomputable example :
    {m : Type} → (n : Type) → [DecidableEq m] → [DecidableEq n] → m → Matrix n (m × n) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.braLeft

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (i : m) {l : Type} (Y : Matrix (m × n) l ℂ) (a : n) (j : l),
      (braLeft n i * Y) a j = Y (i, a) j :=
  @ProjectAinos.QuantumMechanics.Finite.braLeft_mul

noncomputable example :
    (m : Type) → {n : Type} → [DecidableEq m] → [DecidableEq n] → n → Matrix m (m × n) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.braRight

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (k : n) {l : Type} (Y : Matrix (m × n) l ℂ) (i : m) (j : l),
      (braRight m k * Y) i j = Y (i, k) j :=
  @ProjectAinos.QuantumMechanics.Finite.braRight_mul

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] {ρ : Matrix m m ℂ}
      {σ : Matrix n n ℂ},
      IsDensity ρ → IsDensity σ → IsDensity (kroneckerMap (fun x1 x2 => x1 * x2) ρ σ) :=
  @ProjectAinos.QuantumMechanics.Finite.isDensity_kronecker

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ},
      IsDensity X → IsDensity (partialTraceLeft X) :=
  @ProjectAinos.QuantumMechanics.Finite.isDensity_partialTraceLeft

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ},
      IsDensity X → IsDensity (partialTraceRight X) :=
  @ProjectAinos.QuantumMechanics.Finite.isDensity_partialTraceRight

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (i : m) {l : Type} (Y : Matrix l (m × n) ℂ) (j : l) (a : n),
      (Y * (braLeft n i)ᴴ) j a = Y j (i, a) :=
  @ProjectAinos.QuantumMechanics.Finite.mul_braLeft_conjTranspose

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (k : n) {l : Type} (Y : Matrix l (m × n) ℂ) (j : l) (i : m),
      (Y * (braRight m k)ᴴ) j i = Y j (i, k) :=
  @ProjectAinos.QuantumMechanics.Finite.mul_braRight_conjTranspose

noncomputable example :
    {m n : Type} → [Fintype m] → Matrix (m × n) (m × n) ℂ → Matrix n n ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceLeft

example :
    ∀ {m n : Type} [Fintype m] (X : Matrix (m × n) (m × n) ℂ) (a b : n),
      partialTraceLeft X a b = ∑ i, X (i, a) (i, b) :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceLeft_apply

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ),
      partialTraceLeft X = ∑ i, braLeft n i * X * (braLeft n i)ᴴ :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceLeft_eq_sum

example :
    ∀ {m n : Type} [Fintype m] (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      partialTraceLeft (kroneckerMap (fun x1 x2 => x1 * x2) A B) = A.trace • B :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceLeft_kronecker

noncomputable example :
    {m n : Type} → [Fintype n] → Matrix (m × n) (m × n) ℂ → Matrix m m ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceRight

example :
    ∀ {m n : Type} [Fintype n] (X : Matrix (m × n) (m × n) ℂ) (i j : m),
      partialTraceRight X i j = ∑ k, X (i, k) (j, k) :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceRight_apply

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ),
      partialTraceRight X = ∑ k, braRight m k * X * (braRight m k)ᴴ :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceRight_eq_sum

example :
    ∀ {m n : Type} [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      partialTraceRight (kroneckerMap (fun x1 x2 => x1 * x2) A B) = B.trace • A :=
  @ProjectAinos.QuantumMechanics.Finite.partialTraceRight_kronecker

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ},
      X.PosSemidef → (partialTraceLeft X).PosSemidef :=
  @ProjectAinos.QuantumMechanics.Finite.posSemidef_partialTraceLeft

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] {X : Matrix (m × n) (m × n) ℂ},
      X.PosSemidef → (partialTraceRight X).PosSemidef :=
  @ProjectAinos.QuantumMechanics.Finite.posSemidef_partialTraceRight

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] (X : Matrix (m × n) (m × n) ℂ),
      (partialTraceLeft X).trace = X.trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_partialTraceLeft

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      (X : Matrix (m × n) (m × n) ℂ) (B : Matrix n n ℂ),
      (partialTraceLeft X * B).trace =
        (X * kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix m m ℂ) B).trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_partialTraceLeft_mul

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] (X : Matrix (m × n) (m × n) ℂ),
      (partialTraceRight X).trace = X.trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_partialTraceRight

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (X : Matrix (m × n) (m × n) ℂ) (A : Matrix m m ℂ),
      (partialTraceRight X * A).trace =
        (X * kroneckerMap (fun x1 x2 => x1 * x2) A (1 : Matrix n n ℂ)).trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_partialTraceRight_mul

/-! ### 10A: channels -/

noncomputable example :
    {m n l : Type} →
      [Fintype m] →
        [Fintype n] → [Fintype l] → Channel n l → Channel m n → Channel m l :=
  @ProjectAinos.QuantumInformation.Channel.comp

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] (self : Channel m n),
      IsCompletelyPositive self.toLinearMap :=
  @ProjectAinos.QuantumInformation.Channel.completelyPositive

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (Φ : Channel m n)
      {ρ : Matrix m m ℂ},
      IsDensity ρ → IsDensity ((Φ.toLinearMap : Matrix m m ℂ → Matrix n n ℂ) ρ) :=
  @ProjectAinos.QuantumInformation.Channel.isDensity

noncomputable example :
    {m n : Type} →
      [Fintype m] →
        [Fintype n] →
          [DecidableEq n] →
            {m' n' : Type} →
              [Fintype m'] →
                [DecidableEq m'] →
                  [Fintype n'] →
                    Channel m n → Channel m' n' → Channel (m × m') (n × n') :=
  @ProjectAinos.QuantumInformation.Channel.tensor

noncomputable example :
    {m n : Type} →
      [Fintype m] → [Fintype n] → Channel m n → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  @ProjectAinos.QuantumInformation.Channel.toLinearMap

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] (self : Channel m n),
      IsTracePreserving self.toLinearMap :=
  @ProjectAinos.QuantumInformation.Channel.tracePreserving

noncomputable example :
    {m n : Type} → (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) → Prop :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive

example :
    ∀ {m n : Type} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsCompletelyPositive Φ →
        ∀ (j : Type) [Fintype j] [DecidableEq j], IsCompletelyPositive (amplify j Φ) :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.amplify

example :
    ∀ {m n : Type} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsCompletelyPositive Φ →
        ∀ (l : Type) [Fintype l] [DecidableEq l], IsCompletelyPositive (amplifyRight l Φ) :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.amplifyRight

example :
    ∀ {m n l : Type} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
      {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ},
      IsCompletelyPositive Φ → IsCompletelyPositive Ψ → IsCompletelyPositive (Ψ ∘ₗ Φ) :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.comp

example :
    ∀ {m n : Type} [Fintype m] [DecidableEq m] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsCompletelyPositive Φ →
        ∀ {X : Matrix m m ℂ}, X.PosSemidef → ((Φ : Matrix m m ℂ → Matrix n n ℂ) X).PosSemidef :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.posSemidef

example :
    ∀ {m n : Type} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsCompletelyPositive Φ → ∀ {c : ℂ}, (0 : ℂ) ≤ c → IsCompletelyPositive (c • Φ) :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.smul

example :
    ∀ {m n m' n' : Type} [Fintype n] [DecidableEq n] [Fintype m'] [DecidableEq m']
      {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ},
      IsCompletelyPositive Φ → IsCompletelyPositive Ψ → IsCompletelyPositive (tensor Φ Ψ) :=
  @ProjectAinos.QuantumInformation.IsCompletelyPositive.tensor

noncomputable example :
    {m n : Type} → [Fintype m] → [Fintype n] → (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) → Prop :=
  @ProjectAinos.QuantumInformation.IsTracePreserving

example :
    ∀ {m n : Type} [Fintype m] [Fintype n]
      {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsTracePreserving Φ → ∀ (k : Type) [Fintype k], IsTracePreserving (amplify k Φ) :=
  @ProjectAinos.QuantumInformation.IsTracePreserving.amplify

example :
    ∀ {m n : Type} [Fintype m] [Fintype n]
      {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ},
      IsTracePreserving Φ →
        ∀ (l : Type) [Fintype l], IsTracePreserving (amplifyRight l Φ) :=
  @ProjectAinos.QuantumInformation.IsTracePreserving.amplifyRight

example :
    ∀ {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
      {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ},
      IsTracePreserving Φ → IsTracePreserving Ψ → IsTracePreserving (Ψ ∘ₗ Φ) :=
  @ProjectAinos.QuantumInformation.IsTracePreserving.comp

example :
    ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m']
      [Fintype n'] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
      {Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ},
      IsTracePreserving Φ → IsTracePreserving Ψ → IsTracePreserving (tensor Φ Ψ) :=
  @ProjectAinos.QuantumInformation.IsTracePreserving.tensor

noncomputable example :
    {m n : Type} →
      (k : Type) →
        (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) →
          Matrix (k × m) (k × m) ℂ →ₗ[ℂ] Matrix (k × n) (k × n) ℂ :=
  @ProjectAinos.QuantumInformation.amplify

noncomputable example :
    {m n : Type} →
      (l : Type) →
        (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) →
          Matrix (m × l) (m × l) ℂ →ₗ[ℂ] Matrix (n × l) (n × l) ℂ :=
  @ProjectAinos.QuantumInformation.amplifyRight

example :
    ∀ {m n : Type} (l : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
      (X : Matrix (m × l) (m × l) ℂ) (i j : n) (a b : l),
      (amplifyRight l Φ : Matrix (m × l) (m × l) ℂ → Matrix (n × l) (n × l) ℂ) X (i, a) (j, b) =
        (Φ : Matrix m m ℂ → Matrix n n ℂ) (blockRight X a b) i j :=
  @ProjectAinos.QuantumInformation.amplifyRight_apply

example :
    ∀ {m n : Type} (k l : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
      (X : Matrix (k × m × l) (k × m × l) ℂ),
      (amplify k (amplifyRight l Φ) :
            Matrix (k × m × l) (k × m × l) ℂ → Matrix (k × n × l) (k × n × l) ℂ)
          X =
        ((amplify (k × l) Φ :
                Matrix ((k × l) × m) ((k × l) × m) ℂ → Matrix ((k × l) × n) ((k × l) × n) ℂ)
              (X.submatrix (⇑(assocSwap k m l).symm : (k × l) × m → k × m × l)
                (⇑(assocSwap k m l).symm : (k × l) × m → k × m × l))).submatrix
          (⇑(assocSwap k n l) : k × n × l → (k × l) × n)
          (⇑(assocSwap k n l) : k × n × l → (k × l) × n) :=
  @ProjectAinos.QuantumInformation.amplify_amplifyRight

example :
    ∀ {m n : Type} (k : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
      (X : Matrix (k × m) (k × m) ℂ) (a b : k) (i j : n),
      (amplify k Φ : Matrix (k × m) (k × m) ℂ → Matrix (k × n) (k × n) ℂ) X (a, i) (b, j) =
        (Φ : Matrix m m ℂ → Matrix n n ℂ) (block X a b) i j :=
  @ProjectAinos.QuantumInformation.amplify_apply

example :
    ∀ {m n l : Type} (k : Type) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
      (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix l l ℂ), amplify k (Ψ ∘ₗ Φ) = amplify k Ψ ∘ₗ amplify k Φ :=
  @ProjectAinos.QuantumInformation.amplify_comp

noncomputable example :
    (k m l : Type) → k × m × l ≃ (k × l) × m :=
  @ProjectAinos.QuantumInformation.assocSwap

noncomputable example :
    {m k : Type} → Matrix (k × m) (k × m) ℂ → k → k → Matrix m m ℂ :=
  @ProjectAinos.QuantumInformation.block

noncomputable example :
    {m l : Type} → Matrix (m × l) (m × l) ℂ → l → l → Matrix m m ℂ :=
  @ProjectAinos.QuantumInformation.blockRight

noncomputable example :
    {m n m' n' : Type} →
      (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) →
        (Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ) →
          Matrix (m × m') (m × m') ℂ →ₗ[ℂ] Matrix (n × n') (n × n') ℂ :=
  @ProjectAinos.QuantumInformation.tensor

example :
    ∀ {m n : Type} [Fintype m] [DecidableEq m] {m' n' : Type} [Fintype m'] [DecidableEq m']
      (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (Ψ : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ)
      (A : Matrix m m ℂ) (B : Matrix m' m' ℂ),
      (tensor Φ Ψ : Matrix (m × m') (m × m') ℂ → Matrix (n × n') (n × n') ℂ)
          (kroneckerMap (fun x1 x2 => x1 * x2) A B) =
        kroneckerMap (fun x1 x2 => x1 * x2) ((Φ : Matrix m m ℂ → Matrix n n ℂ) A)
          ((Ψ : Matrix m' m' ℂ → Matrix n' n' ℂ) B) :=
  @ProjectAinos.QuantumInformation.tensor_kronecker

/-! ### 10A: Kraus maps, the partial trace channel and instruments -/

noncomputable example :
    {m n o : Type} →
      [Fintype o] →
        [Fintype m] → [Fintype n] → Instrument o m n → Channel m n :=
  @ProjectAinos.QuantumInformation.Instrument.channel

example :
    ∀ {o m n : Type} [Fintype o] [Fintype m] [Fintype n]
      (self : Instrument o m n) (x : o), IsCompletelyPositive (self.op x) :=
  @ProjectAinos.QuantumInformation.Instrument.completelyPositive

noncomputable example :
    {o m n : Type} →
      [Fintype o] →
        [Fintype m] →
          [Fintype n] → Instrument o m n → o → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  @ProjectAinos.QuantumInformation.Instrument.op

noncomputable example :
    {m n o : Type} →
      [Fintype o] →
        [Fintype m] → [Fintype n] → Instrument o m n → Matrix m m ℂ → o → ℝ :=
  @ProjectAinos.QuantumInformation.Instrument.prob

example :
    ∀ {m n o : Type} [Fintype o] [Fintype m] [Fintype n]
      [DecidableEq m] (I : Instrument o m n) {ρ : Matrix m m ℂ},
      IsDensity ρ → ∀ (x : o), (0 : ℝ) ≤ I.prob ρ x :=
  @ProjectAinos.QuantumInformation.Instrument.prob_nonneg

example :
    ∀ {m n o : Type} [Fintype o] [Fintype m] [Fintype n]
      (I : Instrument o m n) {ρ : Matrix m m ℂ}, IsDensity ρ → ∑ x, I.prob ρ x = (1 : ℝ) :=
  @ProjectAinos.QuantumInformation.Instrument.sum_prob

example :
    ∀ {o m n : Type} [Fintype o] [Fintype m] [Fintype n]
      (self : Instrument o m n), IsTracePreserving (∑ x, self.op x) :=
  @ProjectAinos.QuantumInformation.Instrument.tracePreserving

example :
    ∀ {m n ι : Type} [Fintype ι] [Fintype m] (k : Type) [Fintype k]
      [DecidableEq k] (K : ι → Matrix n m ℂ) (X : Matrix (k × m) (k × m) ℂ),
      (amplify k (krausMap K) : Matrix (k × m) (k × m) ℂ → Matrix (k × n) (k × n) ℂ) X =
        ∑ i,
          kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix k k ℂ) (K i) * X *
            (kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix k k ℂ) (K i))ᴴ :=
  @ProjectAinos.QuantumInformation.amplify_krausMap

example :
    ∀ {m n ι : Type} [Fintype ι] [Fintype m] [Fintype n] (K : ι → Matrix n m ℂ),
      IsCompletelyPositive (krausMap K) :=
  @ProjectAinos.QuantumInformation.isCompletelyPositive_krausMap

example :
    ∀ {m n ι : Type} [Fintype ι] [Fintype m] [Fintype n]
      [DecidableEq m] (K : ι → Matrix n m ℂ),
      ∑ i, (K i)ᴴ * K i = (1 : Matrix m m ℂ) → IsTracePreserving (krausMap K) :=
  @ProjectAinos.QuantumInformation.isTracePreserving_krausMap

noncomputable example :
    {m n ι : Type} →
      [Fintype ι] →
        [Fintype m] →
          [Fintype n] →
            [DecidableEq m] →
              (K : ι → Matrix n m ℂ) → ∑ i, (K i)ᴴ * K i = (1 : Matrix m m ℂ) → Channel m n :=
  @ProjectAinos.QuantumInformation.krausChannel

noncomputable example :
    {m n ι : Type} →
      [Fintype ι] → [Fintype m] → (ι → Matrix n m ℂ) → Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ :=
  @ProjectAinos.QuantumInformation.krausMap

example :
    ∀ {m n ι : Type} [Fintype ι] [Fintype m] (K : ι → Matrix n m ℂ)
      (X : Matrix m m ℂ), (krausMap K : Matrix m m ℂ → Matrix n n ℂ) X = ∑ i, K i * X * (K i)ᴴ :=
  @ProjectAinos.QuantumInformation.krausMap_apply

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] → (P : Matrix n n ℂ) → IsProjection P → Instrument Bool n n :=
  @ProjectAinos.QuantumInformation.ludersInstrument

noncomputable example :
    (m n : Type) →
      [Fintype m] →
        [Fintype n] → [DecidableEq m] → [DecidableEq n] → Channel (m × n) n :=
  @ProjectAinos.QuantumInformation.partialTraceLeftChannel

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ),
      ((partialTraceLeftChannel m n).toLinearMap : Matrix (m × n) (m × n) ℂ → Matrix n n ℂ) X =
        partialTraceLeft X :=
  @ProjectAinos.QuantumInformation.partialTraceLeftChannel_apply

noncomputable example :
    (m n : Type) →
      [Fintype m] →
        [Fintype n] → [DecidableEq m] → [DecidableEq n] → Channel (m × n) m :=
  @ProjectAinos.QuantumInformation.partialTraceRightChannel

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ),
      ((partialTraceRightChannel m n).toLinearMap : Matrix (m × n) (m × n) ℂ → Matrix m m ℂ) X =
        partialTraceRight X :=
  @ProjectAinos.QuantumInformation.partialTraceRightChannel_apply

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n],
      ∑ i, (braLeft n i)ᴴ * braLeft n i = (1 : Matrix (m × n) (m × n) ℂ) :=
  @ProjectAinos.QuantumInformation.sum_braLeft_conjTranspose_mul

example :
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
      [DecidableEq n],
      ∑ k, (braRight m k)ᴴ * braRight m k = (1 : Matrix (m × n) (m × n) ℂ) :=
  @ProjectAinos.QuantumInformation.sum_braRight_conjTranspose_mul

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → ↥(unitaryGroup n ℂ) → Channel n n :=
  @ProjectAinos.QuantumInformation.unitaryChannel

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (X : Matrix n n ℂ),
      ((unitaryChannel U).toLinearMap : Matrix n n ℂ → Matrix n n ℂ) X =
        (↑U : Matrix n n ℂ) * X * (↑U : Matrix n n ℂ)ᴴ :=
  @ProjectAinos.QuantumInformation.unitaryChannel_apply

/-! ### 10B: the maximally entangled state -/

noncomputable example :
    Matrix (Fin (2 : ℕ) × Fin (2 : ℕ)) (Fin (2 : ℕ) × Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.bellState

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      star (entangledKet n) ⬝ᵥ entangledKet n = (↑(Fintype.card n) : ℂ) :=
  @ProjectAinos.QuantumInformation.dotProduct_star_entangledKet

noncomputable example :
    (n : Type) → [DecidableEq n] → n × n → ℂ :=
  @ProjectAinos.QuantumInformation.entangledKet

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n],
      IsDensity (maxEntangled n) :=
  @ProjectAinos.QuantumInformation.isDensity_maxEntangled

noncomputable example :
    (n : Type) → [Fintype n] → [DecidableEq n] → Matrix (n × n) (n × n) ℂ :=
  @ProjectAinos.QuantumInformation.maxEntangled

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (p q : n × n),
      maxEntangled n p q =
        (↑(Fintype.card n) : ℂ)⁻¹ *
          ((if p.1 = p.2 then (1 : ℂ) else (0 : ℂ)) * if q.1 = q.2 then (1 : ℂ) else (0 : ℂ)) :=
  @ProjectAinos.QuantumInformation.maxEntangled_apply

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n],
      maxEntangled n * maxEntangled n = maxEntangled n :=
  @ProjectAinos.QuantumInformation.maxEntangled_mul_self

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      (1 : ℕ) < Fintype.card n →
        (↑(Fintype.card n) : ℂ)⁻¹ • (1 : Matrix n n ℂ) *
            (↑(Fintype.card n) : ℂ)⁻¹ • (1 : Matrix n n ℂ) ≠
          (↑(Fintype.card n) : ℂ)⁻¹ • (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumInformation.maxMixed_mul_self_ne

example :
    partialTraceLeft bellState = (2 : ℂ)⁻¹ • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.partialTraceLeft_bellState

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      partialTraceLeft (maxEntangled n) = (↑(Fintype.card n) : ℂ)⁻¹ • (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumInformation.partialTraceLeft_maxEntangled

example :
    partialTraceRight bellState = (2 : ℂ)⁻¹ • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.partialTraceRight_bellState

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      partialTraceRight (maxEntangled n) = (↑(Fintype.card n) : ℂ)⁻¹ • (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumInformation.partialTraceRight_maxEntangled

/-! ### 10B: no-cloning -/

noncomputable example :
    {n : Type} → [DecidableEq n] → n → Matrix (n × n) (n × n) ℂ :=
  @ProjectAinos.QuantumInformation.basisCloner

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (i₀ i : n),
      basisCloner i₀ * kroneckerMap (fun x1 x2 => x1 * x2) (basisState i) (basisState i₀) *
          star (basisCloner i₀) =
        kroneckerMap (fun x1 x2 => x1 * x2) (basisState i) (basisState i) :=
  @ProjectAinos.QuantumInformation.basisCloner_clone

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (i₀ : n)
      (X : Matrix (n × n) (n × n) ℂ),
      basisCloner i₀ * X * star (basisCloner i₀) =
        X.submatrix (⇑(clonePerm i₀) : n × n → n × n) (⇑(clonePerm i₀) : n × n → n × n) :=
  @ProjectAinos.QuantumInformation.basisCloner_conj

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (i₀ : n),
      basisCloner i₀ ∈ unitaryGroup (n × n) ℂ :=
  @ProjectAinos.QuantumInformation.basisCloner_mem_unitaryGroup

noncomputable example :
    {n : Type} → [DecidableEq n] → n → Matrix n n ℂ :=
  @ProjectAinos.QuantumInformation.basisState

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (i : n),
      basisState i * basisState i = basisState i :=
  @ProjectAinos.QuantumInformation.basisState_mul_self

noncomputable example :
    {n : Type} → [DecidableEq n] → n → Equiv.Perm (n × n) :=
  @ProjectAinos.QuantumInformation.clonePerm

example :
    ∀ {n : Type} [Fintype n] {ρ₁ ρ₂ : Matrix n n ℂ},
      IsDensity ρ₁ →
        ρ₁ * ρ₁ = ρ₁ → IsDensity ρ₂ → ρ₂ * ρ₂ = ρ₂ → (ρ₁ * ρ₂).trace = (1 : ℂ) → ρ₁ = ρ₂ :=
  @ProjectAinos.QuantumInformation.eq_of_trace_mul_eq_one

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ₁ ρ₂ β : Matrix n n ℂ},
      IsDensity ρ₁ →
        ρ₁ * ρ₁ = ρ₁ →
          IsDensity ρ₂ →
            ρ₂ * ρ₂ = ρ₂ →
              IsDensity β →
                β * β = β →
                  ∀ (U : ↥(unitaryGroup (n × n) ℂ)),
                    (↑U : Matrix (n × n) (n × n) ℂ) * kroneckerMap (fun x1 x2 => x1 * x2) ρ₁ β *
                          star (↑U : Matrix (n × n) (n × n) ℂ) =
                        kroneckerMap (fun x1 x2 => x1 * x2) ρ₁ ρ₁ →
                      (↑U : Matrix (n × n) (n × n) ℂ) *
                              kroneckerMap (fun x1 x2 => x1 * x2) ρ₂ β *
                            star (↑U : Matrix (n × n) (n × n) ℂ) =
                          kroneckerMap (fun x1 x2 => x1 * x2) ρ₂ ρ₂ →
                        ρ₁ = ρ₂ ∨ (ρ₁ * ρ₂).trace = (0 : ℂ) :=
  @ProjectAinos.QuantumInformation.eq_or_trace_mul_eq_zero_of_clone

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (i : n), IsDensity (basisState i) :=
  @ProjectAinos.QuantumInformation.isDensity_basisState

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ₁ ρ₂ : Matrix n n ℂ},
      IsDensity ρ₁ →
        ρ₁ * ρ₁ = ρ₁ →
          IsDensity ρ₂ →
            ρ₂ * ρ₂ = ρ₂ →
              ρ₁ ≠ ρ₂ →
                (ρ₁ * ρ₂).trace ≠ (0 : ℂ) →
                  ¬∃ (β : Matrix n n ℂ) (U : ↥(unitaryGroup (n × n) ℂ)),
                      IsDensity β ∧
                        β * β = β ∧
                          (↑U : Matrix (n × n) (n × n) ℂ) *
                                  kroneckerMap (fun x1 x2 => x1 * x2) ρ₁ β *
                                star (↑U : Matrix (n × n) (n × n) ℂ) =
                              kroneckerMap (fun x1 x2 => x1 * x2) ρ₁ ρ₁ ∧
                            (↑U : Matrix (n × n) (n × n) ℂ) *
                                  kroneckerMap (fun x1 x2 => x1 * x2) ρ₂ β *
                                star (↑U : Matrix (n × n) (n × n) ℂ) =
                              kroneckerMap (fun x1 x2 => x1 * x2) ρ₂ ρ₂ :=
  @ProjectAinos.QuantumInformation.not_exists_cloner

example :
    ∀ {k : Type} [Fintype k] [DecidableEq k] (U : ↥(unitaryGroup k ℂ))
      (X Y : Matrix k k ℂ),
      ((↑U : Matrix k k ℂ) * X * star (↑U : Matrix k k ℂ) *
            ((↑U : Matrix k k ℂ) * Y * star (↑U : Matrix k k ℂ))).trace =
        (X * Y).trace :=
  @ProjectAinos.QuantumInformation.trace_conj_mul_conj

/-! ### 10C: teleportation -/

example :
    ∀ (k : Type) (Y : Matrix (k × Fin (2 : ℕ)) (k × Fin (2 : ℕ)) ℂ),
      (amplify k teleportation.toLinearMap :
            Matrix (k × Fin (2 : ℕ)) (k × Fin (2 : ℕ)) ℂ →
              Matrix (k × Fin (2 : ℕ)) (k × Fin (2 : ℕ)) ℂ)
          Y =
        Y :=
  @ProjectAinos.QuantumInformation.amplify_teleportation

noncomputable example :
    (m : Type) →
      {l : Type} →
        [Fintype m] →
          [Fintype l] →
            [DecidableEq l] → (σ : Matrix l l ℂ) → IsDensity σ → Channel m (m × l) :=
  @ProjectAinos.QuantumInformation.appendChannel

noncomputable example :
    (m : Type) → {l : Type} → Matrix l l ℂ → Matrix m m ℂ →ₗ[ℂ] Matrix (m × l) (m × l) ℂ :=
  @ProjectAinos.QuantumInformation.appendMap

example :
    ∀ {m l : Type} (σ : Matrix l l ℂ) (X : Matrix m m ℂ),
      (appendMap m σ : Matrix m m ℂ → Matrix (m × l) (m × l) ℂ) X =
        kroneckerMap (fun x1 x2 => x1 * x2) X σ :=
  @ProjectAinos.QuantumInformation.appendMap_apply

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.bellBra

noncomputable example :
    Matrix (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.bellEmbed

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Fin (2 : ℕ) × Fin (2 : ℕ) → ℂ :=
  @ProjectAinos.QuantumInformation.bellVec

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.correction

example :
    ∀ (X : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      kroneckerMap (fun x1 x2 => x1 * x2) X bellState = (2 : ℂ)⁻¹ • (bellEmbed * X * bellEmbedᴴ) :=
  @ProjectAinos.QuantumInformation.kronecker_bellState

example :
    ∀ (p q : Fin (2 : ℕ) × Fin (2 : ℕ)),
      ∑ o, bellVec o p * star (bellVec o q) = if p = q then (2 : ℂ) else (0 : ℂ) :=
  @ProjectAinos.QuantumInformation.sum_bellVec

example :
    ∑ o, (teleportKraus o)ᴴ * teleportKraus o =
      (2 : ℂ) •
        (1 :
          Matrix (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ))
            (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.sum_teleportKraus

noncomputable example :
    Instrument (Fin (2 : ℕ) × Fin (2 : ℕ)) (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ))
      (Fin (2 : ℕ)) :=
  @ProjectAinos.QuantumInformation.teleportInstrument

example :
    ∀ (o : Fin (2 : ℕ) × Fin (2 : ℕ)) (X : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      (teleportInstrument.op o :
            Matrix (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ))
                (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ)) ℂ →
              Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ)
          (kroneckerMap (fun x1 x2 => x1 * x2) X bellState) =
        (4 : ℂ)⁻¹ • X :=
  @ProjectAinos.QuantumInformation.teleportInstrument_op_append

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ) × Fin (2 : ℕ) × Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.teleportKraus

example :
    ∀ (o : Fin (2 : ℕ) × Fin (2 : ℕ)),
      teleportKraus o * bellEmbed = (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.teleportKraus_mul_bellEmbed

example :
    ∀ (ρ : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      IsDensity ρ →
        ∀ (o : Fin (2 : ℕ) × Fin (2 : ℕ)),
          teleportInstrument.prob (kroneckerMap (fun x1 x2 => x1 * x2) ρ bellState) o =
            (1 / 4 : ℝ) :=
  @ProjectAinos.QuantumInformation.teleport_prob

noncomputable example :
    Channel (Fin (2 : ℕ)) (Fin (2 : ℕ)) :=
  @ProjectAinos.QuantumInformation.teleportation

example :
    ∀ (X : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      (teleportation.toLinearMap :
            Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ)
          X =
        X :=
  @ProjectAinos.QuantumInformation.teleportation_apply

example :
    teleportation.toLinearMap = LinearMap.id :=
  @ProjectAinos.QuantumInformation.teleportation_eq_id

/-! ### 10D: the three-qubit repetition code -/

noncomputable example :
    Type :=
  @ProjectAinos.QuantumInformation.RepetitionCode.Bits

example :
    ∀ (a b : Fin (2 : ℕ)), ((fun _ : Fin (3 : ℕ) => a) = fun _ => b) ↔ a = b :=
  @ProjectAinos.QuantumInformation.RepetitionCode.const_eq_const_iff

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Option (Fin (3 : ℕ)) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.correctionOf

noncomputable example :
    Matrix RepetitionCode.Bits (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.encode

example :
    RepetitionCode.encodeᴴ * RepetitionCode.encode = (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.encode_conjTranspose_mul

noncomputable example :
    Option (Fin (3 : ℕ)) → Fin (2 : ℕ) × Fin (2 : ℕ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.errSyndrome

noncomputable example :
    Option (Fin (3 : ℕ)) → Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.errorOp

example :
    ∀ (e : Option (Fin (3 : ℕ))),
      (RepetitionCode.errorOp e)ᴴ * RepetitionCode.errorOp e =
        (1 : Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.errorOp_conjTranspose_mul_self

example :
    ∀ {l : Type} (e : Option (Fin (3 : ℕ))) (M : Matrix RepetitionCode.Bits l ℂ)
      (s : RepetitionCode.Bits) (j : l),
      (RepetitionCode.errorOp e * M) s j = M (RepetitionCode.flipOpt e s) j :=
  @ProjectAinos.QuantumInformation.RepetitionCode.errorOp_mul

example :
    RepetitionCode.errorOp none = (1 : Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.errorOp_none

noncomputable example :
    Option (Fin (3 : ℕ)) → RepetitionCode.Bits → RepetitionCode.Bits :=
  @ProjectAinos.QuantumInformation.RepetitionCode.flipOpt

example :
    ∀ (e : Option (Fin (3 : ℕ))) (s : RepetitionCode.Bits),
      RepetitionCode.flipOpt e (RepetitionCode.flipOpt e s) = s :=
  @ProjectAinos.QuantumInformation.RepetitionCode.flipOpt_flipOpt

example :
    ∀ (e : Option (Fin (3 : ℕ))), Function.Injective (RepetitionCode.flipOpt e) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.flipOpt_injective

example :
    ∀ {ρ : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ},
      IsDensity ρ → IsDensity (RepetitionCode.encode * ρ * RepetitionCode.encodeᴴ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.isDensity_encode

noncomputable example :
    Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.logicalZ

noncomputable example :
    Fin (3 : ℕ) → Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.phaseFlip

example :
    ∀ (k : Fin (3 : ℕ)),
      RepetitionCode.phaseFlip k * RepetitionCode.encode =
        RepetitionCode.encode * RepetitionCode.logicalZ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.phaseFlip_mul_encode

noncomputable example :
    Channel RepetitionCode.Bits RepetitionCode.Bits :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recovery

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recoveryKraus

example :
    ∀ (e : Option (Fin (3 : ℕ))) (σ : Fin (2 : ℕ) × Fin (2 : ℕ)),
      RepetitionCode.recoveryKraus σ * RepetitionCode.errorOp e * RepetitionCode.encode =
        if σ = RepetitionCode.errSyndrome e then RepetitionCode.encode
        else (0 : Matrix RepetitionCode.Bits (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recoveryKraus_mul_errorOp_mul_encode

example :
    ∀ (e : Option (Fin (3 : ℕ))) (ρ : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      (RepetitionCode.recovery.toLinearMap :
            Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ →
              Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ)
          (RepetitionCode.errorOp e * (RepetitionCode.encode * ρ * RepetitionCode.encodeᴴ) *
            (RepetitionCode.errorOp e)ᴴ) =
        RepetitionCode.encode * ρ * RepetitionCode.encodeᴴ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recovery_errorOp

example :
    ∀ (k : Fin (3 : ℕ)) (ρ : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      (RepetitionCode.recovery.toLinearMap :
            Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ →
              Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ)
          (RepetitionCode.phaseFlip k * (RepetitionCode.encode * ρ * RepetitionCode.encodeᴴ) *
            (RepetitionCode.phaseFlip k)ᴴ) =
        RepetitionCode.encode * (RepetitionCode.logicalZ * ρ * RepetitionCode.logicalZᴴ) *
          RepetitionCode.encodeᴴ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recovery_phaseFlip

example :
    (RepetitionCode.recovery.toLinearMap :
          Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ →
            Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ)
        (RepetitionCode.phaseFlip (0 : Fin (3 : ℕ)) *
            (RepetitionCode.encode * Examples.xPlus * RepetitionCode.encodeᴴ) *
          (RepetitionCode.phaseFlip (0 : Fin (3 : ℕ)))ᴴ) ≠
      RepetitionCode.encode * Examples.xPlus * RepetitionCode.encodeᴴ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recovery_phaseFlip_ne

example :
    ∀ (e : Option (Fin (3 : ℕ))) (σ : Fin (2 : ℕ) × Fin (2 : ℕ)) (s : RepetitionCode.Bits)
      (b : Fin (2 : ℕ)),
      (RepetitionCode.syndrome (RepetitionCode.flipOpt (RepetitionCode.correctionOf σ) s) = σ ∧
          RepetitionCode.flipOpt e (RepetitionCode.flipOpt (RepetitionCode.correctionOf σ) s) =
            fun _ => b) ↔
        σ = RepetitionCode.errSyndrome e ∧ s = fun _ => b :=
  @ProjectAinos.QuantumInformation.RepetitionCode.recovery_table

example :
    ∑ σ, (RepetitionCode.recoveryKraus σ)ᴴ * RepetitionCode.recoveryKraus σ =
      (1 : Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.sum_recoveryKraus

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → Matrix RepetitionCode.Bits RepetitionCode.Bits ℂ :=
  @ProjectAinos.QuantumInformation.RepetitionCode.synProj

noncomputable example :
    RepetitionCode.Bits → Fin (2 : ℕ) × Fin (2 : ℕ) :=
  @ProjectAinos.QuantumInformation.RepetitionCode.syndrome

/-! ### 10E: the quantum Fourier transform -/

noncomputable example :
    {n : ℕ} → (Fin n → Fin (2 : ℕ)) → ZMod ((2 : ℕ) ^ n) :=
  @ProjectAinos.QuantumInformation.Fourier.fromBits

noncomputable example :
    (N : ℕ) → [NeZero N] → Matrix (ZMod N) (ZMod N) ℂ :=
  @ProjectAinos.QuantumInformation.Fourier.qft

example :
    ∀ {N : ℕ} [NeZero N] (k j : ZMod N),
      Fourier.qft N k j = (↑(√(↑N : ℝ))⁻¹ : ℂ) * (ZMod.stdAddChar : ZMod N → ℂ) (j * k) :=
  @ProjectAinos.QuantumInformation.Fourier.qft_apply

example :
    ∀ {N : ℕ} [NeZero N],
      (Fourier.qft N)ᴴ * Fourier.qft N = (1 : Matrix (ZMod N) (ZMod N) ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.qft_conjTranspose_mul_self

example :
    ∀ {n : ℕ} (c : Fin n → Fin (2 : ℕ)) (j : ZMod ((2 : ℕ) ^ n)),
      Fourier.qft ((2 : ℕ) ^ n) (Fourier.fromBits c) j =
        ∏ l,
          (↑(√(2 : ℝ))⁻¹ : ℂ) *
            if c l = (1 : Fin (2 : ℕ)) then
              (ZMod.stdAddChar : ZMod ((2 : ℕ) ^ n) → ℂ)
                (j * (2 : ZMod ((2 : ℕ) ^ n)) ^ (↑l : ℕ))
            else (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.qft_fromBits

example :
    ∀ {n : ℕ} (c b : Fin n → Fin (2 : ℕ)),
      Fourier.qft ((2 : ℕ) ^ n) (Fourier.fromBits c) (Fourier.fromBits b) =
        ∏ l,
          (↑(√(2 : ℝ))⁻¹ : ℂ) *
            ∏ m,
              if c l = (1 : Fin (2 : ℕ)) ∧ b m = (1 : Fin (2 : ℕ)) then
                (ZMod.stdAddChar : ZMod ((2 : ℕ) ^ n) → ℂ)
                  ((2 : ZMod ((2 : ℕ) ^ n)) ^ ((↑l : ℕ) + (↑m : ℕ)))
              else (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.qft_fromBits_fromBits

example :
    ∀ {N : ℕ} [NeZero N], Fourier.qft N ∈ unitaryGroup (ZMod N) ℂ :=
  @ProjectAinos.QuantumInformation.Fourier.qft_mem_unitaryGroup

example :
    ∀ {N : ℕ} [NeZero N] (v : ZMod N → ℂ),
      Fourier.qft N *ᵥ v = (↑√(↑N : ℝ) : ℂ) • (ZMod.dft.symm : (ZMod N → ℂ) → ZMod N → ℂ) v :=
  @ProjectAinos.QuantumInformation.Fourier.qft_mulVec

example :
    ∀ (n : ℕ), (↑(√(↑((2 : ℕ) ^ n) : ℝ))⁻¹ : ℂ) = (↑(√(2 : ℝ))⁻¹ : ℂ) ^ n :=
  @ProjectAinos.QuantumInformation.Fourier.sqrt_two_pow_inv

example :
    ∀ {N : ℕ} [NeZero N] (x : ZMod N) (b : Fin (2 : ℕ)),
      (ZMod.stdAddChar : ZMod N → ℂ) (x * (↑(↑b : ℕ) : ZMod N)) =
        if b = (1 : Fin (2 : ℕ)) then (ZMod.stdAddChar : ZMod N → ℂ) x else (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.stdAddChar_mul_bit

example :
    ∀ {N : ℕ} [NeZero N] {ι : Type} (s : Finset ι) (f : ι → ZMod N),
      (ZMod.stdAddChar : ZMod N → ℂ) (∑ i ∈ s, f i) =
        ∏ i ∈ s, (ZMod.stdAddChar : ZMod N → ℂ) (f i) :=
  @ProjectAinos.QuantumInformation.Fourier.stdAddChar_sum

example :
    ∀ {n p : ℕ},
      n ≤ p →
        (ZMod.stdAddChar : ZMod ((2 : ℕ) ^ n) → ℂ) ((2 : ZMod ((2 : ℕ) ^ n)) ^ p) = (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.stdAddChar_two_pow_of_le

example :
    ∀ {N : ℕ} [NeZero N] (t : ZMod N),
      ∑ i, (ZMod.stdAddChar : ZMod N → ℂ) (t * i) =
        if t = (0 : ZMod N) then (↑N : ℂ) else (0 : ℂ) :=
  @ProjectAinos.QuantumInformation.Fourier.sum_stdAddChar_mul

/-! ### 10E: the Bernstein–Vazirani algorithm -/

noncomputable example :
    ℂ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.hAmp

example :
    BernsteinVazirani.hAmp * BernsteinVazirani.hAmp = (2 : ℂ)⁻¹ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.hAmp_mul_self

noncomputable example :
    (n : ℕ) → Matrix (Fin n → Fin (2 : ℕ)) (Fin n → Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.hadamardN

example :
    ∀ {n : ℕ},
      (BernsteinVazirani.hadamardN n)ᴴ * BernsteinVazirani.hadamardN n =
        (1 : Matrix (Fin n → Fin (2 : ℕ)) (Fin n → Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.hadamardN_conjTranspose_mul_self

noncomputable example :
    {n : ℕ} → (Fin n → Fin (2 : ℕ)) → Matrix (Fin n → Fin (2 : ℕ)) (Fin n → Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.oracle

example :
    ∀ {n : ℕ} (a : Fin n → Fin (2 : ℕ)),
      (BernsteinVazirani.oracle a)ᴴ * BernsteinVazirani.oracle a =
        (1 : Matrix (Fin n → Fin (2 : ℕ)) (Fin n → Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.oracle_conjTranspose_mul_self

noncomputable example :
    {n : ℕ} → (Fin n → Fin (2 : ℕ)) → (Fin n → Fin (2 : ℕ)) → ℂ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.output

example :
    ∀ {n : ℕ} (a : Fin n → Fin (2 : ℕ)), BernsteinVazirani.output a = Pi.single a (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.output_eq

example :
    ∀ {n : ℕ} (a : Fin n → Fin (2 : ℕ)),
      (Complex.normSq : ℂ → ℝ) (BernsteinVazirani.output a a) = (1 : ℝ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.prob_output

noncomputable example :
    {n : ℕ} → (Fin n → Fin (2 : ℕ)) → (Fin n → Fin (2 : ℕ)) → ℂ :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.sign

example :
    ∀ {n : ℕ} (x y : Fin n → Fin (2 : ℕ)),
      BernsteinVazirani.sign x y = BernsteinVazirani.sign y x :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.sign_comm

example :
    ∀ {n : ℕ} (x : Fin n → Fin (2 : ℕ)),
      BernsteinVazirani.sign x (0 : Fin n → Fin (2 : ℕ)) = (1 : ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.sign_zero_right

example :
    ∀ {n : ℕ} (u v : Fin n → Fin (2 : ℕ)),
      ∑ x, BernsteinVazirani.sign u x * BernsteinVazirani.sign v x =
        if u = v then (2 : ℂ) ^ n else (0 : ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.sum_sign_mul_sign

example :
    ∀ (u v : Fin (2 : ℕ)),
      ∑ t : Fin (2 : ℕ), (-1 : ℂ) ^ ((↑u : ℕ) * (↑t : ℕ)) * (-1 : ℂ) ^ ((↑v : ℕ) * (↑t : ℕ)) =
        if u = v then (2 : ℂ) else (0 : ℂ) :=
  @ProjectAinos.QuantumInformation.BernsteinVazirani.sum_two

#print axioms IsCompletelyPositive.tensor
#print axioms eq_or_trace_mul_eq_zero_of_clone
#print axioms teleportation_eq_id
#print axioms RepetitionCode.recovery_errorOp
#print axioms Fourier.qft_fromBits_fromBits
#print axioms BernsteinVazirani.output_eq

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let user := privateToUserName name
    if (`ProjectAinos.QuantumInformation).isPrefixOf user ||
        (`ProjectAinos.QuantumMechanics.Finite).isPrefixOf user then
      count := count + 1
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  unless count > 0 do
    throwError "No QuantumInformation declarations were imported"
  logInfo m!"Quantum information axiom audit passed for {count} declarations."
