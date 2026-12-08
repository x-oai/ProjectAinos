/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ProjectAinos.QuantumStatisticalMechanics.BlockMarginal
import Lean.Util.CollectAxioms

/-! Public API and transitive axiom audit for finite quantum statistical mechanics (Topic 9,
rows 9A–9E). -/

open Matrix
open scoped ComplexOrder Kronecker
open ProjectAinos.QuantumMechanics.Finite ProjectAinos.QuantumStatisticalMechanics
open ProjectAinos.QuantumStatisticalMechanics.Spins

/-! ### 9A: microcanonical and Gibbs states -/

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (β : ℝ), Commute H (gibbs hH β) :=
  @ProjectAinos.QuantumStatisticalMechanics.commute_gibbs

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), Commute H (microcanonical hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.commute_microcanonical

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (ħ t : ℝ),
      evolution ħ H t = spectralFunction hH fun x => Complex.exp (phase ħ t * (↑x : ℂ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.evolution_eq_spectralFunction

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (c : ℂ),
      NormedSpace.exp (c • H) = spectralFunction hH fun x => Complex.exp (c * (↑x : ℂ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.exp_smul_eq_spectralFunction

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → ℝ → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.gibbs

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (β : ℝ),
      gibbs hH β = (NormedSpace.exp (-(↑β : ℂ) • H)).trace⁻¹ • NormedSpace.exp (-(↑β : ℂ) • H) :=
  @ProjectAinos.QuantumStatisticalMechanics.gibbs_eq

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} [Nonempty n]
      (hH : H.IsHermitian) (β : ℝ), IsDensity (gibbs hH β) :=
  @ProjectAinos.QuantumStatisticalMechanics.isDensity_gibbs

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) → IsDensity (microcanonical hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.isDensity_microcanonical

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {r : ℝ → ℝ},
      (∀ (i : n), (0 : ℝ) ≤ r (hH.eigenvalues i)) →
        ∑ i, r (hH.eigenvalues i) = (1 : ℝ) →
          IsDensity (spectralFunction hH fun x => (↑(r x) : ℂ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.isDensity_spectralFunction

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), IsProjection (shellProjection hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.isProjection_shellProjection

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.microcanonical

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      microcanonical hH I =
        spectralFunction hH fun x =>
          (↑((↑(shellDim hH I) : ℝ)⁻¹ * I.indicator (1 : ℝ → ℝ) x) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.microcanonical_eq_spectralFunction

noncomputable example :
    {n : Type} → [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → ℝ → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.partitionFunction

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} [Nonempty n]
      (hH : H.IsHermitian) (β : ℝ), (0 : ℝ) < partitionFunction hH β :=
  @ProjectAinos.QuantumStatisticalMechanics.partitionFunction_pos

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (β ħ t : ℝ), schrodinger ħ H t (gibbs hH β) = gibbs hH β :=
  @ProjectAinos.QuantumStatisticalMechanics.schrodinger_gibbs

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ) (ħ t : ℝ),
      schrodinger ħ H t (microcanonical hH I) = microcanonical hH I :=
  @ProjectAinos.QuantumStatisticalMechanics.schrodinger_microcanonical

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (ħ t : ℝ) (f : ℝ → ℂ),
      schrodinger ħ H t (spectralFunction hH f) = spectralFunction hH f :=
  @ProjectAinos.QuantumStatisticalMechanics.schrodinger_spectralFunction

noncomputable example :
    {n : Type} → [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → ℕ :=
  @ProjectAinos.QuantumStatisticalMechanics.shellDim

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      shellProjection hH I =
        ∑ x ∈ spectrumSet hH, I.indicator (1 : ℝ → ℂ) x • eigenProjection hH x :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection_eq_sum

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), (shellProjection hH I).IsHermitian :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection_isHermitian

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      shellProjection hH I * shellProjection hH I = shellProjection hH I :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection_mul_self

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → (ℝ → ℂ) → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (f g : ℝ → ℂ),
      Commute (spectralFunction hH f) (spectralFunction hH g) :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_commute

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (f : ℝ → ℂ),
      spectralFunction hH f = ∑ x ∈ spectrumSet hH, f x • eigenProjection hH x :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_eq_sum

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian), (spectralFunction hH fun x => (↑x : ℂ)) = H :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_id

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (f g : ℝ → ℂ),
      spectralFunction hH f * spectralFunction hH g = spectralFunction hH fun x => f x * g x :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (c : ℂ) (f : ℝ → ℂ),
      c • spectralFunction hH f = spectralFunction hH fun x => c * f x :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_smul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (β : ℝ),
      (NormedSpace.exp (-(↑β : ℂ) • H)).trace = (↑(partitionFunction hH β) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.trace_exp_eq_partitionFunction

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), (shellProjection hH I).trace = (↑(shellDim hH I) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.trace_shellProjection

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (f : ℝ → ℂ),
      (spectralFunction hH f).trace = ∑ i, f (hH.eigenvalues i) :=
  @ProjectAinos.QuantumStatisticalMechanics.trace_spectralFunction

/-! ### 9D: time averages and dephasing -/

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (r q : n → ℝ),
      born (diagonal fun i => (↑(r i) : ℂ)) (diagonal fun i => (↑(q i) : ℂ)) = ∑ i, r i * q i :=
  @ProjectAinos.QuantumStatisticalMechanics.born_diagonal_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ} (q : n → ℂ) (ħ t : ℝ)
      (ρ : Matrix n n ℂ),
      born (schrodinger ħ (diagonal fun i => (↑(d i) : ℂ)) t ρ) (diagonal q) =
        born ρ (diagonal q) :=
  @ProjectAinos.QuantumStatisticalMechanics.born_schrodinger_diagonal

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Matrix n n ℂ → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.dephase

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (ρ : Matrix n n ℂ),
      dephase hH ρ =
        (of : (n → n → ℂ) → Matrix n n ℂ) fun i j => if d i = d j then ρ i j else (0 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.dephase_diagonal

example :
    dephase (isHermitian_diagonal_ofReal threeLevelEnergy) uniformState (0 : Fin (3 : ℕ))
        (1 : Fin (3 : ℕ)) =
      (3 : ℂ)⁻¹ :=
  @ProjectAinos.QuantumStatisticalMechanics.dephase_uniformState_coherence

example :
    dephase (isHermitian_diagonal_ofReal threeLevelEnergy) uniformState (0 : Fin (3 : ℕ))
        (2 : Fin (3 : ℕ)) =
      (0 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.dephase_uniformState_decoherence

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (x : ℝ),
      eigenProjection hH x = diagonal fun i => if d i = x then (1 : ℂ) else (0 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.eigenProjection_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ},
      (diagonal fun i => (↑(d i) : ℂ)).IsHermitian →
        ∀ (ħ t : ℝ),
          evolution ħ (diagonal fun i => (↑(d i) : ℂ)) t =
            diagonal fun i => Complex.exp (phase ħ t * (↑(d i) : ℂ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.evolution_diagonal

example :
    ∀ (ħ t x y : ℝ),
      Complex.exp (phase ħ t * (↑x : ℂ)) * star (Complex.exp (phase ħ t * (↑y : ℂ))) =
        Complex.exp (Complex.I * (↑((y - x) / ħ) : ℂ) * (↑t : ℂ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.exp_phase_mul_star_exp

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (β : ℝ),
      gibbs hH β = diagonal fun i => (↑(Real.exp (-β * d i) / ∑ j, Real.exp (-β * d j)) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.gibbs_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {ρ : Matrix n n ℂ}, IsDensity ρ → IsDensity (dephase hH ρ) :=
  @ProjectAinos.QuantumStatisticalMechanics.isDensity_dephase

example :
    IsDensity uniformState :=
  @ProjectAinos.QuantumStatisticalMechanics.isDensity_uniformState

example :
    ∀ {n : Type} [DecidableEq n] (d : n → ℝ),
      (diagonal fun i => (↑(d i) : ℂ)).IsHermitian :=
  @ProjectAinos.QuantumStatisticalMechanics.isHermitian_diagonal_ofReal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (i : n), d i ∈ spectrumSet hH :=
  @ProjectAinos.QuantumStatisticalMechanics.mem_spectrumSet_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (I : Set ℝ),
      microcanonical hH I =
        diagonal fun i => (↑((↑(shellDim hH I) : ℝ)⁻¹ * I.indicator (1 : ℝ → ℝ) (d i)) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.microcanonical_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (β : ℝ),
      partitionFunction hH β = ∑ i, Real.exp (-β * d i) :=
  @ProjectAinos.QuantumStatisticalMechanics.partitionFunction_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ} (r : n → ℂ) (ħ t : ℝ),
      schrodinger ħ (diagonal fun i => (↑(d i) : ℂ)) t (diagonal r) = diagonal r :=
  @ProjectAinos.QuantumStatisticalMechanics.schrodinger_diagonal_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (ħ t : ℝ) (ρ : Matrix n n ℂ),
      schrodinger ħ H t ρ =
        ∑ x ∈ spectrumSet hH,
          ∑ y ∈ spectrumSet hH,
            Complex.exp (Complex.I * (↑((y - x) / ħ) : ℂ) * (↑t : ℂ)) •
              (eigenProjection hH x * ρ * eigenProjection hH y) :=
  @ProjectAinos.QuantumStatisticalMechanics.schrodinger_eq_sum

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (I : Set ℝ),
      (↑(shellDim hH I) : ℝ) = ∑ i, I.indicator (1 : ℝ → ℝ) (d i) :=
  @ProjectAinos.QuantumStatisticalMechanics.shellDim_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (f : ℝ → ℂ),
      spectralFunction hH f = diagonal fun i => f (d i) :=
  @ProjectAinos.QuantumStatisticalMechanics.spectralFunction_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ}
      (hH : (diagonal fun i => (↑(d i) : ℂ)).IsHermitian) (f : ℝ → ℝ),
      ∑ i, f (hH.eigenvalues i) = ∑ i, f (d i) :=
  @ProjectAinos.QuantumStatisticalMechanics.sum_eigenvalues_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {ħ : ℝ},
      ħ ≠ (0 : ℝ) →
        ∀ (ρ : Matrix n n ℂ),
          Filter.Tendsto (timeAverage fun t => schrodinger ħ H t ρ) Filter.atTop
            (nhds (dephase hH ρ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.tendsto_timeAverage_schrodinger

noncomputable example :
    Fin (3 : ℕ) → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.threeLevelEnergy

noncomputable example :
    {n : Type} → (ℝ → Matrix n n ℂ) → ℝ → Matrix n n ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.timeAverage

noncomputable example :
    Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.uniformState

/-! ### 9B: typical pure states of an energy shell -/

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → Type :=
  @ProjectAinos.QuantumStatisticalMechanics.ShellIndex

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → Type :=
  @ProjectAinos.QuantumStatisticalMechanics.ShellSphere

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      ∀ᵐ (ψ : n → ℂ) ∂shellLaw hH I, star ψ ⬝ᵥ ψ = (1 : ℂ) ∧ shellProjection hH I *ᵥ ψ = ψ :=
  @ProjectAinos.QuantumStatisticalMechanics.ae_shellLaw

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), Fintype.card (ShellIndex hH I) = shellDim hH I :=
  @ProjectAinos.QuantumStatisticalMechanics.card_shellIndex

noncomputable example :
    {ι : Type} → EuclideanSpace ℝ (ι × Fin (2 : ℕ)) → ι → ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.complexify

example :
    ∀ {ι : Type} (x : EuclideanSpace ℝ (ι × Fin (2 : ℕ))) (k l : ι),
      complexify x k * star (complexify x l) =
        (↑(x.ofLp (k, (0 : Fin (2 : ℕ))) * x.ofLp (l, (0 : Fin (2 : ℕ))) +
                x.ofLp (k, (1 : Fin (2 : ℕ))) * x.ofLp (l, (1 : Fin (2 : ℕ)))) :
            ℂ) +
          (↑(x.ofLp (k, (1 : Fin (2 : ℕ))) * x.ofLp (l, (0 : Fin (2 : ℕ))) -
                  x.ofLp (k, (0 : Fin (2 : ℕ))) * x.ofLp (l, (1 : Fin (2 : ℕ)))) :
              ℂ) *
            Complex.I :=
  @ProjectAinos.QuantumStatisticalMechanics.complexify_mul_star

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      (shellIsometry hH I)ᴴ * shellIsometry hH I =
        (1 : Matrix (ShellIndex hH I) (ShellIndex hH I) ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.conjTranspose_shellIsometry_mul

example :
    ∀ {ι : Type}, Continuous (complexify (ι := ι)) :=
  @ProjectAinos.QuantumStatisticalMechanics.continuous_complexify

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ), Continuous (shellVector hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.continuous_shellVector

example :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (k l : ι),
      ∫ (x : (↑(Metric.sphere (0 : EuclideanSpace ℝ (ι × Fin (2 : ℕ))) (1 : ℝ)) : Type)),
          complexify (↑x : EuclideanSpace ℝ (ι × Fin (2 : ℕ))) k *
            star
              (complexify (↑x : EuclideanSpace ℝ (ι × Fin (2 : ℕ)))
                l) ∂ProjectAinos.SmoothGeometry.Sphere.uniformSphere
            (EuclideanSpace ℝ (ι × Fin (2 : ℕ))) =
        if k = l then (↑(Fintype.card ι) : ℂ)⁻¹ else (0 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.integral_complexify_mul_star

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) →
        ∀ (i j : n), ∫ (ψ : n → ℂ), ψ i * star (ψ j) ∂shellLaw hH I = microcanonical hH I i j :=
  @ProjectAinos.QuantumStatisticalMechanics.integral_shellLaw_mul_star

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) →
        ∀ (i j : n),
          ∫ (x : ShellSphere hH I),
              shellVector hH I x i *
                star
                  (shellVector hH I x
                    j) ∂ProjectAinos.SmoothGeometry.Sphere.uniformSphere
                (EuclideanSpace ℝ (ShellIndex hH I × Fin (2 : ℕ))) =
            microcanonical hH I i j :=
  @ProjectAinos.QuantumStatisticalMechanics.integral_shellVector_mul_star

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) →
        ∀ (Q : Matrix n n ℂ),
          ∫ (x : ShellSphere hH I),
              star (shellVector hH I x) ⬝ᵥ
                Q *ᵥ
                  shellVector hH I
                    x ∂ProjectAinos.SmoothGeometry.Sphere.uniformSphere
                (EuclideanSpace ℝ (ShellIndex hH I × Fin (2 : ℕ))) =
            (microcanonical hH I * Q).trace :=
  @ProjectAinos.QuantumStatisticalMechanics.integral_shellVector_quadratic

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) → MeasureTheory.IsProbabilityMeasure (shellLaw hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.isProbabilityMeasure_shellLaw

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ}, shellDim hH I ≠ (0 : ℕ) → Nonempty (ShellIndex hH I) :=
  @ProjectAinos.QuantumStatisticalMechanics.nonempty_shellIndex

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] →
          {H : Matrix n n ℂ} → (hH : H.IsHermitian) → (I : Set ℝ) → Matrix n (ShellIndex hH I) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.shellIsometry

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      shellIsometry hH I * (shellIsometry hH I)ᴴ = shellProjection hH I :=
  @ProjectAinos.QuantumStatisticalMechanics.shellIsometry_mul_conjTranspose

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] →
          {H : Matrix n n ℂ} → H.IsHermitian → Set ℝ → MeasureTheory.Measure (n → ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.shellLaw

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) {I : Set ℝ},
      shellDim hH I ≠ (0 : ℕ) →
        ∀ {Q : Matrix n n ℂ},
          Q.PosSemidef →
            ∀ {ε δ : ℝ},
              (0 : ℝ) < δ →
                born (microcanonical hH I) Q ≤ ε →
                  (shellLaw hH I).real {ψ | δ < (star ψ ⬝ᵥ Q *ᵥ ψ).re} ≤ ε / δ :=
  @ProjectAinos.QuantumStatisticalMechanics.shellLaw_real_lt_le

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ) (x : ShellSphere hH I),
      shellProjection hH I *ᵥ shellVector hH I x = shellVector hH I x :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection_mulVec_shellVector

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ),
      shellProjection hH I * shellIsometry hH I = shellIsometry hH I :=
  @ProjectAinos.QuantumStatisticalMechanics.shellProjection_mul_shellIsometry

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] →
          {H : Matrix n n ℂ} → (hH : H.IsHermitian) → (I : Set ℝ) → ShellSphere hH I → n → ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.shellVector

example :
    ∀ {ι : Type} [Fintype ι]
      (x : (↑(Metric.sphere (0 : EuclideanSpace ℝ (ι × Fin (2 : ℕ))) (1 : ℝ)) : Type)),
      star (complexify (↑x : EuclideanSpace ℝ (ι × Fin (2 : ℕ)))) ⬝ᵥ
          complexify (↑x : EuclideanSpace ℝ (ι × Fin (2 : ℕ))) =
        (1 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.star_complexify_dotProduct

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ) (x : ShellSphere hH I),
      star (shellVector hH I x) ⬝ᵥ shellVector hH I x = (1 : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.star_shellVector_dotProduct

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (I : Set ℝ) (f : n → ℂ),
      ∑ k : ShellIndex hH I, f (↑k : n) = ∑ i, I.indicator (1 : ℝ → ℂ) (hH.eigenvalues i) * f i :=
  @ProjectAinos.QuantumStatisticalMechanics.sum_shellIndex

/-! ### 9C: the hypergeometric law and its concentration -/

noncomputable example :
    ℕ → ℕ → Type :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.Config

noncomputable example :
    {k M : ℕ} → Spins.Config k M → Matrix (Spins.Config k M) (Spins.Config k M) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.basisState

noncomputable example :
    ℕ → ℕ → ℕ → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockMean

noncomputable example :
    (k M : ℕ) → (ℕ → ℝ) → Matrix (Spins.Config k M) (Spins.Config k M) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockObservable

example :
    ∀ {k M : ℕ} (g : ℕ → ℝ),
      blockObservable k M g =
        kroneckerMap (fun x1 x2 => x1 * x2) (diagonal fun s => (↑(g (excitations s)) : ℂ))
          (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockObservable_eq_kronecker

noncomputable example :
    ℕ → ℕ → ℕ → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockVariance

example :
    ∀ {k M m : ℕ},
      (1 : ℕ) ≤ k → m ≤ k + M → (2 : ℕ) ≤ k + M → blockVariance k M m ≤ (↑k : ℝ) / (4 : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockVariance_le

example :
    ∀ {k M : ℕ} (p : Spins.Config k M) (g : ℕ → ℝ),
      born (basisState p) (blockObservable k M g) = g (excitations p.1) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_basisState_blockObservable

example :
    ∀ {k M : ℕ} (Δ ħ t : ℝ) (p : Spins.Config k M) (g : ℕ → ℝ),
      born (schrodinger ħ (hamiltonian k M Δ) t (basisState p)) (blockObservable k M g) =
        g (excitations p.1) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_schrodinger_basisState

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m j : ℕ),
          born (sectorState k M Δ m)
              (blockObservable k M fun i => if i = j then (1 : ℝ) else (0 : ℝ)) =
            if j ≤ m then
              (↑(k.choose j) : ℝ) * (↑(M.choose (m - j)) : ℝ) / (↑((k + M).choose m) : ℝ)
            else (0 : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_blockCount

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m : ℕ) (g : ℕ → ℝ),
          born (sectorState k M Δ m) (blockObservable k M g) =
            (∑ x ∈ Finset.antidiagonal m,
                (↑(k.choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) * g x.1) /
              (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_blockObservable

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ},
          m ≤ k + M →
            (2 : ℕ) ≤ k + M →
              ∀ {a : ℝ},
                (0 : ℝ) < a →
                  born (sectorState k M Δ m)
                      (blockObservable k M fun i =>
                        if a ≤ |(↑i : ℝ) - blockMean k M m| then (1 : ℝ) else (0 : ℝ)) ≤
                    blockVariance k M m / a ^ (2 : ℕ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_deviation_le

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ},
          (1 : ℕ) ≤ k →
            m ≤ k + M →
              (2 : ℕ) ≤ k + M →
                ∀ {a : ℝ},
                  (0 : ℝ) < a →
                    born (sectorState k M Δ m)
                        (blockObservable k M fun i =>
                          if a ≤ |(↑i : ℝ) - blockMean k M m| then (1 : ℝ) else (0 : ℝ)) ≤
                      (↑k : ℝ) / ((4 : ℝ) * a ^ (2 : ℕ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_deviation_le_div

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ},
          m ≤ k + M →
            (0 : ℕ) < k + M →
              born (sectorState k M Δ m) (blockObservable k M fun i => (↑i : ℝ)) =
                blockMean k M m :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_mean

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ},
          m ≤ k + M →
            (2 : ℕ) ≤ k + M →
              born (sectorState k M Δ m)
                  (blockObservable k M fun i => ((↑i : ℝ) - blockMean k M m) ^ (2 : ℕ)) =
                blockVariance k M m :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.born_sectorState_sq

example :
    ∀ (k j : ℕ),
      (Finset.univ.filter fun s : Fin k → Bool => excitations s = j).card = k.choose j :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.card_excitations_eq

example :
    ∀ {k M : ℕ} (Δ : ℝ) (p : Spins.Config k M),
      dephase (isHermitian_hamiltonian k M Δ) (basisState p) = basisState p :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.dephase_basisState

noncomputable example :
    {k M : ℕ} → ℝ → Spins.Config k M → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.energy

noncomputable example :
    {k : ℕ} → (Fin k → Bool) → ℕ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.excitations

example :
    ∀ {k : ℕ} (s : Fin k → Bool), excitations s ≤ k :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.excitations_le

example :
    ∀ (k : ℕ), (excitations fun _ : Fin k => true) = k :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.excitations_true

example :
    ∀ {k M m : ℕ}, k ≤ m → m ≤ k + M → ∃ p : Config k M,
      totalExcitations p = m ∧ excitations p.1 = k :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.exists_config_block_excited

noncomputable example :
    (k M : ℕ) → ℝ → Matrix (Spins.Config k M) (Spins.Config k M) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.hamiltonian

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m : ℕ) (p : Spins.Config k M),
          (sector Δ m).indicator (1 : ℝ → ℝ) (energy Δ p) =
            if totalExcitations p = m then (1 : ℝ) else (0 : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.indicator_sector

example :
    ∀ {k M : ℕ} (p : Spins.Config k M), IsDensity (basisState p) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.isDensity_basisState

example :
    ∀ {k M : ℕ} {Δ : ℝ}, Δ ≠ (0 : ℝ) → ∀ {m : ℕ}, m ≤ k + M → IsDensity (sectorState k M Δ m) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.isDensity_sectorState

example :
    ∀ (k M : ℕ) (Δ : ℝ), (hamiltonian k M Δ).IsHermitian :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.isHermitian_hamiltonian

example :
    ∀ {k M : ℕ} {g : ℕ → ℝ}, (∀ (j : ℕ), (0 : ℝ) ≤ g j) → (blockObservable k M g).PosSemidef :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.posSemidef_blockObservable

example :
    ∀ {k M : ℕ} (Δ ħ t : ℝ) (p : Spins.Config k M),
      schrodinger ħ (hamiltonian k M Δ) t (basisState p) = basisState p :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.schrodinger_basisState

noncomputable example :
    ℝ → ℕ → Set ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sector

noncomputable example :
    (k M : ℕ) → ℝ → ℕ → Matrix (Spins.Config k M) (Spins.Config k M) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sectorState

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m : ℕ),
          sectorState k M Δ m =
            diagonal fun p =>
              (↑(if totalExcitations p = m then (↑((k + M).choose m) : ℝ)⁻¹ else (0 : ℝ)) : ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sectorState_eq

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m : ℕ),
          (↑(shellDim (isHermitian_hamiltonian k M Δ) (sector Δ m)) : ℝ) =
            (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.shellDim_sector

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ}, m ≤ k + M → shellDim (isHermitian_hamiltonian k M Δ) (sector Δ m) ≠ (0 : ℕ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.shellDim_sector_ne_zero

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ},
          (1 : ℕ) ≤ k →
            m ≤ k + M →
              (2 : ℕ) ≤ k + M →
                ∀ {a δ : ℝ},
                  (0 : ℝ) < a →
                    (0 : ℝ) < δ →
                      (shellLaw (isHermitian_hamiltonian k M Δ) (sector Δ m)).real
                          {ψ |
                            δ <
                              (star ψ ⬝ᵥ
                                  (blockObservable k M fun i =>
                                      if a ≤ |(↑i : ℝ) - blockMean k M m| then (1 : ℝ)
                                      else (0 : ℝ)) *ᵥ
                                    ψ).re} ≤
                        (↑k : ℝ) / ((4 : ℝ) * a ^ (2 : ℕ) * δ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.shellLaw_real_deviation_le

example :
    ∀ (k M m : ℕ),
      ∑ x ∈ Finset.antidiagonal m, (↑(k.choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) =
        (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_antidiagonal_choose

example :
    ∀ (k M m : ℕ),
      (∑ x ∈ Finset.antidiagonal m,
            (↑(k.choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) * (↑x.1 : ℝ)) *
          ((↑k : ℝ) + (↑M : ℝ)) =
        (↑k : ℝ) * (↑m : ℝ) * (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_antidiagonal_mul

example :
    ∀ (k M m : ℕ),
      (∑ x ∈ Finset.antidiagonal m,
            (↑(k.choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) *
              ((↑x.1 : ℝ) * ((↑x.1 : ℝ) - (1 : ℝ)))) *
          (((↑k : ℝ) + (↑M : ℝ)) * ((↑k : ℝ) + (↑M : ℝ) - (1 : ℝ))) =
        (↑k : ℝ) * ((↑k : ℝ) - (1 : ℝ)) * ((↑m : ℝ) * ((↑m : ℝ) - (1 : ℝ))) *
          (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_antidiagonal_mul_sub_one

example :
    ∀ (k M m : ℕ),
      ∑ x ∈ Finset.antidiagonal (m + (1 : ℕ)),
          (↑((k + (1 : ℕ)).choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) * (↑x.1 : ℝ) =
        ((↑k : ℝ) + (1 : ℝ)) * (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_antidiagonal_succ_mul

example :
    ∀ (k M m : ℕ),
      ∑ x ∈ Finset.antidiagonal (m + (2 : ℕ)),
          (↑((k + (2 : ℕ)).choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) *
            ((↑x.1 : ℝ) * ((↑x.1 : ℝ) - (1 : ℝ))) =
        ((↑k : ℝ) + (2 : ℝ)) * ((↑k : ℝ) + (1 : ℝ)) * (↑((k + M).choose m) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_antidiagonal_succ_succ_mul

example :
    ∀ (k : ℕ) (f : ℕ → ℝ),
      ∑ s : Fin k → Bool, f (excitations s) =
        ∑ j ∈ Finset.range (k + (1 : ℕ)), (↑(k.choose j) : ℝ) * f j :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_excitations

example :
    ∀ (k M m : ℕ) (g : ℕ → ℝ),
      (∑ p : Config k M, if totalExcitations p = m then g (excitations p.1) else (0 : ℝ)) =
        ∑ x ∈ Finset.antidiagonal m, (↑(k.choose x.1) : ℝ) * (↑(M.choose x.2) : ℝ) * g x.1 :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_sector

noncomputable example :
    {k M : ℕ} → Spins.Config k M → ℕ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.totalExcitations

/-! ### 9E: block marginals and their Gibbs limit -/

noncomputable example :
    (k : ℕ) → ℝ → Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockHamiltonian

noncomputable example :
    ℝ → ℝ → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockInverseTemperature

example :
    ∀ {Δ ν : ℝ},
      (0 : ℝ) < Δ →
        (0 : ℝ) < ν → ν < (1 : ℝ) → ((0 : ℝ) < blockInverseTemperature Δ ν ↔ ν < (1 / 2 : ℝ)) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.blockInverseTemperature_pos_iff

example :
    ∀ {n i : ℕ},
      i ≤ n → (↑(n.descFactorial i) : ℝ) = (↑n.factorial : ℝ) / (↑(n - i).factorial : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.cast_descFactorial_eq_div

example :
    ∀ {k M m j : ℕ},
      j ≤ m →
        j ≤ k →
          m ≤ M →
            (↑(M.choose (m - j)) : ℝ) / (↑((k + M).choose m) : ℝ) =
              (↑(m.descFactorial j) : ℝ) * (↑((k + M - m).descFactorial (k - j)) : ℝ) /
                (↑((k + M).descFactorial k) : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.choose_div_choose_eq

example :
    ∀ {Δ ν : ℝ},
      Δ ≠ (0 : ℝ) →
        (0 : ℝ) < ν →
          ν < (1 : ℝ) → Real.exp (-(blockInverseTemperature Δ ν * Δ)) = ν / ((1 : ℝ) - ν) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.exp_neg_blockInverseTemperature_mul

example :
    ∀ {k : ℕ} {Δ β ν : ℝ},
      (0 : ℝ) < ν →
        ν < (1 : ℝ) →
          Real.exp (-(β * Δ)) = ν / ((1 : ℝ) - ν) →
            gibbs (isHermitian_blockHamiltonian k Δ) β = productState k ν :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.gibbs_blockHamiltonian_eq

example :
    ∀ (k : ℕ) {ν : ℝ}, (0 : ℝ) ≤ ν → ν ≤ (1 : ℝ) → IsDensity (productState k ν) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.isDensity_productState

example :
    ∀ (k : ℕ) (Δ : ℝ), (blockHamiltonian k Δ).IsHermitian :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.isHermitian_blockHamiltonian

example :
    ∀ {k M : ℕ} {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ (m : ℕ),
          partialTraceRight (sectorState k M Δ m) =
            diagonal fun s =>
              (↑((if excitations s ≤ m then (↑(M.choose (m - excitations s)) : ℝ)
                    else (0 : ℝ)) /
                    (↑((k + M).choose m) : ℝ)) :
                ℂ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.partialTraceRight_sectorState

example :
    ∀ {k : ℕ} (a b : ℝ) (s : Fin k → Bool),
      (∏ i, if s i = true then a else b) = a ^ excitations s * b ^ (k - excitations s) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.prod_ite_bool

example :
    ∀ {k : ℕ} (ν : ℝ) (s : Fin k → Bool),
      ∏ i, siteWeight ν (s i) = ν ^ excitations s * ((1 : ℝ) - ν) ^ (k - excitations s) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.prod_siteWeight

noncomputable example :
    (k : ℕ) → ℝ → Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.productState

noncomputable example :
    ℝ → Bool → ℝ :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.siteWeight

example :
    ∀ (k : ℕ) (f : Bool → ℝ), ∑ s : Fin k → Bool, ∏ i, f (s i) = (f true + f false) ^ k :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_prod_bool

example :
    ∀ (M j m : ℕ),
      (∑ l ∈ Finset.range (M + (1 : ℕ)),
          (↑(M.choose l) : ℝ) * if j + l = m then (1 : ℝ) else (0 : ℝ)) =
        if j ≤ m then (↑(M.choose (m - j)) : ℝ) else (0 : ℝ) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.sum_range_choose_ite

example :
    ∀ (k j : ℕ),
      j ≤ k →
        ∀ {m : ℕ → ℕ} {ν : ℝ},
          (0 : ℝ) < ν →
            ν < (1 : ℝ) →
              Filter.Tendsto (fun M => (↑(m M) : ℝ) / (↑M : ℝ)) Filter.atTop (nhds ν) →
                Filter.Tendsto
                  (fun M =>
                    (if j ≤ m M then (↑(M.choose (m M - j)) : ℝ) else (0 : ℝ)) /
                      (↑((k + M).choose (m M)) : ℝ))
                  Filter.atTop (nhds (ν ^ j * ((1 : ℝ) - ν) ^ (k - j))) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.tendsto_choose_div_choose

example :
    ∀ {a : ℕ → ℕ} {c : ℝ},
      Filter.Tendsto (fun M => (↑(a M) : ℝ) / (↑M : ℝ)) Filter.atTop (nhds c) →
        ∀ (i : ℕ),
          Filter.Tendsto (fun M => (↑((a M).descFactorial i) : ℝ) / (↑M : ℝ) ^ i) Filter.atTop
            (nhds (c ^ i)) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.tendsto_descFactorial_div_pow

example :
    ∀ (k : ℕ) {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ → ℕ} {ν : ℝ},
          (0 : ℝ) < ν →
            ν < (1 : ℝ) →
              Filter.Tendsto (fun M => (↑(m M) : ℝ) / (↑M : ℝ)) Filter.atTop (nhds ν) →
                Filter.Tendsto (fun M => partialTraceRight (sectorState k M Δ (m M)))
                  Filter.atTop (nhds (productState k ν)) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.tendsto_partialTraceRight_sectorState

example :
    ∀ (k : ℕ) {Δ : ℝ},
      Δ ≠ (0 : ℝ) →
        ∀ {m : ℕ → ℕ} {ν : ℝ},
          (0 : ℝ) < ν →
            ν < (1 : ℝ) →
              Filter.Tendsto (fun M => (↑(m M) : ℝ) / (↑M : ℝ)) Filter.atTop (nhds ν) →
                Filter.Tendsto (fun M => partialTraceRight (sectorState k M Δ (m M)))
                  Filter.atTop
                  (nhds
                    (gibbs (isHermitian_blockHamiltonian k Δ) (blockInverseTemperature Δ ν))) :=
  @ProjectAinos.QuantumStatisticalMechanics.Spins.tendsto_partialTraceRight_sectorState_gibbs

noncomputable example {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (I : Set ℝ) : Fintype (ShellIndex hH I) :=
  inferInstance

#print axioms schrodinger_gibbs
#print axioms tendsto_timeAverage_schrodinger
#print axioms shellLaw_real_lt_le
#print axioms Spins.shellLaw_real_deviation_le
#print axioms Spins.tendsto_partialTraceRight_sectorState_gibbs

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let user := privateToUserName name
    if (`ProjectAinos.QuantumStatisticalMechanics).isPrefixOf user ||
        (`ProjectAinos.SmoothGeometry.Sphere).isPrefixOf user ||
        (`ProjectAinos.SpecialFunctions.cesaroAverage).isPrefixOf user then
      count := count + 1
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  unless count > 0 do
    throwError "No QuantumStatisticalMechanics declarations were imported"
  logInfo m!"Quantum statistical mechanics axiom audit passed for {count} declarations."
