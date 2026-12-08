# Classical Statistical Mechanics: Guide, Proof Map and v0.1 Ledger

Topic 6 follows the Boltzmannian typicality plan of
[issue #55](https://github.com/x-oai/ProjectAinos/issues/55), after Goldstein and Lebowitz.
Its conceptual centre is the Boltzmann entropy of an individual microstate, the log volume of
its macroregion, kept apart from the Gibbs entropy of a distribution and from the
thermodynamic entropy of Topic 1. For v0.1 the library proves the six statements A–F of the
plan for finite systems, under explicit hypotheses, and gives a finite model for every
principal notion. The library is `ProjectAinos/StatisticalMechanics/`; it builds in the
mechanics subject of the CI. [Formalization notes](statistical-mechanics-notes.md)

## Ledger

The ledger gives one status to each statement A–F and to each model of §5 of the plan, with
the vocabulary of the [mechanics ledger](cinfty-mechanics.md#ledger): *proved* (Lean, no
`sorry`, axioms audited), *proved modulo interface*, *hypothesis*, *evidence* or *informal*.
A status is only promoted. A row is closed when it is *proved*, or when its remark names the
proved part and gives the reason why the rest is not proved.

| Item | Target | Status | Lean declarations, and the scope |
|:---|:---|:---|:---|
| A | Finite-volume microcanonical measure | proved | `microcanonical`, `microcanonical_apply`, `isProbabilityMeasure_microcanonical`, `measurePreserving_microcanonical`, `energyWindow`, `measurePreserving_microcanonical_energyWindow`; the Hamiltonian instance `Oscillator.isProbabilityMeasure_microcanonical_energyWindow`, `Oscillator.measurePreserving_microcanonical_energyWindow_flow`. Scope: any measurable space and measure, a region with `0 < λ(Γ) < ∞` invariant under the map; thick energy windows; the harmonic oscillator as the Hamiltonian instance |
| B | Boltzmann entropy and product macroregions | proved | `macroregion`, `boltzmannEntropy`, `boltzmannEntropyAt`, `macroregion_prod`, `boltzmannEntropy_prod`. Scope: the product measure with an s-finite second factor, the product macrostate, `v₀ = v₀₁ v₀₂` and positive volumes; nothing for interacting systems |
| C | Equilibrium typicality in the divided box | proved | `BoxOccupancy.boxMeasure_macroregion`, `BoxOccupancy.measureReal_nonequilibrium_le`, `BoxOccupancy.one_sub_le_microcanonical_equilibriumRegion`, `BoxOccupancy.microcanonical_unitBox_macroregion`, `BoxOccupancy.microcanonical_unitBox_deviation_le`. Scope: independent particles and halves of equal volume, every `N` and `η ≥ 0` |
| D | Equilibrium residence without ergodicity | proved | `IsMeasurePreservingFlow`, `residenceFraction`, `integral_residenceFraction_le`, `measureReal_lt_residenceFraction_le`. Scope: a jointly measurable flow preserving a finite measure, every `T > 0` and `η > 0`; no group law, ergodicity or mixing |
| E | Conditional approximate H-theorem | proved | `measure_le_of_autonomy`, `boltzmannEntropy_le_of_autonomy`. Scope: one measure-preserving map, `0 ≤ δ < 1`, `k ≥ 0`, `λ(Γ_m) > 0` and `λ(Γ_{m'}) < ∞`; the autonomy is a hypothesis |
| F | Gibbs-entropy invariance | proved | `gibbsEntropy`, `map_withDensity_comp_symm`, `gibbsEntropy_comp_symm`, `gibbsEntropy_comp_symm_iterate`, `gibbsEntropy_reference`. Scope: real densities, a measure-preserving measurable equivalence (a flow at each time at which it is one); the change of reference volume for `∫ ρ dλ = 1` |
| §5.1 | Box-occupancy dominance | proved | Row C, and `BoxOccupancy.boltzmannEntropy_leftCount_le_half` |
| §5.2 | Product model | proved | `BoxOccupancy.boltzmannEntropy_leftCount_prod`, and its failure for the total count `BoxOccupancy.boltzmannEntropy_add_lt_totalLeftCount` |
| §5.3 | Nonergodic model | proved | `Examples.frozen_measureReal_equilibrium`, `Examples.frozen_integral_residenceFraction`, `Examples.frozen_residenceFraction_zero`. Scope: the identity flow on `Fin n`; a Hamiltonian version is not done ([SM15](statistical-mechanics-notes.md#sm15-the-harmonic-oscillator-is-a-hamiltonian-instance-of-statement-a)) |
| §5.4 | Reversible and recurrent trajectory | proved | `boltzmannEntropyAt_reversal`, `Examples.rotation_iterate_three`, `Examples.reflection_rotation_reflection`, `Examples.boltzmannEntropyAt_rotation_lt`, `Examples.not_monotone_boltzmannEntropyAt_iterate`. Scope: the rotation of `Fin 3` |
| §5.5 | Gibbs versus Boltzmann | proved | `Examples.map_withDensity_pointDensity`, `Examples.gibbsEntropy_const_and_boltzmannEntropyAt_lt` |

Count: 11 proved, 0 proved modulo interface, 0 informal.

Closed with a stated remainder: none.

The milestones M4 (canonical ensembles) and M5 (thermodynamic limits and the bridge to the
entropy of Topic 1) and parts 6.5–6.6 of the outline are later milestones; v0.1 starts none
of them. [Beyond v0.1](#beyond-v01)

## A. The microcanonical measure

[Microcanonical.lean](../ProjectAinos/StatisticalMechanics/Microcanonical.lean)

For a measure `λ` on a measurable space `Ω` and a region `Γ`, `microcanonical λ Γ` is the
conditional measure `λ[|Γ]`, so that

\[
\mu_\Gamma(A)=\frac{\lambda(\Gamma\cap A)}{\lambda(\Gamma)}
\]

for measurable `Γ` (`microcanonical_apply`). It is a probability measure when
`0 < λ(Γ) < ∞` (`isProbabilityMeasure_microcanonical`) and gives the complement of `Γ` measure
zero (`microcanonical_compl`). A measurable map `Φ` that preserves `λ` and satisfies
`Φ⁻¹(Γ) = Γ` preserves `μ_Γ` (`measurePreserving_microcanonical`).

The energy window `energyWindow H E Δ = H⁻¹[E, E + Δ)` of a measurable Hamiltonian is
measurable, and it is invariant under every map that conserves `H` pointwise
(`preimage_energyWindow`). So a measure-preserving, energy-conserving map preserves the
microcanonical measure of every window
(`measurePreserving_microcanonical_energyWindow`). The abstract result comes first, as the
plan asks; the Hamiltonian instance is in [the oscillator model](#models-and-counterexamples).
Thick shells come before exact energy surfaces
([SM02](statistical-mechanics-notes.md#sm02-thick-energy-shells-first)).

## B. Macrostates and the Boltzmann entropy

[BoltzmannEntropy.lean](../ProjectAinos/StatisticalMechanics/BoltzmannEntropy.lean)

A macrostate is a map `M : Ω → 𝓜`, measurable with measurable singletons for the measurability
of its macroregions `macroregion M m = M⁻¹{m}`
([SM03](statistical-mechanics-notes.md#sm03-a-macrostate-is-a-measurable-map)). With a
constant `k` and a reference volume `v₀ > 0`,

\[
S_B(m)=k\log\frac{\lambda(\Gamma_m)}{v_0},\qquad S_B(x)=S_B(M(x)),
\]

are `boltzmannEntropy k v₀ λ M m` and `boltzmannEntropyAt k v₀ λ M x`. The volume is the real
volume `λ.real`, and theorems carry the positivity they need.

For independent systems with the product measure `λ₁ ⊗ λ₂`, the product macrostate
`x ↦ (M₁ x₁, M₂ x₂)` and `v₀ = v₀₁ v₀₂`, the macroregions factorize (`macroregion_prod`) and

\[
S_B(m_1,m_2)=S_B(m_1)+S_B(m_2)
\]

when both macroregions have positive volume (`boltzmannEntropy_prod`). Nothing is claimed for
interacting systems, and additivity fails for a macrostate of the combined system that is not a
product ([SM08](statistical-mechanics-notes.md#sm08-additivity-fails-for-the-total-occupation-of-two-boxes)).

## C. Equilibrium dominance in the box-occupancy model

[BoxOccupancy.lean](../ProjectAinos/StatisticalMechanics/BoxOccupancy.lean)

A microstate of `N` particles in a box divided into two halves is the occupation pattern
`x : Fin N → Bool`, and the macrostate is the number `N_L = leftCount x` of particles in the
left half. The measure `boxMeasure N` is the product of the uniform measures on `Bool`: the
particles are independent, and the halves have equal volumes
([SM06](statistical-mechanics-notes.md#sm06-independence-is-part-of-the-box-measure)). It is
the uniform measure on the patterns and the microcanonical measure of the counting measure
(`boxMeasure_eq_uniformOn`, `boxMeasure_eq_microcanonical`).

| Statement | Lean |
| --- | --- |
| `Pr(N_L = n) = 2^{-N} C(N, n)` | `card_leftCount_eq`, `boxMeasure_macroregion`, `measureReal_macroregion` |
| `Pr(\|N_L/N − 1/2\| ≥ η) ≤ 2 exp(−2Nη²)` for `η ≥ 0` | `measureReal_deviation_le`, `measureReal_nonequilibrium_le` (`> η`) |
| `Pr(Γ_eq) ≥ 1 − 2 exp(−2Nη²)` for `Γ_eq = {\|N_L/N − 1/2\| ≤ η}` | `equilibriumRegion`, `one_sub_le_measureReal_equilibriumRegion`, `one_sub_le_microcanonical_equilibriumRegion` |
| `S_B(n) = k log(2^{-N} C(N, n)/v₀) ≤ S_B(⌊N/2⌋)` for `n ≤ N`, `k ≥ 0` | `boltzmannEntropy_leftCount`, `boltzmannEntropy_leftCount_le_half` |
| Two boxes: `S_B(n₁, n₂) = S_B(n₁) + S_B(n₂)` | `boltzmannEntropy_leftCount_prod`, `measureReal_macroregion_prod` |
| Two boxes, total count: volume `2^{-(N₁+N₂)} C(N₁ + N₂, n)`, entropy above the sum | `measureReal_macroregion_totalLeftCount`, `boltzmannEntropy_add_lt_totalLeftCount` |

The concentration bound is Mathlib's Hoeffding inequality for the independent centred
occupations, which take values in an interval of length one. The bound needs `η ≥ 0` and no
lower bound on `N`. The balanced macrostate is the most probable one and has the largest
entropy among the attainable macrostates
([SM07](statistical-mechanics-notes.md#sm07-an-unattainable-macrostate-has-entropy-zero)).

**Positions.** For independent positions with a common probability measure `ν` and a measurable
left part `L` with `ν(L) = 1/2`, the occupation map `occupation L` carries the product of the
`ν` to `boxMeasure N` (`map_occupation`), and with it the exact law, the concentration bound and
the entropy (`pi_macroregion_occupation`, `measureReal_deviation_occupation_le`,
`boltzmannEntropy_occupation`). For the unit box `[0,1]^N` with the left half `x < 1/2`, the
microcanonical measure of the Lebesgue volume is the product of the uniform measures on
`[0, 1]` (`microcanonical_unitBox`), and the macroregion of `n` left particles has the
normalized volume `2^{-N} C(N, n)` (`microcanonical_unitBox_macroregion`,
`microcanonical_unitBox_deviation_le`)
([SM09](statistical-mechanics-notes.md#sm09-positions-enter-only-through-the-equal-volume-hypothesis)).

## D. Equilibrium residence without ergodicity

[Residence.lean](../ProjectAinos/StatisticalMechanics/Residence.lean)

`IsMeasurePreservingFlow Φ μ` says that `(t, x) ↦ Φ t x` is jointly measurable and that every
`Φ t` preserves `μ`; no group law is assumed
([SM10](statistical-mechanics-notes.md#sm10-a-measure-preserving-flow-needs-no-group-law-for-residence)).
The restriction of such a flow to an invariant region or an energy window is again one
(`isMeasurePreservingFlow_microcanonical`,
`isMeasurePreservingFlow_microcanonical_energyWindow`). For a measurable set `B`, the
complement of the equilibrium region, the residence fraction is

\[
f_T(x)=\frac1T\int_0^T\mathbf 1_B(\Phi_t x)\,dt
\]

(`residenceFraction`). By Tonelli's theorem and the invariance of `μ`,
`∫ f_T dμ = μ(B)` for every `T > 0` (`integral_residenceFraction`), so for `μ(B) ≤ ε`

\[
\int f_T\,d\mu\le\varepsilon,\qquad \mu\{f_T>\eta\}\le\frac{\varepsilon}{\eta}\quad(\eta>0)
\]

(`integral_residenceFraction_le`, `measureReal_lt_residenceFraction_le`). The core is the
residence time in `[0, ∞]`, `residenceTime`, with `lintegral_residenceTime` and Markov's
inequality `measure_le_residenceTime_le`
([SM11](statistical-mechanics-notes.md#sm11-the-residence-time-lives-in-the-extended-reals)).
Most initial states drawn from `μ` spend most of `[0, T]` in equilibrium when `μ(B)` is small.
The theorem needs neither ergodicity nor mixing, and it proves no relaxation from a small
nonequilibrium macroregion: the identity flow satisfies all its hypotheses.

## E. The conditional approximate H-theorem

[BoltzmannEntropy.lean](../ProjectAinos/StatisticalMechanics/BoltzmannEntropy.lean)

Let `Φ` preserve `λ`, and suppose that all but a fraction `δ < 1` of the macroregion `Γ_m` is
carried into `Γ_{m'}`:

\[
\lambda\bigl(\Gamma_m\cap\Phi^{-1}\Gamma_{m'}\bigr)\ge(1-\delta)\,\lambda(\Gamma_m).
\]

Then `λ(Γ_{m'}) ≥ (1 − δ) λ(Γ_m)` (`measure_le_of_autonomy`), and for `k ≥ 0`, `v₀ > 0`,
`λ(Γ_m) > 0` and `λ(Γ_{m'}) < ∞`,

\[
S_B(m')\ge S_B(m)+k\log(1-\delta)
\]

(`boltzmannEntropy_le_of_autonomy`). The flow enters at one time only
([SM05](statistical-mechanics-notes.md#sm05-the-conditional-h-theorem-is-a-one-step-inclusion)).
This is an if-then statement: the approximate macroscopic autonomy is a hypothesis, to be
proved for each model, and the theorem gives neither strict increase nor a relaxation time.

## F. The Gibbs entropy and its invariance

[GibbsEntropy.lean](../ProjectAinos/StatisticalMechanics/GibbsEntropy.lean)

A distribution with a real density `ρ` with respect to `λ` has the fine-grained Gibbs entropy

\[
S_G(\rho;v_0)=-k\int\rho\log(\rho v_0)\,d\lambda
\]

(`gibbsEntropy k v₀ λ ρ`), with `0 log 0 = 0`; `ρ v₀` is dimensionless. A measure-preserving
measurable equivalence `Φ` of `λ` carries the distribution of `ρ₀` to that of
`ρ_t = ρ₀ ∘ Φ⁻¹` (`map_withDensity_comp_symm`), and

\[
S_G(\rho_0\circ\Phi^{-1};v_0)=S_G(\rho_0;v_0)
\]

(`gibbsEntropy_comp_symm`, and `gibbsEntropy_comp_symm_iterate` along the iterates), with no
integrability hypothesis
([SM12](statistical-mechanics-notes.md#sm12-densities-are-real-and-invariance-needs-no-integrability)).
For a density with `∫ ρ dλ = 1`, the change of reference volume is the constant shift
`S_G(ρ; v₁) = S_G(ρ; v₀) − k log(v₁/v₀)` (`gibbsEntropy_reference`), a normalization and not
entropy production
([SM13](statistical-mechanics-notes.md#sm13-changing-the-reference-volume-is-a-normalization)).
The Gibbs entropy is a functional of a distribution and is constant in time; the Boltzmann
entropy of an individual trajectory is not (§5.5 below).

## Models and counterexamples

[Examples.lean](../ProjectAinos/StatisticalMechanics/Examples.lean) ·
[Oscillator.lean](../ProjectAinos/StatisticalMechanics/Oscillator.lean)

Section 5 of the plan asks for a finite model of every principal notion. The box-occupancy
model of statement C gives the first two. The other three use the counting measure on a
finite set
([SM14](statistical-mechanics-notes.md#sm14-what-liouville-invariance-does-not-give)).

- **Nonergodic model.** The identity flow on `Fin n` satisfies the hypotheses of statement D,
  and the equilibrium region `{0}ᶜ` has measure `1 − 1/n`, but the residence fraction of `0`
  in `{0}` is `1` for every `T` (`Examples.frozen_*`). Dominance of the equilibrium volume does
  not imply relaxation from every initial state.
- **Reversible and recurrent trajectory.** The rotation `x ↦ x + 1` of `Fin 3` preserves the
  counting measure, satisfies `rotation^[3] = id`, and is conjugated to its inverse by the
  reflection `x ↦ −x`, which preserves the macrostate with macroregions `{0}` and `{1, 2}`.
  Loschmidt's reversal `boltzmannEntropyAt_reversal` is proved in general, and gives the step
  of the trajectory of `2` along which the Boltzmann entropy decreases
  (`Examples.boltzmannEntropyAt_rotation_lt`), so it is not monotone
  (`Examples.not_monotone_boltzmannEntropyAt_iterate`).
- **Gibbs versus Boltzmann.** The point mass at `2` transported by the rotation keeps its Gibbs
  entropy `−k log v₀` at every step, while the Boltzmann entropy of the point that carries it
  decreases (`Examples.gibbsEntropy_const_and_boltzmannEntropyAt_lt`).
- **A Hamiltonian instance of A.** For the harmonic oscillator
  `H(q, p) = p²/2m + mω²q²/2`, tied to the free C∞-ring Hamiltonian of the mechanics library
  by `Oscillator.hamiltonian_apply`, the matrix flow conserves `H` (`Oscillator.energy_flow`)
  and preserves the phase area. An energy window with `m > 0`, `ω ≠ 0`, `E ≥ 0` and `Δ > 0` has
  finite positive area, so its microcanonical measure is a probability measure preserved at
  every time and the flow restricted to it satisfies the hypotheses of statement D
  ([SM15](statistical-mechanics-notes.md#sm15-the-harmonic-oscillator-is-a-hamiltonian-instance-of-statement-a)).

## Proof map

| Module | Statements | Imports in the project |
| --- | --- | --- |
| `StatisticalMechanics.Microcanonical` | A | none |
| `StatisticalMechanics.BoltzmannEntropy` | B, E | `Microcanonical` |
| `StatisticalMechanics.BoxOccupancy` | C, §§5.1–5.2 | `BoltzmannEntropy` |
| `StatisticalMechanics.Residence` | D | `Microcanonical` |
| `StatisticalMechanics.GibbsEntropy` | F | none |
| `StatisticalMechanics.Examples` | §§5.3–5.5 | `BoltzmannEntropy`, `GibbsEntropy`, `Residence` |
| `StatisticalMechanics.Oscillator` | A (Hamiltonian instance) | `Residence`, `Mechanics.Oscillations.PhaseVolume` |

The typed pins of every public statement are in `checks/StatisticalMechanicsAPI.lean`,
`checks/StatisticalMechanicsBoxAPI.lean` and `checks/StatisticalMechanicsDynamicsAPI.lean`.
Every proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later milestones are not started:

- **6.1, the rest:** exact energy surfaces and their surface measures, additional conserved
  quantities and composition sectors in the admissible region.
- **6.3, the rest:** equilibrium typicality for interacting systems, for systems with
  additional conserved quantities or disconnected invariant components, and at phase
  coexistence.
- **6.4, the rest:** proofs of approximate macroscopic autonomy for explicit models, kinetic
  equations and strict approach to equilibrium.
- **6.5 (M4):** canonical ensembles, subsystem marginals, weak coupling and equivalence of
  ensembles.
- **6.6 (M5):** the ideal-gas entropy from phase volume, thermodynamic limits, and the
  comparison with the entropy and adiabatic order of Topic 1 on matched composition sectors.

The open questions of §6 of the plan were settled on 2026-12-08: the six defaults recorded in
[SM16](statistical-mechanics-notes.md#sm16-the-open-questions-of-the-plan-and-the-defaults-of-v01)
are accepted, and M4 and M5 are stated under them.
