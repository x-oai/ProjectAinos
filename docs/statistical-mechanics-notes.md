# Classical Statistical Mechanics Formalization Notes

These notes record the mathematical distinctions and modelling decisions made explicit by
the Lean development of Topic 6. Each entry gives the observation, its effect on the public
interface, and the proof status. The plan is
[issue #55](https://github.com/x-oai/ProjectAinos/issues/55); the guide presents the
statements and their proofs. [Guide and ledger](statistical-mechanics.md)

## SM01. Conditioning is defined for every region

**Observation.** The normalized measure `μ_Γ(A) = λ(A ∩ Γ)/λ(Γ)` is Mathlib's conditional
measure `λ[|Γ]`, which is defined for every set: it is the zero measure when `λ(Γ) = 0` or
`λ(Γ) = ∞`, because `(λ Γ)⁻¹ = 0` in the extended reals in the second case.

**Interface decision.** `microcanonical μ Γ` carries no hypothesis. The finite positive volume
`0 < λ(Γ) < ∞` of statement A is a hypothesis of
`isProbabilityMeasure_microcanonical`, not part of the definition. Invariance needs the
preimage equation `Φ⁻¹(Γ) = Γ`, not only `Φ(Γ) ⊆ Γ`; for an energy window it follows from the
pointwise conservation `H ∘ Φ = H`.

**Proof status.** `microcanonical_apply`, `isProbabilityMeasure_microcanonical`,
`microcanonical_compl`, `measurePreserving_microcanonical` and
`measurePreserving_microcanonical_energyWindow` are proved for an arbitrary measurable space.
[Microcanonical.lean](../ProjectAinos/StatisticalMechanics/Microcanonical.lean)

## SM02. Thick energy shells first

**Observation.** The energy window `Γ_{E,Δ} = H⁻¹[E, E + Δ)` needs only a measurable
Hamiltonian, and its invariance needs only the conservation of `H` along the dynamics. An
exact energy surface needs a surface measure, and with it the regularity of `H` near the
surface (a regular value and the coarea formula).

**Interface decision.** The first interface uses thick shells (open question 2 of the plan).
The window is half-open so that windows of a fixed width tile the energy axis.

**Proof status.** Thick shells are proved; exact surface measures are not attempted in v0.1.

## SM03. A macrostate is a measurable map

**Observation.** The two descriptions of open question 1 coincide on the data used here: a
measurable map `M : Ω → 𝓜` to a measurable space with measurable singletons gives the
measurable partition into the fibres `Γ_m = M⁻¹{m}`, and a partition indexed by `𝓜` gives
the map sending a point to the index of its cell. A tolerance (an equilibrium region
`|N_L/N − 1/2| ≤ η`) is a union of fibres, not a fibre.

**Interface decision.** `macroregion M m := M ⁻¹' {m}`, and the Boltzmann entropy
`boltzmannEntropy k v₀ μ M m = k log(μ.real Γ_m / v₀)` keeps the constant `k` and the
reference volume `v₀` explicit. `μ.real` is the real volume, which is `0` for an infinite
volume, and Mathlib's `Real.log 0 = 0`; so the entropy of an empty or infinite macroregion is
`0`, not `−∞`, and every theorem that compares entropies carries the positivity and finiteness
it needs as hypotheses. The entropy of a microstate is `boltzmannEntropyAt k v₀ μ M x`, the
entropy of the macrostate `M x`.

**Proof status.** The definitions and `measurableSet_macroregion` are in
[BoltzmannEntropy.lean](../ProjectAinos/StatisticalMechanics/BoltzmannEntropy.lean).

## SM04. Additivity needs product hypotheses

**Observation.** The macroregion of the joint macrostate `(m₁, m₂)` of two systems with the
macrostate `x ↦ (M₁ x₁, M₂ x₂)` is the product `Γ_{m₁} × Γ_{m₂}`, for any measures. Its volume
is the product of the volumes only for the product measure, and the logarithm then adds only
when the reference volume factorizes as `v₀ = v₀₁ v₀₂` and both volumes are positive.

**Interface decision.** `boltzmannEntropy_prod` states all four hypotheses: the product
measure (with an s-finite second factor), the product macrostate, `v₀ = v₀₁ v₀₂`, and
positive volumes. No additivity is stated for interacting systems or for a macrostate of the
combined system that is not a product.

**Proof status.** `macroregion_prod` and `boltzmannEntropy_prod` are proved.

## SM05. The conditional H-theorem is a one-step inclusion

**Observation.** Statement E uses the flow only at the time `t` of the comparison, and only
through the equation `λ(Φ⁻¹ Γ_{m'}) = λ(Γ_{m'})`. The inclusion
`Γ_m ∩ Φ⁻¹ Γ_{m'} ⊆ Φ⁻¹ Γ_{m'}` then gives `λ(Γ_{m'}) ≥ (1 − δ) λ(Γ_m)`. The logarithm of the
real volumes needs `δ < 1`, `λ(Γ_m) > 0` and `λ(Γ_{m'}) < ∞`.

**Interface decision.** `boltzmannEntropy_le_of_autonomy` takes one measure-preserving map
`Φ`, so it applies at each time of a flow, and the approximate autonomy
`(1 − δ) λ(Γ_m) ≤ λ(Γ_m ∩ Φ⁻¹ Γ_{m'})` is its hypothesis. It is an if-then statement and
proves neither strict increase nor a relaxation time.

**Proof status.** `measure_le_of_autonomy` and `boltzmannEntropy_le_of_autonomy` are proved.

## SM06. Independence is part of the box measure

**Observation.** Hoeffding's inequality in Mathlib needs independent bounded variables. The
uniform measure on the `2^N` occupation patterns makes the occupations independent, but that
is a theorem about the uniform measure; the product of the one-particle measures has it by
construction (`iIndepFun_pi`).

**Interface decision.** `boxMeasure N` is the product `Measure.pi` of the uniform measures on
`Bool`, so the two hypotheses of statement C, independence and equal volumes, are visible in
the definition. `boxMeasure_eq_uniformOn` and `boxMeasure_eq_microcanonical` identify it with
the uniform measure and with the microcanonical measure of the counting measure, so any
statement about one is a rewrite away from the other. Nothing is claimed for interacting
gases, for which neither hypothesis holds.

**Proof status.** The exact law `Pr(N_L = n) = 2^{-N} C(N, n)`, the bound
`Pr(|N_L/N − 1/2| ≥ η) ≤ 2 exp(−2Nη²)` and equilibrium dominance are proved for every `N` and
every `η ≥ 0`. For `N = 0` the bound is `2 ≥ 1`; for `η < 0` the event is the whole space
and the bound fails, so `η ≥ 0` is needed. The `≥ η` form implies the `> η` form of the plan.
[BoxOccupancy.lean](../ProjectAinos/StatisticalMechanics/BoxOccupancy.lean)

## SM07. An unattainable macrostate has entropy zero

**Observation.** By SM03 the Boltzmann entropy of an empty macroregion is `k log(0/v₀) = 0`.
In the box model the macrostate `n > N` is empty, and `0` exceeds the entropy
`k log(2^{-N} C(N, ⌊N/2⌋)/v₀)` of the balanced macrostate whenever `v₀` is larger than the
volume of the balanced macroregion.

**Interface decision.** `boltzmannEntropy_leftCount_le_half` (the balanced macrostate has the
largest entropy) carries `n ≤ N`, and the product model discharges the positivity hypotheses
of `boltzmannEntropy_prod` exactly on the attainable macrostates `n₁ ≤ N₁`, `n₂ ≤ N₂`.

**Proof status.** Proved, with `Nat.choose_le_middle`.

## SM08. Additivity fails for the total occupation of two boxes

**Observation.** For two independent boxes the total left count `N_L = N_{L,1} + N_{L,2}` is a
macrostate of the combined system that is not a product. Its macroregion is the disjoint
union of the product macroregions of the splits `n = n₁ + n₂`, so its volume is a sum, and by
Vandermonde's identity it is `2^{-(N₁+N₂)} C(N₁ + N₂, n)`.

**Interface decision.** The theorem `boltzmannEntropy_add_lt_totalLeftCount` records the
failure: the entropy of the total exceeds `S_B(n₁) + S_B(n₂)` strictly as soon as `n` has a
second attainable split. The check file instantiates it with one particle in each box. This
is the concrete form of the plan's warning against additivity for a conditioned or
non-product macrostate (SM04).

**Proof status.** `measureReal_macroregion_prod`, `measureReal_macroregion_totalLeftCount` and
`boltzmannEntropy_add_lt_totalLeftCount` are proved.

## SM09. Positions enter only through the equal-volume hypothesis

**Observation.** Coarse-graining a position to the half of the box it lies in is the map
`Set.boolIndicator L`. For a probability measure `ν` of one position with `ν(L) = 1/2` its
image is the uniform measure on `Bool`, and the image of the product of `N` copies of `ν` is
`boxMeasure N` (`Measure.pi_map_pi`).

**Interface decision.** The position version is stated for any measurable space of one
position, any probability measure `ν` and any measurable left part `L` with `ν(L) = 1/2`.
The unit box `[0,1]^N` with the left half `x < 1/2` and the normalized Lebesgue volume, the
foundation's `microcanonical volume (unitBox N)`, is the instance. A split into unequal
volumes would need the Bernoulli(`p`) law and is not treated.

**Proof status.** `map_occupation`, `pi_macroregion_occupation`,
`measureReal_deviation_occupation_le`, `boltzmannEntropy_occupation`,
`microcanonical_unitBox_macroregion` and `microcanonical_unitBox_deviation_le` are proved.

## SM10. A measure-preserving flow needs no group law for residence

**Observation.** Statement D uses the flow only through the joint measurability of
`(t, x) ↦ Φ t x`, for Tonelli's theorem, and the invariance of `μ` under each `Φ t`. The group
law `Φ (s + t) = Φ s ∘ Φ t` plays no role, and Mathlib's `Flow` is topological and includes it.

**Interface decision.** `IsMeasurePreservingFlow Φ μ` has the two fields and nothing else. Its
proved instances are the identity flow, the harmonic-oscillator flow, and the restriction of a
flow to an invariant region or an energy window with a conserved Hamiltonian.

**Proof status.** `isMeasurePreservingFlow_id`, `isMeasurePreservingFlow_microcanonical`,
`isMeasurePreservingFlow_microcanonical_energyWindow` and
`Oscillator.isMeasurePreservingFlow_flow` are proved.
[Residence.lean](../ProjectAinos/StatisticalMechanics/Residence.lean)

## SM11. The residence time lives in the extended reals

**Observation.** Tonelli's theorem and Markov's inequality hold for the residence time
`∫_0^T 1_B(Φ t x) dt` as a lower Lebesgue integral with values in `[0, ∞]`, for an s-finite
measure and without integrability hypotheses. The real fraction
`f_T(x) = T⁻¹ ∫_0^T 1_B(Φ t x) dt` of the plan is a Bochner integral, which is `0` for a
non-measurable integrand.

**Interface decision.** The core is `residenceTime` with `lintegral_residenceTime`,
`∫ (∫_0^T 1_B(Φ t x) dt) dμ = T μ(B)`, and `measure_le_residenceTime_le`. The fraction
`residenceFraction` follows the plan literally and is tied to the core by
`residenceFraction_eq_toReal`, which uses the joint measurability. The real Markov bound
`measureReal_lt_residenceFraction_le` needs a finite measure for the integrability of `f_T`.

**Proof status.** Statement D is proved for every `T > 0`: `∫ f_T dμ = μ(B)`, hence
`∫ f_T dμ ≤ ε` and `μ{f_T > η} ≤ ε/η` for `η > 0` when `μ(B) ≤ ε`. It needs neither ergodicity
nor mixing, and it says nothing about initial states conditioned to lie in `B` (SM14).

## SM12. Densities are real and invariance needs no integrability

**Observation.** The invariance of the fine-grained Gibbs entropy is the change of variables
`∫ g(ρ₀(Φ⁻¹ x)) dλ(x) = ∫ g(ρ₀(y)) dλ(y)` for a measure-preserving measurable equivalence `Φ`,
with `g(r) = r log(r v₀)`. It holds for every function `g`, integrable or not, because the
Bochner integrals on both sides are transported together.

**Interface decision.** `gibbsEntropy k v₀ λ ρ = −k ∫ ρ log(ρ v₀) dλ` takes a real density
`ρ`, with the distribution `λ.withDensity (ofReal ∘ ρ)`; `Real.log 0 = 0` gives `0 log 0 = 0`.
`map_withDensity_comp_symm` proves that `ρ₀ ∘ Φ⁻¹` is the density of the transported
distribution, so the invariance `gibbsEntropy_comp_symm` is about the evolved distribution and
not only about a rearranged function. For a flow it applies at each time `t` at which `Φ t` is
a measurable equivalence. A non-integrable entropy is the junk value `0` on both sides; a
theorem that needs a finite entropy carries the integrability.

**Proof status.** `map_withDensity_comp_symm`, `gibbsEntropy_comp_symm` and
`gibbsEntropy_comp_symm_iterate` are proved.
[GibbsEntropy.lean](../ProjectAinos/StatisticalMechanics/GibbsEntropy.lean)

## SM13. Changing the reference volume is a normalization

**Observation.** For a density with `∫ ρ dλ = 1`,
`S_G(ρ; v₁) = S_G(ρ; v₀) − k log(v₁/v₀)`. The proof needs only `v₀, v₁ ≠ 0`, `∫ ρ dλ = 1`
and the integrability of `ρ log(ρ v₀)`: the integrability of `ρ` follows from `∫ ρ dλ ≠ 0`,
and the pointwise identity `ρ log(ρ v₁) = ρ log(ρ v₀) + ρ log(v₁/v₀)` holds for every real
`ρ`, so `ρ ≥ 0` is not needed.

**Interface decision.** `gibbsEntropy_reference` states these weaker hypotheses. The shift is
the same for every density and every time, so it is not entropy production.

**Proof status.** Proved.

## SM14. What Liouville invariance does not give

**Observation.** Three finite models with the counting measure separate the plan's notions.
The identity flow on `Fin n` satisfies every hypothesis of statement D, and the equilibrium
region `{0}ᶜ` has measure `1 − 1/n`, but the state `0` stays out of equilibrium forever. The
rotation `x ↦ x + 1` of `Fin 3`, with the macroregions `{0}` and `{1, 2}`, preserves the
volume, returns after three steps and is conjugated to its inverse by the reflection
`x ↦ −x`, which preserves the macrostate; the Boltzmann entropy of the trajectory of `2`
decreases at the first step. The point mass at `2`, transported by the rotation, keeps its
Gibbs entropy while the Boltzmann entropy of the point that carries it decreases.

**Interface decision.** Loschmidt's argument is a general theorem,
`boltzmannEntropyAt_reversal`: a time reversal `R` that preserves the macrostate and satisfies
`Φ (R (Φ x)) = R x` turns every step of increasing Boltzmann entropy into a step of decreasing
entropy. The decrease in the rotation model is derived from it. Recurrence there is exact,
`rotation^[3] = id`, so no recurrence theorem is needed.

**Proof status.** `Examples.frozen_*`, `Examples.boltzmannEntropyAt_rotation_lt`,
`Examples.not_monotone_boltzmannEntropyAt_iterate` and
`Examples.gibbsEntropy_const_and_boltzmannEntropyAt_lt` are proved.
[Examples.lean](../ProjectAinos/StatisticalMechanics/Examples.lean)

## SM15. The harmonic oscillator is a Hamiltonian instance of statement A

**Observation.** The project's oscillator flow preserves the Lebesgue measure of the phase
plane (`Mechanics.Oscillator.measurePreserving_flowMatrix`), but its energy conservation was
not stated for the matrix flow. The energy window of `H(q, p) = p²/2m + mω²q²/2` has finite
area when `m > 0` and `ω ≠ 0`, and positive area when `m > 0`, `E ≥ 0` and `Δ > 0`, since it
contains the nonempty open set `H⁻¹(E, E + Δ)`.

**Interface decision.** `Oscillator.energy` is tied to the free C∞-ring Hamiltonian
`Mechanics.Oscillator.hamiltonian` by `hamiltonian_apply`, and `energy_flow` proves the
conservation. The oscillator is itself nonergodic on a thick window: the set `{H < E₁}` is
invariant. A Hamiltonian version of the nonergodic model of SM14 would compute its
microcanonical share by the scaling of the area; it is not done.

**Proof status.** `Oscillator.isProbabilityMeasure_microcanonical_energyWindow`,
`Oscillator.measurePreserving_microcanonical_energyWindow_flow` and
`Oscillator.isMeasurePreservingFlow_microcanonical_energyWindow_flow` are proved; the check
file applies the bound of statement D to the oscillator ensemble.
[Oscillator.lean](../ProjectAinos/StatisticalMechanics/Oscillator.lean)

## SM16. The open questions of the plan and the defaults of v0.1

**Observation.** Section 6 of the plan leaves six questions open. v0.1 had to take a position
on each to state anything; the positions below were proposed as defaults, to be confirmed or
replaced. On 2026-12-08 the owner of the plan accepted all six. They are now the readings
under which the later milestones M4 and M5 are stated.

**Interface decision.**

1. *Macroscopic ontology.* A macrostate is a measurable map `M : Ω → 𝓜`, equivalent to a
   measurable partition (SM03). A tolerance is a union of macroregions, as the equilibrium
   region of the box model. Fuzzy macroregions and phase coexistence are deferred.
2. *Energy conditioning.* Thick half-open windows first (SM02). Exact energy surfaces are
   added when the canonical ensemble or ensemble equivalence needs them, with a regular-value
   hypothesis on `H`.
3. *Additional conservation laws.* The admissible region is the intersection of windows of
   all the conserved quantities that are fixed, and invariance follows from
   `measurePreserving_microcanonical` with each of them conserved. Equilibrium is defined
   relative to that region, not built into the definition. Integrable systems, such as the
   oscillator (SM15), serve as nonergodic examples.
4. *Dynamical scope.* v0.1 proves no approximate macroscopic autonomy for a nontrivial model;
   statement E keeps it as a hypothesis. The first candidate is the Kac ring, a finite model
   in which autonomy can be proved for most configurations; kinetic limits come after it.
5. *Thermodynamic correspondence.* The interface is a map from the equilibrium macrostates of
   a matched composition sector to the states of Topic 1, with
   `S_th = a S_stat + ℓ(q(X))`, `a > 0` and `ℓ` linear on the conserved quantities. The first
   instance is the ideal gas, whose entropy from phase volume per particle is to be compared
   with the operational ideal gas of Topic 1 in the limit of many particles.
6. *Priority of Gibbsian methods.* The first canonical result is the marginal of the
   microcanonical measure of a large product system on a small subsystem (M4). Large
   deviations and ensemble equivalence for interacting systems come later.

**Proof status.** Decisions only, accepted on 2026-12-08; nothing beyond v0.1 is proved.
