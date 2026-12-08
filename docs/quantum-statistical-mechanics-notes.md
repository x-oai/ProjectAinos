# Quantum Statistical Mechanics Formalization Notes

These notes record the mathematical distinctions and modelling decisions made explicit by
the Lean development of Topic 9. Each entry gives the observation, its effect on the public
interface, and the proof status. The plan is
[issue #201](https://github.com/x-oai/ProjectAinos/issues/201); the guide presents the
statements and their proofs. [Guide and ledger](quantum-statistical-mechanics.md)

## QSM01. Functions of a Hermitian matrix through one eigenbasis

**Observation.** The ensembles are functions of `H`: the indicator of a window and the Boltzmann
factor. In an eigenbasis `U` of `H` every function is the matrix `U diag(f(eᵢ)) U*`, and all the
algebra reduces to diagonal matrices. Mathlib's `IsHermitian.cfc` is this construction for
real-valued functions; the proofs here also need complex values, for the phases `e^{-ixt/ħ}` of
the evolution, and the comparison with the spectral sums `∑ₓ f(x) P_x` of Topic 7, which are
indexed by the distinct eigenvalues. That comparison shows that the matrix does not depend on the
eigenbasis, and Topic 7's spectral formula for the exponential identifies the Gibbs state with
`e^{-βH}/tr e^{-βH}`.

**Interface decision.** `spectralFunction hH f` takes `f : ℝ → ℂ` and is defined with Mathlib's
eigenbasis of `hH`. The shell projection, the microcanonical state and the Gibbs state are
spectral functions, and `gibbs_eq` states the Gibbs state with the matrix exponential. A
spectral function is a density matrix when its values are nonnegative reals that sum to one over
the eigenvalues, and every spectral function is stationary.

**Proof status.** `spectralFunction_eq_sum`, `exp_smul_eq_spectralFunction`, `gibbs_eq`,
`isDensity_microcanonical`, `isDensity_gibbs`, `schrodinger_microcanonical` and
`schrodinger_gibbs` are proved.
[Ensembles.lean](../ProjectAinos/QuantumStatisticalMechanics/Ensembles.lean)

## QSM02. The uniform law of a shell through a fixed eigenbasis

**Observation.** The plan asks for the unitarily invariant measure on the unit sphere of the
shell. The mean projector needs only the second moments of that measure, and they follow from
its invariance under the coordinate reflections and transpositions of `ℝ^{2D}`. These are linear
isometries, and Mathlib's surface measure `toSphere` of a finite-dimensional real inner product
space is invariant under every linear isometry, by the cone construction of
`SmoothGeometry.Euclidean.SphereIntegral`. The unit vectors of the shell are then parametrized
by one isometry `V : ℂ^D → ℂⁿ` built from Mathlib's eigenbasis of `H`. The unitary invariance of
the resulting law on the shell, and its independence of the eigenbasis, follow from the same
isometry invariance, since a unitary of `ℂ^D` is a real isometry of `ℝ^{2D}`; they are not used
and not stated.

**Interface decision.** `shellLaw hH I` is a measure on `n → ℂ`: the image of the normalized
surface measure of the unit sphere of `EuclideanSpace ℝ (ShellIndex hH I × Fin 2)` under
`ψ = V φ`, where the coordinates `(k, 0)` and `(k, 1)` are the real and imaginary parts of `φ_k`.
The shared module `SphereInvariance` provides `uniformSphere`, its isometry invariance and the
second moments `∫ xₐ x_b = δ_{ab}/d`, with no physics import.

**Proof status.** `integral_uniformSphere_comp_linearIsometryEquiv`, `integral_coord_mul_coord`,
`integral_shellLaw_mul_star` and `isProbabilityMeasure_shellLaw` are proved.
[Typicality.lean](../ProjectAinos/QuantumStatisticalMechanics/Typicality.lean) ·
[SphereInvariance.lean](../ProjectAinos/SmoothGeometry/Euclidean/SphereInvariance.lean)

## QSM03. Typicality is Markov's inequality for any positive observable

**Observation.** The plan states the bound for an effect `0 ≤ Q_neq ≤ 1`. Markov's inequality
uses only `⟨ψ, Qψ⟩ ≥ 0`, so the upper bound `Q ≤ 1` is not needed, and the mean
`E[⟨ψ, Qψ⟩] = tr(ρ_mc Q)` holds for every matrix `Q`. The plan separates the bound on the
microcanonical weight `tr(ρ_mc Q_neq) ≤ ε` from typicality, and the theorem takes it as a
hypothesis; row 9C discharges it for the block count of independent spins.

**Interface decision.** `shellLaw_real_lt_le` takes `Q.PosSemidef`, `δ > 0` and
`born (microcanonical hH I) Q ≤ ε`, and bounds `(shellLaw hH I).real {ψ | δ < ⟨ψ, Qψ⟩.re}` by
`ε/δ`. The model instance is `Spins.shellLaw_real_deviation_le`.

**Proof status.** `integral_shellVector_quadratic`, `shellLaw_real_lt_le` and
`Spins.shellLaw_real_deviation_le` are proved.
[Typicality.lean](../ProjectAinos/QuantumStatisticalMechanics/Typicality.lean)

## QSM04. The block is a factor, and the bound is uniform in the environment

**Observation.** "The excitation count measured on `k` specified sites" is invariant under a
relabeling of the sites, so the block can be the first factor of the configuration space
`(Fin k → Bool) × (Fin M → Bool)`. The block observables are then `g(K) ⊗ 1`, and the partial
trace of Topic 7 over the environment gives the block marginal of 9E directly. The count of
configurations with `j` excitations is the count `card_leftCount_eq` of Topic 6, and the moments
of the hypergeometric law are Vandermonde's identity and its first two derivatives in the form
`∑ j C(k, j) C(M, m − j) = k C(N − 1, m − 1)`. The variance `kmM(N − m)/(N²(N − 1))` is at most
`k/4` whatever the environment, so Chebyshev's inequality gives a finite-size bound `k/(4a²)`
that does not degrade as `M` grows.

**Interface decision.** `Spins.Config k M` is the product, `Spins.hamiltonian k M Δ` is diagonal
with a common gap `Δ ≠ 0` of either sign, and the sector is the shell `{Δ m}`. The concentration
is stated for the indicator of the deviation `|K − km/N| ≥ a`, with `1 ≤ k` and `2 ≤ k + M`.

**Proof status.** `Spins.born_sectorState_blockCount`, `Spins.born_sectorState_sq`,
`Spins.blockVariance_le` and `Spins.born_sectorState_deviation_le_div` are proved.
[Spins.lean](../ProjectAinos/QuantumStatisticalMechanics/Spins.lean)

## QSM05. Time averages entrywise, with the oscillations as a shared layer

**Observation.** The plan's infinite-time average of a matrix-valued function needs no Bochner
integral of matrices: the Cesàro average `T⁻¹ ∫₀ᵀ` of each entry suffices, and the limit
`T → ∞` is the limit in the product topology. The state at time `t` is a finite sum of
oscillations `e^{i(y − x)t/ħ} P_x ρ P_y`, and the average of `e^{iωt}` has the integral bound
`2/|ω|`. The degenerate eigenspaces are those of the distinct eigenvalues, so `P_x ρ P_x` keeps
every coherence inside a degenerate eigenspace. A configuration state of the spins of 9C is an
eigenstate of the Hamiltonian, so it is a stationary state whose block count can sit far from the
microcanonical mean forever.

**Interface decision.** `SpecialFunctions.TimeAverage` defines `cesaroAverage` for functions
`ℝ → ℂ` and proves `tendsto_cesaroAverage_exp`, with no physics import. `timeAverage` applies it
to each entry, and `dephase hH ρ` sums over the distinct eigenvalues `spectrumSet hH` of Topic 7.
The degeneracy test is the three-level example `threeLevelEnergy` with the uniform pure state; the
nonequilibrium test is `Spins.basisState` of a configuration with the block fully excited.

**Proof status.** `tendsto_cesaroAverage_exp`, `tendsto_timeAverage_schrodinger`,
`dephase_uniformState_coherence`, `dephase_uniformState_decoherence`, `Spins.dephase_basisState`
and `Spins.born_schrodinger_basisState` are proved.
[Equilibration.lean](../ProjectAinos/QuantumStatisticalMechanics/Equilibration.lean) ·
[TimeAverage.lean](../ProjectAinos/SpecialFunctions/TimeAverage.lean)

## QSM06. The Gibbs limit holds for every density, negative temperatures included

**Observation.** The marginal weight `C(M, m − j)/C(k + M, m)` is a ratio of descending
factorials, `(m)_j (M + k − m)_{k−j} / (M + k)_k`, so its limit along `m(M)/M → ν` needs only
`(M − i)/M → 1` for finitely many `i`; no Stirling estimate enters. The limit is
`ν^j (1 − ν)^{k−j}` for every `ν ∈ (0, 1)`. It is the Gibbs state of the block at
`β = log((1 − ν)/ν)/Δ`, which is positive for `ν < 1/2`, zero at `ν = 1/2` and negative above,
for `Δ > 0`. The plan asks for the match "when its inverse temperature is in the chosen range";
because the Gibbs state of 9A is defined for every real `β`, the match holds on the whole range.
The limit is taken along the environment size `M` with the block fixed; the total size is
`N = k + M`, so `m/M → ν` and `m/N → ν` are the same condition.

**Interface decision.** `Spins.tendsto_partialTraceRight_sectorState` takes a sequence
`m : ℕ → ℕ` with `m(M)/M → ν`, and `Spins.tendsto_partialTraceRight_sectorState_gibbs` names the
inverse temperature `Spins.blockInverseTemperature Δ ν`. `Spins.blockInverseTemperature_pos_iff`
records when it is positive.

**Proof status.** `Spins.partialTraceRight_sectorState`, `Spins.tendsto_choose_div_choose`,
`Spins.gibbs_blockHamiltonian_eq` and both limit theorems are proved.
[BlockMarginal.lean](../ProjectAinos/QuantumStatisticalMechanics/BlockMarginal.lean)

## QSM07. The defaults of v0.1

**Observation.** The plan leaves several choices of interface open. Version 0.1 adopts the
following defaults.

1. Boltzmann's constant is one and `β` is an inverse energy; the Gibbs state is defined for
   every real `β`.
2. An energy shell is the spectral projection of `H` for an arbitrary set `I ⊆ ℝ` of
   eigenvalues, not only an interval; the microcanonical state needs `D ≠ 0`.
3. The uniform law of a shell is the image of the normalized surface measure of the unit sphere
   of `ℝ^{2D}` under a fixed orthonormal eigenbasis of the shell; its unitary invariance is later.
4. Typicality is stated for every positive observable, effects included, through Markov's
   inequality; the bound on the microcanonical weight is a separate model theorem.
5. The specified sites are the first factor of the product of the block and the environment, and
   the common gap is any `Δ ≠ 0`.
6. Time averages are entrywise Cesàro averages `T⁻¹ ∫₀ᵀ` with `T → ∞`, for `ħ ≠ 0`.
7. The thermodynamic limit of the block marginals is taken along the environment size with the
   block fixed and `m(M)/M → ν ∈ (0, 1)`, and the Gibbs match covers every such `ν`, with the
   sign of `β` determined by `ν` and `Δ`.
8. The ideal Bose and Fermi gases remain the follow-up milestone of the plan.

**Interface decision.** The library implements these defaults.

**Proof status.** The user accepted all eight defaults on 2026-12-08, together with those of the
other quantum topics of v0.1.
