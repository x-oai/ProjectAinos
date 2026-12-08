# Quantum Statistical Mechanics: Guide, Proof Map and v0.1 Ledger

Topic 9 follows the provisional plan of
[issue #201](https://github.com/x-oai/ProjectAinos/issues/201), after Tasaki's equilibrium
typicality program. Version 0.1 works with finite isolated quantum systems and their energy
shells. It proves the microcanonical and Gibbs states stationary density matrices, the mean
projector and the typicality bound of a uniformly distributed unit vector of a shell, the
hypergeometric law of a block of noninteracting two-level sites with its finite-size
concentration, the infinite-time average of a state as its dephasing, and the convergence of the
block marginals to a product Gibbs state. The library is
`ProjectAinos/QuantumStatisticalMechanics/`, on the finite quantum layer
`QuantumMechanics/Finite/` of Topic 7. Two shared modules carry the analysis: the uniform measure
on a Euclidean sphere with its isometry invariance and second moments, and the Cesàro averages of
oscillations. It builds in the mechanics subject of the CI.
[Formalization notes](quantum-statistical-mechanics-notes.md)

## Ledger

The ledger gives one status to each initial proof target of the plan, with the vocabulary of
the [mechanics ledger](cinfty-mechanics.md#ledger): *proved* (Lean, no `sorry`, axioms
audited), *proved modulo interface*, *hypothesis*, *evidence* or *informal*. A status is only
promoted. A row is closed when it is *proved*, or when its remark names the proved part and
gives the reason why the rest is not proved. Row 9A is item 9.1 of the plan; rows 9B–9E are its
four initial proof targets.

| Item | Target | Status | Lean declarations, and the scope |
|:---|:---|:---|:---|
| 9A | Microcanonical and Gibbs states are positive, normalized and stationary | proved | `spectralFunction`, `shellProjection`, `shellDim`, `isProjection_shellProjection`, `trace_shellProjection`, `microcanonical`, `isDensity_microcanonical`, `schrodinger_microcanonical`, `partitionFunction`, `gibbs`, `gibbs_eq`, `isDensity_gibbs`, `schrodinger_gibbs`. Scope: a Hermitian matrix on any finite index type, any energy window `I ⊆ ℝ` with `D ≠ 0`, any real `β` in inverse units of energy with `k_B = 1` |
| 9B | Mean projector and typicality bound of a uniform unit vector of the shell | proved | `uniformSphere`, `integral_coord_mul_coord`, `shellIsometry`, `shellVector`, `shellLaw`, `isProbabilityMeasure_shellLaw`, `integral_shellLaw_mul_star`, `integral_shellVector_quadratic`, `shellLaw_real_lt_le`. Scope: the uniform law is the image of the normalized surface measure of the unit sphere of `ℝ^{2D}` under a fixed orthonormal eigenbasis of the shell; the bound holds for every `Q ≥ 0`, effects included |
| 9C | Hypergeometric law of the block count and finite-size concentration | proved | `Spins.hamiltonian`, `Spins.shellDim_sector`, `Spins.blockObservable_eq_kronecker`, `Spins.born_sectorState_blockCount`, `Spins.born_sectorState_mean`, `Spins.born_sectorState_sq`, `Spins.born_sectorState_deviation_le`, `Spins.blockVariance_le`, `Spins.born_sectorState_deviation_le_div`, `Spins.shellLaw_real_deviation_le`. Scope: a block of `k` sites and an environment of `M` sites with a common gap `Δ ≠ 0`, the `m`-excitation sector, `1 ≤ k` and `2 ≤ k + M` for the bounds |
| 9D | The infinite-time average is the dephased state; degeneracy and nonequilibrium tests | proved | `cesaroAverage`, `tendsto_cesaroAverage_exp`, `timeAverage`, `dephase`, `isDensity_dephase`, `tendsto_timeAverage_schrodinger`, `dephase_uniformState_coherence`, `dephase_uniformState_decoherence`, `Spins.dephase_basisState`, `Spins.born_schrodinger_basisState`, `Spins.exists_config_block_excited`. Scope: every state of a finite system, every `ħ ≠ 0`, the Cesàro average `T⁻¹ ∫₀ᵀ` entrywise as `T → ∞` |
| 9E | Block marginals converge, and the limit is a product Gibbs state | proved | `Spins.partialTraceRight_sectorState`, `Spins.tendsto_choose_div_choose`, `Spins.productState`, `Spins.isDensity_productState`, `Spins.tendsto_partialTraceRight_sectorState`, `Spins.gibbs_blockHamiltonian_eq`, `Spins.blockInverseTemperature`, `Spins.blockInverseTemperature_pos_iff`, `Spins.tendsto_partialTraceRight_sectorState_gibbs`. Scope: a fixed block of `k` sites, the environment size `M → ∞` with `m(M)/M → ν ∈ (0, 1)`; the Gibbs match holds for every such `ν`, with `β > 0` exactly when `ν < 1/2` for `Δ > 0` |

Count: 5 proved, 0 proved modulo interface, 0 informal.

Closed with a stated remainder: none.

The unitary invariance of the shell law, canonical typicality beyond independent spins,
interacting spin systems, entropy and the ideal Bose and Fermi gases are later milestones.
[Beyond v0.1](#beyond-v01)

## 9A. Ensembles

A function of a Hermitian matrix `H` is computed in an eigenbasis `U`:
`spectralFunction hH f = U diag(f(eᵢ)) U*`. It is the spectral sum `∑ₓ f(x) P_x` of the
spectral projections of Topic 7 (`spectralFunction_eq_sum`), so it does not depend on the choice
of `U`, and it is multiplicative and commutes with `H` (`spectralFunction_mul`,
`spectralFunction_commute`). Its trace is `∑ᵢ f(eᵢ)`, and the exponential of Topic 7 is one of
these functions (`exp_smul_eq_spectralFunction`). A function with nonnegative real values that
sum to one is a density matrix (`isDensity_spectralFunction`), and every function of `H` is
stationary under the evolution that `H` generates (`schrodinger_spectralFunction`).

The shell projection is the function `1_I` of `H` for an energy window `I ⊆ ℝ`. It is a
Hermitian projection whose trace is the number `D = shellDim hH I` of eigenvalues in `I`, counted
with multiplicity (`isProjection_shellProjection`, `trace_shellProjection`). The microcanonical
state is `ρ_mc = P_I / D` (`microcanonical`); it is a density matrix when `D ≠ 0`
(`isDensity_microcanonical`) and is stationary (`schrodinger_microcanonical`).

The partition function is `Z(β) = ∑ᵢ e^{-βeᵢ} > 0`, the trace of `e^{-βH}`
(`trace_exp_eq_partitionFunction`). The Gibbs state is the function `e^{-βx}/Z(β)` of `H`, and it
equals `(tr e^{-βH})⁻¹ e^{-βH}` with the matrix exponential of Mathlib (`gibbs_eq`). Here `β` is
an inverse energy, Boltzmann's constant being one, and every real `β` is allowed. On a nonempty
index type it is a density matrix (`isDensity_gibbs`), and it is stationary (`schrodinger_gibbs`).

## 9B. Typical pure states of a shell

The eigenvectors with eigenvalue in `I` are the columns of an isometry `V : ℂ^D → ℂⁿ`
(`shellIsometry`) with `V V* = P_I` and `V* V = 1`. A unit vector of the shell is `ψ = V φ` with
`φ` a unit vector of `ℂ^D`, and the real and imaginary parts of `φ` form a unit vector of
`ℝ^{2D}`, indexed by `D × Fin 2` (`complexify`, `shellVector`). The shell law `shellLaw hH I` is
the image under this map of the normalized surface measure of the unit sphere, which is a
probability measure when `D ≠ 0` (`isProbabilityMeasure_shellLaw`), and it is carried by the unit
vectors of the shell (`ae_shellLaw`).

The shared module `SmoothGeometry.Euclidean.SphereInvariance` proves that the surface measure of
the sphere in a finite-dimensional real inner product space is invariant under every linear
isometry (`integral_uniformSphere_comp_linearIsometryEquiv`). A coordinate reflection then makes
the mixed second moments vanish, and a transposition of coordinates makes the diagonal ones equal,
so `∫ xₐ x_b = δ_{ab}/d` in dimension `d` (`integral_coord_mul_coord`). In complex coordinates
this is `∫ φ_k φ̄_l = δ_{kl}/D` (`integral_complexify_mul_star`), and pushing through `V` gives the
mean projector

`∫ ψᵢ ψ̄ⱼ d shellLaw = (P_I / D)ᵢⱼ` (`integral_shellLaw_mul_star`),

so `E[⟨ψ, Qψ⟩] = tr(ρ_mc Q)` for every matrix `Q` (`integral_shellVector_quadratic`). For
`Q ≥ 0` the quantity `⟨ψ, Qψ⟩` is nonnegative, and Markov's inequality gives typicality: if
`tr(ρ_mc Q) ≤ ε` and `δ > 0`, then `Pr(⟨ψ, Qψ⟩ > δ) ≤ ε/δ` (`shellLaw_real_lt_le`). The
statement does not need `Q ≤ 1`, so it holds for every effect `Q_neq` of the plan. The bound on
the microcanonical weight `tr(ρ_mc Q_neq)` is a theorem about a model, and row 9C proves one.

## 9C. Noninteracting two-level sites

The configurations of `k + M` two-level sites are the pairs `(s, r)` of a block configuration
`s : Fin k → Bool` and an environment configuration `r : Fin M → Bool` (`Spins.Config`). With a
common gap `Δ ≠ 0` the Hamiltonian is `Δ` times the number of excitations, diagonal in the
configuration basis (`Spins.hamiltonian`). The shell `{Δ m}` is the `m`-excitation sector, of
dimension `C(k + M, m)` (`Spins.shellDim_sector`), and its microcanonical state is uniform on the
configurations of the sector (`Spins.sectorState_eq`). The counting of configurations with a given
number of excitations reuses `BoxOccupancy.card_leftCount_eq` of Topic 6.

A block observable `g(K)` is a function of the number `K` of excitations of the block. It acts on
the block alone, as `g(K) ⊗ 1` (`Spins.blockObservable_eq_kronecker`), and it is positive when
`g ≥ 0`. Measured in the sector state, `K` has the hypergeometric law
`Pr(K = j) = C(k, j) C(M, m − j) / C(k + M, m)` (`Spins.born_sectorState_blockCount`). Its mean is
`km/N` and its variance is `kmM(N − m)/(N²(N − 1))` with `N = k + M`
(`Spins.born_sectorState_mean`, `Spins.born_sectorState_sq`); the proofs are Vandermonde's
identity and its two derivatives.

Chebyshev's inequality bounds the weight of the deviation `|K − km/N| ≥ a` by the variance over
`a²` (`Spins.born_sectorState_deviation_le`). The variance is at most `k/4` for every `M` and `m`
(`Spins.blockVariance_le`), so the bound `k/(4a²)` holds uniformly in the size of the environment
(`Spins.born_sectorState_deviation_le_div`). For the relative deviation `a = ηk` it is
`1/(4kη²)`, which is small for a large block. With 9B, a uniformly distributed unit vector of the
sector gives weight more than `δ` to this deviation with probability at most `k/(4a²δ)`
(`Spins.shellLaw_real_deviation_le`).

## 9D. Time averages and dephasing

The state at time `t` is the double spectral sum `ρ(t) = ∑ₓ ∑_y e^{i(y − x)t/ħ} P_x ρ P_y`
(`schrodinger_eq_sum`). The shared module `SpecialFunctions.TimeAverage` defines the Cesàro
average `T⁻¹ ∫₀ᵀ f` and proves that the average of `e^{iωt}` tends to `1` for `ω = 0` and to `0`
otherwise, through the bound `2/|ω|` on its integral (`tendsto_cesaroAverage_exp`). Taken
entrywise (`timeAverage`), the average of `ρ(t)` therefore converges to the dephased state
`∑ₓ P_x ρ P_x` as `T → ∞` for every `ħ ≠ 0` (`tendsto_timeAverage_schrodinger`), which is again a
state (`isDensity_dephase`).

The coherences between different energies average out, and those inside a degenerate eigenspace
remain. For a diagonal Hamiltonian the dephased state keeps exactly the entries `ρᵢⱼ` with
`dᵢ = dⱼ` (`dephase_diagonal`). The test on three levels with energies `0, 0, 1` and the uniform
pure state keeps the coherence `1/3` of the degenerate pair (`dephase_uniformState_coherence`) and
loses the coherence between the levels `0` and `1` (`dephase_uniformState_decoherence`).

The stationary nonequilibrium test is a configuration of the spins of 9C. A configuration state is
stationary, equal to its own time average (`Spins.dephase_basisState`), and its block count never
changes (`Spins.born_schrodinger_basisState`). When `k ≤ m ≤ k + M` the sector contains a
configuration whose block is fully excited (`Spins.exists_config_block_excited`). Its block count
stays at `k`, at the distance `k − km/N` from the microcanonical mean for all times, while 9C
bounds the microcanonical weight of that deviation. Equilibrium typicality therefore does not imply
thermalization from every initial state of the shell.

## 9E. Block marginals and the Gibbs limit

The marginal of the sector state on the block is diagonal, with the weight
`C(M, m − j)/C(k + M, m)` on each block configuration with `j ≤ m` excitations
(`Spins.partialTraceRight_sectorState`). When the environment grows and `m(M)/M → ν`, the ratio
tends to `ν^j (1 − ν)^{k−j}` (`Spins.tendsto_choose_div_choose`); the proof writes it as a ratio of
descending factorials and uses `(M − i)/M → 1` for each fixed `i`. The marginal therefore converges
to the product state `productState k ν`, in which each site is excited with probability `ν`
independently (`Spins.tendsto_partialTraceRight_sectorState`).

The product state is the Gibbs state of the block Hamiltonian `ΔK` at every `β` with
`e^{−βΔ} = ν/(1 − ν)` (`Spins.gibbs_blockHamiltonian_eq`). The solution is
`β = log((1 − ν)/ν)/Δ` (`Spins.blockInverseTemperature`), so the block marginals converge to the
Gibbs state of the block at this inverse temperature
(`Spins.tendsto_partialTraceRight_sectorState_gibbs`). For `Δ > 0` the inverse temperature is
positive exactly when `ν < 1/2` (`Spins.blockInverseTemperature_pos_iff`); it is zero at
`ν = 1/2` and negative above, which is the population inversion of a two-level system. The theorem
holds in the whole range `ν ∈ (0, 1)`.

## Proof map

| Module | Rows | Imports in the project |
| --- | --- | --- |
| `SmoothGeometry.Euclidean.SphereInvariance` | 9B (shared) | none (Mathlib only) |
| `SpecialFunctions.TimeAverage` | 9D (shared) | none (Mathlib only) |
| `QuantumStatisticalMechanics.Ensembles` | 9A | `Finite.Dynamics` |
| `QuantumStatisticalMechanics.Equilibration` | 9D | `Ensembles`, `Finite.Measurement`, `SpecialFunctions.TimeAverage` |
| `QuantumStatisticalMechanics.Typicality` | 9B | `Ensembles`, `Finite.Measurement`, `SmoothGeometry.Euclidean.SphereInvariance` |
| `QuantumStatisticalMechanics.Spins` | 9C, 9D | `Equilibration`, `Typicality`, `StatisticalMechanics.BoxOccupancy` |
| `QuantumStatisticalMechanics.BlockMarginal` | 9E | `Spins`, `Finite.Composite` |

The typed pins of every public statement are in `checks/QuantumStatisticalMechanicsAPI.lean`,
which also audits the axioms of every declaration of the topic and of the two shared modules, and
in `checks/SphereInvarianceAPI.lean` and `checks/TimeAverageAPI.lean`. Every proof uses only
`propext`, `Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later parts are not started:

- **9.2–9.3, the rest:** the invariance of the shell law under the unitary group of the shell and
  its independence of the eigenbasis, concentration of measure beyond Markov's bound, several
  compatible macroscopic tests, and canonical typicality of the reduced state of a typical vector.
- **9.4, the rest:** bounds on temporal fluctuations under nondegenerate gaps, and the dynamical
  hypotheses of thermalization in a concrete model.
- **9.5:** short-range interacting spin systems, local ensemble equivalence and the finite-size
  errors of local expectations.
- **9.6:** the entropies `log D`, von Neumann's entropy and its invariance under the evolution, and
  the comparison with Topic 1.
- **Follow-up milestone:** the ideal Bose and Fermi gases.

The defaults that version 0.1 adopts for the choices the plan leaves open, accepted on
2026-12-08, are recorded in
[QSM07](quantum-statistical-mechanics-notes.md#qsm07-the-defaults-of-v01).
