# Quantum Mechanics: Guide, Proof Map and v0.1 Ledger

Topic 7 follows the provisional plan of
[issue #200](https://github.com/x-oai/ProjectAinos/issues/200), after Sakurai and Napolitano's
*Modern Quantum Mechanics*. Version 0.1 covers finite-dimensional systems: states and density
matrices of a full matrix algebra, spectral measurements and unitary dynamics, the qubit ray
space in an affine chart with its Fubini–Study Poisson structure, and spin one-half. The
library is `ProjectAinos/QuantumMechanics/Finite/`, next to the earlier
[qubit comparison prototype](quantum-mechanics-prototype.md), which it extends and does not
change. It builds in the mechanics subject of the CI.
[Formalization notes](quantum-mechanics-notes.md)

## Ledger

The ledger gives one status to each initial proof target of the plan, with the vocabulary of
the [mechanics ledger](cinfty-mechanics.md#ledger): *proved* (Lean, no `sorry`, axioms
audited), *proved modulo interface*, *hypothesis*, *evidence* or *informal*. A status is only
promoted. A row is closed when it is *proved*, or when its remark names the proved part and
gives the reason why the rest is not proved.

| Item | Target | Status | Lean declarations, and the scope |
|:---|:---|:---|:---|
| 7A | States of a full matrix algebra and their purity | proved | `State`, `IsDensity`, `densityOf`, `densityEquiv`, `State.existsUnique_density`, `IsDensity.exists_spectral`, `mem_extremePoints_densitySet`, `State.mem_extremePoints_iff`, `IsDensity.mul_self_of_rank_eq_one`; the qubit comparison `Qubit.stateEquiv`, `Qubit.mem_extremePoints_iff_mem_range_rayState`, `Qubit.extremeStates_eq_range_rayState`. Scope: `Mₙ(ℂ)` for every finite index type |
| 7B | Born normalization, state update and the two pictures | proved | `eigenProjection`, `sum_eigenProjection`, `exp_smul_eq_sum`, `ProjectiveMeasurement`, `sum_born`, `trace_mul_re_eq_sum_born`, `isDensity_luders`, `born_luders`, `not_isDensity_luders`, `evolution_mem_unitaryGroup`, `evolution_add`, `hasDerivAt_evolution`, `trace_schrodinger_mul`, `born_schrodinger`, `schrodinger_vecMulVec_of_mulVec_eq`; the checks `Examples.precession_expectation_x`, `Examples.schrodinger_ketZero`, `Examples.not_isDensity_luders_ketZero_projOne`. Scope: a time-independent Hermitian Hamiltonian |
| 7C | The qubit ray space with the Fubini–Study structure | proved | `ProjectiveChart.fubiniStudy`, `fubiniStudy_bracket`, `expectation_val`, `bracket_expectation`, `hasDerivAt_re_chart`, `hasDerivAt_im_chart`, `hasDerivAt_evolution_mulVec`, `fsDensity_transition`. Scope: the affine chart `v₀ ≠ 0` as the free C∞-ring of `ℝ²`, which contains every ray but one; the second chart enters through the transition `w = 1/z`. No global `ChartedSpace` instance on `ℂP¹` ([QM05](quantum-mechanics-notes.md#qm05-the-ray-space-in-an-affine-chart)) |
| 7D | Spin one-half, two spins and the trace obstruction | proved | `SpinRotation.spinHom`, `SpinRotation.det_rotation`, `SpinRotation.suHom_eq_one_iff`, `SpinRotation.range_suHom`, `TwoSpin.swapOp_eq`, `TwoSpin.rank_tripletProj`, `TwoSpin.rank_singletProj`, `TwoSpin.totalSpinSq_eq`, `not_exists_commutator_eq`. Scope: the defining representation of `SU(2)` and two spins one-half |

Count: 4 proved, 0 proved modulo interface, 0 informal.

Closed with a stated remainder: none.

Tensor products and partial traces of finite systems, which Topics 9 and 10 share, enter with
Topic 10. Unbounded operators, canonical pairs, general angular momentum and the later
chapters of the plan are later milestones. [Beyond v0.1](#beyond-v01)

## 7A. States and density matrices

[State.lean](../ProjectAinos/QuantumMechanics/Finite/State.lean) ·
[QubitBridge.lean](../ProjectAinos/QuantumMechanics/Finite/QubitBridge.lean)

A state of `Mₙ(ℂ)` is a complex-linear functional `ω` with `ω(1) = 1` and `0 ≤ ω(A)` for every
positive semidefinite `A`, in the order of `ℂ` that forces a real value
([QM01](quantum-mechanics-notes.md#qm01-states-are-functionals-on-the-full-matrix-algebra)).
The matrix `densityOf ω` with entries `ω(E_{ji})` represents it, `ω(A) = tr(ρA)`
(`trace_densityOf_mul`), and it is Hermitian, positive semidefinite and of trace one
(`State.isDensity`). With `traceState` this gives the bijection
`densityEquiv n : State n ≃ DensityMatrix n` and the uniqueness of the representative
(`State.existsUnique_density`).

A density matrix diagonalizes as `ρ = U diag(e) U*` with a probability vector `e` and
`rank ρ = #{i | eᵢ ≠ 0}` (`IsDensity.exists_spectral`). The density matrices form a convex set
whose extreme points are exactly those of rank one (`mem_extremePoints_densitySet`). The
trace pairing is a linear equivalence, so it carries extreme points to extreme points and a
state is extreme exactly when its density matrix has rank one (`State.mem_extremePoints_iff`).
A density matrix of rank one is a projection (`IsDensity.mul_self_of_rank_eq_one`).

The qubit states of the prototype are the states of `M₂(ℂ)` (`Qubit.stateEquiv`), and their
extreme points are exactly the vector states `Set.range rayState`
(`Qubit.extremeStates_eq_range_rayState`): the purity classification that the prototype left
open ([QM02](quantum-mechanics-notes.md#qm02-purity-is-rank-one)).

## 7B. Measurements and dynamics

[Spectral.lean](../ProjectAinos/QuantumMechanics/Finite/Spectral.lean) ·
[Measurement.lean](../ProjectAinos/QuantumMechanics/Finite/Measurement.lean) ·
[Dynamics.lean](../ProjectAinos/QuantumMechanics/Finite/Dynamics.lean) ·
[Examples.lean](../ProjectAinos/QuantumMechanics/Finite/Examples.lean)

For a Hermitian `A`, `eigenProjection hA x` projects onto the eigenspace of the value `x`,
indexed by the finite set `spectrumSet hA` of distinct eigenvalues, so degenerate values give
one projection ([QM03](quantum-mechanics-notes.md#qm03-spectral-projections-are-indexed-by-values)).
These projections are orthogonal, sum to one and resolve `A` (`sum_eigenProjection`,
`sum_smul_eigenProjection_eq`), and the exponential is `exp(cA) = Σₓ e^{cx} Pₓ`
(`exp_smul_eq_sum`).

A projective measurement is a finite family of projections with sum one. Its Born
probabilities `p(i) = Re tr(ρ Pᵢ)` are nonnegative and sum to one (`sum_born`), and the
expectation of `A` is `Σₓ x p(x)` (`trace_mul_re_eq_sum_born`). For an outcome of positive
probability the Lüders update `Pρ P / p` is a state in which the outcome is certain
(`isDensity_luders`, `born_luders`); for an outcome of probability zero it is not a state
(`not_isDensity_luders`). The rank of a projection is its trace (`rank_eq_trace_of_mul_self`).

The evolution `U(t) = exp(−itH/ħ)` is unitary, `U(0) = 1` and `U(s + t) = U(s) U(t)`, and its
entries solve `U' = −(i/ħ) H U` (`hasDerivAt_evolution`). The Schrödinger state
`U ρ U*` and the Heisenberg observable `U* A U` give the same expectations and Born
probabilities (`trace_schrodinger_mul`, `born_schrodinger`), and the projector onto an energy
eigenvector is stationary (`schrodinger_vecMulVec_of_mulVec_eq`).

The checks of the plan are on one qubit:

- **Precession.** For `H = (ħω/2) σ_z` and the state along `+x`, `⟨σ_x⟩(t) = cos ωt` and
  `⟨σ_z⟩(t) = 0` (`Examples.precession_expectation_x`, `Examples.precession_expectation_z`).
- **An energy eigenstate.** `|0⟩⟨0|` does not evolve (`Examples.schrodinger_ketZero`).
- **A zero-probability outcome.** In `|0⟩⟨0|` the outcome `|1⟩` has probability zero and its
  Lüders update is not a state (`Examples.born_ketZero_projOne`,
  `Examples.not_isDensity_luders_ketZero_projOne`).

## 7C. The ray space in an affine chart

[ProjectiveChart.lean](../ProjectAinos/QuantumMechanics/Finite/ProjectiveChart.lean)

The ray of `ψ = (1, z)` with `z = x + iy` is a point of the affine chart of `ℂP¹`. The chart
ring is the free C∞-ring on `x` and `y`, the smooth functions on `ℝ²`, which contains
`(1 + x² + y²)⁻¹` (`invRsq`). The Fubini–Study Poisson structure is

\[
\{x, y\} = \frac{(1 + x^2 + y^2)^2}{2\hbar},
\]

whose scale and sign are fixed by the comparison below
([QM05](quantum-mechanics-notes.md#qm05-the-ray-space-in-an-affine-chart)). The Jacobi identity
holds because the chart has two coordinates (`fubiniStudy`). For a Hermitian `A`, the function
`expectation A` is `⟨ψ, Aψ⟩ / ⟨ψ, ψ⟩` (`expectation_val`), and

\[
\{f_A, f_B\} = f_{[A, B]/(i\hbar)}
\]

(`bracket_expectation`). Along any curve with `iħv' = Hv` and `v₀ ≠ 0`, the chart point
`v₁/v₀` moves by `ẋ = {x, f_H}` and `ẏ = {y, f_H}` (`hasDerivAt_re_chart`,
`hasDerivAt_im_chart`); the curves `t ↦ U(t)v` are such curves
(`hasDerivAt_evolution_mulVec`). The transition `w = 1/z` to the other chart has a real
Jacobian of determinant `|z|⁻⁴` and preserves the area density `2ħ/(1 + |z|²)²`, the
reciprocal of `{x, y}` (`fsDensity_transition`, `fsBracketXY_mul_fsDensity`).

## 7D. Spin one-half and the trace obstruction

[SpinRotation.lean](../ProjectAinos/QuantumMechanics/Finite/SpinRotation.lean) ·
[TwoSpin.lean](../ProjectAinos/QuantumMechanics/Finite/TwoSpin.lean) ·
[Commutator.lean](../ProjectAinos/QuantumMechanics/Finite/Commutator.lean)

A vector `x ∈ ℝ³` gives the traceless Hermitian matrix `x·σ`, and every traceless Hermitian
`2 × 2` matrix is `x·σ` for one `x` (`pauliVec_coords`, `coords_pauliVec`). A unitary acts by
`x·σ ↦ U(x·σ)U*`. Because `(x·σ)² = ‖x‖²` and `tr((x·σ)(y·σ)(z·σ)) = 2i det[x y z]`, this
is a linear isometry of determinant one (`rotation`, `det_rotation`), and `spinHom` is a group
homomorphism. On `U(2)` it is trivial exactly on scalars (`rotation_eq_one_iff`), so on `SU(2)`
its kernel is `{1, −1}` (`suHom_eq_one_iff`). Conjugation by `v̂·σ` is minus the reflection in
`v⊥` (`rotation_pauliVec_eq_neg_reflection`), so the Cartan–Dieudonné theorem of Mathlib makes
every rotation of determinant one the image of an element of `SU(2)`
(`exists_suHom_eq`, `range_suHom`;
[QM06](quantum-mechanics-notes.md#qm06-su2-covers-so3-through-reflections)).

On two spins the exchange operator is `SWAP = (1 + Σₐ σₐ ⊗ σₐ)/2` (`TwoSpin.swapOp_eq`). The
triplet and singlet projections `(1 ± SWAP)/2` have ranks three and one
(`TwoSpin.rank_tripletProj`, `TwoSpin.rank_singletProj`), the singlet is the projector of
`|01⟩ − |10⟩` (`TwoSpin.singletProj_eq_vecMulVec`), and `S² = 2ħ² P_triplet`, so `S²` is
`s(s + 1)ħ²` with `s = 1` on the triplet and `0` on the singlet (`TwoSpin.totalSpinSq_eq`).

The trace of a commutator vanishes, so no matrices satisfy `[X, P] = iħ` on a nonzero
finite-dimensional space when `ħ ≠ 0` (`not_exists_commutator_eq`).

## Proof map

| Module | Rows | Imports in the project |
| --- | --- | --- |
| `QuantumMechanics.Finite.State` | 7A | none |
| `QuantumMechanics.Finite.QubitBridge` | 7A (qubit) | `Finite.State`, `QuantumMechanics.Qubit` |
| `QuantumMechanics.Finite.Spectral` | 7B | none |
| `QuantumMechanics.Finite.Measurement` | 7B | `Finite.Spectral`, `Finite.State` |
| `QuantumMechanics.Finite.Dynamics` | 7B | `Finite.Measurement` |
| `QuantumMechanics.Finite.Examples` | 7B (checks) | `Finite.Dynamics`, `QuantumMechanics.Pauli` |
| `QuantumMechanics.Finite.ProjectiveChart` | 7C | `Finite.Dynamics`, `SmoothAlgebra.FreeCalculus`, `SmoothAlgebra.Poisson.Free` |
| `QuantumMechanics.Finite.SpinRotation` | 7D | `Finite.State`, `QuantumMechanics.Pauli` |
| `QuantumMechanics.Finite.TwoSpin` | 7D | `Finite.Measurement`, `QuantumMechanics.Pauli` |
| `QuantumMechanics.Finite.Commutator` | 7D | none |

The typed pins of the principal statements are in `checks/QuantumMechanicsFiniteAPI.lean`,
which also audits the axioms of every `QuantumMechanics` declaration it imports. Every proof
uses only `propext`, `Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later parts are not started:

- **7.1, the rest:** tensor products and partial traces, which enter with Topic 10, and
  states of infinite systems.
- **7.2, the rest:** strongly continuous unitary groups, self-adjoint generators and spectral
  measures, canonical pairs through the Weyl relations, and path integrals.
- **7.3, the rest:** general unitary representations of `SU(2)`, the addition of angular
  momentum beyond two spins one-half, and Clebsch–Gordan coefficients.
- **7.4–7.8:** Wigner's theorem and antiunitary symmetries, approximation methods, scattering,
  identical particles and relativistic wave equations.

The defaults that version 0.1 adopts for the choices the plan leaves open, accepted on
2026-12-08, are recorded in
[QM09](quantum-mechanics-notes.md#qm09-the-defaults-of-v01).
