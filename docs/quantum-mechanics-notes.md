# Quantum Mechanics Formalization Notes

These notes record the mathematical distinctions and modelling decisions made explicit by
the Lean development of Topic 7. Each entry gives the observation, its effect on the public
interface, and the proof status. The plan is
[issue #200](https://github.com/x-oai/ProjectAinos/issues/200); the guide presents the
statements and their proofs. [Guide and ledger](quantum-mechanics.md)

## QM01. States are functionals on the full matrix algebra

**Observation.** A positive normalized functional on `Mₙ(ℂ)` determines its density matrix
through its values on the matrix units, `ρ_{ij} = ω(E_{ji})`, with no inner product or
orthonormal basis. Positivity in the order of `ℂ` (`ComplexOrder`) already forces a real value,
so the Hermiticity of `ρ` follows from positivity on the rank-one projectors `v v*`.

**Interface decision.** `Finite.State n` has the same three fields as the qubit prototype's
`Qubit.State`, for any finite index type `n`. Density matrices are the subtype
`DensityMatrix n` of matrices with `IsDensity`, and `densityEquiv` is a plain equivalence.
The trace pairing is also a complex-linear equivalence `tracePairing n` of the matrices with
the functionals, which is what transports convex structure.

**Proof status.** `densityEquiv`, `State.functional_eq_trace` and
`State.existsUnique_density` are proved. [State.lean](../ProjectAinos/QuantumMechanics/Finite/State.lean)

## QM02. Purity is rank one

**Observation.** Mathlib has the spectral theorem for Hermitian matrices and the rank as the
number of nonzero eigenvalues, but no statement about extreme states. A rank-one density
matrix `U diag(e) U*` has one eigenvalue equal to one; a proper convex decomposition, conjugated
by `U`, has positive semidefinite summands with zero diagonal off that eigenvalue, hence zero
rows and columns there, so each summand is the same diagonal projector. Conversely, a density
matrix with two nonzero eigenvalues splits along its spectral projections.

**Interface decision.** Extreme points are taken in the real vector space of matrices, and
`image_extremePoints` for the real restriction of `tracePairing` moves the statement to the
functionals. The qubit comparison reuses the prototype's `RankOneProjector` and
`exists_projector`, through the lemma that a rank-one density matrix is idempotent.

**Proof status.** `mem_extremePoints_densitySet`, `State.mem_extremePoints_iff` and
`Qubit.extremeStates_eq_range_rayState` are proved.

## QM03. Spectral projections are indexed by values

**Observation.** Mathlib's `IsHermitian.eigenvalues` is indexed by the rows, so a degenerate
eigenvalue occurs several times. A projective measurement needs one projection per value.

**Interface decision.** `spectrumSet hA` is the finite set of values, and
`eigenProjection hA x` conjugates the indicator of `{i | λᵢ = x}` by the eigenvector unitary.
Functions of `A` are written `Σₓ f(x) Pₓ` (`sum_smul_eigenProjection`); the exponential is the
case `f = exp(c ·)`. The outcome type of `spectralMeasurement hA` is the subtype of
`spectrumSet hA`.

**Proof status.** Orthogonality, completeness, the exponential formula and the Born
expectation formula are proved. [Spectral.lean](../ProjectAinos/QuantumMechanics/Finite/Spectral.lean)

## QM04. The state update needs a positive probability

**Observation.** The Lüders map `ρ ↦ PρP / tr(ρP)` divides by the probability. In Lean the
inverse of zero is zero, so the formula is defined for every outcome; for an outcome of
probability zero it gives the zero matrix, which is not a state.

**Interface decision.** `luders ρ P` carries no hypothesis. The statements that it is a state
and that the outcome is then certain assume `0 < born ρ P`; `not_isDensity_luders` records the
failure at probability zero, and the zero-probability example of the plan is an instance.

**Proof status.** `isDensity_luders`, `born_luders`, `not_isDensity_luders` and
`Examples.not_isDensity_luders_ketZero_projOne` are proved.
[Measurement.lean](../ProjectAinos/QuantumMechanics/Finite/Measurement.lean)

## QM05. The ray space in an affine chart

**Observation.** The ray of `(v₀, v₁)` with `v₀ ≠ 0` is the point `z = v₁/v₀` of an affine chart
of `ℂP¹`, which contains every ray except that of `(0, 1)`. The expectation of a Hermitian `A`
is a smooth function on all of `ℝ²`, a rational function with denominator `1 + x² + y²`. Since
that denominator never vanishes, its inverse is an element of the free C∞-ring itself, and its
partial derivatives follow from the Leibniz rule. In two coordinates every skew bivector
satisfies the Jacobi identity. Requiring `{f_A, f_B} = f_{[A,B]/(iħ)}` at `z = 0` for `σ_x`
and `σ_y` fixes `{x, y}(0) = 1/(2ħ)`, and the comparison for all Hermitian matrices then fixes
the whole bivector `(1 + x² + y²)²/(2ħ)`, with a plus sign in the orientation `(x, y)` of
`z = x + iy`. The Hamiltonian vector field is `ḟ = {f, f_H}`. The reciprocal of `{x, y}` is the
Fubini–Study area density `2ħ/(1 + |z|²)²`, whose total area is `2πħ`.

**Interface decision.** The model of `ℂP¹` is the affine chart, as the free C∞-ring
`FreeSmoothRing (Fin 2)` with the Poisson structure `fubiniStudy ħ` built by
`poissonOfCoordinates`. The other chart enters through the transition `w = 1/z`: its real
Jacobian is the multiplication by `−1/z²`, of determinant `|z|⁻⁴`, and it preserves the area
density. The dynamics are stated for any curve with `iħv' = Hv` and `v₀ ≠ 0`, of which
`t ↦ U(t)v` is an instance; the flow of the chart is not used. No `ChartedSpace` or manifold
instance on `Projectivization ℂ (Fin 2 → ℂ)` is constructed: Mathlib has none, and the
comparisons of the plan are statements in a chart.

**Proof status.** `fubiniStudy`, `expectation_val`, `bracket_expectation`,
`hasDerivAt_re_chart`, `hasDerivAt_im_chart`, `hasDerivAt_evolution_mulVec` and
`fsDensity_transition` are proved. A global smooth structure on `ℂP¹` with its Poisson
structure is not attempted in v0.1.
[ProjectiveChart.lean](../ProjectAinos/QuantumMechanics/Finite/ProjectiveChart.lean)

## QM06. SU(2) covers SO(3) through reflections

**Observation.** The adjoint action of a unitary on traceless Hermitian matrices preserves
`(x·σ)² = ‖x‖²` and the triple product `tr((x·σ)(y·σ)(z·σ)) = 2i det[x y z]`, so it is a rotation
of determinant one for every unitary, not only for `SU(2)`. For a unit vector `u`, conjugation
by `u·σ` is `y ↦ 2⟨u, y⟩u − y`, which is minus the reflection in `u⊥`; in dimension three minus
a reflection has determinant one. Mathlib's Cartan–Dieudonné theorem writes every linear
isometry as a product of reflections, so a rotation of determinant one is, up to the sign
`(−1)ᵏ`, the action of a product of `k` matrices `u·σ`, of determinant `(−1)ᵏ`; comparing
determinants forces `(−1)ᵏ = 1`. No Euler angles or axis of rotation are needed.

**Interface decision.** `SO(3)` is the set of linear isometries of `EuclideanSpace ℝ (Fin 3)` of
determinant one, the form in which Mathlib states Cartan–Dieudonné; `range_suHom` identifies
the image of `SU(2)` with it. The homomorphism is defined on `U(2)` (`spinHom`), with the
scalars as its kernel, and restricted to `SU(2)` (`suHom`), with kernel `{1, −1}`.

**Proof status.** `spinHom`, `det_rotation`, `rotation_eq_one_iff`, `suHom_eq_one_iff`,
`exists_suHom_eq` and `range_suHom` are proved.
[SpinRotation.lean](../ProjectAinos/QuantumMechanics/Finite/SpinRotation.lean)

## QM07. Two spins through the exchange operator

**Observation.** The exchange operator of `ℂ² ⊗ ℂ²` is `(1 + Σₐ σₐ ⊗ σₐ)/2`, and the total spin
is `S² = ħ²(1 + SWAP) = 2ħ² P_triplet`. So the singlet–triplet decomposition and the values
`s(s + 1)ħ²` need no Clebsch–Gordan table. The rank of a projection is its trace.

**Interface decision.** Two-spin operators are matrices on `Fin 2 × Fin 2` and tensor products
are Kronecker products. The ranks are computed from the traces by
`rank_eq_trace_of_mul_self`, a general lemma of `Finite.Measurement`.

**Proof status.** `TwoSpin.swapOp_eq`, `TwoSpin.rank_tripletProj`, `TwoSpin.rank_singletProj`,
`TwoSpin.totalSpinSq_eq` and its two eigenvalue corollaries are proved.
[TwoSpin.lean](../ProjectAinos/QuantumMechanics/Finite/TwoSpin.lean)

## QM08. The canonical commutation relation needs infinite dimension

**Observation.** On a nonzero finite-dimensional space, `tr[X, P] = 0` while `tr(iħ·1) = iħ n`.
So the canonical pair of Topic 7.2 cannot be matrices, and its unbounded operators need their
domains, as the plan says.

**Interface decision.** `commutator A B = AB − BA` on `Mₙ(ℂ)`; the theorem assumes a nonempty
index type and `ħ ≠ 0`.

**Proof status.** `not_exists_commutator_eq` is proved.
[Commutator.lean](../ProjectAinos/QuantumMechanics/Finite/Commutator.lean)

## QM09. The defaults of v0.1

**Observation.** The plan leaves several choices of interface open. Version 0.1 adopts the
following defaults.

1. States are positive normalized functionals on a full matrix algebra `Mₙ(ℂ)`; states of
   general finite-dimensional C*-algebras and the GNS construction are later.
2. The Fubini–Study convention is `{x, y} = (1 + x² + y²)²/(2ħ)` in the chart `z = x + iy` of
   `ψ = (1, z)`, with `ḟ = {f, f_H}`; it is the one convention for which
   `{f_A, f_B} = f_{[A,B]/(iħ)}`.
3. `ℂP¹` is modelled by its affine chart and the transition to the second chart; a global
   manifold instance waits for shared smooth geometry of projective spaces.
4. `SO(3)` is the group of linear isometries of `EuclideanSpace ℝ (Fin 3)` of determinant one;
   the comparison with `Matrix.specialOrthogonalGroup` is not stated.
5. Tensor products and partial traces of finite systems are built with Topic 10, which uses
   them first, and are shared with Topic 9 from there.
6. The evolution `exp(−itH/ħ)` is defined for every real `ħ`; the statements with physical
   content assume `ħ ≠ 0` where they need it.

**Interface decision.** The library implements these defaults.

**Proof status.** The user accepted all six defaults on 2026-12-08, together with those of the
other quantum topics of v0.1.
