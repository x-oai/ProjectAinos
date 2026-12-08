# Quantum Field Theory: Guide, Proof Map and v0.1 Ledger

Topic 8 follows the provisional plan of
[issue #46](https://github.com/x-oai/ProjectAinos/issues/46). Its initial concrete target is the
free massive scalar field, the calibration example of the Wightman and Osterwalder–Schrader
programs. Version 0.1 proves the two-point package of that field: the two-point function as an
inner product in `L²` of the mass shell, its positivity, covariance, spectral condition and
Klein–Gordon equation, the one-particle Hilbert space it determines, and the part of locality
that follows from a reflection symmetry. It also proves the reflection positivity of the Gaussian
covariance `(m² − Δ)⁻¹` on a periodic lattice, the entrance to Gate B of the plan. The library is
`ProjectAinos/QuantumFieldTheory/FreeField/` and `ProjectAinos/QuantumFieldTheory/Lattice/`, on
the Minkowski spacetime and the shell measure of Topic 3 and the positive kernels of the imported
`External/YM` code. It builds in the classical-fields subject of the CI.
[Formalization notes](quantum-field-theory-notes.md) ·
[Scalar smeared-field prototype](quantum-field-theory-prototype.md)

## Ledger

The ledger gives one status to each initial proof target of the plan, with the vocabulary of
the [mechanics ledger](cinfty-mechanics.md#ledger): *proved* (Lean, no `sorry`, axioms
audited), *proved modulo interface*, *hypothesis*, *evidence* or *informal*. A status is only
promoted, and a row whose target is proved only in part stays at the lower status, with the
proved part named. A row is closed when it is *proved*, or when its remark names the proved part
and gives the reason why the rest is not proved. Rows 8A–8D are the two-point package of the free
scalar field in 8.1 of the plan, and row 8E is the first step of Gate B.

| Item | Target | Status | Lean declarations, and the scope |
|:---|:---|:---|:---|
| 8A | The two-point function `W(f, g) = ⟨T f, T g⟩` of the free scalar field: continuity, sesquilinearity, Hermiticity and positivity | proved | `fourier`, `fourier_apply`, `shellRestrict`, `oneParticle`, `oneParticle_apply`, `twoPoint`, `twoPoint_eq_integral`, `continuous_twoPoint`, `twoPoint_add_left`, `twoPoint_add_right`, `twoPoint_smul_left`, `twoPoint_smul_right`, `star_twoPoint`, `twoPoint_self`, `twoPoint_self_nonneg`. Scope: complex Schwartz tests on time-first Minkowski spacetime, a mass `m > 0`, the measure `dπ/E` on the future shell; `W` is conjugate-linear in `f` |
| 8B | Translation and orthochronous Lorentz covariance, the spectral condition and the Klein–Gordon equation | proved | `translate`, `fourier_translate`, `twoPoint_translate`, `lorentz`, `fourier_lorentz`, `measurePreserving_lorentz`, `twoPoint_lorentz`, `shellPoint_mem`, `oneParticle_eq_zero`, `twoPoint_eq_zero_of_futureCausal`, `twoPoint_eq_zero_of_futureCausal_left`, `kleinGordon`, `fourier_kleinGordon`, `oneParticle_kleinGordon`, `twoPoint_kleinGordon_right`, `twoPoint_kleinGordon_left`. Scope: every translation and every element of the orthochronous Lorentz group, parity included; the spectral condition for tests whose Fourier transform vanishes on the closed forward cone |
| 8C | Locality: `W(f, g) = W(g, f)` for real tests with spacelike separated supports | informal | Proved: `commutator`, `commutator_eq`, `commutator_translate`, `commutator_lorentz`, `fourier_neg`, `twoPoint_timeReversal`, `commutator_timeReversal`, `commutator_eq_zero_of_timeReversal`, `commutator_translate_lorentz`, `evenBump_spacePoint_spacelikeSeparated`, `commutator_evenBump_spacePoint`. The commutator of real tests is odd under time reversal, so it vanishes for real tests that are invariant under a common time reflection, in any frame and about any point, and an even pair of bumps at spacelike separation is an instance. Not proved: the commutator of real tests without a common reflection symmetry. It vanishes because the Pauli–Jordan distribution is supported in the closed light cone, and that needs the Paley–Wiener–Schwartz theorem or the finite propagation speed of the Klein–Gordon equation, neither of which is in Mathlib (QFT04) |
| 8D | The one-particle Hilbert space from the positivity of the two-point kernel | proved | `nnKernel_twoPoint`, `Gram.exists_isometry`, `Gram.exists_equiv`, `Gram.reindex`, `Gram.exists_unitary`, `oneParticleSpace`, `oneParticleVector`, `dense_range_oneParticleVector`, `oneParticleGram`, `exists_equiv_oneParticleGram`, `oneParticleVector_kleinGordon`, `exists_translation_unitary`, `exists_lorentz_unitary`. Scope: every realisation of `W` as a `YM.Kernel.Gram` is unitarily equivalent to the closure of the range of `T` in `L²(dπ/E)`; each translation and orthochronous Lorentz transformation is a unitary operator on it. The group law and strong continuity of these operators are not stated |
| 8E | Reflection positivity of the lattice Gaussian covariance `(m² − Δ)⁻¹` | proved | `Lattice.reflection_positive`, `Lattice.cycleLaplacian`, `Lattice.dotProduct_cycleLaplacian`, `Lattice.latticeOperator`, `Lattice.isUnit_latticeOperator`, `Lattice.timeReflection`, `Lattice.latticeOperator_reflection_positive`, `Lattice.torus_reflection_positive`. Scope: the covariance of `m² − Δ_time + K` on `ZMod (2N) × S` with `m ≠ 0` and a symmetric spatial coupling `K` with a nonnegative form, the reflection `t ↦ −t` through the sites `0` and `N`, and functions supported in `0 < t < N`; the general lemma holds for any symmetric invertible `A` with a nonnegative form and no coupling across the plane. The positivity is that of the covariance, not yet of the Gaussian measure on all functionals |

Count: 4 proved, 0 proved modulo interface, 1 informal.

Closed with a stated remainder: 8C.

The `n`-point Wick hierarchy, Fock space, the Wightman and Osterwalder–Schrader reconstruction
theorems and the reflection positivity of the Gaussian measure are later milestones.
[Beyond v0.1](#beyond-v01)

## 8A. The two-point function

The tests are the complex Schwartz functions on time-first Minkowski spacetime
(`QuantumFieldTheory.Test`), with the pairing `p·x = p₀x₀ − p⃗·x⃗` of Topic 3. The Fourier
transform is `f̃(p) = ∫ e^{i p·x} f(x) d⁴x` (`fourier_apply`). It is Mathlib's Fourier transform
of the Schwartz space composed with the linear equivalence `frequencyEquiv`, which sends `p` to
the frequency `(2π)⁻¹(−p₀, p⃗)` of Euclidean space, because `−2π⟨x, frequencyEquiv p⟩ = p·x`
(`inner_frequencyEquiv`). Hence `fourier` is a continuous linear map of the tests.

For a mass `m > 0` the future shell is parametrized by the space momentum,
`p = (E(π), π)` with `E(π) = √(m² + |π|²)` (`shellPoint`), and carries the measure `dπ/E` of
Topic 3 (`shellMeasure`). This measure is at most `m⁻¹` times Lebesgue measure
(`shellMeasure_le`), and the decay `((1 + |π|)⁴)⁻¹` is square integrable for it
(`memLp_decay`). A Schwartz function `Φ` satisfies `|Φ(p)| ≤ C((1 + |p|)⁴)⁻¹` with a
Schwartz seminorm `C`, and `|π| ≤ |p|` on the shell (`norm_le_norm_shellPoint`,
`norm_le_decay`), so restriction to the shell is a continuous linear map from the tests to
`L²(dπ/E)` (`shellRestrict`). The one-particle map is `T = shellRestrict ∘ fourier`
(`oneParticle`).

The two-point function is the inner product `W(f, g) = ⟨T f, T g⟩` (`twoPoint`), that is

`W(f, g) = ∫ conj f̃(E(π), π) · g̃(E(π), π) dπ/E(π)` (`twoPoint_eq_integral`).

It is jointly continuous on pairs of tests (`continuous_twoPoint`), additive in each test,
conjugate-linear in `f` and linear in `g` (`twoPoint_smul_left`, `twoPoint_smul_right`),
Hermitian (`star_twoPoint`), and positive, `W(f, f) = ‖T f‖² ≥ 0` (`twoPoint_self`,
`twoPoint_self_nonneg`). For a field with the one-particle vectors `φ(g)Ω = T g`, `W(f, g)` is
`⟨φ(f)Ω, φ(g)Ω⟩`, and the Wightman two-point function `⟨Ω, φ(f)φ(g)Ω⟩` is `W(f̄, g)`.

## 8B. Covariance, spectrum and the field equation

A translation `(τ_a f)(x) = f(x − a)` multiplies the Fourier transform by the phase
`e^{i a·p}` (`fourier_translate`), which has modulus one, so `W(τ_a f, τ_a g) = W(f, g)`
(`twoPoint_translate`). A Lorentz transformation `L` acts on the tests by
`(L f)(x) = f(L⁻¹x)` (`lorentz`). It preserves Lebesgue measure, because its determinant is
`±1` (`measurePreserving_lorentz`), so `(L f)~ = f̃ ∘ L⁻¹` (`fourier_lorentz`). An orthochronous
`L` maps the future shell to itself, `L(E(π), π) = (E(π'), π')` with the action of Topic 3
(`shellPoint_action`), and the shell measure is invariant under that action. Therefore
`W(L f, L g) = W(f, g)` for every orthochronous `L` (`twoPoint_lorentz`), parity included.

The shell lies in the closed forward cone (`shellPoint_mem`). If `g̃` vanishes on the closed
forward cone, then `T g = 0` and `W(f, g) = W(g, f) = 0` for every `f`
(`twoPoint_eq_zero_of_futureCausal`, `twoPoint_eq_zero_of_futureCausal_left`): the
two-point function only sees the forward energy–momentum spectrum.

The Fourier transform turns a directional derivative into the factor `−i v·p`
(`fourier_lineDeriv`). With `□ = ∂₀² − ∂₁² − ∂₂² − ∂₃²` the Klein–Gordon operator is
`(□ + m²) g` (`kleinGordon`), and its Fourier transform is `(m² − p·p) g̃` (`fourier_kleinGordon`).
The factor vanishes on the shell, so `T((□ + m²) g) = 0` (`oneParticle_kleinGordon`) and
`W(f, (□ + m²) g) = W((□ + m²) f, g) = 0` (`twoPoint_kleinGordon_right`,
`twoPoint_kleinGordon_left`).

## 8C. Locality and reflections

The commutator is `C(f, g) = W(f, g) − W(g, f) = 2i Im W(f, g)` (`commutator`,
`commutator_eq`); it is the vacuum expectation of `[φ(f), φ(g)]` for real tests. By 8B it is
invariant under translations and orthochronous Lorentz transformations of both tests
(`commutator_translate`, `commutator_lorentz`).

Time reversal `Θ(x₀, x⃗) = (−x₀, x⃗)` is the reflection of Topic 3 in the time direction
(`timeReversal`). It is in the Lorentz group but not orthochronous: it maps the future shell to
the past shell, `Θ(E(π), π) = −(E(−π), −π)` (`shellPoint_neg`). The Fourier transform of a real
test satisfies `f̃(−p) = conj f̃(p)` (`fourier_neg`), and the parity `π ↦ −π` preserves the shell
measure (`parity`, `action_parity`). Together they give, for real `f` and `g`,
`W(Θf, Θg) = W(g, f)` (`twoPoint_timeReversal`), so the commutator of real tests is odd under
time reversal (`commutator_timeReversal`).

Two real tests that are both invariant under `Θ` therefore commute
(`commutator_eq_zero_of_timeReversal`), and by covariance so do the tests `τ_a L f` and
`τ_a L g` for every translation `a` and orthochronous `L` (`commutator_translate_lorentz`). The
even part `(f + f∘Θ)/2` of a bump at time zero is supported in the same ball
(`tsupport_evenPart_bump`). The even bumps at the origin and five units along a spatial axis are
spacelike separated (`evenBump_spacePoint_spacelikeSeparated`), equal one at their centres
(`evenPart_bump_self`), and commute (`commutator_evenBump_spacePoint`).

The general statement is not proved. Two spacelike separated tests need not be invariant under a
common time reflection, and their commutator vanishes because the Pauli–Jordan distribution
`C(x) = ∫ (e^{−ip·x} − e^{ip·x}) dπ/E` is supported in the closed light cone. The proof of that
support needs the Paley–Wiener–Schwartz theorem for the Fourier transforms of distributions, or
the finite propagation speed of the Klein–Gordon equation by energy estimates. Mathlib has
neither, so the row is closed with this remainder (QFT04).

## 8D. The one-particle space

The two-point function is a positive kernel in the sense of the imported `YM.Analysis.NNKernel`:
every matrix `(W(fᵢ, fⱼ))` is a Gram matrix of vectors of `L²`, hence positive semidefinite
(`nnKernel_twoPoint`). The imported `YM.Kernel.host` realises every positive kernel in a Hilbert
space by completing the finitely supported combinations. A realisation `YM.Kernel.Gram K` is a
Hilbert space with vectors `plant x` whose span is dense and whose inner products are `K`.

The general lemmas of `Gram` complete this interface. A family `p` of vectors of a Hilbert space
with the inner products `K` extends from any realisation of `K` by an isometry that sends
`plant x` to `p x` (`Gram.exists_isometry`). Two realisations of the same kernel are therefore
unitarily equivalent (`Gram.exists_equiv`), and a surjection of the index set that preserves `K`
acts on every realisation by a unitary operator (`Gram.reindex`, `Gram.exists_unitary`).

For the free field the realisation is concrete. The one-particle space is the closure of the
range of `T` in `L²(dπ/E)` (`oneParticleSpace`), with the vectors `T f` (`oneParticleVector`),
whose range is dense (`dense_range_oneParticleVector`). It realises `W` (`oneParticleGram`), and
every realisation of `W` is unitarily equivalent to it (`exists_equiv_oneParticleGram`). The
vector of a Klein–Gordon test is zero (`oneParticleVector_kleinGordon`). Translations and
orthochronous Lorentz transformations are bijections of the tests that preserve `W`, so each is a
unitary operator `U` with `U(T f) = T(τ_a f)` or `U(T f) = T(L f)`
(`exists_translation_unitary`, `exists_lorentz_unitary`). These are the one-particle
representations of the Poincaré group; their group law and strong continuity are not stated.

## 8E. Lattice reflection positivity

Let `A` be a symmetric matrix on a finite set `Λ` with a nonnegative quadratic form and an
inverse, invariant under an involution `θ`. Let `P ⊆ Λ` be disjoint from `θP`, let `θ` fix every
point outside `P ∪ θP`, and let `A` have no entry between `P` and `θP`. Then
`⟨θF, A⁻¹F⟩ ≥ 0` for every `F` supported in `P` (`Lattice.reflection_positive`). The proof is a
harmonic extension: with `u = A⁻¹F` and `w = u ∘ θ`, the vector `h` equal to `w` on `P` and to
`u` elsewhere satisfies `⟨θF, A⁻¹F⟩ = ⟨h, Ah⟩`. The two equalities behind this use that `Au`
vanishes off `P` and that `Aw` vanishes on `P`, and the second uses the absence of coupling
across the plane.

The cycle Laplacian `(−Δy)(t) = 2y(t) − y(t + 1) − y(t − 1)` of `ZMod n`
(`Lattice.cycleLaplacian`) has the form `∑ₜ (y(t + 1) − y(t))²` (`Lattice.dotProduct_cycleLaplacian`).
On `ZMod (2N) × S` the operator `m² − Δ_time + K` (`Lattice.latticeOperator`), with a symmetric
spatial coupling `K` whose form is nonnegative, is symmetric, invariant under the time
reflection `(t, s) ↦ (−t, s)` (`Lattice.timeReflection`), and has a form at least `m²‖x‖²`, so it
is invertible for `m ≠ 0` (`Lattice.isUnit_latticeOperator`). The sites `0 < t < N` and their
reflections are not neighbours, and the reflection fixes the remaining sites `0` and `N`. The
lemma therefore gives the reflection positivity of the lattice covariance
(`Lattice.latticeOperator_reflection_positive`). The two-dimensional torus
`ZMod (2N) × ZMod L` with `K` the cycle Laplacian of `ZMod L` is an instance
(`Lattice.torus_reflection_positive`).

## Proof map

| Module | Rows | Imports in the project |
| --- | --- | --- |
| `QuantumFieldTheory.FreeField.TwoPoint` | 8A | `QuantumFieldTheory.SmearedField`, `SpecialRelativity.ShellMeasure` |
| `QuantumFieldTheory.FreeField.Covariance` | 8B | `TwoPoint`, `SmoothGeometry.Minkowski.Matrix` |
| `QuantumFieldTheory.FreeField.Locality` | 8C | `Covariance`, `QuantumFieldTheory.LocalityExamples`, `SmoothGeometry.Minkowski.Reflection` |
| `QuantumFieldTheory.FreeField.OneParticle` | 8D | `Covariance`, `External.YM.Hilbert.Kolmogorov` |
| `QuantumFieldTheory.Lattice.ReflectionPositivity` | 8E | none (Mathlib only) |

The typed pins of every public statement are in `checks/QuantumFieldTheoryFreeFieldAPI.lean`,
which also audits the axioms of every declaration of the topic. Every proof uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later parts are not started:

- **8.1, the rest of Gate A:** the Wightman `n`-point hierarchy of the free field with Wick's
  theorem, Fock space and the field operators on it, the group law and continuity of the unitary
  representation of the covering group, vacuum uniqueness, full locality, and the Wightman
  reconstruction theorem.
- **Gate B, the rest:** reflection positivity of the lattice Gaussian measure on all functionals,
  the Osterwalder–Schrader Hilbert space with its transfer matrix, the continuum Schwinger
  functions of the free field, and the comparison with Gate A.
- **Gates C–F and 8.2–8.4:** interacting constructive models, the Yang–Mills audit, and the
  Weinberg chapters.

The defaults that version 0.1 adopts for the choices the plan leaves open, accepted on
2026-12-08, are recorded in
[QFT07](quantum-field-theory-notes.md#qft07-the-defaults-of-v01).
