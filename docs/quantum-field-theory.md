# Quantum Field Theory: Guide, Proof Map and v0.1 Ledger

Topic 8 follows the provisional plan of
[issue #46](https://github.com/x-oai/ProjectAinos/issues/46). Its initial concrete target is the
free massive scalar field, the calibration example of the Wightman and Osterwalder–Schrader
programs. Version 0.1 proves the two-point package of that field: the two-point function as an
inner product in `L²` of the mass shell, its positivity, covariance, spectral condition and
Klein–Gordon equation, the one-particle Hilbert space it determines, and locality at spacelike
separation. It also proves the reflection positivity of the Gaussian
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
| 8C | Locality: `W(f, g) = W(g, f)` for real tests with spacelike separated supports | proved | `commutator`, `commutator_eq`, `commutator_translate`, `commutator_lorentz`, `fourier_neg`, `twoPoint_timeReversal`, `commutator_timeReversal`, `commutator_eq_zero_of_timeReversal`, `commutator_translate_lorentz`, `evenBump_spacePoint_spacelikeSeparated`, `commutator_evenBump_spacePoint`, `boostForm`, `boostForm_im_nonneg`, `boostTransform`, `boostTransform_decay`, `differentiableOn_boostTransform`, `wedgeFunction`, `differentiableAt_wedgeFunction`, `wedgeFunction_add_ofReal`, `wedgeFunction_zero_eq_pi_I`, `wedgeFunction_zero`, `wedgeFunction_pi_I`, `twoPoint_comm_of_wedge`, `twoPoint_comm_of_near`, `twoPoint_comm_of_spacelikeSeparated_of_compact`, `SchwartzTruncation.tendsto_truncate`, `twoPoint_comm_of_spacelikeSeparated`, `commutator_eq_zero_of_spacelikeSeparated`. Scope: every pair of real Schwartz tests whose closed supports are spacelike separated (`SpacelikeSeparated`), compact or not, and every mass `m > 0`. The proof continues `W` analytically in a complex boost (QFT08); the Pauli–Jordan distribution and its support are not formalized |
| 8D | The one-particle Hilbert space from the positivity of the two-point kernel | proved | `nnKernel_twoPoint`, `Gram.exists_isometry`, `Gram.exists_equiv`, `Gram.reindex`, `Gram.exists_unitary`, `oneParticleSpace`, `oneParticleVector`, `dense_range_oneParticleVector`, `oneParticleGram`, `exists_equiv_oneParticleGram`, `oneParticleVector_kleinGordon`, `exists_translation_unitary`, `exists_lorentz_unitary`. Scope: every realisation of `W` as a `YM.Kernel.Gram` is unitarily equivalent to the closure of the range of `T` in `L²(dπ/E)`; each translation and orthochronous Lorentz transformation is a unitary operator on it. The group law and strong continuity of these operators are not stated |
| 8E | Reflection positivity of the lattice Gaussian covariance `(m² − Δ)⁻¹` | proved | `Lattice.reflection_positive`, `Lattice.cycleLaplacian`, `Lattice.dotProduct_cycleLaplacian`, `Lattice.latticeOperator`, `Lattice.isUnit_latticeOperator`, `Lattice.timeReflection`, `Lattice.latticeOperator_reflection_positive`, `Lattice.torus_reflection_positive`. Scope: the covariance of `m² − Δ_time + K` on `ZMod (2N) × S` with `m ≠ 0` and a symmetric spatial coupling `K` with a nonnegative form, the reflection `t ↦ −t` through the sites `0` and `N`, and functions supported in `0 < t < N`; the general lemma holds for any symmetric invertible `A` with a nonnegative form and no coupling across the plane. The positivity is that of the covariance, not yet of the Gaussian measure on all functionals |

Count: 5 proved, 0 proved modulo interface, 0 informal.

Closed with a stated remainder: none.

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

## 8C. Locality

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

Two spacelike separated tests need not be invariant under a common time reflection. Their
commutator vanishes in general, and the library proves it by continuing `W` analytically in a
complex boost, as in the theorem of Bisognano and Wichmann (QFT08). The textbook route through
the support of the Pauli–Jordan distribution, which needs the Paley–Wiener–Schwartz theorem, is
not used.

**Opposite wedges.** For a complex rapidity `θ` the boosted pairing `x·Λ(θ)p` along the first
space axis (`boostForm`) has a nonnegative imaginary part when `x` lies in the left wedge
`|x₀| ≤ −x₁`, `p` in the closed future cone and `0 ≤ Im θ ≤ π` (`boostForm_im_nonneg`). The
transform `f̂_θ(p) = ∫ e^{i x·Λ(θ)p} f(x) d⁴x` (`boostTransform`) of a test supported in the left
wedge is then bounded, and two integrations by parts give
`(1 + ‖p‖)² |f̂_θ(p)| ≤ decayConst f` for `|Re θ| ≤ 1` (`boostTransform_decay`). The transform is
holomorphic in `θ` on the box `(−1, 1) × i(0, π)` and continuous on its closure
(`differentiableOn_boostTransform`, `continuousOn_boostTransform`). The wedge function
`G(θ) = ∫ f̂_θ ĝ_θ dπ/E` (`wedgeFunction`) of two tests in the left wedge is holomorphic on the
box (`differentiableAt_wedgeFunction`; Cauchy estimates give the dominating bound of the
derivative) and invariant under real shifts of `θ`, which are real boosts of the shell
(`wedgeFunction_add_ofReal`). Its derivative vanishes on the connected box, so `G(0) = G(iπ)`
(`wedgeFunction_zero_eq_pi_I`). If `f` lies in the right wedge, its point reflection lies in the
left wedge, and `G(0)` is `W(f, g)` (`wedgeFunction_zero`). The boost by `iπ` followed by the
half-turn about the first axis is `p ↦ −p`, so `G(iπ)` is `W(g, f)` for real `g`
(`wedgeFunction_pi_I`). Real tests in opposite wedges therefore commute
(`twoPoint_comm_of_wedge`, `commutator_eq_zero_of_wedge`).

**Small tests.** If `f` and `g` are supported in balls of radius `nearRadius ε` about points `x`
and `y` with `‖x⃗ − y⃗‖ − |x₀ − y₀| ≥ ε`, the translation to the midpoint followed by a rotation of
`x⃗ − y⃗` onto the first axis (`alignment`, a Householder reflection, acting as `spatial`) puts them
in opposite wedges (`aligned_mem_rightWedge`, `aligned_mem_leftWedge`). Covariance under 8B gives
`W(f, g) = W(g, f)` (`twoPoint_comm_of_near`).

**Compact supports.** Compact spacelike separated supports are separated by a uniform `ε`
(`exists_separation`). A smooth partition of unity splits each test into finitely many real
pieces supported in balls of radius `nearRadius ε` about points of its support
(`exists_cutoffs`), and the sesquilinearity of `W` reduces the statement to pairs of pieces
(`twoPoint_comm_of_spacelikeSeparated_of_compact`).

**All Schwartz tests.** The truncations `χ(x/(n + 1)) f(x)` of a Schwartz test, with a bump `χ`
equal to `1` on the unit ball, have compact supports inside the support of `f` and converge to
`f` in the Schwartz topology: every seminorm of the difference is `O(1/(n + 1))`
(`SchwartzTruncation.tendsto_truncate`, in the shared `SmoothGeometry.Fourier`). They stay real
(`conjugate_truncate`) and spacelike separated, and `W` is continuous, so locality passes to the
limit (`twoPoint_comm_of_spacelikeSeparated`, `commutator_eq_zero_of_spacelikeSeparated`).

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
| `QuantumFieldTheory.FreeField.Wedge` | 8C | `Locality` |
| `SmoothGeometry.Fourier.SchwartzTruncation` | 8C | none (Mathlib only) |
| `QuantumFieldTheory.FreeField.SpacelikeLocality` | 8C | `Wedge`, `SmoothGeometry.Fourier.SchwartzTruncation` |
| `QuantumFieldTheory.FreeField.OneParticle` | 8D | `Covariance`, `External.YM.Hilbert.Kolmogorov` |
| `QuantumFieldTheory.Lattice.ReflectionPositivity` | 8E | none (Mathlib only) |

The typed pins of every public statement are in `checks/QuantumFieldTheoryFreeFieldAPI.lean`,
which also audits the axioms of every declaration of the topic. Every proof uses only `propext`,
`Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later parts are not started:

- **8.1, the rest of Gate A:** the Wightman `n`-point hierarchy of the free field with Wick's
  theorem, Fock space and the field operators on it, the group law and continuity of the unitary
  representation of the covering group, vacuum uniqueness, the locality of the field operators
  themselves, and the Wightman reconstruction theorem.
- **Gate B, the rest:** reflection positivity of the lattice Gaussian measure on all functionals,
  the Osterwalder–Schrader Hilbert space with its transfer matrix, the continuum Schwinger
  functions of the free field, and the comparison with Gate A.
- **Gates C–F and 8.2–8.4:** interacting constructive models, the Yang–Mills audit, and the
  Weinberg chapters.

The defaults that version 0.1 adopts for the choices the plan leaves open, accepted on
2026-12-08, are recorded in
[QFT07](quantum-field-theory-notes.md#qft07-the-defaults-of-v01).
