# Quantum Field Theory Formalization Notes

These notes record the mathematical distinctions and modelling decisions made explicit by
the Lean development of Topic 8. Each entry gives the observation, its effect on the public
interface, and the proof status. The plan is
[issue #46](https://github.com/x-oai/ProjectAinos/issues/46); the guide presents the
statements and their proofs. [Guide and ledger](quantum-field-theory.md)

## QFT01. The Fourier transform with the Minkowski pairing

**Observation.** Mathlib's Fourier transform of Schwartz functions lives on a real inner product
space and uses the kernel `e^{−2πi⟨x, ξ⟩}`. Spacetime is `Fin 4 → ℝ` with the sup norm, which is
not an inner product space, and physics uses the kernel `e^{i p·x}` with the Minkowski pairing.
The two agree after a linear change of variables in each space: Euclidean space
`EuclideanSpace ℝ (Fin 4)` for the positions, and the frequency `(2π)⁻¹(−p₀, p⃗)` for the
momenta. The Schwartz space is functorial under continuous linear equivalences, so the transform
remains a continuous linear map of the tests.

**Interface decision.** `fourier : Test →L[ℂ] Test` is defined by composing Mathlib's
`fourierTransformCLM` with these two equivalences, and `fourier_apply` states the physical
formula `f̃(p) = ∫ e^{i p·x} f(x) d⁴x`, without factors of `2π`. With this sign a test whose
transform is carried by the future shell has positive energy.

**Proof status.** `inner_frequencyEquiv` and `fourier_apply` are proved.
[TwoPoint.lean](../ProjectAinos/QuantumFieldTheory/FreeField/TwoPoint.lean)

## QFT02. The two-point function as an inner product

**Observation.** The two-point distribution of the free field is a positive measure on the mass
shell. Writing it as the inner product of shell restrictions in `L²(dπ/E)` makes positivity,
Hermiticity and continuity immediate, and it gives the one-particle space of 8D. The restriction
is continuous because a Schwartz seminorm bounds `(1 + |p|)⁴ |Φ(p)|`, and `((1 + |π|)⁴)⁻¹` is
square integrable for `dπ/E ≤ m⁻¹ dπ` in three dimensions. The tests are not a normed space, so
Mathlib's bilinear composition of continuous linear maps does not apply; joint continuity
follows from the continuity of the inner product instead.

**Interface decision.** `oneParticle m : Test →L[ℂ] Lp ℂ 2 (shellMeasure m)` is the restricted
Fourier transform, built with `SchwartzMap.mkCLMtoNormedSpace`, and `twoPoint m f g` is
`⟪oneParticle m f, oneParticle m g⟫_ℂ`, conjugate-linear in `f`, with the integral formula
`twoPoint_eq_integral`. The mass is a `Fact (0 < m)` instance. The measure is the shell measure
`dπ/E` of Topic 3, without the normalization `(2π)⁻³/2`.

**Proof status.** `shellRestrict`, `continuous_twoPoint`, `star_twoPoint` and
`twoPoint_self_nonneg` are proved.
[TwoPoint.lean](../ProjectAinos/QuantumFieldTheory/FreeField/TwoPoint.lean)

## QFT03. Covariance through the shell measure of Topic 3

**Observation.** Topic 3 proves that the orthochronous Lorentz group acts on the future shell
and preserves the measure `dπ/E`, through `FutureShell.integral_comp_action`. Covariance of the
two-point function only needs, in addition, that a Lorentz transformation preserves Lebesgue
measure on spacetime, which follows from `det L = ±1`. The improper orthochronous
transformations, such as parity, are included, and the parity is used again in 8C.

**Interface decision.** The tests carry the actions `translate a` and `lorentz L`, with
`(lorentz L f)(x) = f(L⁻¹x)` for every `L` in the full Lorentz group, so that time reversal can
act on tests. The invariance `twoPoint_lorentz` is stated for `L` in `orthochronousLorentzGroup 3`.

**Proof status.** `twoPoint_translate`, `twoPoint_lorentz`, `twoPoint_eq_zero_of_futureCausal`
and `twoPoint_kleinGordon_right` are proved.
[Covariance.lean](../ProjectAinos/QuantumFieldTheory/FreeField/Covariance.lean)

## QFT04. Locality needs the support of the Pauli–Jordan distribution

**Observation.** The commutator `W(f, g) − W(g, f)` of real tests is the pairing of `f ⊗ g` with
the Pauli–Jordan distribution `C(x − y)`. The standard proof of locality shows that `C`
vanishes at spacelike `x`: `C` is Lorentz invariant and odd, and a spacelike point is mapped to
its negative by an orthochronous transformation. For smeared tests this argument needs `C` as a
distribution with its support, and the support of `C` in the closed light cone is the
Paley–Wiener–Schwartz theorem, or the finite propagation speed of the Klein–Gordon equation.
Mathlib has the Fourier transform of Schwartz functions and of tempered distributions, but not
the Paley–Wiener–Schwartz theorem, and not energy estimates for the wave equation.

The reflection argument does apply to the smeared tests when both are invariant under a common
time reflection. For real tests, complex conjugation of the Fourier transform turns the past
shell into the future shell, and with the parity of the shell it gives `W(Θf, Θg) = W(g, f)`.
The commutator is then odd under `Θ`, and it vanishes for `Θ`-invariant real tests; covariance
moves the reflection to any frame and any point.

**Interface decision.** Row 8C stays *informal* and is closed with a stated remainder. The proved
part is `commutator_translate_lorentz`, with the nonzero spacelike witness
`commutator_evenBump_spacePoint`. The general locality theorem is left for a module of tempered
distributions with the Paley–Wiener–Schwartz theorem, or for the energy method.

**Proof status.** `twoPoint_timeReversal`, `commutator_timeReversal`,
`commutator_translate_lorentz` and `commutator_evenBump_spacePoint` are proved. Locality for all
spacelike separated real tests is not proved here; QFT08 corrects the judgement that it needs
the Paley–Wiener–Schwartz theorem and proves it.
[Locality.lean](../ProjectAinos/QuantumFieldTheory/FreeField/Locality.lean)

## QFT05. Uniqueness of the realisation of a positive kernel

**Observation.** The imported `YM.Hilbert.Kolmogorov` proves that a positive kernel has a
realisation (`YM.Kernel.host`) and extends bounded maps from it (`Gram.by_bound`), but it does not
prove that two realisations are unitarily equivalent. Without that, "the" one-particle space of
the two-point function is not well defined. The equivalence follows from `by_bound`: a family
with the same inner products has combinations of equal norms, so it extends by an isometry, and
the two isometries are inverse on the dense spans. The same lemma turns every kernel-preserving
bijection of the tests into a unitary operator, which gives the one-particle representation of
the translations and of the orthochronous Lorentz group without a computation in `L²`.

**Interface decision.** The kernel lemmas are stated for any `YM.Kernel.Gram K` in the namespace
`ProjectAinos.QuantumFieldTheory.Gram`, inside the QFT library rather than in `External/YM`, which
stays a faithful import. The one-particle space is the closure of the range of `T`, not
`L²(dπ/E)` itself, because density of the shell restrictions of Schwartz functions is not proved.
The unitary operators are given by existence statements.

**Proof status.** `Gram.exists_equiv`, `Gram.exists_unitary`, `exists_equiv_oneParticleGram`,
`exists_translation_unitary` and `exists_lorentz_unitary` are proved. The group law and the
strong continuity of the representation are not stated.
[OneParticle.lean](../ProjectAinos/QuantumFieldTheory/FreeField/OneParticle.lean)

## QFT06. Reflection positivity by harmonic extension

**Observation.** The reflection positivity of a Gaussian covariance `A⁻¹` is usually proved
through the Markov property of the Gaussian field, or by a Schur complement in the block
decomposition `P ⊔ Z ⊔ θP`. Both need block matrices. The harmonic extension avoids them: with
`u = A⁻¹F` and `w = u ∘ θ`, the vector equal to `w` on `P` and to `u` elsewhere has the quadratic
form `⟨θF, A⁻¹F⟩`. The proof needs that `θ` fixes the sites outside `P ∪ θP`, which is the site
reflection of a periodic lattice through `t = 0` and `t = N`; a bond reflection has no such sites
and is also covered by the lemma.

**Interface decision.** `Lattice.reflection_positive` takes the symmetry, the nonnegative form
and the invertibility of `A` as hypotheses, instead of Mathlib's `PosDef`, whose quadratic form is
written with finitely supported vectors. The lattice model is `ZMod (2N) × S` with a general
symmetric spatial coupling `K` of nonnegative form, so that every torus is an instance. The mass
is any `m ≠ 0`, which makes the operator invertible. The statement concerns the covariance; the
reflection positivity of the Gaussian measure on all functionals is a later step.

**Proof status.** `Lattice.reflection_positive`, `Lattice.latticeOperator_reflection_positive`
and `Lattice.torus_reflection_positive` are proved.
[ReflectionPositivity.lean](../ProjectAinos/QuantumFieldTheory/Lattice/ReflectionPositivity.lean)

## QFT07. The defaults of v0.1

**Observation.** The plan leaves several choices of interface open. Version 0.1 adopts the
following defaults.

1. The tests are the complex Schwartz functions on time-first Minkowski spacetime with the
   pairing `p·x = p₀x₀ − p⃗·x⃗`, and the Fourier transform is `f̃(p) = ∫ e^{i p·x} f(x) d⁴x`, with no
   factors of `2π`.
2. The two-point function `W(f, g)` is conjugate-linear in `f`, as the inner product of
   Mathlib; the bilinear Wightman function is `W(f̄, g)`.
3. The mass is positive, and the shell measure is `dπ/E` without the normalization `(2π)⁻³/2`.
   The massless field is later.
4. Row 8C is closed with a stated remainder: locality is proved for real tests invariant under a
   common time reflection, in any frame and about any point, and the general case waits for the
   Paley–Wiener–Schwartz theorem or the energy method.
5. The one-particle space is the closure of the range of `T` in `L²(dπ/E)`, unique up to unitary
   equivalence among the realisations of `W`. The unitary operators of the Poincaré group are
   given by existence, without the group law or continuity.
6. The lattice of Gate B is periodic in time, `ZMod (2N) × S`, with the site reflection through
   `t = 0` and `t = N`, a general spatial coupling, and `m ≠ 0`; the positivity is that of the
   covariance.
7. Fock space, the `n`-point Wick hierarchy, and the Wightman and Osterwalder–Schrader
   reconstructions remain later milestones of the plan.

**Interface decision.** The library implements these defaults.

**Proof status.** The user accepted all seven defaults on 2026-12-08, together with those of the
other quantum topics of v0.1. Default 4 is superseded by QFT08: row 8C is now *proved*.

## QFT08. Locality by a complex boost, without Paley–Wiener–Schwartz

**Observation.** QFT04 judged that locality for all spacelike separated real tests needs the
support of the Pauli–Jordan distribution, hence the Paley–Wiener–Schwartz theorem or the energy
method. That judgement was wrong: the analytic continuation in a complex boost, the mechanism of
the Bisognano–Wichmann theorem, needs only Cauchy's theorem in one variable and estimates of
ordinary integrals. For tests in the left wedge `|x₀| ≤ −x₁` and momenta in the closed future
cone, the phase `e^{i x·Λ(θ)p}` is bounded for `0 ≤ Im θ ≤ π`, and two integrations by parts give
a decay `(1 + ‖p‖)⁻²` uniform in `θ`. The wedge function `G(θ) = ∫ f̂_θ ĝ_θ dπ/E` is holomorphic
in the strip and invariant under real boosts, so it is constant; its values at `0` and `iπ` are
`W(f, g)` and `W(g, f)` after a point reflection of `f`. A translation to the midpoint and a
spatial rotation put any two small spacelike separated tests into opposite wedges, a partition
of unity handles compact supports, and a truncation that converges in the Schwartz topology
handles the rest. Mathlib has no density of compactly supported smooth functions in the Schwartz
space; the shared module `SmoothGeometry.Fourier.SchwartzTruncation` proves the sequential form,
with every seminorm of `χ(x/(n + 1)) f − f` bounded by `C/(n + 1)`.

**Interface decision.** Row 8C is promoted from *informal* to *proved*, with the scope of all
real Schwartz tests whose closed supports are spacelike separated
(`twoPoint_comm_of_spacelikeSeparated`, `commutator_eq_zero_of_spacelikeSeparated`). The
hypotheses are those of the target: reality of both tests and `SpacelikeSeparated f g`; no
compactness is assumed. The theorem for compact supports is kept as
`twoPoint_comm_of_spacelikeSeparated_of_compact`. The Pauli–Jordan distribution is not
introduced; the reflection results of QFT04 remain as the elementary special case. The
truncation lives in a shared directory because it imports no physics.

**Proof status.** `twoPoint_comm_of_wedge`, `twoPoint_comm_of_near`,
`twoPoint_comm_of_spacelikeSeparated_of_compact`, `SchwartzTruncation.tendsto_truncate`,
`twoPoint_comm_of_spacelikeSeparated` and `commutator_eq_zero_of_spacelikeSeparated` are proved
with the axioms `propext`, `Classical.choice` and `Quot.sound`. The locality of field operators
on a Fock space, and locality for the `n`-point functions, remain with the later milestones.
[Wedge.lean](../ProjectAinos/QuantumFieldTheory/FreeField/Wedge.lean) ·
[SpacelikeLocality.lean](../ProjectAinos/QuantumFieldTheory/FreeField/SpacelikeLocality.lean) ·
[SchwartzTruncation.lean](../ProjectAinos/SmoothGeometry/Fourier/SchwartzTruncation.lean)
