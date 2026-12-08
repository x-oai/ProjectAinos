# P⊗AI (Project Ainos)

*Final answer to Hilbert's sixth problem*

P⊗AI is pronounced `poai`.

**P⊗AI (Project Ainos)** is a *proof of artificial intelligence* project that seeks to demonstrate AI's capacity for rigorous scientific reasoning through machine-checked proofs.
Taking Hilbert's sixth problem as its starting point, it aims to formalize the whole of theoretical physics in Lean 4.
The proof library makes each theory's assumptions explicit and connects its results to other theories through special cases and limits.

## v0.1 milestone

v0.1 is a first pass through Topics 1–10, ending with quantum information.
It builds on the existing work in Topics 1–5 and calls for core definitions
and representative results checked in Lean for each of Topics 6–10. The topic
plans record the remaining proof obligations. Full textbook coverage and the
advanced targets in each plan belong to later milestones.

The milestone's Lean requirement is met. Each of Topics 6–10 has a guide with a
v0.1 ledger, and 29 of the 30 ledger rows are proved. The remaining row, general
locality of the free field (8C), is closed with a stated remainder. The defaults
for the open interface choices, accepted on 2026-12-08, are recorded at the end
of each topic's notes.

## Table of Contents

### 1. Thermodynamics (Lieb–Yngvason 2.0)

The Lean library derives entropy from adiabatic accessibility, tracks conserved quantities
through mixing and chemical reactions, and constructs an operational ideal-gas model.
[Mathematical guide](docs/thermodynamics.md) · [Models and counterexamples](docs/thermodynamics-models.md)

### 2–5. Mechanics and classical field theory (Landau–Lifshitz 2.0)

The program is complete for Volumes 1 and 2. Lean proofs cover all 52 section targets in
*Mechanics* and all 119 in *The Classical Theory of Fields*. Each ledger records the
hypotheses and scope of the result for each textbook section.

| Topic and proof guide | Textbook sections and ledger | Selected results |
| --- | --- | --- |
| 2. [Mechanics](docs/mechanics.md) | [Vol. 1, §§1–52](docs/cinfty-mechanics.md#ledger) | Least action and conservation laws, scattering, oscillations, rigid bodies, Hamiltonian mechanics and action–angle variables |
| 3. [Special relativity](docs/special-relativity.md) | [Vol. 2, §§1–14](docs/cinfty-special-relativity.md#ledger) | Lorentz transformations, proper time, relativistic collisions and invariant mass-shell measures |
| 4. [Electrodynamics](docs/electrodynamics.md) | [Vol. 2, §§15–80](docs/cinfty-electrodynamics.md#ledger) | Lorentz force, Maxwell equations, diffraction, retarded fields, radiation reaction and scattering |
| 5. [General relativity](docs/general-relativity.md) | [Vol. 2, §§81–119](docs/cinfty-general-relativity.md#ledger) | Einstein equations, Schwarzschild and Kerr fields, gravitational radiation, spherical collapse and cosmological perturbations |

### 6. Classical statistical mechanics (Goldstein–Lebowitz 2.0)

The program starts with Hamiltonian phase volume and the Boltzmann entropy of a
macrostate. It asks when typical systems spend most of their time in equilibrium and how
the ideal-gas entropy and adiabatic comparison of Topic 1 emerge in the thermodynamic
limit. For v0.1 the Lean library proves the six core statements of the plan for finite
systems. They are the microcanonical measure and its invariance, and the Boltzmann entropy
with additivity for independent systems. They include equilibrium dominance in a divided
box, equilibrium residence without ergodicity, and the conditional H-theorem. The sixth is
the invariance of the Gibbs entropy. Finite models show what phase-volume invariance does
not give: relaxation from every state, monotone Boltzmann entropy, or a changing Gibbs
entropy. [Guide and v0.1 ledger](docs/statistical-mechanics.md#ledger) ·
[Six-part outline and references](docs/research-overview.md#classical-statistical-mechanics)

### 7. Quantum mechanics (Sakurai 2.0)

Starting from the qubit prototype, the program develops states, observables, Born
probabilities, and unitary dynamics for finite systems. It then follows Sakurai and
Napolitano through angular momentum and symmetry, approximation methods, scattering,
identical particles, and relativistic wave equations. For v0.1 the Lean library proves the
four initial targets of the plan for finite systems. A state of a full matrix algebra has a
unique density matrix, and it is pure exactly when that matrix has rank one. Born
probabilities are normalized, the state update holds for outcomes of positive probability,
and the Schrödinger and Heisenberg pictures agree. In an affine chart of the qubit ray
space, the Fubini–Study Poisson bracket of expectations is the expectation of the
commutator, and the projected Schrödinger flow is Hamiltonian. `SU(2)` covers `SO(3)` with
kernel `{±1}`, two spins split into a singlet and a triplet, and the trace forbids a finite
canonical commutation relation. [Guide and v0.1 ledger](docs/quantum-mechanics.md#ledger) ·
[Provisional plan (#200)](https://github.com/x-oai/ProjectAinos/issues/200)

### 8. Quantum field theory (Weinberg 2.0)

The program begins with the Wightman axioms and follows Weinberg's three volumes
through scattering and renormalization, gauge and effective field theories, and
supersymmetry. The constructive program then studies regulated models, continuum
limits, and Osterwalder–Schrader reconstruction. For v0.1 the Lean library proves the
two-point package of the free massive scalar field and the first step of the Euclidean
program. The two-point function is the inner product of the Fourier transforms of the tests
restricted to the mass shell. It is continuous, Hermitian and positive, invariant under
translations and orthochronous Lorentz transformations, supported in the forward spectrum, and
annihilated by the Klein–Gordon operator. The commutator of real tests is odd under time
reversal, so tests invariant under a common time reflection commute in every frame. The general
locality theorem needs the Paley–Wiener–Schwartz theorem, which Mathlib lacks, and that row is
closed with a stated remainder. The positive kernel determines the one-particle space up to
unitary equivalence, and the Poincaré transformations act on it by unitary operators. The
lattice Gaussian covariance `(m² − Δ)⁻¹` on a periodic lattice is reflection positive.
[Guide and v0.1 ledger](docs/quantum-field-theory.md#ledger) ·
[Provisional plan (#46)](https://github.com/x-oai/ProjectAinos/issues/46)

### 9. Quantum statistical mechanics (Tasaki 2.0)

This topic combines the ensemble questions of Topic 6 with the quantum dynamics of
Topic 7. It starts with finite energy shells and studies equilibrium typicality
and the dynamical conditions for thermalization. Local equivalence of ensembles
and thermodynamic limits connect these questions to Topic 1. For v0.1 the Lean library proves
the initial targets of the plan for finite systems. The microcanonical and Gibbs states are
stationary density matrices. A uniformly distributed unit vector of an energy shell has the
mean projector `P_I/D`, and an observable with small microcanonical mean is small on most such
vectors. For noninteracting two-level sites the excitation count of a block has the
hypergeometric law, with a finite-size concentration bound that is uniform in the environment.
The infinite-time average of a state is its dephasing in the energy eigenspaces, which keeps the
coherences of a degenerate level, and a stationary configuration stays out of equilibrium. The
block marginals converge to a product Gibbs state when the excitation density tends to
`ν ∈ (0, 1)`, with an inverse temperature that is negative for `ν > 1/2`.
[Guide and v0.1 ledger](docs/quantum-statistical-mechanics.md#ledger) ·
[Provisional plan (#201)](https://github.com/x-oai/ProjectAinos/issues/201)

### 10. Quantum information (Nielsen-Chuang 2.0)

This topic uses the finite quantum systems of Topic 7 to give circuits, measurements,
and noisy channels a common mathematical semantics. It develops quantum algorithms,
communication protocols, and error correction. Quantum entropy and distinguishability
also give tools for comparing subsystem states in Topic 9. For v0.1 the Lean library proves
the five initial targets of the plan for finite systems. Completely positive, trace-preserving
maps are closed under composition and tensor products between any dimensions, and unitary
gates, partial traces and the Lüders instrument are examples. The Bell state has maximally
mixed marginals, and two distinct, nonorthogonal pure states have no common cloner.
Teleportation, with the two-bit record discarded, is the identity channel, also on inputs
entangled with a reference. The three-qubit repetition code corrects every single bit flip and
not a phase flip. The quantum Fourier transform is unitary and factors into the qubit circuit,
and the Bernstein–Vazirani circuit finds the hidden string with one query and probability one.
[Guide and v0.1 ledger](docs/quantum-information.md#ledger) ·
[Provisional plan (#202)](https://github.com/x-oai/ProjectAinos/issues/202)

## Further reading

- [Research overview and references](docs/research-overview.md) gives the field-theory results by subject and links to the individual proofs.
- [Shared smooth algebra and geometry](docs/shared-smooth-algebra-and-geometry.md) and the [Courant–Hilbert correspondence](docs/courant-hilbert.md) describe the mathematical foundations.
- The quantum prototypes cover a [qubit](docs/quantum-mechanics-prototype.md) and a [scalar smeared field](docs/quantum-field-theory-prototype.md).
- The [documentation index](docs/README.md) links to the proof maps, implementation history, and handbook build instructions.

## Textbook references

The “2.0” labels name Project Ainos's research programs. Topic 1 draws on
E. H. Lieb and J. Yngvason, *The Physics and Mathematics of the Second Law of
Thermodynamics*, *Physics Reports* 310(1) (1999), pp. 1–96.
[Published article](https://doi.org/10.1016/S0370-1573(98)00082-9) ·
[Open preprint](https://arxiv.org/abs/cond-mat/9708200)

Topic 2 follows L. D. Landau and E. M. Lifshitz's *Mechanics*, Volume 1 of the
*Course of Theoretical Physics*, 3rd English edition (1976).
[Publisher's catalogue](https://shop.elsevier.com/books/mechanics/landau/978-0-08-050347-9)

Topics 3, 4, and 5 follow Chapters I–II, III–IX, and X–XIV, respectively, of
Landau and Lifshitz's *The Classical Theory of Fields*, Volume 2 of the
*Course of Theoretical Physics*, 4th revised English edition.
[Publisher's catalogue](https://shop.elsevier.com/books/the-classical-theory-of-fields/landau/978-0-08-025072-4) ·
[Chapter correspondence](docs/landau-lifshitz.md#special-relativity)

Topic 7 follows J. J. Sakurai and Jim Napolitano, *Modern Quantum Mechanics*,
3rd edition. [Textbook](https://doi.org/10.1017/9781108587280)

Topic 8 follows Steven Weinberg, *The Quantum Theory of Fields*, Volumes I–III.
[I. Foundations](https://www.cambridge.org/core/books/quantum-theory-of-fields/22986119910BF6A2EFE42684801A3BDF) ·
[II. Modern Applications](https://www.cambridge.org/core/books/quantum-theory-of-fields/0E0C89894938BE38EE0BCCDB1BC857E5) ·
[III. Supersymmetry](https://www.cambridge.org/core/books/quantum-theory-of-fields/BF857EF8D16BC77134395EA8FB22D5CE)

Topic 9 draws on Hal Tasaki's work on equilibrium typicality and thermalization.
[Revised §4.1 of *Statistical Mechanics I*](https://haltasaki.github.io/books/SM/section41.html) ·
[Equilibrium typicality and thermalization](https://arxiv.org/abs/1507.06479)

Topic 10 follows Michael A. Nielsen and Isaac L. Chuang, *Quantum Computation
and Quantum Information*, 10th anniversary edition. [Textbook](https://doi.org/10.1017/CBO9780511976667)

## License

[Apache License 2.0](LICENSE) · [Copyright notice](NOTICE)
