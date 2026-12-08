# Quantum Information: Guide, Proof Map and v0.1 Ledger

Topic 10 follows the provisional plan of
[issue #202](https://github.com/x-oai/ProjectAinos/issues/202), after Nielsen and Chuang's
*Quantum Computation and Quantum Information*. Version 0.1 gives finite quantum systems a
common semantics of channels, instruments and composite systems, and proves the five initial
targets of the plan with it: the closure of channels under composition and tensor products,
entanglement and no-cloning, teleportation, the three-qubit repetition code, and the quantum
Fourier transform with one algorithm. The library is `ProjectAinos/QuantumInformation/`, with
the composite systems and partial traces in `QuantumMechanics/Finite/Composite.lean`, where
Topic 9 shares them. It builds in the mechanics subject of the CI.
[Formalization notes](quantum-information-notes.md)

## Ledger

The ledger gives one status to each initial proof target of the plan, with the vocabulary of
the [mechanics ledger](cinfty-mechanics.md#ledger): *proved* (Lean, no `sorry`, axioms
audited), *proved modulo interface*, *hypothesis*, *evidence* or *informal*. A status is only
promoted. A row is closed when it is *proved*, or when its remark names the proved part and
gives the reason why the rest is not proved.

| Item | Target | Status | Lean declarations, and the scope |
|:---|:---|:---|:---|
| 10A | Channels and instruments, closed under composition and tensor products | proved | `amplify`, `IsCompletelyPositive`, `IsTracePreserving`, `Channel`, `IsCompletelyPositive.comp`, `IsCompletelyPositive.tensor`, `IsTracePreserving.tensor`, `Channel.comp`, `Channel.tensor`, `tensor_kronecker`, `isCompletelyPositive_krausMap`, `isTracePreserving_krausMap`; the checks `unitaryChannel`, `partialTraceRightChannel`, `partialTraceLeftChannel`, `Instrument`, `Instrument.sum_prob`, `ludersInstrument`. Scope: linear maps between full matrix algebras of any finite dimensions; complete positivity by amplification with every finite reference system |
| 10B | Bell marginals and no-cloning | proved | `isDensity_maxEntangled`, `maxEntangled_mul_self`, `partialTraceRight_maxEntangled`, `partialTraceLeft_maxEntangled`, `partialTraceRight_bellState`, `maxMixed_mul_self_ne`, `eq_or_trace_mul_eq_zero_of_clone`, `not_exists_cloner`; the calibration `basisCloner_mem_unitaryGroup`, `basisCloner_clone`. Scope: pure states of any finite dimension, one unitary and one pure blank |
| 10C | Teleportation is the identity channel | proved | `appendChannel`, `teleportInstrument`, `teleportKraus_mul_bellEmbed`, `teleportation`, `teleportation_eq_id`, `amplify_teleportation`, `teleport_prob`. Scope: one qubit, the Bell pair of `maxEntangled (Fin 2)`, the two-bit record of the Bell measurement and the corrections `Z^z X^x` |
| 10D | The three-qubit repetition code | proved | `RepetitionCode.recovery`, `RepetitionCode.recovery_errorOp`, `RepetitionCode.recovery_table`, `RepetitionCode.phaseFlip_mul_encode`, `RepetitionCode.recovery_phaseFlip`, `RepetitionCode.recovery_phaseFlip_ne`. Scope: the error set `{I, X₁, X₂, X₃}` on every encoded state; the counterexample is `Z₁` on the encoded `+` state |
| 10E | A Fourier-transform circuit and an algorithm | proved | `Fourier.qft`, `Fourier.qft_conjTranspose_mul_self`, `Fourier.qft_mulVec`, `Fourier.qft_fromBits`, `Fourier.qft_fromBits_fromBits`, `Fourier.stdAddChar_two_pow_of_le`; `BernsteinVazirani.output_eq`, `BernsteinVazirani.prob_output`, `BernsteinVazirani.hadamardN_conjTranspose_mul_self`. Scope: the circuit identity is the product formula on `n` qubits, with its controlled phases; the algorithm is Bernstein–Vazirani with one oracle query and success probability one |

Count: 5 proved, 0 proved modulo interface, 0 informal.

Closed with a stated remainder: none.

The Choi characterization, distinguishability and fidelity, the Knill–Laflamme criterion,
entropy and the later chapters of the plan are later milestones. [Beyond v0.1](#beyond-v01)

## 10A. Channels and instruments

A linear map `Φ : Mₘ(ℂ) → Mₙ(ℂ)` is completely positive (`IsCompletelyPositive`) when its
amplification `amplify k Φ = id_k ⊗ Φ` maps positive semidefinite matrices to positive
semidefinite matrices for every finite reference system `k : Type`. The amplification acts
blockwise: the block `(a, b)` of `(id_k ⊗ Φ) X` is `Φ` of the block `(a, b)` of `X`, so it needs
no tensor product of linear maps. A `Channel m n` is a completely positive, trace-preserving
map, and it maps states to states (`Channel.isDensity`).

Composition preserves both properties (`IsCompletelyPositive.comp`,
`IsTracePreserving.comp`). The tensor product of maps between different dimensions is
`tensor Φ Ψ = (id ⊗ Ψ) ∘ (Φ ⊗ id)`, and it acts on product operators as
`tensor Φ Ψ (A ⊗ B) = Φ A ⊗ Ψ B` (`tensor_kronecker`). The amplification of `Φ ⊗ id_l` by `k`
is the amplification of `Φ` by `k × l`, reindexed (`amplify_amplifyRight`), so both factors of
the tensor product are completely positive, and so is the product
(`IsCompletelyPositive.tensor`, `IsTracePreserving.tensor`).

A Kraus map `X ↦ ∑ᵢ Kᵢ X Kᵢᴴ` is completely positive, because its amplification is the Kraus
map of the operators `1 ⊗ Kᵢ` (`amplify_krausMap`); it preserves the trace when
`∑ᵢ Kᵢᴴ Kᵢ = 1`. The unitary conjugations and both partial traces are Kraus channels
(`unitaryChannel`, `partialTraceRightChannel`, `partialTraceLeftChannel`). An `Instrument` is
a family of completely positive maps indexed by a finite set of outcomes whose sum preserves the
trace; its outcome probabilities are nonnegative and sum to one, and forgetting the outcome is a
channel (`Instrument.channel`). The Lüders instrument of a projection `P` has the two outcomes
`X ↦ P X P` and `X ↦ (1 - P) X (1 - P)` (`ludersInstrument`).

The composite systems are in `QuantumMechanics.Finite.Composite`: the partial traces, their
Kraus form with the bras of the traced factor, their duality with `A ↦ A ⊗ 1`, and the facts
that marginals and product states of states are states.

## 10B. Entanglement and no-cloning

The maximally entangled state `ω = (1/d) ∑ᵢⱼ |i i⟩⟨j j|` is a pure state
(`isDensity_maxEntangled`, `maxEntangled_mul_self`) whose two marginals are `(1/d)·1`
(`partialTraceRight_maxEntangled`), and `(1/d)·1` is not pure for `d ≥ 2`
(`maxMixed_mul_self_ne`). For the Bell state, `d = 2`, the marginals are `½·1`.

A cloner is a unitary `U` on two copies and a pure blank `β` with `U (ρ ⊗ β) U* = ρ ⊗ ρ`.
Unitary conjugation preserves `tr(XY)` (`trace_conj_mul_conj`), so two pure states cloned by
the same `U` and `β` have an overlap `t = tr(ρ₁ρ₂)` with `t = t²`. Hence the states are
orthogonal, or `t = 1` and they are equal (`eq_of_trace_mul_eq_one`,
`eq_or_trace_mul_eq_zero_of_clone`): two distinct, nonorthogonal pure states have no common
cloner (`not_exists_cloner`). The permutation `|i, j⟩ ↦ |i, (i₀ i) j⟩` is a unitary that clones
every state of the basis with the blank `|i₀⟩⟨i₀|` (`basisCloner_clone`), which calibrates the
statement.

## 10C. Teleportation

The protocol is the composite of two channels. `appendChannel (Fin 2) bellState` adjoins the
Bell pair `A' B` to the input `A`. `teleportInstrument` measures `A A'` in the Bell basis, with
the two-bit outcome `(x, z)`, applies the Pauli correction `Z^z X^x` to `B` and discards
`A A'`. With unnormalized Bell vectors the outcome `(x, z)` applies `Y ↦ ½ K Y Kᴴ`, and the
composite of the Kraus operator `K` with the isometry that adjoins the unnormalized pair is
the identity (`teleportKraus_mul_bellEmbed`). Hence each outcome contributes `¼ ρ`: forgetting
the record, the composite `teleportation` is the identity channel (`teleportation_eq_id`), its
amplification by every reference system is the identity (`amplify_teleportation`), and each
outcome has probability `1/4` whatever the input (`teleport_prob`).

## 10D. The repetition code

Three qubits are indexed by bit strings `Fin 3 → Fin 2`. The encoding is `|b⟩ ↦ |b b b⟩`, the
error `X_k` flips the bit `k`, and the recovery measures the syndrome `(s₀ + s₁, s₁ + s₂)` and
flips the named bit back; it is a Kraus channel (`RepetitionCode.recovery`). The table of the
recovery, a statement about the 256 combinations of error, syndrome, string and logical bit,
is checked by `decide` (`recovery_table`). It gives each Kraus operator after an error on the
code space, and so the exact recovery of every encoded state from each error of
`{I, X₁, X₂, X₃}` (`recovery_errorOp`).

The phase flip `Z_k` acts on the code space as the logical `Z` (`phaseFlip_mul_encode`), which
has syndrome zero. The recovery therefore returns the encoded state with the logical `Z`
applied (`recovery_phaseFlip`), which differs from the encoded state for the input `|+⟩`
(`recovery_phaseFlip_ne`).

## 10E. The quantum Fourier transform and Bernstein–Vazirani

The quantum Fourier transform on `ℤ/N` is `F_{k j} = N^{-1/2} e^{2πi jk/N}`, written with
Mathlib's standard character. It is unitary by the orthogonality of the characters
(`Fourier.qft_conjTranspose_mul_self`), and it is `√N` times Mathlib's inverse discrete Fourier
transform (`Fourier.qft_mulVec`), whose sign convention is the opposite. For `N = 2ⁿ`, with the
bit `l` of weight `2ˡ`, the amplitude factors over the output qubits:
`F|j⟩ = ⊗ₗ (|0⟩ + e^{2πi j 2ˡ/2ⁿ} |1⟩)/√2` (`Fourier.qft_fromBits`). Writing the input in bits
as well, the phase of the output qubit `l` is a product of the phases `e^{2πi 2^{l+m}/2ⁿ}` over
the input bits `m` (`Fourier.qft_fromBits_fromBits`), and the phases with `l + m ≥ n` are
trivial (`Fourier.stdAddChar_two_pow_of_le`). This is the circuit identity: a Hadamard gate on
each qubit, whose sign is the phase with `l + m = n - 1`, and the controlled phases with
`l + m < n - 1`.

Bernstein–Vazirani: the promise is that the oracle computes `f(x) = a·x mod 2` for a hidden
string `a`, given as the phase oracle `O_a |x⟩ = (-1)^{a·x} |x⟩`. The cost measure is the
number of oracle queries, and the circuit `H^{⊗n} O_a H^{⊗n}` makes one. The output convention
is a measurement of the `n` qubits in the computational basis. The circuit maps `|0…0⟩` to
`|a⟩` exactly (`BernsteinVazirani.output_eq`), so the measurement returns `a` with probability
one (`BernsteinVazirani.prob_output`). The proof is the character sum
`∑ₓ (-1)^{u·x} (-1)^{v·x} = 2ⁿ [u = v]` (`sum_sign_mul_sign`), which also shows that `H^{⊗n}` is
unitary; the oracle is unitary too.

## Proof map

| Module | Rows | Imports in the project |
| --- | --- | --- |
| `QuantumMechanics.Finite.Composite` | 10A (shared with Topic 9) | `Finite.State` |
| `QuantumInformation.Channel` | 10A | `Finite.Composite` |
| `QuantumInformation.Kraus` | 10A | `QuantumInformation.Channel`, `Finite.Measurement` |
| `QuantumInformation.Entanglement` | 10B | `Finite.Composite` |
| `QuantumInformation.NoCloning` | 10B | `Finite.Composite` |
| `QuantumInformation.Teleportation` | 10C | `QuantumInformation.Entanglement`, `QuantumInformation.Kraus` |
| `QuantumInformation.RepetitionCode` | 10D | `QuantumInformation.Kraus`, `Finite.Examples` |
| `QuantumInformation.Fourier` | 10E | `Finite.State` |
| `QuantumInformation.BernsteinVazirani` | 10E | `Finite.State` |

The typed pins of every public statement are in `checks/QuantumInformationAPI.lean`, which also
audits the axioms of every `QuantumInformation` and `QuantumMechanics.Finite` declaration it
imports. Every proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## Beyond v0.1

The plan's later parts are not started:

- **10.1, the rest:** the Schmidt decomposition, entanglement measures, and the oracle and
  gate-cost models of general circuits.
- **10.2, the rest:** a typed circuit language with wiring, phase estimation, amplitude
  amplification and physical gate sets.
- **10.3, the rest:** the Choi and Stinespring characterizations, feed-forward of classical
  outcomes in general, and trace-nonincreasing operations as a class of their own.
- **10.4–10.6:** trace distance and fidelity, the Knill–Laflamme criterion, stabilizer codes and
  fault tolerance, and entropy and communication.

The defaults that version 0.1 adopts for the choices the plan leaves open, accepted on
2026-12-08, are recorded in
[QI08](quantum-information-notes.md#qi08-the-defaults-of-v01).
