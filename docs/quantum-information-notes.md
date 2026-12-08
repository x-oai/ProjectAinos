# Quantum Information Formalization Notes

These notes record the mathematical distinctions and modelling decisions made explicit by
the Lean development of Topic 10. Each entry gives the observation, its effect on the public
interface, and the proof status. The plan is
[issue #202](https://github.com/x-oai/ProjectAinos/issues/202); the guide presents the
statements and their proofs. [Guide and ledger](quantum-information.md)

## QI01. Complete positivity by blockwise amplification

**Observation.** Complete positivity quantifies over all reference systems, so it needs the
map `id_k ⊗ Φ` for every finite `k`. Mathlib has the Kronecker product of matrices but no
tensor product of linear maps between matrix algebras in a form that keeps the index types.
The amplification is, however, a blockwise operation: the block `(a, b)` of `(id_k ⊗ Φ) X` is
`Φ` of the block `(a, b)` of `X`. Defined this way, every identity between amplifications is
an equality of entries that holds by definition, up to a reindexing of the product types.

**Interface decision.** `amplify k Φ` is defined blockwise, and `IsCompletelyPositive Φ`
quantifies over every `k : Type` with `Fintype` and `DecidableEq`. The tensor product of maps
is `tensor Φ Ψ = amplify n Ψ ∘ amplifyRight m' Φ`, and `amplifyRight` is reduced to `amplify`
by the reindexing `assocSwap`. Choi's theorem, which would reduce the quantifier to one
reference system, is not needed and not stated.

**Proof status.** `IsCompletelyPositive.comp`, `IsCompletelyPositive.tensor`,
`IsTracePreserving.tensor` and `tensor_kronecker` are proved.
[Channel.lean](../ProjectAinos/QuantumInformation/Channel.lean)

## QI02. Partial traces are Kraus maps

**Observation.** The partial trace over the second factor is the Kraus map of the bras
`1 ⊗ ⟨k|`, and `∑ₖ (1 ⊗ ⟨k|)ᴴ (1 ⊗ ⟨k|) = 1`. Its positivity, its complete positivity and its
trace preservation all follow from the Kraus form, and so does the same for the first factor.
The bra `braRight m k` does not determine the index type `m` of the remaining factor.

**Interface decision.** The partial traces and the bras live in
`QuantumMechanics.Finite.Composite`, which imports only `Finite.State`, so Topic 9 can use them
without the channel layer. Following the convention of the repository for index types that the
other arguments do not determine, `braRight m k`, `braLeft n i` and `appendMap m σ` take that
index type explicitly.

**Proof status.** `partialTraceRight_eq_sum`, `isDensity_partialTraceRight`,
`trace_partialTraceRight_mul` and `partialTraceRightChannel_apply` are proved, with their
left-hand versions. [Composite.lean](../ProjectAinos/QuantumMechanics/Finite/Composite.lean)

## QI03. No-cloning needs a pure blank

**Observation.** With a unitary `U` and a blank `β`, the overlaps of two cloned states satisfy
`t · tr(β²) = t²`, where `t = tr(ρ₁ρ₂)`. A pure blank gives `t = t²` and the dichotomy of the
plan. A mixed blank gives `t ∈ {0, tr(β²)}`, which is weaker; the plan fixes a common blank
state, and the statement takes it pure. The second alternative, `t = 1`, forces `ρ₁ = ρ₂`
through `tr((ρ₁ − ρ₂)²) = 0`, so the pure states need no vector representatives.

**Interface decision.** The theorem is stated for density matrices `ρ` with `ρ² = ρ`, in
`unitaryGroup (n × n) ℂ`, with the conjugation `U X U*` written as in Topic 7.

**Proof status.** `eq_or_trace_mul_eq_zero_of_clone`, `not_exists_cloner` and the calibration
`basisCloner_clone` are proved. [NoCloning.lean](../ProjectAinos/QuantumInformation/NoCloning.lean)

## QI04. Teleportation without square roots

**Observation.** The Bell state as a density matrix is `½ |e⟩⟨e|` with the unnormalized vector
`e = |00⟩ + |11⟩`, and the Bell projectors are `½ |β_o⟩⟨β_o|` with unnormalized Bell vectors.
The factors `1/√2` of the usual Kraus operators therefore combine into one factor `½` in each
operation, and the composite of the correction, the Bell bra and the embedding of `e` is the
identity. No square root enters the proof.

**Interface decision.** The protocol is the composite channel
`teleportInstrument.channel.comp (appendChannel (Fin 2) bellState _)`, so its two parts are
channels on their own and the two-bit record is the outcome type of an `Instrument`. The
operation of outcome `o` is `(1/2) •` the Kraus map of `Z^z X^x (⟨β_o| ⊗ 1)`.

**Proof status.** `teleportation_eq_id`, `amplify_teleportation` and `teleport_prob` are
proved. [Teleportation.lean](../ProjectAinos/QuantumInformation/Teleportation.lean)

## QI05. The repetition code by a finite table

**Observation.** Each Kraus operator of the recovery, after an error, maps the code space to
itself or to zero. The case analysis is a statement about bit strings: for an error `e`, a
syndrome `σ`, a string `s` and a logical bit `b`, the corrected string is a code word with the
measured syndrome exactly when `σ` is the syndrome of `e` and `s` is a code word. It has
`4 · 4 · 8 · 2 = 256` cases, and `decide` checks it at once. The phase flip `Z_k` is not an
error the code detects: on the code space it equals the logical `Z`.

**Interface decision.** Bit strings are functions `Fin 3 → Fin 2`, the errors are
`Option (Fin 3)` with `none` the identity, and the error operators are permutation matrices of
the bit flips. The counterexample uses the encoded `Examples.xPlus` of Topic 7.

**Proof status.** `recovery_table`, `recovery_errorOp` and `recovery_phaseFlip_ne` are proved.
[RepetitionCode.lean](../ProjectAinos/QuantumInformation/RepetitionCode.lean)

## QI06. The Fourier circuit is the product formula

**Observation.** Mathlib's discrete Fourier transform `ZMod.dft` uses the character
`e^{−2πi jk/N}` and no normalization, and its inverse carries the factor `1/N`. The quantum
Fourier transform of Nielsen and Chuang uses `e^{+2πi jk/N}/√N`, so it is `√N` times Mathlib's
inverse transform. The circuit identity of the plan is the product formula: for `N = 2ⁿ` each
output qubit is in the state `(|0⟩ + e^{2πi j 2ˡ/2ⁿ} |1⟩)/√2`, and the phase factors into
controlled phases of the input bits. The radix-2 recursion of the fast Fourier transform is a
different factorization of the same matrix; it is not stated.

**Interface decision.** `Fourier.qft N` is a matrix indexed by `ZMod N` and built from
`ZMod.stdAddChar`. Bit strings enter through `fromBits c = ∑ₗ cₗ 2ˡ` in `ZMod (2ⁿ)`, with
the bit `l` of weight `2ˡ`.

**Proof status.** `qft_conjTranspose_mul_self`, `qft_mulVec`, `qft_fromBits` and
`qft_fromBits_fromBits` are proved. [Fourier.lean](../ProjectAinos/QuantumInformation/Fourier.lean)

## QI07. The promise, the cost and the output of Bernstein–Vazirani

**Observation.** The plan asks for an algorithm with its promise, cost measure and output
convention. For Bernstein–Vazirani the promise is that `f(x) = a·x mod 2`, given as a phase
oracle; the cost is one query; and the output is a computational-basis measurement. The
success probability is one, so the bound is exact. The character sum over bit strings is a
product of sums over one bit, `Finset.prod_univ_sum`.

**Interface decision.** The circuit is the explicit product `H^{⊗n} O_a H^{⊗n}` applied to the
basis vector of `0`; it contains the oracle once, which is the cost. The Hadamard tensor power
is the matrix `2^{−n/2} (−1)^{x·y}`, and its unitarity is proved, as is the oracle's.

**Proof status.** `output_eq`, `prob_output`, `hadamardN_conjTranspose_mul_self` and
`oracle_conjTranspose_mul_self` are proved.
[BernsteinVazirani.lean](../ProjectAinos/QuantumInformation/BernsteinVazirani.lean)

## QI08. The defaults of v0.1

**Observation.** The plan leaves several choices of interface open. Version 0.1 adopts the
following defaults.

1. Complete positivity is defined by amplification with every finite reference system in
   `Type`; the Choi and Stinespring characterizations are later.
2. Composite systems are indexed by `m × n` with the first factor on the left; the
   amplification `id_k ⊗ Φ` puts the reference system on the left, and the partial traces
   over either factor are both available.
3. A channel is a completely positive, trace-preserving map between full matrix algebras. An
   instrument is a family of completely positive maps indexed by a finite outcome type whose sum
   preserves the trace; the outcome record is that type.
4. The quantum Fourier transform uses `e^{+2πi jk/N}/√N`, which is `√N` times Mathlib's inverse
   transform; on qubits the bit `l` has weight `2ˡ`.
5. The cost of an algorithm is its number of oracle queries; gate counts are read off the
   circuit identity and not formalized as a cost model.
6. Errors are operators applied to the encoded state, and correctability is stated for a
   given recovery channel; the Knill–Laflamme criterion is later.

**Interface decision.** The library implements these defaults.

**Proof status.** The user accepted all six defaults on 2026-12-08, together with those of the
other quantum topics of v0.1.
