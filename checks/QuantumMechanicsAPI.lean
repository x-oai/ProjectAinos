module

import ProjectAinos.QuantumMechanics.Pauli
import Lean.Util.CollectAxioms

/-! Public API and transitive axiom audit for the qubit prototype. -/

open ProjectAinos.QuantumMechanics.Qubit

example (v w : Ket) :
    pairing v w = inner ℂ (WithLp.toLp 2 v : Hilbert) (WithLp.toLp 2 w : Hilbert) :=
  pairing_eq_inner v w

example (v : NonzeroKet) :
    Module.finrank ℂ (LinearMap.range (projector v).mulVecLin) = 1 :=
  projector_finrank v

example (v w : NonzeroKet) :
    projector v = projector w ↔ Projectivization.mk' ℂ v = Projectivization.mk' ℂ w :=
  projector_eq_iff_ray v w

example (c : ℂ) (hc : c ≠ 0) (v : NonzeroKet) (A : Operator) :
    expectation (rescale c hc v) A = expectation v A :=
  expectation_rescale c hc v A

example (v : NonzeroKet) (A : Operator) :
    (vectorState v).functional A = expectation v A :=
  vectorState_expectation v A

example (v : NonzeroKet) (A : Observable) : (expectation v A).im = 0 :=
  expectation_real v A

noncomputable example : Ray ≃ RankOneProjector := rayEquivRankOneProjectors

example (r : Ray) : (rayEquivRankOneProjectors r : Operator) = rayProjector r := rfl

example (v : NonzeroKet) :
    rayEquivRankOneProjectors (Projectivization.mk' ℂ v) = (projector v : Operator) := rfl

example : Function.Injective rayState := rayState_injective

example (v : NonzeroKet) (axis : Fin 3) (plus : Bool) :
    probability (vectorState v) (pauliProjection axis plus) =
      (1 + (if plus then 1 else -1) * (expectation v (pauli axis)).re) / 2 :=
  pauli_born v axis plus

example (s : State) (axis : Fin 3) (plus : Bool) :
    probability s (pauliProjection axis plus) ∈ Set.Icc (0 : ℝ) 1 :=
  pauli_probability_mem_Icc s axis plus

example (s : State) (axis : Fin 3) :
    probability s (pauliProjection axis true) +
      probability s (pauliProjection axis false) = 1 :=
  pauli_probabilities_sum s axis

example :
    probability (vectorState yPlusKet) (pauliProjection 1 true) = 1 ∧
    probability (vectorState yPlusKet) (pauliProjection 1 false) = 0 :=
  yPlus_probabilities

#print axioms rayEquivRankOneProjectors
#print axioms vectorState_expectation
#print axioms pauli_probability_mem_Icc
#print axioms yPlus_probabilities

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if (`ProjectAinos.QuantumMechanics).isPrefixOf (privateToUserName name) then
      count := count + 1
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  unless count > 0 do
    throwError "No QuantumMechanics declarations were imported by the root"
  logInfo m!"Quantum axiom audit passed for {count} declarations."
