/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumMechanics.Finite.State
public import ProjectAinos.QuantumMechanics.Qubit

/-! # The qubit states as finite states

The earlier qubit module `ProjectAinos.QuantumMechanics.Qubit` defines states of `M₂(ℂ)`,
vector states and rays, and classifies the rank-one projections. Here its states are
identified with `Finite.State (Fin 2)`, and the extreme qubit states are shown to be exactly
the vector states `Set.range rayState`. This is the purity classification that the qubit
module left open.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace ProjectAinos.QuantumMechanics.Qubit

/-- The qubit states are the finite states on `Fin 2`. -/
def stateEquiv : State ≃ Finite.State (Fin 2) where
  toFun s := ⟨s.functional, s.normalized, s.positive⟩
  invFun s := ⟨s.functional, s.normalized, s.positive⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem stateEquiv_functional (s : State) :
    (stateEquiv s).functional = s.functional := rfl

/-- The density matrix of a vector state is its projector. -/
theorem densityOf_vectorState (v : NonzeroKet) :
    Finite.densityOf (vectorState v).functional = projector v := by
  have : (vectorState v).functional = Finite.traceFunctional (projector v) := rfl
  rw [this, Finite.densityOf_traceFunctional]

/-- **Purity of qubit states.** A qubit state is extreme in the convex set of states exactly
when it is a vector state. -/
theorem mem_extremePoints_iff_mem_range_rayState (s : State) :
    s.functional ∈ (Finite.stateSet (Fin 2)).extremePoints ℝ ↔ s ∈ Set.range rayState := by
  rw [← stateEquiv_functional, Finite.State.mem_extremePoints_iff, stateEquiv_functional]
  constructor
  · intro hr
    have hρ : Finite.IsDensity (Finite.densityOf s.functional) := (stateEquiv s).isDensity
    let P : RankOneProjector := ⟨Finite.densityOf s.functional, hρ.1.isHermitian,
      Finite.IsDensity.mul_self_of_rank_eq_one hρ hr, hr⟩
    obtain ⟨v, hv⟩ := exists_projector P
    refine ⟨Projectivization.mk' ℂ v, ?_⟩
    rw [rayState_mk]
    refine State.ext (LinearMap.ext fun A => ?_)
    rw [vectorState_expectation, ← trace_projector_mul, hv]
    exact Finite.trace_densityOf_mul s.functional A
  · rintro ⟨r, rfl⟩
    induction r using Projectivization.ind with | h v hv =>
      change (Finite.densityOf (vectorState ⟨v, hv⟩).functional).rank = 1
      rw [densityOf_vectorState]
      exact projector_finrank ⟨v, hv⟩

/-- The extreme qubit states are the vector states. -/
theorem extremeStates_eq_range_rayState :
    {s : State | s.functional ∈ (Finite.stateSet (Fin 2)).extremePoints ℝ} =
      Set.range rayState :=
  Set.ext mem_extremePoints_iff_mem_range_rayState

end ProjectAinos.QuantumMechanics.Qubit
