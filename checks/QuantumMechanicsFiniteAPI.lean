module

import ProjectAinos.QuantumMechanics.Finite.Commutator
import ProjectAinos.QuantumMechanics.Finite.Examples
import ProjectAinos.QuantumMechanics.Finite.ProjectiveChart
import ProjectAinos.QuantumMechanics.Finite.QubitBridge
import ProjectAinos.QuantumMechanics.Finite.SpinRotation
import ProjectAinos.QuantumMechanics.Finite.TwoSpin
import Lean.Util.CollectAxioms

/-! Public API and transitive axiom audit for finite-dimensional quantum mechanics
(Topic 7, rows 7A–7D). -/

open Matrix
open scoped ComplexOrder Kronecker
open ProjectAinos.QuantumMechanics
open ProjectAinos.QuantumMechanics.Finite

/-! ### 7A: states and density matrices -/

noncomputable example (n : Type) [Fintype n] [DecidableEq n] : State n ≃ DensityMatrix n :=
  densityEquiv n

example {n : Type} [Fintype n] [DecidableEq n] (s : State n) :
    ∃! ρ : Matrix n n ℂ, IsDensity ρ ∧ ∀ A, s.functional A = (ρ * A).trace :=
  s.existsUnique_density

example {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    ∃ (U : unitaryGroup n ℂ) (e : n → ℝ),
      ρ = (U : Matrix n n ℂ) * diagonal (fun i => (e i : ℂ)) * star (U : Matrix n n ℂ) ∧
      (∀ i, 0 ≤ e i) ∧ ∑ i, e i = 1 ∧ ρ.rank = Fintype.card {i // e i ≠ 0} :=
  hρ.exists_spectral

example {n : Type} [Fintype n] [DecidableEq n] : Convex ℝ (densitySet n) := convex_densitySet

example {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} :
    ρ ∈ (densitySet n).extremePoints ℝ ↔ IsDensity ρ ∧ ρ.rank = 1 :=
  mem_extremePoints_densitySet

example {n : Type} [Fintype n] [DecidableEq n] (s : State n) :
    s.functional ∈ (stateSet n).extremePoints ℝ ↔ (densityOf s.functional).rank = 1 :=
  s.mem_extremePoints_iff

example {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hr : ρ.rank = 1) : ρ * ρ = ρ :=
  hρ.mul_self_of_rank_eq_one hr

noncomputable example : Qubit.State ≃ State (Fin 2) := Qubit.stateEquiv

example : {s : Qubit.State | s.functional ∈ (stateSet (Fin 2)).extremePoints ℝ} =
    Set.range Qubit.rayState :=
  Qubit.extremeStates_eq_range_rayState

/-! ### 7B: spectral measurements and dynamics -/

example {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∑ x ∈ spectrumSet hA, eigenProjection hA x = 1 :=
  sum_eigenProjection hA

example {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {x y : ℝ} (h : x ≠ y) : eigenProjection hA x * eigenProjection hA y = 0 :=
  eigenProjection_mul_of_ne hA h

example {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (c : ℂ) : NormedSpace.exp (c • A) =
      ∑ x ∈ spectrumSet hA, Complex.exp (c * x) • eigenProjection hA x :=
  exp_smul_eq_sum hA c

example {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (h : P * P = P) :
    (P.rank : ℂ) = P.trace :=
  rank_eq_trace_of_mul_self h

example {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {ρ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (M : ProjectiveMeasurement ι n) : ∑ i, born ρ (M.proj i) = 1 :=
  sum_born hρ M

example {n : Type} [Fintype n] [DecidableEq n] {ρ A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (ρ * A).trace.re = ∑ x ∈ spectrumSet hA, x * born ρ (eigenProjection hA x) :=
  trace_mul_re_eq_sum_born hA

example {n : Type} [Fintype n] [DecidableEq n] {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hP : IsProjection P) (hp : 0 < born ρ P) :
    IsDensity (luders ρ P) ∧ born (luders ρ P) P = 1 :=
  ⟨isDensity_luders hρ hP hp, born_luders hρ hP hp⟩

example {n : Type} [Fintype n] [DecidableEq n] {ρ P : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hP : IsProjection P) (hp : born ρ P = 0) : ¬ IsDensity (luders ρ P) :=
  not_isDensity_luders hρ hP hp

example {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ħ s t : ℝ) : evolution ħ H t ∈ unitaryGroup n ℂ ∧
      evolution ħ H (s + t) = evolution ħ H s * evolution ħ H t :=
  ⟨evolution_mem_unitaryGroup hH ħ t, evolution_add hH ħ s t⟩

example {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ħ t : ℝ) (i j : n) :
    HasDerivAt (fun t => evolution ħ H t i j)
      ((-(Complex.I / ħ) • (H * evolution ħ H t)) i j) t :=
  hasDerivAt_evolution hH ħ t i j

example {n : Type} [Fintype n] [DecidableEq n] (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ)
    (ρ A : Matrix n n ℂ) :
    (schrodinger ħ H t ρ * A).trace = (ρ * heisenberg ħ H t A).trace :=
  trace_schrodinger_mul ħ H t ρ A

example {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {v : n → ℂ} {E : ℝ} (hv : H *ᵥ v = (E : ℂ) • v) (ħ t : ℝ) :
    schrodinger ħ H t (vecMulVec v (star v)) = vecMulVec v (star v) :=
  schrodinger_vecMulVec_of_mulVec_eq hH hv ħ t

example {ħ : ℝ} (hħ : ħ ≠ 0) (ω t : ℝ) :
    (schrodinger ħ (Examples.precessionHamiltonian ħ ω) t Examples.xPlus *
      Qubit.pauli 0).trace = Real.cos (ω * t) :=
  Examples.precession_expectation_x hħ ω t

example (ħ ω t : ℝ) :
    schrodinger ħ (Examples.precessionHamiltonian ħ ω) t Examples.ketZero = Examples.ketZero :=
  Examples.schrodinger_ketZero ħ ω t

example : born Examples.ketZero Examples.projOne = 0 ∧
    ¬ IsDensity (luders Examples.ketZero Examples.projOne) :=
  ⟨Examples.born_ketZero_projOne, Examples.not_isDensity_luders_ketZero_projOne⟩

/-! ### 7C: the projective chart -/

example (ħ : ℝ) (f g : ProjectiveChart.Chart) :
    (ProjectiveChart.fubiniStudy ħ).bracket f g = ProjectiveChart.fsBracketXY ħ *
      (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation 0 f *
          ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation 1 g -
        ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation 1 f *
          ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation 0 g) :=
  ProjectiveChart.fubiniStudy_bracket ħ f g

example {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (p : Fin 2 → ℝ) :
    (ProjectiveChart.expectation A : (Fin 2 → ℝ) → ℝ) p =
      (star (ProjectiveChart.chartKet p) ⬝ᵥ (A *ᵥ ProjectiveChart.chartKet p)).re /
        (star (ProjectiveChart.chartKet p) ⬝ᵥ ProjectiveChart.chartKet p).re :=
  ProjectiveChart.expectation_val hA p

example {ħ : ℝ} (hħ : ħ ≠ 0) {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (ProjectiveChart.fubiniStudy ħ).bracket (ProjectiveChart.expectation A)
        (ProjectiveChart.expectation B) =
      ProjectiveChart.expectation ((Complex.I * ħ)⁻¹ • (A * B - B * A)) :=
  ProjectiveChart.bracket_expectation hħ hA hB

example {ħ : ℝ} (hħ : ħ ≠ 0) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    {v : ℝ → Fin 2 → ℂ} {t : ℝ} (hv : HasDerivAt v (-(Complex.I / ħ) • (H *ᵥ v t)) t)
    (h0 : v t 0 ≠ 0) :
    HasDerivAt (fun s => (v s 1 / v s 0).re)
        (((ProjectiveChart.fubiniStudy ħ).bracket ProjectiveChart.cx
          (ProjectiveChart.expectation H) : (Fin 2 → ℝ) → ℝ)
          (ProjectiveChart.chartPoint (v t 1 / v t 0))) t ∧
      HasDerivAt (fun s => (v s 1 / v s 0).im)
        (((ProjectiveChart.fubiniStudy ħ).bracket ProjectiveChart.cy
          (ProjectiveChart.expectation H) : (Fin 2 → ℝ) → ℝ)
          (ProjectiveChart.chartPoint (v t 1 / v t 0))) t :=
  ⟨ProjectiveChart.hasDerivAt_re_chart hħ hH hv h0,
    ProjectiveChart.hasDerivAt_im_chart hħ hH hv h0⟩

example {ħ : ℝ} {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) (v : Fin 2 → ℂ)
    (t : ℝ) :
    HasDerivAt (fun s => evolution ħ H s *ᵥ v)
      (-(Complex.I / ħ) • (H *ᵥ (evolution ħ H t *ᵥ v))) t :=
  ProjectiveChart.hasDerivAt_evolution_mulVec hH v t

example (ħ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ J : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w : ℂ => w⁻¹) J z ∧
      ProjectiveChart.fsDensity ħ z⁻¹ * LinearMap.det (J : ℂ →ₗ[ℝ] ℂ) =
        ProjectiveChart.fsDensity ħ z :=
  ProjectiveChart.fsDensity_transition ħ hz

/-! ### 7D: spin, two spins and the canonical commutation relation -/

example {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ∃ X P : Matrix n n ℂ, commutator X P = (Complex.I * ħ) • (1 : Matrix n n ℂ) :=
  not_exists_commutator_eq hħ

example : TwoSpin.swapOp = (2 : ℂ)⁻¹ • (1 + ∑ a, Qubit.pauli a ⊗ₖ Qubit.pauli a) :=
  TwoSpin.swapOp_eq

example : TwoSpin.tripletProj.rank = 3 ∧ TwoSpin.singletProj.rank = 1 :=
  ⟨TwoSpin.rank_tripletProj, TwoSpin.rank_singletProj⟩

example (ħ : ℝ) : TwoSpin.totalSpinSq ħ = ((2 * ħ ^ 2 : ℝ) : ℂ) • TwoSpin.tripletProj :=
  TwoSpin.totalSpinSq_eq ħ

example (ħ : ℝ) : TwoSpin.totalSpinSq ħ * TwoSpin.singletProj = 0 :=
  TwoSpin.totalSpinSq_mul_singletProj ħ

noncomputable example :
    unitaryGroup (Fin 2) ℂ →* (SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3) :=
  SpinRotation.spinHom

example (U : unitaryGroup (Fin 2) ℂ) :
    LinearMap.det (SpinRotation.rotation U).toLinearMap = 1 :=
  SpinRotation.det_rotation U

example (U : specialUnitaryGroup (Fin 2) ℂ) :
    SpinRotation.suHom U = 1 ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -1 :=
  SpinRotation.suHom_eq_one_iff U

example : Set.range SpinRotation.suHom =
    {φ | LinearMap.det φ.toLinearMap = 1} :=
  SpinRotation.range_suHom

#print axioms densityEquiv
#print axioms mem_extremePoints_densitySet
#print axioms ProjectiveChart.bracket_expectation
#print axioms SpinRotation.range_suHom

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
    throwError "No QuantumMechanics declarations were imported"
  logInfo m!"Finite quantum axiom audit passed for {count} declarations."
