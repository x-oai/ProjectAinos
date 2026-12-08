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

/-! ### Supporting public statements of rows 7A–7D -/

noncomputable example :
    ℝ → Fin (2 : ℕ) → Fin (2 : ℕ) → ↥ProjectiveChart.Chart :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.fsBivector

noncomputable example :
    ↥ProjectiveChart.Chart :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.invRsq

noncomputable example :
    ProjectAinos.SmoothAlgebra.SmoothOperation (2 : ℕ) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.invRsqOp

noncomputable example :
    ↥ProjectiveChart.Chart :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.rsq

noncomputable example :
    ↥(unitaryGroup (Fin (2 : ℕ)) ℂ) →
      Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ →ₗ[ℝ] Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.conjLin

noncomputable example :
    Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ → SpinRotation.E3 :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.coords

noncomputable example :
    Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ →ₗ[ℝ] SpinRotation.E3 :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.coordsLin

noncomputable example :
    SpinRotation.E3 → Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec

noncomputable example :
    SpinRotation.E3 →ₗ[ℝ] Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVecLin

noncomputable example :
    ↥(unitaryGroup (Fin (2 : ℕ)) ℂ) → SpinRotation.E3 →ₗ[ℝ] SpinRotation.E3 :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotationLin

noncomputable example :
    SpinRotation.E3 → SpinRotation.E3 → SpinRotation.E3 → ℝ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.triple

noncomputable example :
    Fin (2 : ℕ) × Fin (2 : ℕ) → ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.singletKet

noncomputable example :
    ℝ → Fin (3 : ℕ) → TwoSpin.Operator :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.totalSpin

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] →
          {H : Matrix n n ℂ} → H.IsHermitian → ℝ → ℝ → ↥(unitaryGroup n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.evolutionUnitary

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] →
          {A : Matrix n n ℂ} →
            (hA : A.IsHermitian) → ProjectiveMeasurement (↥(spectrumSet hA)) n :=
  @ProjectAinos.QuantumMechanics.Finite.spectralMeasurement

noncomputable example :
    {n : Type} → [Fintype n] → [DecidableEq n] → Matrix n n ℂ → Matrix n n ℂ →ₗ[ℂ] ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.traceFunctional

noncomputable example :
    {n : Type} →
      [Fintype n] → [DecidableEq n] → DensityMatrix n → Finite.State n :=
  @ProjectAinos.QuantumMechanics.Finite.traceState

noncomputable example :
    {n : Type} →
      [Fintype n] →
        [DecidableEq n] → ↥(unitaryGroup n ℂ) → Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.unitaryConj

example :
    ∀ (a : ℝ),
      (↑(Real.cos ((2 : ℝ) * a)) : ℂ) =
        (Complex.exp (Complex.I * (↑a : ℂ)) * Complex.exp (Complex.I * (↑a : ℂ)) +
            Complex.exp (-(Complex.I * (↑a : ℂ))) * Complex.exp (-(Complex.I * (↑a : ℂ)))) /
          (2 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.cos_two_mul_eq_exp

example :
    ∀ {ħ : ℝ},
      ħ ≠ (0 : ℝ) →
        ∀ (ω t : ℝ),
          evolution ħ (Examples.precessionHamiltonian ħ ω) t =
            diagonal
              ![Complex.exp (-(Complex.I * (↑(ω * t / (2 : ℝ)) : ℂ))),
                Complex.exp (Complex.I * (↑(ω * t / (2 : ℝ)) : ℂ))] :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.evolution_precession

example :
    IsDensity Examples.ketZero :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.isDensity_ketZero

example :
    IsDensity Examples.xPlus :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.isDensity_xPlus

example :
    IsProjection Examples.projOne :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.isProjection_projOne

example :
    Examples.ketZero =
      vecMulVec (Pi.single (0 : Fin (2 : ℕ)) (1 : ℂ))
        (star (Pi.single (0 : Fin (2 : ℕ)) (1 : ℂ))) :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.ketZero_eq_vecMulVec

example :
    ∀ (ħ ω : ℝ),
      Examples.precessionHamiltonian ħ ω =
        diagonal ![(↑(ħ * ω / (2 : ℝ)) : ℂ), -(↑(ħ * ω / (2 : ℝ)) : ℂ)] :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.precessionHamiltonian_eq

example :
    ∀ (ħ ω : ℝ), (Examples.precessionHamiltonian ħ ω).IsHermitian :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.precessionHamiltonian_isHermitian

example :
    ∀ {ħ : ℝ},
      ħ ≠ (0 : ℝ) →
        ∀ (ω t : ℝ),
          (schrodinger ħ (Examples.precessionHamiltonian ħ ω) t Examples.xPlus *
                Qubit.pauli (2 : Fin (3 : ℕ))).trace =
            (0 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.precession_expectation_z

example :
    Examples.xPlus = (2 : ℂ)⁻¹ • vecMulVec ![(1 : ℂ), (1 : ℂ)] (star ![(1 : ℂ), (1 : ℂ)]) :=
  @ProjectAinos.QuantumMechanics.Finite.Examples.xPlus_eq_smul_vecMulVec

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ σ₁ σ₂ : Matrix n n ℂ},
      IsDensity ρ →
        ρ.rank = (1 : ℕ) →
          IsDensity σ₁ →
            IsDensity σ₂ → ∀ {a b : ℝ}, (0 : ℝ) < a → (0 : ℝ) < b → a • σ₁ + b • σ₂ = ρ → σ₁ = ρ :=
  @ProjectAinos.QuantumMechanics.Finite.IsDensity.eq_of_rank_eq_one

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ},
      IsProjection P → IsProjection ((1 : Matrix n n ℂ) - P) :=
  @ProjectAinos.QuantumMechanics.Finite.IsProjection.complement

example :
    ∀ (r : ℝ) (p : Fin (2 : ℕ) → ℝ),
      (↑((algebraMap ℝ ↥ProjectiveChart.Chart : ℝ → ↥ProjectiveChart.Chart) r) :
            (Fin (2 : ℕ) → ℝ) → ℝ)
          p =
        r :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.algebraMap_val

example :
    ∀ (p : Fin (2 : ℕ) → ℝ),
      (↑ProjectiveChart.cx : (Fin (2 : ℕ) → ℝ) → ℝ) p = p (0 : Fin (2 : ℕ)) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.cx_val

example :
    ∀ (p : Fin (2 : ℕ) → ℝ),
      (↑ProjectiveChart.cy : (Fin (2 : ℕ) → ℝ) → ℝ) p = p (1 : Fin (2 : ℕ)) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.cy_val

example :
    ∀ {A : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ},
      A.IsHermitian →
        ∃ a b₁ b₂ d : ℝ,
          A =
            !![(↑a : ℂ), (↑b₁ : ℂ) + (↑b₂ : ℂ) * Complex.I;
              (↑b₁ : ℂ) - (↑b₂ : ℂ) * Complex.I, (↑d : ℂ)] :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.exists_eq_of_isHermitian

example :
    ∀ (ħ : ℝ) (a b : Fin (2 : ℕ)),
      ProjectiveChart.fsBivector ħ a b = -ProjectiveChart.fsBivector ħ b a :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.fsBivector_skew

example :
    ∀ {ħ : ℝ},
      ħ ≠ (0 : ℝ) →
        ∀ (z : ℂ),
          (↑(ProjectiveChart.fsBracketXY ħ) : (Fin (2 : ℕ) → ℝ) → ℝ)
                (ProjectiveChart.chartPoint z) *
              ProjectiveChart.fsDensity ħ z =
            (1 : ℝ) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.fsBracketXY_mul_fsDensity

example :
    ∀ {ħ : ℝ} {H : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ} {v : ℝ → Fin (2 : ℕ) → ℂ} {t : ℝ},
      HasDerivAt v (-(Complex.I / (↑ħ : ℂ)) • H *ᵥ v t) t →
        v t (0 : Fin (2 : ℕ)) ≠ (0 : ℂ) →
          HasDerivAt (fun s => v s (1 : Fin (2 : ℕ)) / v s (0 : Fin (2 : ℕ)))
            (-(Complex.I / (↑ħ : ℂ)) *
              (H (1 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ)) +
                  (H (1 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) -
                      H (0 : Fin (2 : ℕ)) (0 : Fin (2 : ℕ))) *
                    (v t (1 : Fin (2 : ℕ)) / v t (0 : Fin (2 : ℕ))) -
                H (0 : Fin (2 : ℕ)) (1 : Fin (2 : ℕ)) *
                  (v t (1 : Fin (2 : ℕ)) / v t (0 : Fin (2 : ℕ))) ^ (2 : ℕ)))
            t :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.hasDerivAt_chart

example :
    ProjectiveChart.invRsq * ProjectiveChart.rsq = (1 : ↥ProjectiveChart.Chart) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.invRsq_mul_rsq

example :
    ∀ (p : Fin (2 : ℕ) → ℝ),
      (↑ProjectiveChart.invRsq : (Fin (2 : ℕ) → ℝ) → ℝ) p =
        ((1 : ℝ) + p (0 : Fin (2 : ℕ)) * p (0 : Fin (2 : ℕ)) +
            p (1 : Fin (2 : ℕ)) * p (1 : Fin (2 : ℕ)))⁻¹ :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.invRsq_val

example :
    ∀ (s t : ℝ), (0 : ℝ) < (1 : ℝ) + s * s + t * t :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.one_add_mul_self_pos

example :
    ∀ (a : Fin (2 : ℕ)),
      (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation a :
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
              ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
          ProjectiveChart.invRsq =
        -(ProjectiveChart.invRsq * ProjectiveChart.invRsq *
            (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation a :
                ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
                  ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
              ProjectiveChart.rsq) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_invRsq

example :
    (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation (1 : Fin (2 : ℕ)) :
          ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
        ProjectiveChart.cx =
      (0 : ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ)))) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_one_cx

example :
    (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation (1 : Fin (2 : ℕ)) :
          ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
        ProjectiveChart.cy =
      (1 : ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ)))) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_one_cy

example :
    ∀ (a : Fin (2 : ℕ)),
      (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation a :
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
              ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
          ProjectiveChart.rsq =
        (algebraMap ℝ ↥ProjectiveChart.Chart : ℝ → ↥ProjectiveChart.Chart) (2 : ℝ) *
          (ProjectiveChart.cx *
              (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation a :
                  ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
                    ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
                ProjectiveChart.cx +
            ProjectiveChart.cy *
              (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation a :
                  ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
                    ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
                ProjectiveChart.cy) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_rsq

example :
    (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation (0 : Fin (2 : ℕ)) :
          ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
        ProjectiveChart.cx =
      (1 : ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ)))) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_zero_cx

example :
    (ProjectAinos.SmoothAlgebra.FreeSmoothRing.partialDerivation (0 : Fin (2 : ℕ)) :
          ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))) →
            ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ))))
        ProjectiveChart.cy =
      (0 : ↥(ProjectAinos.SmoothAlgebra.FreeSmoothRing (Fin (2 : ℕ)))) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveChart.partialDerivation_zero_cy

example :
    ∀ {ι : Type} [Fintype ι] {n : Type} [Fintype n] [DecidableEq n]
      (self : ProjectiveMeasurement ι n) (i : ι), IsProjection (self.proj i) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveMeasurement.isProjection

example :
    ∀ {ι : Type} [Fintype ι] {n : Type} [Fintype n] [DecidableEq n]
      (self : ProjectiveMeasurement ι n), ∑ i, self.proj i = (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.ProjectiveMeasurement.sum_eq_one

example :
    ∀ (M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) (a : Fin (3 : ℕ)),
      (SpinRotation.coords M).ofLp a = ((M * Qubit.pauli a).trace / (2 : ℂ)).re :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.coords_apply

example :
    ∀ (x : SpinRotation.E3), SpinRotation.coords (SpinRotation.pauliVec x) = x :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.coords_pauliVec

example :
    ∀ (f : SpinRotation.E3 →ₗ[ℝ] SpinRotation.E3),
      (LinearMap.det : (SpinRotation.E3 →ₗ[ℝ] SpinRotation.E3) → ℝ) f =
        SpinRotation.triple
          ((f : SpinRotation.E3 → SpinRotation.E3)
            (EuclideanSpace.single (0 : Fin (3 : ℕ)) (1 : ℝ)))
          ((f : SpinRotation.E3 → SpinRotation.E3)
            (EuclideanSpace.single (1 : Fin (3 : ℕ)) (1 : ℝ)))
          ((f : SpinRotation.E3 → SpinRotation.E3)
            (EuclideanSpace.single (2 : Fin (3 : ℕ)) (1 : ℝ))) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.det_eq_triple

example :
    ∀ (x : SpinRotation.E3), (SpinRotation.pauliVec x).det = -(↑(‖x‖ ^ (2 : ℕ)) : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.det_pauliVec

example :
    ∀ (φ : SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3),
      (LinearMap.det : (SpinRotation.E3 →ₗ[ℝ] SpinRotation.E3) → ℝ)
            (↑φ.toLinearEquiv : SpinRotation.E3 →ₗ[ℝ] SpinRotation.E3) =
          (1 : ℝ) →
        ∃ U,
          (SpinRotation.suHom :
                ↥(specialUnitaryGroup (Fin (2 : ℕ)) ℂ) → SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3)
              U =
            φ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.exists_suHom_eq

example :
    ∀ (l : List SpinRotation.E3),
      ∃ (W : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (k : ℕ),
        (↑W : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ).det = (-1 : ℂ) ^ k ∧
          ∀ (y : SpinRotation.E3),
            (SpinRotation.rotation W : SpinRotation.E3 → SpinRotation.E3) y =
              (-1 : ℝ) ^ k •
                ((List.map (fun v => (ℝ ∙ v)ᗮ.reflection) l).prod :
                    SpinRotation.E3 → SpinRotation.E3)
                  y :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.exists_unitary_of_reflections

example :
    ∀ {v : SpinRotation.E3}, v ≠ (0 : SpinRotation.E3) → ‖‖v‖⁻¹ • v‖ = (1 : ℝ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.norm_inv_norm_smul

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (x : SpinRotation.E3),
      ‖(SpinRotation.rotationLin U : SpinRotation.E3 → SpinRotation.E3) x‖ = ‖x‖ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.norm_rotationLin

example :
    ∀ (x y : SpinRotation.E3),
      SpinRotation.pauliVec (x + y) = SpinRotation.pauliVec x + SpinRotation.pauliVec y :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_add

example :
    ∀ {M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ},
      M.IsHermitian → M.trace = (0 : ℂ) → SpinRotation.pauliVec (SpinRotation.coords M) = M :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_coords

example :
    ∀ (x : SpinRotation.E3),
      SpinRotation.pauliVec x =
        !![(↑(x.ofLp (2 : Fin (3 : ℕ))) : ℂ),
            (↑(x.ofLp (0 : Fin (3 : ℕ))) : ℂ) - Complex.I * (↑(x.ofLp (1 : Fin (3 : ℕ))) : ℂ);
          (↑(x.ofLp (0 : Fin (3 : ℕ))) : ℂ) + Complex.I * (↑(x.ofLp (1 : Fin (3 : ℕ))) : ℂ),
            -(↑(x.ofLp (2 : Fin (3 : ℕ))) : ℂ)] :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_eq

example :
    Function.Injective SpinRotation.pauliVec :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_injective

example :
    ∀ (x : SpinRotation.E3), (SpinRotation.pauliVec x).IsHermitian :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_isHermitian

example :
    ∀ {u : SpinRotation.E3},
      ‖u‖ = (1 : ℝ) → SpinRotation.pauliVec u ∈ unitaryGroup (Fin (2 : ℕ)) ℂ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_mem_unitaryGroup

example :
    ∀ (u x : SpinRotation.E3),
      SpinRotation.pauliVec u * SpinRotation.pauliVec x * SpinRotation.pauliVec u =
        SpinRotation.pauliVec (((2 : ℝ) * inner ℝ u x) • u - ‖u‖ ^ (2 : ℕ) • x) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_mul_mul_self

example :
    ∀ (x : SpinRotation.E3),
      SpinRotation.pauliVec x * SpinRotation.pauliVec x =
        (↑(‖x‖ ^ (2 : ℕ)) : ℂ) • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_mul_self

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (x : SpinRotation.E3),
      SpinRotation.pauliVec ((SpinRotation.rotation U : SpinRotation.E3 → SpinRotation.E3) x) =
        (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) * SpinRotation.pauliVec x *
          star (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_rotation

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (x : SpinRotation.E3),
      SpinRotation.pauliVec
          ((SpinRotation.rotationLin U : SpinRotation.E3 → SpinRotation.E3) x) =
        (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) * SpinRotation.pauliVec x *
          star (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_rotationLin

example :
    ∀ (a : Fin (3 : ℕ)), SpinRotation.pauliVec (EuclideanSpace.single a (1 : ℝ)) = Qubit.pauli a :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_single

example :
    ∀ (r : ℝ) (x : SpinRotation.E3),
      SpinRotation.pauliVec (r • x) = (↑r : ℂ) • SpinRotation.pauliVec x :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.pauliVec_smul

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (x : SpinRotation.E3),
      (SpinRotation.rotationLin U : SpinRotation.E3 → SpinRotation.E3) x =
        SpinRotation.coords
          ((↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) * SpinRotation.pauliVec x *
            star (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ)) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotationLin_apply

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)),
      SpinRotation.rotation U = (1 : SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3) ↔
        ∃ c : ℂ,
          (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) =
            c • (1 : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotation_eq_one_iff

example :
    ∀ (U V : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)),
      SpinRotation.rotation (U * V) = SpinRotation.rotation U * SpinRotation.rotation V :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotation_mul

example :
    SpinRotation.rotation (1 : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) =
      (1 : SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotation_one

example :
    ∀ {u : SpinRotation.E3} (hu : ‖u‖ = (1 : ℝ)) (y : SpinRotation.E3),
      (SpinRotation.rotation
              ⟨SpinRotation.pauliVec u, SpinRotation.pauliVec_mem_unitaryGroup hu⟩ :
            SpinRotation.E3 → SpinRotation.E3)
          y =
        ((2 : ℝ) * inner ℝ u y) • u - y :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotation_pauliVec

example :
    ∀ {v : SpinRotation.E3} (hv : v ≠ (0 : SpinRotation.E3)) (y : SpinRotation.E3),
      (SpinRotation.rotation
              ⟨SpinRotation.pauliVec (‖v‖⁻¹ • v),
                SpinRotation.pauliVec_mem_unitaryGroup (SpinRotation.norm_inv_norm_smul hv)⟩ :
            SpinRotation.E3 → SpinRotation.E3)
          y =
        -((ℝ ∙ v)ᗮ.reflection : SpinRotation.E3 → SpinRotation.E3) y :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.rotation_pauliVec_eq_neg_reflection

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)),
      (SpinRotation.spinHom :
            ↥(unitaryGroup (Fin (2 : ℕ)) ℂ) → SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3)
          U =
        SpinRotation.rotation U :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.spinHom_apply

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (M : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
      star (↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) *
          ((↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ) * M) =
        M :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.star_mul_mul_cancel

example :
    ∀ (U : ↥(specialUnitaryGroup (Fin (2 : ℕ)) ℂ)),
      (SpinRotation.suHom :
            ↥(specialUnitaryGroup (Fin (2 : ℕ)) ℂ) → SpinRotation.E3 ≃ₗᵢ[ℝ] SpinRotation.E3)
          U =
        SpinRotation.rotation
          ⟨(↑U : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℂ),
            specialUnitaryGroup_le_unitaryGroup U.property⟩ :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.suHom_apply

example :
    ∀ (x : SpinRotation.E3), (SpinRotation.pauliVec x).trace = (0 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.trace_pauliVec

example :
    ∀ (x y z : SpinRotation.E3),
      (SpinRotation.pauliVec x * SpinRotation.pauliVec y * SpinRotation.pauliVec z).trace =
        (2 : ℂ) * Complex.I * (↑(SpinRotation.triple x y z) : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.trace_pauliVec_mul_mul

example :
    ∀ (U : ↥(unitaryGroup (Fin (2 : ℕ)) ℂ)) (x y z : SpinRotation.E3),
      SpinRotation.triple ((SpinRotation.rotation U : SpinRotation.E3 → SpinRotation.E3) x)
          ((SpinRotation.rotation U : SpinRotation.E3 → SpinRotation.E3) y)
          ((SpinRotation.rotation U : SpinRotation.E3 → SpinRotation.E3) z) =
        SpinRotation.triple x y z :=
  @ProjectAinos.QuantumMechanics.Finite.SpinRotation.triple_rotation

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      (densityOf s.functional).IsHermitian :=
  @ProjectAinos.QuantumMechanics.Finite.State.densityOf_isHermitian

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      (densityOf s.functional).PosSemidef :=
  @ProjectAinos.QuantumMechanics.Finite.State.densityOf_posSemidef

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n)
      (A : Matrix n n ℂ),
      (s.functional : Matrix n n ℂ → ℂ) A =
        ((↑((densityEquiv n : Finite.State n → DensityMatrix n) s) : Matrix n n ℂ) * A).trace :=
  @ProjectAinos.QuantumMechanics.Finite.State.functional_eq_trace

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      s.functional ∈ stateSet n :=
  @ProjectAinos.QuantumMechanics.Finite.State.functional_mem_stateSet

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      IsDensity (densityOf s.functional) :=
  @ProjectAinos.QuantumMechanics.Finite.State.isDensity

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (self : Finite.State n),
      (self.functional : Matrix n n ℂ → ℂ) (1 : Matrix n n ℂ) = (1 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.State.normalized

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      (densityOf s.functional).trace = (1 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.State.trace_densityOf

example :
    IsProjection TwoSpin.singletProj :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.isProjection_singletProj

example :
    IsProjection TwoSpin.tripletProj :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.isProjection_tripletProj

example :
    TwoSpin.singletProj = (2 : ℂ)⁻¹ • vecMulVec TwoSpin.singletKet (star TwoSpin.singletKet) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.singletProj_eq_vecMulVec

example :
    IsHermitian TwoSpin.swapOp :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.swapOp_isHermitian

example :
    TwoSpin.swapOp * TwoSpin.swapOp = (1 : TwoSpin.Operator) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.swapOp_mul_self

example :
    TwoSpin.swapOp * TwoSpin.singletProj = -TwoSpin.singletProj :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.swapOp_mul_singletProj

example :
    TwoSpin.swapOp * TwoSpin.tripletProj = TwoSpin.tripletProj :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.swapOp_mul_tripletProj

example :
    ∀ (ħ : ℝ),
      TwoSpin.totalSpinSq ħ * TwoSpin.tripletProj =
        (↑((2 : ℝ) * ħ ^ (2 : ℕ)) : ℂ) • TwoSpin.tripletProj :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.totalSpinSq_mul_tripletProj

example :
    ∀ (ħ : ℝ) (a : Fin (3 : ℕ)),
      TwoSpin.totalSpin ħ a * TwoSpin.totalSpin ħ a =
        (↑(ħ ^ (2 : ℕ) / (2 : ℝ)) : ℂ) •
          ((1 : TwoSpin.Operator) +
            kroneckerMap (fun x1 x2 => x1 * x2) (Qubit.pauli a) (Qubit.pauli a)) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.totalSpin_mul_self

example :
    Matrix.trace TwoSpin.swapOp = (2 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.trace_swapOp

example :
    TwoSpin.tripletProj + TwoSpin.singletProj = (1 : TwoSpin.Operator) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.tripletProj_add_singletProj

example :
    TwoSpin.tripletProj * TwoSpin.singletProj = (0 : TwoSpin.Operator) :=
  @ProjectAinos.QuantumMechanics.Finite.TwoSpin.tripletProj_mul_singletProj

example :
    ∀ {n : Type} [Fintype n] {ρ P : Matrix n n ℂ},
      IsDensity ρ → IsProjection P → (born ρ P = (0 : ℝ) ↔ P * ρ * P = (0 : Matrix n n ℂ)) :=
  @ProjectAinos.QuantumMechanics.Finite.born_eq_zero_iff

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ P : Matrix n n ℂ},
      IsDensity ρ → IsProjection P → born ρ P ≤ (1 : ℝ) :=
  @ProjectAinos.QuantumMechanics.Finite.born_le_one

example :
    ∀ {n : Type} [Fintype n] {ρ P : Matrix n n ℂ},
      IsDensity ρ → IsProjection P → (0 : ℝ) ≤ born ρ P :=
  @ProjectAinos.QuantumMechanics.Finite.born_nonneg

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ħ : ℝ) (H : Matrix n n ℂ) (t : ℝ)
      (ρ P : Matrix n n ℂ), born (schrodinger ħ H t ρ) P = born ρ (heisenberg ħ H t P) :=
  @ProjectAinos.QuantumMechanics.Finite.born_schrodinger

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (X : Matrix n n ℂ),
      (↑U : Matrix n n ℂ) * (star (↑U : Matrix n n ℂ) * X * (↑U : Matrix n n ℂ)) *
          star (↑U : Matrix n n ℂ) =
        X :=
  @ProjectAinos.QuantumMechanics.Finite.conj_star_mul_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (s : Finite.State n),
      (↑((densityEquiv n : Finite.State n → DensityMatrix n) s) : Matrix n n ℂ) =
        densityOf s.functional :=
  @ProjectAinos.QuantumMechanics.Finite.densityEquiv_apply

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ),
      densityOf (traceFunctional ρ) = ρ :=
  @ProjectAinos.QuantumMechanics.Finite.densityOf_traceFunctional

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ω : Matrix n n ℂ →ₗ[ℂ] ℂ)
      (v : n → ℂ), star v ⬝ᵥ densityOf ω *ᵥ v = (ω : Matrix n n ℂ → ℂ) (vecMulVec v (star v)) :=
  @ProjectAinos.QuantumMechanics.Finite.dotProduct_densityOf_mulVec

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) {x : ℝ},
      x ∉ spectrumSet hA → eigenProjection hA x = (0 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_eq_zero

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ), (eigenProjection hA x).IsHermitian :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_isHermitian

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x y : ℝ),
      eigenProjection hA x * eigenProjection hA y =
        if x = y then eigenProjection hA x else (0 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) {v : n → ℂ} {E : ℝ},
      A *ᵥ v = (↑E : ℂ) • v →
        ∀ (x : ℝ), eigenProjection hA x *ᵥ v = if x = E then v else (0 : n → ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_mulVec_of_mulVec_eq

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ), eigenProjection hA x * A = (↑x : ℂ) • eigenProjection hA x :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_mul_eq

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ),
      eigenProjection hA x * eigenProjection hA x = eigenProjection hA x :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_mul_self

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ), (eigenProjection hA x).PosSemidef :=
  @ProjectAinos.QuantumMechanics.Finite.eigenProjection_posSemidef

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian),
      A =
        (unitaryConj hA.eigenvectorUnitary : Matrix n n ℂ → Matrix n n ℂ)
          (diagonal fun i => (↑(hA.eigenvalues i) : ℂ)) :=
  @ProjectAinos.QuantumMechanics.Finite.eq_unitaryConj

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
      (hρ : ρ.IsHermitian),
      ρ =
        ((↑hρ.eigenvectorUnitary : Matrix n n ℂ) *
            diagonal fun i => (↑(hρ.eigenvalues i) : ℂ)) *
          star (↑hρ.eigenvectorUnitary : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.eq_unitary_conj_of_isHermitian

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (ħ t : ℝ),
      evolution ħ H t =
        ∑ x ∈ spectrumSet hH, Complex.exp (phase ħ t * (↑x : ℂ)) • eigenProjection hH x :=
  @ProjectAinos.QuantumMechanics.Finite.evolution_eq_sum

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
      (hH : H.IsHermitian) (ħ t : ℝ),
      evolution ħ H t =
        (unitaryConj hH.eigenvectorUnitary : Matrix n n ℂ → Matrix n n ℂ)
          (diagonal fun i => Complex.exp (phase ħ t * (↑(hH.eigenvalues i) : ℂ))) :=
  @ProjectAinos.QuantumMechanics.Finite.evolution_eq_unitaryConj

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      H.IsHermitian →
        ∀ {v : n → ℂ} {E : ℝ},
          H *ᵥ v = (↑E : ℂ) • v →
            ∀ (ħ t : ℝ), evolution ħ H t *ᵥ v = Complex.exp (phase ħ t * (↑E : ℂ)) • v :=
  @ProjectAinos.QuantumMechanics.Finite.evolution_mulVec_of_mulVec_eq

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ħ : ℝ) (H : Matrix n n ℂ),
      evolution ħ H (0 : ℝ) = (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.evolution_zero

example :
    ∀ (ħ t x : ℝ),
      Complex.exp (phase ħ t * (↑x : ℂ)) * star (Complex.exp (phase ħ t * (↑x : ℂ))) = (1 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.exp_phase_mul_star

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (d : n → ℂ),
      NormedSpace.exp ((unitaryConj U : Matrix n n ℂ → Matrix n n ℂ) (diagonal d)) =
        (unitaryConj U : Matrix n n ℂ → Matrix n n ℂ) (diagonal fun i => Complex.exp (d i)) :=
  @ProjectAinos.QuantumMechanics.Finite.exp_unitaryConj_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      Set.extremePoints ℝ (stateSet n) =
        (⇑(tracePairing n) : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℂ] ℂ) ''
          Set.extremePoints ℝ (densitySet n) :=
  @ProjectAinos.QuantumMechanics.Finite.extremePoints_stateSet

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n],
      (⇑(tracePairing n) : Matrix n n ℂ → Matrix n n ℂ →ₗ[ℂ] ℂ) '' densitySet n = stateSet n :=
  @ProjectAinos.QuantumMechanics.Finite.image_tracePairing_densitySet

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ)),
      (↑U : Matrix n n ℂ)⁻¹ = star (↑U : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.inv_unitary

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {d : n → ℝ},
      IsDensity (diagonal fun i => (↑(d i) : ℂ)) ↔
        (∀ (i : n), (0 : ℝ) ≤ d i) ∧ ∑ i, d i = (1 : ℝ) :=
  @ProjectAinos.QuantumMechanics.Finite.isDensity_diagonal

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      H.IsHermitian →
        ∀ (ħ t : ℝ) {ρ : Matrix n n ℂ}, IsDensity ρ → IsDensity (schrodinger ħ H t ρ) :=
  @ProjectAinos.QuantumMechanics.Finite.isDensity_schrodinger

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ},
      (∀ (v : n → ℂ), (star v ⬝ᵥ ρ *ᵥ v).im = (0 : ℝ)) → ρ.IsHermitian :=
  @ProjectAinos.QuantumMechanics.Finite.isHermitian_of_forall_im_eq_zero

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ), IsProjection (eigenProjection hA x) :=
  @ProjectAinos.QuantumMechanics.Finite.isProjection_eigenProjection

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ},
      H.IsHermitian →
        ∀ (ħ t : ℝ) {P : Matrix n n ℂ}, IsProjection P → IsProjection (heisenberg ħ H t P) :=
  @ProjectAinos.QuantumMechanics.Finite.isProjection_heisenberg

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (i : n), hA.eigenvalues i ∈ spectrumSet hA :=
  @ProjectAinos.QuantumMechanics.Finite.mem_spectrumSet

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (x : ℝ), A * eigenProjection hA x = (↑x : ℂ) • eigenProjection hA x :=
  @ProjectAinos.QuantumMechanics.Finite.mul_eigenProjection

example :
    ∀ {n : Type} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ),
      M * vecMulVec v (star v) * star M = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) :=
  @ProjectAinos.QuantumMechanics.Finite.mul_vecMulVec_mul_star

example :
    ∀ {n : Type} [Fintype n] {ρ P : Matrix n n ℂ},
      IsDensity ρ → IsProjection P → (↑(born ρ P) : ℂ) = (ρ * P).trace :=
  @ProjectAinos.QuantumMechanics.Finite.ofReal_born

example :
    ∀ {n : Type} [Fintype n] {ρ P : Matrix n n ℂ},
      ρ.PosSemidef → IsProjection P → (P * ρ * P).PosSemidef :=
  @ProjectAinos.QuantumMechanics.Finite.posSemidef_projection_mul_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ},
      ρ ∈ Set.extremePoints ℝ (densitySet n) → ρ.rank = (1 : ℕ) :=
  @ProjectAinos.QuantumMechanics.Finite.rank_eq_one_of_mem_extremePoints

example :
    ∀ (ħ t x : ℝ),
      star (Complex.exp (phase ħ t * (↑x : ℂ))) * Complex.exp (phase ħ t * (↑x : ℂ)) = (1 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.star_exp_phase_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (X : Matrix n n ℂ),
      star (↑U : Matrix n n ℂ) * ((↑U : Matrix n n ℂ) * X * star (↑U : Matrix n n ℂ)) *
          (↑U : Matrix n n ℂ) =
        X :=
  @ProjectAinos.QuantumMechanics.Finite.star_mul_conj_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ)),
      star (↑U : Matrix n n ℂ) * (↑U : Matrix n n ℂ) = (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.star_mul_unitary

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (f : ℝ → ℂ),
      ∑ x ∈ spectrumSet hA, f x • eigenProjection hA x =
        (unitaryConj hA.eigenvectorUnitary : Matrix n n ℂ → Matrix n n ℂ)
          (diagonal fun i => f (hA.eigenvalues i)) :=
  @ProjectAinos.QuantumMechanics.Finite.sum_smul_eigenProjection

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian), ∑ x ∈ spectrumSet hA, (↑x : ℂ) • eigenProjection hA x = A :=
  @ProjectAinos.QuantumMechanics.Finite.sum_smul_eigenProjection_eq

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
      (hA : A.IsHermitian) (f : ℝ → ℂ) (i : n),
      (∑ x ∈ spectrumSet hA, if hA.eigenvalues i = x then f x else (0 : ℂ)) =
        f (hA.eigenvalues i) :=
  @ProjectAinos.QuantumMechanics.Finite.sum_spectrumSet_ite

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ A : Matrix n n ℂ),
      (traceFunctional ρ : Matrix n n ℂ → ℂ) A = (ρ * A).trace :=
  @ProjectAinos.QuantumMechanics.Finite.traceFunctional_apply

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ω : Matrix n n ℂ →ₗ[ℂ] ℂ),
      traceFunctional (densityOf ω) = ω :=
  @ProjectAinos.QuantumMechanics.Finite.traceFunctional_densityOf

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ρ : DensityMatrix n),
      (traceState ρ).functional = traceFunctional (↑ρ : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.traceState_functional

example :
    ∀ {n : Type} [Fintype n] (A B : Matrix n n ℂ),
      (Finite.commutator A B).trace = (0 : ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.trace_commutator

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ω : Matrix n n ℂ →ₗ[ℂ] ℂ)
      (A : Matrix n n ℂ), (densityOf ω * A).trace = (ω : Matrix n n ℂ → ℂ) A :=
  @ProjectAinos.QuantumMechanics.Finite.trace_densityOf_mul

example :
    ∀ {n : Type} [Fintype n] {ρ A : Matrix n n ℂ},
      ρ.PosSemidef → A.PosSemidef → (0 : ℂ) ≤ (ρ * A).trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_mul_nonneg

example :
    ∀ {n : Type} [Fintype n] (ρ : Matrix n n ℂ) (v : n → ℂ),
      (ρ * vecMulVec v (star v)).trace = star v ⬝ᵥ ρ *ᵥ v :=
  @ProjectAinos.QuantumMechanics.Finite.trace_mul_vecMulVec_star

example :
    ∀ {n : Type} [Fintype n] {ρ P : Matrix n n ℂ},
      IsProjection P → (P * ρ * P).trace = (ρ * P).trace :=
  @ProjectAinos.QuantumMechanics.Finite.trace_projection_mul_mul

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (X : Matrix n n ℂ),
      (unitaryConj U : Matrix n n ℂ → Matrix n n ℂ) X =
        (↑U : Matrix n n ℂ) * X * star (↑U : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.unitaryConj_apply

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ))
      (d : n → ℂ) (i j : n),
      (unitaryConj U : Matrix n n ℂ → Matrix n n ℂ) (diagonal d) i j =
        ∑ k, (↑U : Matrix n n ℂ) i k * d k * star ((↑U : Matrix n n ℂ) j k) :=
  @ProjectAinos.QuantumMechanics.Finite.unitaryConj_diagonal_apply

example :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (U : ↥(unitaryGroup n ℂ)),
      (↑U : Matrix n n ℂ) * star (↑U : Matrix n n ℂ) = (1 : Matrix n n ℂ) :=
  @ProjectAinos.QuantumMechanics.Finite.unitary_mul_star

example :
    ∀ (v : Qubit.NonzeroKet), densityOf (Qubit.vectorState v).functional = Qubit.projector v :=
  @ProjectAinos.QuantumMechanics.Qubit.densityOf_vectorState

example :
    ∀ (s : Qubit.State),
      s.functional ∈ Set.extremePoints ℝ (stateSet (Fin (2 : ℕ))) ↔ s ∈ Set.range Qubit.rayState :=
  @ProjectAinos.QuantumMechanics.Qubit.mem_extremePoints_iff_mem_range_rayState

example :
    ∀ (s : Qubit.State),
      ((Qubit.stateEquiv : Qubit.State → Finite.State (Fin (2 : ℕ))) s).functional =
        s.functional :=
  @ProjectAinos.QuantumMechanics.Qubit.stateEquiv_functional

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
