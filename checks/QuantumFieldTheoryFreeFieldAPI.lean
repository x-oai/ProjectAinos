/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ProjectAinos.QuantumFieldTheory.FreeField.Locality
import ProjectAinos.QuantumFieldTheory.FreeField.SpacelikeLocality
import ProjectAinos.QuantumFieldTheory.FreeField.OneParticle
import ProjectAinos.QuantumFieldTheory.Lattice.ReflectionPositivity
import Lean.Util.CollectAxioms

/-! Public API and transitive axiom audit for the free scalar field and the lattice reflection
positivity of Topic 8 (rows 8A–8E), with the truncation of Schwartz tests that row 8C uses. -/

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap InnerProductSpace LineDeriv ComplexOrder ContDiff
open ProjectAinos.QuantumFieldTheory ProjectAinos.QuantumFieldTheory.FreeField
open ProjectAinos.SpecialRelativity ProjectAinos.SmoothGeometry.Minkowski
open ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation

universe u_1 u_2

/-! ### 8A: the two-point function -/

noncomputable example :
    Type :=
  @ProjectAinos.QuantumFieldTheory.FreeField.EuclideanSpacetime

example :
    Continuous FreeField.decay :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_decay

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)], Continuous fun p : Test × Test => twoPoint m p.1 p.2 :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_twoPoint

noncomputable example :
    (Fin (3 : ℕ) → ℝ) → ℝ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.decay

noncomputable example :
    EuclideanSpacetime ≃L[ℝ] Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.euclidEquiv

noncomputable example :
    Fin (4 : ℕ) → ℝ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.flipSign

example :
    ∀ (i : Fin (4 : ℕ)), flipSign i * flipSign i = (1 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.flipSign_mul_self

noncomputable example :
    Test →L[ℂ] Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier

example :
    ∀ (f : Test) (p : Spacetime),
      (FreeField.fourier f) p =
        ∫ (x : ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)),
          cexp (↑((pair x) p) * I) * f x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_apply

noncomputable example :
    Spacetime ≃L[ℝ] EuclideanSpacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.frequencyEquiv

example :
    ∀ (p : Spacetime) (i : Fin (4 : ℕ)),
      (frequencyEquiv p).ofLp i = ((2 : ℝ) * Real.pi)⁻¹ * (flipSign i * p i) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.frequencyEquiv_apply

noncomputable example :
    Spacetime ≃ₗ[ℝ] EuclideanSpacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.frequencyLinear

example :
    ∀ (x : EuclideanSpacetime) (p : Spacetime),
      (-2 : ℝ) * Real.pi * ⟪x, frequencyEquiv p⟫_ℝ = (pair (euclidEquiv x)) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.inner_frequencyEquiv

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (π : Fin (3 : ℕ) → ℝ), m ≤ FutureShell.energy m π :=
  @ProjectAinos.QuantumFieldTheory.FreeField.le_energy

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)], MemLp FreeField.decay (2 : ENNReal) (shellMeasure m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.memLp_decay

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (Φ : Test),
      MemLp (fun π => Φ (shellPoint m π)) (2 : ENNReal) (shellMeasure m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.memLp_shell

example :
    ∀ (m : ℝ) (Φ : Test) (π : Fin (3 : ℕ) → ℝ),
      ‖Φ (shellPoint m π)‖ ≤
        (2 : ℝ) ^ (4 : ℕ) *
            ((Finset.Iic ((4 : ℕ), (0 : ℕ))).sup (schwartzSeminormFamily ℂ Spacetime ℂ)) Φ *
          FreeField.decay π :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_le_decay

example :
    ∀ (m : ℝ) (π : Fin (3 : ℕ) → ℝ), ‖π‖ ≤ ‖shellPoint m π‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_le_norm_shellPoint

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Test →L[ℂ] ↥(Lp ℂ (2 : ENNReal) (shellMeasure m)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticle

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test),
      ↑↑((oneParticle m) f) =ᵐ[shellMeasure m] fun π => (FreeField.fourier f) (shellPoint m π) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticle_apply

noncomputable example :
    ℝ → Measure (Fin (3 : ℕ) → ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellMeasure

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)], shellMeasure m ≤ ENNReal.ofReal m⁻¹ • volume :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellMeasure_le

noncomputable example :
    ℝ → (Fin (3 : ℕ) → ℝ) → Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellPoint

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Test →L[ℂ] ↥(Lp ℂ (2 : ENNReal) (shellMeasure m)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellRestrict

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (Φ : Test),
      ↑↑((shellRestrict m) Φ) =ᵐ[shellMeasure m] fun π => Φ (shellPoint m π) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellRestrict_apply

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test), star (twoPoint m f g) = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.star_twoPoint

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Test → Test → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f₁ f₂ g : Test),
      twoPoint m (f₁ + f₂) g = twoPoint m f₁ g + twoPoint m f₂ g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_add_left

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g₁ g₂ : Test),
      twoPoint m f (g₁ + g₂) = twoPoint m f g₁ + twoPoint m f g₂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_add_right

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test),
      twoPoint m f g = ⟪(oneParticle m) f, (oneParticle m) g⟫_ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_def

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test),
      twoPoint m f g =
        ∫ (π : Fin (3 : ℕ) → ℝ),
          star ((FreeField.fourier f) (shellPoint m π)) *
            (FreeField.fourier g) (shellPoint m π) ∂shellMeasure m :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_eq_integral

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test),
      twoPoint m f f = ↑(‖(oneParticle m) f‖ ^ (2 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_self

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test), (0 : ℂ) ≤ twoPoint m f f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_self_nonneg

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (c : ℂ) (f g : Test),
      twoPoint m (c • f) g = star c * twoPoint m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_smul_left

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (c : ℂ) (f g : Test),
      twoPoint m f (c • g) = c * twoPoint m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_smul_right

/-! ### 8B: covariance, spectrum and the Klein–Gordon equation -/

example :
    ∀ (m : ℝ) (g : Test) (p : Spacetime),
      (FreeField.fourier (kleinGordon m g)) p =
        ↑(m ^ (2 : ℕ) - (pair p) p) * (FreeField.fourier g) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_kleinGordon

example :
    ∀ (v : Spacetime) (f : Test) (p : Spacetime),
      (FreeField.fourier (∂_{v} f)) p = -(↑((pair v) p) * I) * (FreeField.fourier f) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_lineDeriv

example :
    ∀ (L : ↥(LorentzGroup (3 : ℕ))) (f : Test) (p : Spacetime),
      ((FreeField.fourier : Test → Test) ((lorentz L : Test → Test) f) : Spacetime → ℂ) p =
        ((FreeField.fourier : Test → Test) f : Spacetime → ℂ)
          (((↑L⁻¹ :
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                  ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
            p) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_lorentz

example :
    ∀ (a : Spacetime) (f : Test) (p : Spacetime),
      (FreeField.fourier ((translate a) f)) p =
        cexp (↑((pair a) p) * I) * (FreeField.fourier f) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_translate

noncomputable example :
    ℝ → Test → Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.kleinGordon

noncomputable example :
    ↥(LorentzGroup (3 : ℕ)) → Test →L[ℂ] Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.lorentz

example :
    ∀ (L : ↥(LorentzGroup (3 : ℕ))) (f : Test) (x : Spacetime),
      ((lorentz L : Test → Test) f : Spacetime → ℂ) x =
        (f : Spacetime → ℂ)
          (((↑L⁻¹ :
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                  ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
            x) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.lorentz_apply

example :
    ∀ (L : ↥(LorentzGroup (3 : ℕ))),
      MeasurePreserving
        (⇑(↑L :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
          ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
            ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
        volume volume :=
  @ProjectAinos.QuantumFieldTheory.FreeField.measurePreserving_lorentz

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {g : Test},
      (∀ p ∈ FutureShell.shell (3 : ℕ) m, (FreeField.fourier g) p = (0 : ℂ)) →
        (oneParticle m) g = (0 : ↥(Lp ℂ (2 : ENNReal) (shellMeasure m))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticle_eq_zero

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (g : Test),
      (oneParticle m) (kleinGordon m g) = (0 : ↥(Lp ℂ (2 : ENNReal) (shellMeasure m))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticle_kleinGordon

example :
    ∀ (i : Fin (3 : ℕ)) (p : Spacetime), (pair (unitVector i.succ)) p = -p i.succ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_unitVector_succ

example :
    ∀ (p : Spacetime), (pair (unitVector (0 : Fin (4 : ℕ)))) p = p (0 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_unitVector_zero

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (L : ↥(orthochronousLorentzGroup (3 : ℕ)))
      (π : Fin (3 : ℕ) → ℝ),
      ((↑(↑L : ↥(LorentzGroup (3 : ℕ))) :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
            ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
          (shellPoint m π) =
        shellPoint m (FutureShell.action m L π) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellPoint_action

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (π : Fin (3 : ℕ) → ℝ),
      shellPoint m π ∈ FutureShell.shell (3 : ℕ) m :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellPoint_mem

example :
    ∀ (θ : ℝ), star (cexp (↑θ * I)) * cexp (↑θ * I) = (1 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.star_cexp_mul_cexp

noncomputable example :
    Spacetime → Test →L[ℂ] Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.translate

example :
    ∀ (a : Spacetime) (f : Test) (x : Spacetime), ((translate a) f) x = f (x - a) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.translate_apply

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {g : Test},
      (∀ (p : ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)),
          FutureCausal p → (FreeField.fourier g) p = (0 : ℂ)) →
        ∀ (f : Test), twoPoint m f g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_eq_zero_of_futureCausal

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f : Test},
      (∀ (p : ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)),
          FutureCausal p → (FreeField.fourier f) p = (0 : ℂ)) →
        ∀ (g : Test), twoPoint m f g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_eq_zero_of_futureCausal_left

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test), twoPoint m (kleinGordon m f) g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_kleinGordon_left

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test), twoPoint m f (kleinGordon m g) = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_kleinGordon_right

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (L : ↥(orthochronousLorentzGroup (3 : ℕ)))
      (f g : Test), twoPoint m ((lorentz ↑L) f) ((lorentz ↑L) g) = twoPoint m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_lorentz

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (a : Spacetime) (f g : Test),
      twoPoint m ((translate a) f) ((translate a) g) = twoPoint m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_translate

noncomputable example :
    Fin (4 : ℕ) → Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.unitVector

/-! ### 8C: the commutator under reflections -/

example :
    ∀ (m : ℝ) (π : Fin (3 : ℕ) → ℝ), FutureShell.action m parity π = -π :=
  @ProjectAinos.QuantumFieldTheory.FreeField.action_parity

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Test → Test → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f g : Test),
      FreeField.commutator m f g = (2 : ℂ) * I * ↑(twoPoint m f g).im :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_eq

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          (lorentz timeReversal) f = f →
            (lorentz timeReversal) g = g → FreeField.commutator m f g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_eq_zero_of_timeReversal

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)],
      FreeField.commutator m (evenPart (bump (0 : Spacetime) (1 : ℝ) one_pos))
          (evenPart (bump (spacePoint (5 : ℝ)) (1 : ℝ) one_pos)) =
        (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_evenBump_spacePoint

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (L : ↥(orthochronousLorentzGroup (3 : ℕ)))
      (f g : Test),
      FreeField.commutator m ((lorentz ↑L) f) ((lorentz ↑L) g) = FreeField.commutator m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_lorentz

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          FreeField.commutator m ((lorentz timeReversal) f) ((lorentz timeReversal) g) =
            -FreeField.commutator m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_timeReversal

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (a : Spacetime) (f g : Test),
      FreeField.commutator m ((translate a) f) ((translate a) g) = FreeField.commutator m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_translate

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (a : Spacetime)
      (L : ↥(orthochronousLorentzGroup (3 : ℕ))) {f g : Test},
      conjugate f = f →
        conjugate g = g →
          (lorentz timeReversal) f = f →
            (lorentz timeReversal) g = g →
              FreeField.commutator m ((translate a) ((lorentz ↑L) f))
                  ((translate a) ((lorentz ↑L) g)) =
                (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_translate_lorentz

example :
    ∀ (p : Spacetime) (r : ℝ) (hr : (0 : ℝ) < r), conjugate (bump p r hr) = bump p r hr :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_bump

example :
    ∀ {f : Test}, conjugate f = f → conjugate (evenPart f) = evenPart f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_evenPart

example :
    ∀ (L : ↥(LorentzGroup (3 : ℕ))) (f : Test),
      conjugate ((lorentz L) f) = (lorentz L) (conjugate f) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_lorentz

example :
    ∀ (a : Spacetime) (f : Test), conjugate ((translate a) f) = (translate a) (conjugate f) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_translate

example :
    SpacelikeSeparated (evenPart (bump (0 : Spacetime) (1 : ℝ) one_pos))
      (evenPart (bump (spacePoint (5 : ℝ)) (1 : ℝ) one_pos)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.evenBump_spacePoint_spacelikeSeparated

noncomputable example :
    Test → Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.evenPart

example :
    ∀ (f : Test) (x : Spacetime),
      (evenPart f : Spacetime → ℂ) x =
        (1 / 2 : ℂ) *
          ((f : Spacetime → ℂ) x +
            (f : Spacetime → ℂ)
              (((↑timeReversal :
                    ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                      ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
                  ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
                    ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
                x)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.evenPart_apply

example :
    ∀ {p : Spacetime},
      p (0 : Fin ((3 : ℕ) + (1 : ℕ))) = (0 : ℝ) →
        ∀ (r : ℝ) (hr : (0 : ℝ) < r), (evenPart (bump p r hr)) p = (1 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.evenPart_bump_self

example :
    ∀ {f : Test},
      conjugate f = f →
        ∀ (p : Spacetime), (FreeField.fourier f) (-p) = star ((FreeField.fourier f) p) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_neg

example :
    intervalQuadratic (unitVector (0 : Fin (4 : ℕ))) = (1 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.intervalQuadratic_unitVector_zero

example :
    ∀ (f : Test), (lorentz timeReversal) (evenPart f) = evenPart f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.lorentz_timeReversal_evenPart

example :
    ∀ (x : Spacetime),
      ‖((↑timeReversal :
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                  ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
            x‖ =
        ‖x‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_timeReversal

noncomputable example :
    ↥(orthochronousLorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.parity

noncomputable example :
    Spacetime ≃ₗ[ℝ] Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.parityLinear

example :
    ∀ (m : ℝ) (π : Fin (3 : ℕ) → ℝ),
      ((↑timeReversal :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
            ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
          (shellPoint m π) =
        -shellPoint m (-π) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.shellPoint_neg

example :
    ∀ (a : ℝ), spacePoint a (0 : Fin ((3 : ℕ) + (1 : ℕ))) = (0 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.spacePoint_zero

example :
    ∀ (x : Spacetime), space (parityLinear x) = -space x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.space_parityLinear

noncomputable example :
    ↥(LorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.timeReversal

example :
    ∀ (x : Spacetime) (i : Fin (4 : ℕ)),
      ((↑timeReversal :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
            ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
          x i =
        flipSign i * x i :=
  @ProjectAinos.QuantumFieldTheory.FreeField.timeReversal_apply

example :
    timeReversal⁻¹ = timeReversal :=
  @ProjectAinos.QuantumFieldTheory.FreeField.timeReversal_inv

example :
    timeReversal * timeReversal = (1 : ↥(LorentzGroup (3 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.timeReversal_mul_self

example :
    ∀ (x : Spacetime),
      ((↑timeReversal :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
            ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
          (((↑timeReversal :
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) ≃ₗ[ℝ]
                  ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)) :
              ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ) →
                ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ))
            x) =
        x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.timeReversal_timeReversal

example :
    ∀ (x : Spacetime), time (parityLinear x) = time x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.time_parityLinear

example :
    ∀ {p : Spacetime},
      p (0 : Fin ((3 : ℕ) + (1 : ℕ))) = (0 : ℝ) →
        ∀ (r : ℝ) (hr : (0 : ℝ) < r), tsupport ⇑(evenPart (bump p r hr)) ⊆ Metric.closedBall p r :=
  @ProjectAinos.QuantumFieldTheory.FreeField.tsupport_evenPart_bump

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          twoPoint m ((lorentz timeReversal) f) ((lorentz timeReversal) g) = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_timeReversal

/-! ### 8C: complex boosts and locality in opposite wedges -/

example :
    ∀ (x p : Spacetime),
      (pair x) p =
        x (0 : Fin ((3 : ℕ) + (1 : ℕ))) * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) -
              x (1 : Fin ((3 : ℕ) + (1 : ℕ))) *
                p (1 : Fin ((3 : ℕ) + (1 : ℕ))) -
            x (2 : Fin ((3 : ℕ) + (1 : ℕ))) *
              p (2 : Fin ((3 : ℕ) + (1 : ℕ))) -
          x (3 : Fin ((3 : ℕ) + (1 : ℕ))) * p (3 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_coord

noncomputable example :
    ℂ → Spacetime → Spacetime →L[ℝ] ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm

example :
    ∀ (θ : ℂ) (p x : Spacetime),
      (boostForm θ p) x =
        ↑(x (0 : Fin ((3 : ℕ) + (1 : ℕ))) *
                    p (0 : Fin ((3 : ℕ) + (1 : ℕ))) -
                  x (1 : Fin ((3 : ℕ) + (1 : ℕ))) *
                    p (1 : Fin ((3 : ℕ) + (1 : ℕ)))) *
              cosh θ +
            ↑(x (0 : Fin ((3 : ℕ) + (1 : ℕ))) *
                    p (1 : Fin ((3 : ℕ) + (1 : ℕ))) -
                  x (1 : Fin ((3 : ℕ) + (1 : ℕ))) *
                    p (0 : Fin ((3 : ℕ) + (1 : ℕ)))) *
              sinh θ -
          ↑(x (2 : Fin ((3 : ℕ) + (1 : ℕ))) *
                p (2 : Fin ((3 : ℕ) + (1 : ℕ))) +
              x (3 : Fin ((3 : ℕ) + (1 : ℕ))) *
                p (3 : Fin ((3 : ℕ) + (1 : ℕ)))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_apply

example :
    ∀ (p x : Spacetime), (boostForm (0 : ℂ) p) x = ↑((pair x) p) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_zero

noncomputable example :
    Set Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.leftWedge

noncomputable example :
    Set Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rightWedge

example :
    IsClosed leftWedge :=
  @ProjectAinos.QuantumFieldTheory.FreeField.isClosed_leftWedge

example :
    IsClosed rightWedge :=
  @ProjectAinos.QuantumFieldTheory.FreeField.isClosed_rightWedge

example :
    ∀ (θ : ℂ),
      cosh θ =
        ↑(Real.cosh θ.re * Real.cos θ.im) +
          ↑(Real.sinh θ.re * Real.sin θ.im) * I :=
  @ProjectAinos.QuantumFieldTheory.FreeField.cosh_eq_re_im

example :
    ∀ (θ : ℂ),
      sinh θ =
        ↑(Real.sinh θ.re * Real.cos θ.im) +
          ↑(Real.cosh θ.re * Real.sin θ.im) * I :=
  @ProjectAinos.QuantumFieldTheory.FreeField.sinh_eq_re_im

example :
    ∀ (θ : ℂ) (p x : Spacetime),
      ((boostForm θ p) x).im =
        Real.sin θ.im *
          (x (0 : Fin ((3 : ℕ) + (1 : ℕ))) *
              (Real.sinh θ.re * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
                Real.cosh θ.re * p (1 : Fin ((3 : ℕ) + (1 : ℕ)))) -
            x (1 : Fin ((3 : ℕ) + (1 : ℕ))) *
              (Real.cosh θ.re * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
                Real.sinh θ.re * p (1 : Fin ((3 : ℕ) + (1 : ℕ))))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_im

example :
    ∀ {p : Spacetime},
      |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤ p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
        ∀ (s : ℝ),
          |Real.sinh s * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
                Real.cosh s * p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤
            Real.cosh s * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
              Real.sinh s * p (1 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.abs_boost_le

example :
    ∀ {θ : ℂ},
      (0 : ℝ) ≤ θ.im ∧ θ.im ≤ Real.pi →
        ∀ {p : Spacetime},
          |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤
              p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
            ∀ {x : Spacetime},
              x ∈ leftWedge → (0 : ℝ) ≤ ((boostForm θ p) x).im :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_im_nonneg

example :
    ∀ {p : Spacetime},
      FutureCausal p →
        |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤ p (0 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.abs_one_le_of_futureCausal

example :
    ∀ {θ : ℂ}, |θ.re| ≤ (1 : ℝ) → ‖cosh θ‖ ≤ (3 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_cosh_le

example :
    ∀ {θ : ℂ}, |θ.re| ≤ (1 : ℝ) → ‖sinh θ‖ ≤ (3 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_sinh_le

example :
    ∀ (θ : ℂ) (p : Spacetime),
      (boostForm θ p) (unitVector (0 : Fin (4 : ℕ))) =
        cosh θ * ↑(p (0 : Fin ((3 : ℕ) + (1 : ℕ)))) +
          sinh θ * ↑(p (1 : Fin ((3 : ℕ) + (1 : ℕ)))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_unitVector_zero

example :
    ∀ (θ : ℂ) (p : Spacetime),
      (boostForm θ p) (unitVector (1 : Fin (4 : ℕ))) =
        -(sinh θ * ↑(p (0 : Fin ((3 : ℕ) + (1 : ℕ)))) +
            cosh θ * ↑(p (1 : Fin ((3 : ℕ) + (1 : ℕ))))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_unitVector_one

example :
    ∀ (θ : ℂ) (p : Spacetime),
      (boostForm θ p) (unitVector (2 : Fin (4 : ℕ))) =
        -↑(p (2 : Fin ((3 : ℕ) + (1 : ℕ)))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_unitVector_two

example :
    ∀ (θ : ℂ) (p : Spacetime),
      (boostForm θ p) (unitVector (3 : Fin (4 : ℕ))) =
        -↑(p (3 : Fin ((3 : ℕ) + (1 : ℕ)))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_unitVector_three

example :
    ∀ {θ : ℂ},
      |θ.re| ≤ (1 : ℝ) →
        ∀ (p : Spacetime),
          ‖p‖ ^ (2 : ℕ) ≤
            (18 : ℝ) * ∑ j, ‖(boostForm θ p) (unitVector j)‖ ^ (2 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_sq_le_sum_boostForm

noncomputable example :
    Test → ℂ → Spacetime → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform

example :
    ∀ (h : Test) (p : Spacetime),
      boostTransform h (0 : ℂ) p = (FreeField.fourier h) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform_zero

noncomputable example :
    ℂ → Spacetime → Test → Prop :=
  @ProjectAinos.QuantumFieldTheory.FreeField.Damped

example :
    ∀ {θ : ℂ},
      (0 : ℝ) ≤ θ.im ∧ θ.im ≤ Real.pi →
        ∀ {p : Spacetime},
          |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤
              p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
            ∀ {h : Test}, tsupport ⇑h ⊆ leftWedge → Damped θ p h :=
  @ProjectAinos.QuantumFieldTheory.FreeField.damped_of_leftWedge

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h → ∀ (v : Spacetime), Damped θ p (∂_{v} h) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.Damped.lineDeriv

example :
    ∀ {θ : ℂ} {p x : Spacetime},
      (0 : ℝ) ≤ ((boostForm θ p) x).im →
        ‖cexp ((boostForm θ p) x * I)‖ ≤ (1 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_cexp_boostForm_le

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h →
        ∀ (x : Spacetime), ‖cexp ((boostForm θ p) x * I) * h x‖ ≤ ‖h x‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_boostIntegrand_le

example :
    ∀ (θ : ℂ) (p : Spacetime) (h : Test),
      Continuous fun x => cexp ((boostForm θ p) x * I) * h x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_boostIntegrand

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h →
        Integrable (fun x => cexp ((boostForm θ p) x * I) * h x) volume :=
  @ProjectAinos.QuantumFieldTheory.FreeField.integrable_boostIntegrand

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h → ‖boostTransform h θ p‖ ≤ ∫ (x : Spacetime), ‖h x‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_boostTransform_le

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h →
        ∀ (v : Spacetime),
          boostTransform (∂_{v} h) θ p =
            -(I * (boostForm θ p) v) * boostTransform h θ p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform_lineDeriv

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h →
        ∀ (v : Spacetime),
          boostTransform (∂_{v} (∂_{v} h)) θ p =
            -(boostForm θ p) v ^ (2 : ℕ) * boostTransform h θ p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform_lineDeriv_two

example :
    ∀ {θ : ℂ} {p : Spacetime} {h : Test},
      Damped θ p h →
        ∀ (v : Spacetime),
          ‖(boostForm θ p) v‖ ^ (2 : ℕ) * ‖boostTransform h θ p‖ ≤
            ∫ (x : Spacetime), ‖(∂_{v} (∂_{v} h)) x‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_sq_mul_boostTransform_le

noncomputable example :
    Test → ℝ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.decayConst

example :
    ∀ {θ : ℂ},
      |θ.re| ≤ (1 : ℝ) →
        ∀ {p : Spacetime} {h : Test},
          Damped θ p h →
            ((1 : ℝ) + ‖p‖) ^ (2 : ℕ) * ‖boostTransform h θ p‖ ≤
              decayConst h :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform_decay

example :
    ∀ (h : Test), (0 : ℝ) ≤ decayConst h :=
  @ProjectAinos.QuantumFieldTheory.FreeField.decayConst_nonneg

noncomputable example :
    Set ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.box

noncomputable example :
    Set ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.closedBox

example :
    IsOpen box :=
  @ProjectAinos.QuantumFieldTheory.FreeField.isOpen_box

example :
    closure box = closedBox :=
  @ProjectAinos.QuantumFieldTheory.FreeField.closure_box

example :
    box ⊆ closedBox :=
  @ProjectAinos.QuantumFieldTheory.FreeField.box_subset_closedBox

example :
    IsPreconnected box :=
  @ProjectAinos.QuantumFieldTheory.FreeField.isPreconnected_box

noncomputable example :
    ℂ → Spacetime → Spacetime → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostFormDeriv

example :
    ∀ (θ : ℂ) (p x : Spacetime),
      HasDerivAt (fun θ => (boostForm θ p) x) (boostFormDeriv θ p x) θ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.hasDerivAt_boostForm

example :
    ∀ (p x : Spacetime), Continuous fun θ => (boostForm θ p) x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_boostForm_rapidity

example :
    ∀ (θ : ℂ) (x : Spacetime), Continuous fun p => (boostForm θ p) x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_boostForm_momentum

example :
    ∀ (θ : ℂ) (p : Spacetime), Continuous fun x => boostFormDeriv θ p x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_boostFormDeriv

example :
    ∀ {θ : ℂ},
      |θ.re| ≤ (1 : ℝ) →
        ∀ (p x : Spacetime), ‖boostFormDeriv θ p x‖ ≤ (12 : ℝ) * ‖p‖ * ‖x‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_boostFormDeriv_le

example :
    ∀ (θ : ℂ) (p x : Spacetime) (h : Test),
      HasDerivAt (fun θ => cexp ((boostForm θ p) x * I) * h x)
        (cexp ((boostForm θ p) x * I) * (boostFormDeriv θ p x * I) * h x) θ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.hasDerivAt_boostIntegrand

example :
    ∀ {θ : ℂ},
      θ ∈ closedBox ↔ |θ.re| ≤ (1 : ℝ) ∧ (0 : ℝ) ≤ θ.im ∧ θ.im ≤ Real.pi :=
  @ProjectAinos.QuantumFieldTheory.FreeField.mem_closedBox_iff

example :
    ∀ {θ₀ : ℂ},
      θ₀ ∈ box →
        ∀ {p : Spacetime},
          |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤
              p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
            ∀ {h : Test},
              tsupport ⇑h ⊆ leftWedge →
                HasDerivAt (fun θ => boostTransform h θ p)
                  (∫ (x : Spacetime),
                    cexp ((boostForm θ₀ p) x * I) *
                        (boostFormDeriv θ₀ p x * I) *
                      h x)
                  θ₀ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.hasDerivAt_boostTransform

example :
    ∀ {p : Spacetime},
      |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤ p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
        ∀ {h : Test},
          tsupport ⇑h ⊆ leftWedge →
            DifferentiableOn ℂ (fun θ => boostTransform h θ p) box :=
  @ProjectAinos.QuantumFieldTheory.FreeField.differentiableOn_boostTransform

example :
    ∀ {p : Spacetime},
      |p (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤ p (0 : Fin ((3 : ℕ) + (1 : ℕ))) →
        ∀ {h : Test},
          tsupport ⇑h ⊆ leftWedge →
            ContinuousOn (fun θ => boostTransform h θ p) closedBox :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuousOn_boostTransform

example :
    ∀ {L : ↥(LorentzGroup (3 : ℕ))},
      (∀ (v : ProjectAinos.SmoothGeometry.MinkowskiModel (3 : ℕ)),
          time (L.val v) = time v) →
        ∀ (v : Spacetime), FutureCausal (L.val v) ↔ FutureCausal v :=
  @ProjectAinos.QuantumFieldTheory.FreeField.futureCausal_iff_of_time

noncomputable example :
    ℝ → Spacetime ≃ₗ[ℝ] Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear

example :
    ∀ (s : ℝ) (p : Spacetime),
      (rapidityLinear s) p (0 : Fin ((3 : ℕ) + (1 : ℕ))) =
        Real.cosh s * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
          Real.sinh s * p (1 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear_zero

example :
    ∀ (s : ℝ) (p : Spacetime),
      (rapidityLinear s) p (1 : Fin ((3 : ℕ) + (1 : ℕ))) =
        Real.sinh s * p (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
          Real.cosh s * p (1 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear_one

example :
    ∀ (s : ℝ) (p : Spacetime),
      (rapidityLinear s) p (2 : Fin ((3 : ℕ) + (1 : ℕ))) =
        p (2 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear_two

example :
    ∀ (s : ℝ) (p : Spacetime),
      (rapidityLinear s) p (3 : Fin ((3 : ℕ) + (1 : ℕ))) =
        p (3 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear_three

example :
    ∀ (s : ℝ) (v w : Spacetime),
      (pair ((rapidityLinear s) v)) ((rapidityLinear s) w) = (pair v) w :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_rapidityLinear

example :
    ∀ (s : ℝ) (v : Spacetime),
      (rapidityLinear (-s)) ((rapidityLinear s) v) = v :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityLinear_neg_apply

example :
    ∀ (s : ℝ) {v : Spacetime},
      FutureCausal v → FutureCausal ((rapidityLinear s) v) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.futureCausal_rapidityLinear

noncomputable example :
    ℝ → ↥(orthochronousLorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityBoost

example :
    ∀ (s : ℝ) (p : Spacetime), (rapidityBoost s).val.val p = (rapidityLinear s) p :=
  @ProjectAinos.QuantumFieldTheory.FreeField.rapidityBoost_apply

example :
    ∀ (θ : ℂ) (s : ℝ) (p x : Spacetime),
      (boostForm (θ + ↑s) p) x = (boostForm θ ((rapidityBoost s).val.val p)) x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_add_ofReal

noncomputable example :
    Spacetime ≃ₗ[ℝ] Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.halfTurnLinear

example :
    ∀ (v w : Spacetime),
      (pair (halfTurnLinear v)) (halfTurnLinear w) = (pair v) w :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_halfTurnLinear

noncomputable example :
    ↥(orthochronousLorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.halfTurn

example :
    ∀ (p : Spacetime),
      halfTurn.val.val p =
        ![p (0 : Fin ((3 : ℕ) + (1 : ℕ))), p (1 : Fin ((3 : ℕ) + (1 : ℕ))),
          -p (2 : Fin ((3 : ℕ) + (1 : ℕ))),
          -p (3 : Fin ((3 : ℕ) + (1 : ℕ)))] :=
  @ProjectAinos.QuantumFieldTheory.FreeField.halfTurn_apply

noncomputable example :
    ↥(LorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pointReflection

example :
    pointReflection⁻¹ = pointReflection :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pointReflection_inv

example :
    ∀ (f : Test) (x : Spacetime), ((lorentz pointReflection) f) x = f (-x) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.lorentz_pointReflection_apply

example :
    ∀ (f : Test) (p : Spacetime),
      (FreeField.fourier ((lorentz pointReflection) f)) p =
        (FreeField.fourier f) (-p) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.fourier_pointReflection

example :
    ∀ (p x : Spacetime),
      (boostForm (↑Real.pi * I) p) x = ↑((pair x) (-halfTurn.val.val p)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostForm_pi_I

example :
    ∀ (h : Test) (p : Spacetime),
      boostTransform h (↑Real.pi * I) p =
        (FreeField.fourier h) (-halfTurn.val.val p) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.boostTransform_pi_I

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (π : Fin (3 : ℕ) → ℝ),
      |shellPoint m π (1 : Fin ((3 : ℕ) + (1 : ℕ)))| ≤
        shellPoint m π (0 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.abs_shellPoint_le

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)],
      Integrable FreeField.decay (shellMeasure m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.integrable_decay

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {θ : ℂ},
      θ ∈ closedBox →
        ∀ {h : Test},
          tsupport ⇑h ⊆ leftWedge →
            Continuous fun π => boostTransform h θ (shellPoint m π) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_boostTransform_shell

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {θ : ℂ},
      θ ∈ closedBox →
        ∀ {h : Test},
          tsupport ⇑h ⊆ leftWedge →
            ∀ (π : Fin (3 : ℕ) → ℝ),
              ‖boostTransform h θ (shellPoint m π)‖ ≤
                decayConst h * (((1 : ℝ) + ‖π‖) ^ (2 : ℕ))⁻¹ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_boostTransform_shell_le

noncomputable example :
    ℝ → Test → Test → ℂ → (Fin (3 : ℕ) → ℝ) → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeIntegrand

noncomputable example :
    ℝ → Test → Test → ℂ → ℂ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeFunction

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ : ℂ}, θ ∈ closedBox → Continuous (wedgeIntegrand m f g θ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuous_wedgeIntegrand

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ : ℂ},
            θ ∈ closedBox →
              ∀ (π : Fin (3 : ℕ) → ℝ),
                ‖wedgeIntegrand m f g θ π‖ ≤
                  decayConst f * decayConst g * FreeField.decay π :=
  @ProjectAinos.QuantumFieldTheory.FreeField.norm_wedgeIntegrand_le

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ : ℂ},
            θ ∈ closedBox →
              Integrable (wedgeIntegrand m f g θ) (shellMeasure m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.integrable_wedgeIntegrand

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ContinuousOn (wedgeFunction m f g) closedBox :=
  @ProjectAinos.QuantumFieldTheory.FreeField.continuousOn_wedgeFunction

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ (π : Fin (3 : ℕ) → ℝ),
            DifferentiableOn ℂ (fun θ => wedgeIntegrand m f g θ π) box :=
  @ProjectAinos.QuantumFieldTheory.FreeField.differentiableOn_wedgeIntegrand

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ₀ : ℂ}, θ₀ ∈ box → DifferentiableAt ℂ (wedgeFunction m f g) θ₀ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.differentiableAt_wedgeFunction

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ : ℂ},
            θ ∈ closedBox →
              ∀ (s : ℝ),
                wedgeFunction m f g (θ + ↑s) = wedgeFunction m f g θ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeFunction_add_ofReal

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          ∀ {θ₀ : ℂ}, θ₀ ∈ box → deriv (wedgeFunction m f g) θ₀ = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.deriv_wedgeFunction

example :
    ∀ {m : ℝ} [Fact ((0 : ℝ) < m)] {f g : Test},
      tsupport ⇑f ⊆ leftWedge →
        tsupport ⇑g ⊆ leftWedge →
          wedgeFunction m f g (0 : ℂ) = wedgeFunction m f g (↑Real.pi * I) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeFunction_zero_eq_pi_I

example :
    ∀ {f : Test},
      tsupport ⇑f ⊆ rightWedge →
        tsupport ⇑((lorentz pointReflection) f) ⊆ leftWedge :=
  @ProjectAinos.QuantumFieldTheory.FreeField.tsupport_pointReflection_subset

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f : Test},
      conjugate f = f →
        ∀ (g : Test),
          wedgeFunction m ((lorentz pointReflection) f) g (0 : ℂ) =
            twoPoint m f g :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeFunction_zero

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test) {g : Test},
      conjugate g = g →
        wedgeFunction m ((lorentz pointReflection) f) g (↑Real.pi * I) =
          twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.wedgeFunction_pi_I

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          tsupport ⇑f ⊆ rightWedge →
            tsupport ⇑g ⊆ leftWedge → twoPoint m f g = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_comm_of_wedge

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          tsupport ⇑f ⊆ rightWedge →
            tsupport ⇑g ⊆ leftWedge → FreeField.commutator m f g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_eq_zero_of_wedge

/-! ### 8C: truncation of Schwartz tests -/

noncomputable example :
    (E : Type u_1) → [NormedAddCommGroup E] → ContDiffBump (0 : E) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.unitBump

example :
    ∀ (E : Type u_1) [NormedAddCommGroup E],
      (unitBump E).rIn = (1 : ℝ) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.unitBump_rIn

example :
    ∀ (E : Type u_1) [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (i : ℕ),
      ∃ B, ∀ (x : E), ‖iteratedFDeriv ℝ i (↑(unitBump E)) x‖ ≤ B :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.exists_bound_iteratedFDeriv_unitBump

noncomputable example :
    {E : Type u_1} →
      [NormedAddCommGroup E] →
        [NormedSpace ℝ E] → [FiniteDimensional ℝ E] → ℕ → E → ℝ :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.scaledBump

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ),
      scaledBump n =
        ↑(unitBump E) ∘ ⇑((↑n + (1 : ℝ))⁻¹ • ContinuousLinearMap.id ℝ E) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.scaledBump_eq_comp

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ),
      ContDiff ℝ ∞ (scaledBump n : E → ℝ) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.contDiff_scaledBump

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ),
      HasCompactSupport (scaledBump n : E → ℝ) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.hasCompactSupport_scaledBump

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
      {x : E}, ‖x‖ ≤ ↑n + (1 : ℝ) → scaledBump n x = (1 : ℝ) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.scaledBump_eq_one

example :
    ∀ {E : Type u_1} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n i : ℕ)
      {B : ℝ},
      (∀ (y : E), ‖iteratedFDeriv ℝ i (↑(unitBump E)) y‖ ≤ B) →
        ∀ (x : E), ‖iteratedFDeriv ℝ i (scaledBump n) x‖ ≤ B :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.norm_iteratedFDeriv_scaledBump_le

noncomputable example :
    {E : Type u_1} →
      {F : Type u_2} →
        [NormedAddCommGroup E] →
          [NormedSpace ℝ E] →
            [FiniteDimensional ℝ E] →
              [NormedAddCommGroup F] →
                [NormedSpace ℝ F] → ℕ → 𝓢(E, F) → 𝓢(E, F) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.truncate

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
      (f : 𝓢(E, F)) (x : E), (truncate n f) x = scaledBump n x • f x :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.truncate_apply

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
      (f : 𝓢(E, F)), HasCompactSupport ⇑(truncate n f) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.hasCompactSupport_truncate

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
      (f : 𝓢(E, F)), tsupport ⇑(truncate n f) ⊆ tsupport ⇑f :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.tsupport_truncate_subset

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
      (f : 𝓢(E, F)) {x : E},
      ‖x‖ < ↑n + (1 : ℝ) → ⇑(truncate n f - f) =ᶠ[nhds x] (0 : E → F) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.truncate_sub_eventuallyEq

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (k l : ℕ)
      (f : 𝓢(E, F)),
      ∃ C,
        ∀ (n : ℕ),
          (SchwartzMap.seminorm ℝ k l) (truncate n f - f) ≤
            C / (↑n + (1 : ℝ)) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.seminorm_truncate_sub_le

example :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : 𝓢(E, F)),
      Filter.Tendsto (fun n => truncate n f) Filter.atTop (nhds f) :=
  @ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation.tendsto_truncate

/-! ### 8C: locality at spacelike separation -/

noncomputable example :
    (Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) → Spacetime ≃ₗ[ℝ] Spacetime :=
  @ProjectAinos.QuantumFieldTheory.FreeField.spatialLinear

example :
    ∀ (Q : Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) (x : Spacetime),
      time ((spatialLinear Q) x) = time x :=
  @ProjectAinos.QuantumFieldTheory.FreeField.time_spatialLinear

example :
    ∀ (Q : Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) (x : Spacetime),
      space ((spatialLinear Q) x) = Q (space x) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.space_spatialLinear

example :
    ∀ (Q : Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) (v w : Spacetime),
      (pair ((spatialLinear Q) v)) ((spatialLinear Q) w) = (pair v) w :=
  @ProjectAinos.QuantumFieldTheory.FreeField.pair_spatialLinear

noncomputable example :
    (Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) →
      ↥(orthochronousLorentzGroup (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.spatial

noncomputable example :
    Space (3 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.firstAxis

noncomputable example :
    Space (3 : ℕ) → Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.alignment

example :
    ∀ (u : Space (3 : ℕ)), (alignment u) u = ‖u‖ • firstAxis :=
  @ProjectAinos.QuantumFieldTheory.FreeField.alignment_self

example :
    ∀ (Q : Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) (x : Spacetime),
      (spatial Q).val.val x (0 : Fin ((3 : ℕ) + (1 : ℕ))) =
        x (0 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.spatial_apply_zero

example :
    ∀ (Q : Space (3 : ℕ) ≃ₗᵢ[ℝ] Space (3 : ℕ)) (x : Spacetime),
      (spatial Q).val.val x (1 : Fin ((3 : ℕ) + (1 : ℕ))) =
        (Q (space x)).ofLp (0 : Fin (3 : ℕ)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.spatial_apply_one

noncomputable example :
    ℝ → ℝ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.nearRadius

example :
    ∀ {ε : ℝ}, (0 : ℝ) < ε → (0 : ℝ) < nearRadius ε :=
  @ProjectAinos.QuantumFieldTheory.FreeField.nearRadius_pos

example :
    ∀ (v w : Spacetime) (t : ℝ),
      (spatial (alignment (space v))).val.val (t • v + w)
          (0 : Fin ((3 : ℕ) + (1 : ℕ))) =
        t * v (0 : Fin ((3 : ℕ) + (1 : ℕ))) +
          w (0 : Fin ((3 : ℕ) + (1 : ℕ))) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.aligned_zero

example :
    ∀ (v w : Spacetime) (t : ℝ),
      |(spatial (alignment (space v))).val.val (t • v + w)
              (1 : Fin ((3 : ℕ) + (1 : ℕ))) -
            t * ‖space v‖| ≤
        ‖(space : Spacetime →L[ℝ] Space (3 : ℕ))‖ * ‖w‖ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.abs_aligned_one_sub_le

example :
    ∀ {v : Spacetime} {ε : ℝ} {w : Spacetime},
      ‖w‖ ≤ nearRadius ε →
        ∀ (t : ℝ),
          |(spatial (alignment (space v))).val.val (t • v + w)
                  (0 : Fin ((3 : ℕ) + (1 : ℕ)))| +
              |(spatial (alignment (space v))).val.val (t • v + w)
                    (1 : Fin ((3 : ℕ) + (1 : ℕ))) -
                  t * ‖space v‖| ≤
            |t| * |v (0 : Fin ((3 : ℕ) + (1 : ℕ)))| + ε / (4 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.aligned_bound

example :
    ∀ {v : Spacetime} {ε : ℝ},
      (0 : ℝ) < ε →
        ε ≤ ‖space v‖ - |time v| →
          ∀ {w : Spacetime},
            ‖w‖ ≤ nearRadius ε →
              (spatial (alignment (space v))).val.val ((1 / 2 : ℝ) • v + w) ∈
                rightWedge :=
  @ProjectAinos.QuantumFieldTheory.FreeField.aligned_mem_rightWedge

example :
    ∀ {v : Spacetime} {ε : ℝ},
      (0 : ℝ) < ε →
        ε ≤ ‖space v‖ - |time v| →
          ∀ {w : Spacetime},
            ‖w‖ ≤ nearRadius ε →
              (spatial (alignment (space v))).val.val (-(1 / 2 : ℝ) • v + w) ∈
                leftWedge :=
  @ProjectAinos.QuantumFieldTheory.FreeField.aligned_mem_leftWedge

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {x y : Spacetime} {ε : ℝ},
      (0 : ℝ) < ε →
        ε ≤ ‖space (x - y)‖ - |time (x - y)| →
          ∀ {f g : Test},
            conjugate f = f →
              conjugate g = g →
                tsupport ⇑f ⊆ Metric.ball x (nearRadius ε) →
                  tsupport ⇑g ⊆ Metric.ball y (nearRadius ε) →
                    twoPoint m f g = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_comm_of_near

example :
    ∀ {K L : Set Spacetime},
      IsCompact K →
        IsCompact L →
          (∀ x ∈ K, ∀ y ∈ L, Spacelike (x - y)) →
            ∃ ε,
              (0 : ℝ) < ε ∧
                ∀ x ∈ K, ∀ y ∈ L, ε ≤ ‖space (x - y)‖ - |time (x - y)| :=
  @ProjectAinos.QuantumFieldTheory.FreeField.exists_separation

noncomputable example :
    (φ : Spacetime → ℝ) →
      ContDiff ℝ ∞ φ → {f : Test} → HasCompactSupport ⇑f → Test :=
  @ProjectAinos.QuantumFieldTheory.FreeField.cutoff

example :
    ∀ (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
      (hf : HasCompactSupport ⇑f) (z : Spacetime),
      (cutoff φ hφ hf) z = ↑(φ z) * f z :=
  @ProjectAinos.QuantumFieldTheory.FreeField.cutoff_apply

example :
    ∀ (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
      (hf : HasCompactSupport ⇑f),
      conjugate f = f → conjugate (cutoff φ hφ hf) = cutoff φ hφ hf :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_cutoff

example :
    ∀ (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
      (hf : HasCompactSupport ⇑f), tsupport ⇑(cutoff φ hφ hf) ⊆ tsupport φ :=
  @ProjectAinos.QuantumFieldTheory.FreeField.tsupport_cutoff_subset

example :
    ∀ {f : Test},
      HasCompactSupport ⇑f →
        ∀ {δ : ℝ},
          (0 : ℝ) < δ →
            ∃ (ι : Type) (_ : Fintype ι) (c : ι → Spacetime) (F : ι → Test),
              (∀ (i : ι), c i ∈ tsupport ⇑f) ∧
                (∀ (i : ι), tsupport ⇑(F i) ⊆ Metric.ball (c i) δ) ∧
                  (conjugate f = f → ∀ (i : ι), conjugate (F i) = F i) ∧
                    f = ∑ i, F i :=
  @ProjectAinos.QuantumFieldTheory.FreeField.exists_cutoffs

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {ι κ : Type} [Fintype ι]
      [Fintype κ] (F : ι → Test) (G : κ → Test),
      twoPoint m (∑ i, F i) (∑ j, G j) = ∑ i, ∑ j, twoPoint m (F i) (G j) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_sum_sum

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          HasCompactSupport ⇑f →
            HasCompactSupport ⇑g →
              SpacelikeSeparated f g → twoPoint m f g = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_comm_of_spacelikeSeparated_of_compact

example :
    ∀ (n : ℕ) {f : Test},
      conjugate f = f → conjugate (truncate n f) = truncate n f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.conjugate_truncate

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          SpacelikeSeparated f g → twoPoint m f g = twoPoint m g f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.twoPoint_comm_of_spacelikeSeparated

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] {f g : Test},
      conjugate f = f →
        conjugate g = g →
          SpacelikeSeparated f g → FreeField.commutator m f g = (0 : ℂ) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.commutator_eq_zero_of_spacelikeSeparated

/-! ### 8D: the one-particle space -/

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test),
      ↑(oneParticleVector m f) = (oneParticle m) f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.coe_oneParticleVector

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)], Dense (Set.range (oneParticleVector m)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.dense_range_oneParticleVector

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (S : YM.Kernel.Gram (twoPoint m)),
      ∃ U : S.H.space ≃ₗᵢ[ℂ] ↥(oneParticleSpace m),
        ∀ (f : Test), U (S.plant f) = oneParticleVector m f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.exists_equiv_oneParticleGram

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (L : ↥(orthochronousLorentzGroup (3 : ℕ))),
      ∃ U : ↥(oneParticleSpace m) ≃ₗᵢ[ℂ] ↥(oneParticleSpace m),
        ∀ (f : Test),
          U (oneParticleVector m f) =
            oneParticleVector m ((lorentz (↑L : ↥(LorentzGroup (3 : ℕ))) : Test → Test) f) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.exists_lorentz_unitary

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (a : Spacetime),
      ∃ U : ↥(oneParticleSpace m) ≃ₗᵢ[ℂ] ↥(oneParticleSpace m),
        ∀ (f : Test),
          U (oneParticleVector m f) = oneParticleVector m ((translate a : Test → Test) f) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.exists_translation_unitary

example :
    ∀ (L : ↥(LorentzGroup (3 : ℕ))) (f : Test), (lorentz L) ((lorentz L⁻¹) f) = f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.lorentz_lorentz_inv

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)], YM.Analysis.NNKernel (twoPoint m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.nnKernel_twoPoint

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → YM.Kernel.Gram (twoPoint m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticleGram

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (f : Test),
      (oneParticleGram m).plant f = oneParticleVector m f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticleGram_plant

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Submodule ℂ ↥(Lp ℂ (2 : ENNReal) (shellMeasure m)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticleSpace

noncomputable example :
    (m : ℝ) → [Fact ((0 : ℝ) < m)] → Test → ↥(oneParticleSpace m) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticleVector

example :
    ∀ (m : ℝ) [Fact ((0 : ℝ) < m)] (g : Test),
      oneParticleVector m (kleinGordon m g) = (0 : ↥(oneParticleSpace m)) :=
  @ProjectAinos.QuantumFieldTheory.FreeField.oneParticleVector_kleinGordon

example :
    ∀ (a : Spacetime) (f : Test), (translate a) ((translate (-a)) f) = f :=
  @ProjectAinos.QuantumFieldTheory.FreeField.translate_translate_neg

example :
    ∀ {X : Type} {K : X → X → ℂ} (S T : YM.Kernel.Gram K),
      ∃ U : S.H.space ≃ₗᵢ[ℂ] T.H.space, ∀ (x : X), U (S.plant x) = T.plant x :=
  @ProjectAinos.QuantumFieldTheory.Gram.exists_equiv

example :
    ∀ {X : Type} {K : X → X → ℂ} (S : YM.Kernel.Gram K) {M : Type u_1}
      [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
      (p : X → M),
      (∀ (x y : X), ⟪p x, p y⟫_ℂ = K x y) →
        ∃ U : S.H.space →L[ℂ] M,
          (∀ (v : S.H.space), ‖U v‖ = ‖v‖) ∧ ∀ (x : X), U (S.plant x) = p x :=
  @ProjectAinos.QuantumFieldTheory.Gram.exists_isometry

example :
    ∀ {X : Type} {K : X → X → ℂ} (S : YM.Kernel.Gram K) (φ : X → X),
      Function.Surjective φ →
        (∀ (x y : X), K (φ x) (φ y) = K x y) →
          ∃ U : S.H.space ≃ₗᵢ[ℂ] S.H.space, ∀ (x : X), U (S.plant x) = S.plant (φ x) :=
  @ProjectAinos.QuantumFieldTheory.Gram.exists_unitary

example :
    ∀ {X : Type} {K : X → X → ℂ} {E : Type u_1} [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] (p : X → E),
      (∀ (x y : X), ⟪p x, p y⟫_ℂ = K x y) →
        ∀ (f : X →₀ ℂ),
          ⟪(Finsupp.linearCombination ℂ p : (X →₀ ℂ) → E) f,
              (Finsupp.linearCombination ℂ p : (X →₀ ℂ) → E) f⟫_ℂ =
            ∑ x ∈ f.support, ∑ y ∈ f.support, star ((f : X → ℂ) x) * ((f : X → ℂ) y * K x y) :=
  @ProjectAinos.QuantumFieldTheory.Gram.inner_linearCombination

noncomputable example :
    {X : Type} →
      {K : X → X → ℂ} →
        YM.Kernel.Gram K →
          (φ : X → X) →
            Function.Surjective φ → (∀ (x y : X), K (φ x) (φ y) = K x y) → YM.Kernel.Gram K :=
  @ProjectAinos.QuantumFieldTheory.Gram.reindex

section Lattice

open Matrix ProjectAinos.QuantumFieldTheory.Lattice

/-! ### 8E: reflection positivity of the lattice covariance -/

noncomputable example :
    (n : ℕ) → Matrix (ZMod n) (ZMod n) ℝ :=
  @ProjectAinos.QuantumFieldTheory.Lattice.cycleLaplacian

example :
    ∀ {n : ℕ} [NeZero n] (y : ZMod n → ℝ) (t : ZMod n),
      (cycleLaplacian n *ᵥ y) t = (2 : ℝ) * y t - y (t + (1 : ZMod n)) - y (t - (1 : ZMod n)) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.cycleLaplacian_mulVec

example :
    ∀ {n : ℕ} (t t' : ZMod n), cycleLaplacian n (-t) (-t') = cycleLaplacian n t t' :=
  @ProjectAinos.QuantumFieldTheory.Lattice.cycleLaplacian_neg

example :
    ∀ {n : ℕ} [NeZero n] (y : ZMod n → ℝ), (0 : ℝ) ≤ y ⬝ᵥ cycleLaplacian n *ᵥ y :=
  @ProjectAinos.QuantumFieldTheory.Lattice.cycleLaplacian_nonneg

example :
    ∀ {n : ℕ}, (cycleLaplacian n)ᵀ = cycleLaplacian n :=
  @ProjectAinos.QuantumFieldTheory.Lattice.cycleLaplacian_transpose

example :
    ∀ {n : ℕ} [NeZero n] (y : ZMod n → ℝ),
      y ⬝ᵥ cycleLaplacian n *ᵥ y = ∑ t, (y (t + (1 : ZMod n)) - y t) ^ (2 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.dotProduct_cycleLaplacian

example :
    ∀ {ι : Type} [Fintype ι] (x : ι → ℝ), (0 : ℝ) ≤ x ⬝ᵥ x :=
  @ProjectAinos.QuantumFieldTheory.Lattice.dotProduct_self_nonneg'

example :
    ∀ {n : ℕ} [NeZero n] {S : Type} [Fintype S] (K : Matrix S S ℝ)
      (x : ZMod n × S → ℝ),
      x ⬝ᵥ spaceCoupling n K *ᵥ x = ∑ t, (fun s => x (t, s)) ⬝ᵥ K *ᵥ fun s => x (t, s) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.dotProduct_spaceCoupling

example :
    ∀ {n : ℕ} [NeZero n] {S : Type} [Fintype S] [DecidableEq S]
      (x : ZMod n × S → ℝ),
      x ⬝ᵥ timeLaplacian n S *ᵥ x =
        ∑ s, (fun t => x (t, s)) ⬝ᵥ cycleLaplacian n *ᵥ fun t => x (t, s) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.dotProduct_timeLaplacian

example :
    ∀ {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} [NeZero N]
      {m : ℝ},
      m ≠ (0 : ℝ) →
        ∀ {K : Matrix S S ℝ},
          (∀ (y : S → ℝ), (0 : ℝ) ≤ y ⬝ᵥ K *ᵥ y) → IsUnit (latticeOperator N m K) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.isUnit_latticeOperator

noncomputable example :
    {S : Type} →
      [DecidableEq S] →
        (N : ℕ) → ℝ → Matrix S S ℝ → Matrix (ZMod ((2 : ℕ) * N) × S) (ZMod ((2 : ℕ) * N) × S) ℝ :=
  @ProjectAinos.QuantumFieldTheory.Lattice.latticeOperator

example :
    ∀ {S : Type} [DecidableEq S] {N : ℕ} [NeZero N] (m : ℝ) (K : Matrix S S ℝ)
      {i j : ZMod ((2 : ℕ) * N) × S},
      upperHalf N i.1 → upperHalf N (-j.1) → latticeOperator N m K i j = (0 : ℝ) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.latticeOperator_eq_zero

example :
    ∀ {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} [NeZero N]
      {m : ℝ},
      m ≠ (0 : ℝ) →
        ∀ {K : Matrix S S ℝ},
          Kᵀ = K →
            (∀ (y : S → ℝ), (0 : ℝ) ≤ y ⬝ᵥ K *ᵥ y) →
              ∀ (F : ZMod ((2 : ℕ) * N) × S → ℝ),
                (∀ (i : ZMod ((2 : ℕ) * N) × S), ¬upperHalf N i.1 → F i = (0 : ℝ)) →
                  (0 : ℝ) ≤ F ∘ timeReflection N S ⬝ᵥ (latticeOperator N m K)⁻¹ *ᵥ F :=
  @ProjectAinos.QuantumFieldTheory.Lattice.latticeOperator_reflection_positive

example :
    ∀ {S : Type} [DecidableEq S] {N : ℕ} (m : ℝ) (K : Matrix S S ℝ)
      (i j : ZMod ((2 : ℕ) * N) × S),
      latticeOperator N m K (timeReflection N S i) (timeReflection N S j) =
        latticeOperator N m K i j :=
  @ProjectAinos.QuantumFieldTheory.Lattice.latticeOperator_timeReflection

example :
    ∀ {S : Type} [DecidableEq S] {N : ℕ} (m : ℝ) {K : Matrix S S ℝ},
      Kᵀ = K → (latticeOperator N m K)ᵀ = latticeOperator N m K :=
  @ProjectAinos.QuantumFieldTheory.Lattice.latticeOperator_transpose

example :
    ∀ {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} [NeZero N] (m : ℝ)
      {K : Matrix S S ℝ},
      (∀ (y : S → ℝ), (0 : ℝ) ≤ y ⬝ᵥ K *ᵥ y) →
        ∀ (x : ZMod ((2 : ℕ) * N) × S → ℝ),
          m ^ (2 : ℕ) * x ⬝ᵥ x ≤ x ⬝ᵥ latticeOperator N m K *ᵥ x :=
  @ProjectAinos.QuantumFieldTheory.Lattice.le_dotProduct_latticeOperator

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)}, ¬upperHalf N t → ¬upperHalf N (-t) → -t = t :=
  @ProjectAinos.QuantumFieldTheory.Lattice.neg_eq_self_of_not_upperHalf

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)}, upperHalf N t → ¬upperHalf N (-t) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.not_upperHalf_neg

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)},
      upperHalf N t → ¬upperHalf N (-(t + (1 : ZMod ((2 : ℕ) * N)))) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.not_upperHalf_neg_add_one

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)},
      upperHalf N t → ¬upperHalf N (-(t - (1 : ZMod ((2 : ℕ) * N)))) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.not_upperHalf_neg_sub_one

example :
    ∀ {N : ℕ} [NeZero N], (1 : ℕ) < (2 : ℕ) * N :=
  @ProjectAinos.QuantumFieldTheory.Lattice.one_lt_two_mul

example :
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : Matrix Λ Λ ℝ),
      Aᵀ = A →
        (∀ (x : Λ → ℝ), (0 : ℝ) ≤ x ⬝ᵥ A *ᵥ x) →
          IsUnit A →
            ∀ (θ : Λ → Λ),
              Function.Involutive θ →
                (∀ (i j : Λ), A (θ i) (θ j) = A i j) →
                  ∀ (P : Set Λ),
                    (∀ i ∈ P, θ i ∉ P) →
                      (∀ i ∉ P, θ i ∉ P → θ i = i) →
                        (∀ i ∈ P, ∀ (j : Λ), θ j ∈ P → A i j = (0 : ℝ)) →
                          ∀ (F : Λ → ℝ), (∀ i ∉ P, F i = (0 : ℝ)) → (0 : ℝ) ≤ F ∘ θ ⬝ᵥ A⁻¹ *ᵥ F :=
  @ProjectAinos.QuantumFieldTheory.Lattice.reflection_positive

noncomputable example :
    {S : Type} → (n : ℕ) → Matrix S S ℝ → Matrix (ZMod n × S) (ZMod n × S) ℝ :=
  @ProjectAinos.QuantumFieldTheory.Lattice.spaceCoupling

example :
    ∀ {n : ℕ} [NeZero n] {S : Type} [Fintype S] (K : Matrix S S ℝ)
      (x : ZMod n × S → ℝ) (i : ZMod n × S),
      (spaceCoupling n K *ᵥ x) i = (K *ᵥ fun s => x (i.1, s)) i.2 :=
  @ProjectAinos.QuantumFieldTheory.Lattice.spaceCoupling_mulVec

example :
    ∀ {n : ℕ} {S : Type} {K : Matrix S S ℝ}, Kᵀ = K → (spaceCoupling n K)ᵀ = spaceCoupling n K :=
  @ProjectAinos.QuantumFieldTheory.Lattice.spaceCoupling_transpose

noncomputable example :
    (n : ℕ) → (S : Type) → [DecidableEq S] → Matrix (ZMod n × S) (ZMod n × S) ℝ :=
  @ProjectAinos.QuantumFieldTheory.Lattice.timeLaplacian

example :
    ∀ {n : ℕ} [NeZero n] {S : Type} [Fintype S] [DecidableEq S]
      (x : ZMod n × S → ℝ) (i : ZMod n × S),
      (timeLaplacian n S *ᵥ x) i = (cycleLaplacian n *ᵥ fun t => x (t, i.2)) i.1 :=
  @ProjectAinos.QuantumFieldTheory.Lattice.timeLaplacian_mulVec

example :
    ∀ {n : ℕ} {S : Type} [DecidableEq S], (timeLaplacian n S)ᵀ = timeLaplacian n S :=
  @ProjectAinos.QuantumFieldTheory.Lattice.timeLaplacian_transpose

noncomputable example :
    (N : ℕ) → (S : Type) → ZMod ((2 : ℕ) * N) × S → ZMod ((2 : ℕ) * N) × S :=
  @ProjectAinos.QuantumFieldTheory.Lattice.timeReflection

example :
    ∀ {N : ℕ} [NeZero N] (L : ℕ) [NeZero L] {m : ℝ},
      m ≠ (0 : ℝ) →
        ∀ (F : ZMod ((2 : ℕ) * N) × ZMod L → ℝ),
          (∀ (i : ZMod ((2 : ℕ) * N) × ZMod L), ¬upperHalf N i.1 → F i = (0 : ℝ)) →
            (0 : ℝ) ≤
              F ∘ timeReflection N (ZMod L) ⬝ᵥ (latticeOperator N m (cycleLaplacian L))⁻¹ *ᵥ F :=
  @ProjectAinos.QuantumFieldTheory.Lattice.torus_reflection_positive

noncomputable example :
    (N : ℕ) → ZMod ((2 : ℕ) * N) → Prop :=
  @ProjectAinos.QuantumFieldTheory.Lattice.upperHalf

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)},
      t.val < N → (t + (1 : ZMod ((2 : ℕ) * N))).val = t.val + (1 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.val_add_one

example :
    ∀ {N : ℕ} [NeZero N] (t : ZMod ((2 : ℕ) * N)), t.val < (2 : ℕ) * N :=
  @ProjectAinos.QuantumFieldTheory.Lattice.val_lt_two_mul

example :
    ∀ {N : ℕ} [NeZero N] (t : ZMod ((2 : ℕ) * N)),
      (-t).val = if t.val = (0 : ℕ) then (0 : ℕ) else (2 : ℕ) * N - t.val :=
  @ProjectAinos.QuantumFieldTheory.Lattice.val_neg

example :
    ∀ {N : ℕ} [NeZero N] {t : ZMod ((2 : ℕ) * N)},
      (0 : ℕ) < t.val → (t - (1 : ZMod ((2 : ℕ) * N))).val = t.val - (1 : ℕ) :=
  @ProjectAinos.QuantumFieldTheory.Lattice.val_sub_one

end Lattice

#print axioms twoPoint_self_nonneg
#print axioms twoPoint_lorentz
#print axioms twoPoint_kleinGordon_right
#print axioms commutator_translate_lorentz
#print axioms commutator_evenBump_spacePoint
#print axioms commutator_eq_zero_of_wedge
#print axioms tendsto_truncate
#print axioms commutator_eq_zero_of_spacelikeSeparated
#print axioms nnKernel_twoPoint
#print axioms exists_lorentz_unitary
#print axioms Lattice.latticeOperator_reflection_positive

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let user := privateToUserName name
    if (`ProjectAinos.QuantumFieldTheory.FreeField).isPrefixOf user ||
        (`ProjectAinos.QuantumFieldTheory.Gram).isPrefixOf user ||
        (`ProjectAinos.QuantumFieldTheory.Lattice).isPrefixOf user ||
        (`ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation).isPrefixOf user then
      count := count + 1
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  unless count > 0 do
    throwError "No free-field declarations were imported"
  logInfo m!"Free-field axiom audit passed for {count} declarations."
