/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.FreeField.Covariance
public import ProjectAinos.External.YM.Hilbert.Kolmogorov
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The one-particle space of the free field

The two-point function `W(f, g) = ⟨T f, T g⟩` is a **positive kernel** on the tests
(`nnKernel_twoPoint`): every matrix `(W(fᵢ, fⱼ))` is positive semidefinite. A positive kernel
has a realisation in a Hilbert space, the completion of the finitely supported combinations of
tests, and any two realisations are unitarily equivalent (`Gram.exists_equiv`).

The realisation of the two-point function is the **one-particle space**: the closure of the
range of `T` in `L²` of the shell measure (`oneParticleGram`). A translation or an orthochronous
Lorentz transformation of the tests is a unitary operator on it (`exists_translation_unitary`,
`exists_lorentz_unitary`), and the vector of a Klein–Gordon test is zero
(`oneParticleGram_kleinGordon`).
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex
open scoped SchwartzMap InnerProductSpace

namespace ProjectAinos.QuantumFieldTheory

/-! ### Realisations of a positive kernel -/

namespace Gram

variable {X : Type} {K : X → X → ℂ}

/-- The inner product of two finite combinations of vectors whose inner products are `K`. -/
theorem inner_linearCombination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : X → E) (hp : ∀ x y, ⟪p x, p y⟫_ℂ = K x y) (f : X →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ p f, Finsupp.linearCombination ℂ p f⟫_ℂ =
      ∑ x ∈ f.support, ∑ y ∈ f.support, star (f x) * (f y * K x y) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, hp, Complex.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **A family with the inner products `K` extends isometrically** from a realisation of `K`. -/
theorem exists_isometry (S : YM.Kernel.Gram K) {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] (p : X → M) (hp : ∀ x y, ⟪p x, p y⟫_ℂ = K x y) :
    ∃ U : S.H →L[ℂ] M, (∀ v, ‖U v‖ = ‖v‖) ∧ ∀ x, U (S.plant x) = p x := by
  have hnorm (f : X →₀ ℂ) : ‖Finsupp.linearCombination ℂ p f‖ = ‖S.stems f‖ := by
    have h := (inner_linearCombination p hp f).trans
      (inner_linearCombination S.plant S.measure f).symm
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
    rfl
  obtain ⟨U, -, hU⟩ := S.by_bound p 1 zero_le_one fun f => by rw [hnorm, one_mul]
  have hstems (f : X →₀ ℂ) : U (S.stems f) = Finsupp.linearCombination ℂ p f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single a r => simp [YM.Kernel.Gram.stems, hU]
  refine ⟨U, fun v => ?_, hU⟩
  refine S.whole.induction_on v (isClosed_eq (continuous_norm.comp U.continuous)
    continuous_norm) fun f => ?_
  rw [hstems, hnorm]

/-- **Two realisations of a positive kernel are unitarily equivalent.** -/
theorem exists_equiv (S T : YM.Kernel.Gram K) :
    ∃ U : S.H ≃ₗᵢ[ℂ] T.H, ∀ x, U (S.plant x) = T.plant x := by
  obtain ⟨U, hU, hUp⟩ := exists_isometry S T.plant T.measure
  obtain ⟨V, -, hVp⟩ := exists_isometry T S.plant S.measure
  have hUV : U.comp V = ContinuousLinearMap.id ℂ T.H :=
    T.by_bud fun x => by simp [hVp, hUp]
  have hsurj : Function.Surjective U := fun w =>
    ⟨V w, by simpa using congrArg (fun A : T.H →L[ℂ] T.H => A w) hUV⟩
  exact ⟨LinearIsometryEquiv.ofSurjective ⟨U.toLinearMap, hU⟩ hsurj, hUp⟩

/-- A realisation of `K` reindexed by a surjection that preserves `K`. -/
def reindex (S : YM.Kernel.Gram K) (φ : X → X) (hφ : Function.Surjective φ)
    (hK : ∀ x y, K (φ x) (φ y) = K x y) : YM.Kernel.Gram K where
  H := S.H
  plant := S.plant ∘ φ
  dense := by rw [Set.range_comp, hφ.range_eq, Set.image_univ]; exact S.dense
  measure x y := by rw [Function.comp_apply, Function.comp_apply, S.measure, hK]

/-- **A surjection that preserves the kernel is a unitary operator** on every realisation. -/
theorem exists_unitary (S : YM.Kernel.Gram K) (φ : X → X) (hφ : Function.Surjective φ)
    (hK : ∀ x y, K (φ x) (φ y) = K x y) :
    ∃ U : S.H ≃ₗᵢ[ℂ] S.H, ∀ x, U (S.plant x) = S.plant (φ x) :=
  exists_equiv S (reindex S φ hφ hK)

end Gram

namespace FreeField

open SpecialRelativity SmoothGeometry.Minkowski

variable (m : ℝ) [Fact (0 < m)]

/-! ### The positive kernel -/

/-- **The two-point function is a positive kernel.** -/
theorem nnKernel_twoPoint : YM.Analysis.NNKernel (twoPoint m) := fun n f => by
  exact Matrix.posSemidef_gram ℂ (fun i => oneParticle m (f i))

/-! ### The one-particle space -/

/-- The one-particle space: the closure of the range of `T` in `L²` of the shell measure. -/
def oneParticleSpace : Submodule ℂ (Lp ℂ 2 (shellMeasure m)) :=
  (LinearMap.range (oneParticle m).toLinearMap).topologicalClosure

instance : CompleteSpace (oneParticleSpace m) :=
  inferInstanceAs (CompleteSpace (LinearMap.range (oneParticle m).toLinearMap).topologicalClosure)

/-- The vector of a test in the one-particle space. -/
def oneParticleVector (f : Test) : oneParticleSpace m :=
  ⟨oneParticle m f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩

theorem coe_oneParticleVector (f : Test) :
    (oneParticleVector m f : Lp ℂ 2 (shellMeasure m)) = oneParticle m f := rfl

theorem dense_range_oneParticleVector : Dense (Set.range (oneParticleVector m)) := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro v
  rw [← Set.range_comp]
  have hv : (v : Lp ℂ 2 (shellMeasure m)) ∈
      (LinearMap.range (oneParticle m).toLinearMap).topologicalClosure := v.2
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hv
  exact hv

/-- **The one-particle space realises the two-point function**: the vectors of the tests span a
dense subspace, and their inner products are `W`. -/
def oneParticleGram : YM.Kernel.Gram (twoPoint m) where
  H := { space := oneParticleSpace m }
  plant := oneParticleVector m
  dense := (dense_range_oneParticleVector m).mono Submodule.subset_span
  measure f g := (twoPoint_def m f g).symm

theorem oneParticleGram_plant (f : Test) :
    (oneParticleGram m).plant f = oneParticleVector m f := rfl

/-- Every realisation of the two-point function is unitarily equivalent to the one-particle
space. -/
theorem exists_equiv_oneParticleGram (S : YM.Kernel.Gram (twoPoint m)) :
    ∃ U : S.H ≃ₗᵢ[ℂ] oneParticleSpace m, ∀ f, U (S.plant f) = oneParticleVector m f :=
  Gram.exists_equiv S (oneParticleGram m)

/-- The vector of a Klein–Gordon test is zero. -/
theorem oneParticleVector_kleinGordon (g : Test) : oneParticleVector m (kleinGordon m g) = 0 :=
  Subtype.ext (oneParticle_kleinGordon m g)

/-! ### Unitary translations and Lorentz transformations -/

omit [Fact (0 < m)] in
theorem translate_translate_neg (a : Spacetime) (f : Test) :
    translate a (translate (-a) f) = f := by
  ext x
  simp [translate_apply]

omit [Fact (0 < m)] in
theorem lorentz_lorentz_inv (L : LorentzGroup 3) (f : Test) :
    lorentz L (lorentz L⁻¹ f) = f := by
  ext x
  rw [lorentz_apply, lorentz_apply, inv_inv]
  change f ((L * L⁻¹).val x) = f x
  rw [mul_inv_cancel]
  rfl

/-- **A translation is a unitary operator on the one-particle space.** -/
theorem exists_translation_unitary (a : Spacetime) :
    ∃ U : oneParticleSpace m ≃ₗᵢ[ℂ] oneParticleSpace m,
      ∀ f, U (oneParticleVector m f) = oneParticleVector m (translate a f) :=
  Gram.exists_unitary (oneParticleGram m) (translate a)
    (fun f => ⟨translate (-a) f, translate_translate_neg a f⟩) (twoPoint_translate m a)

/-- **An orthochronous Lorentz transformation is a unitary operator on the one-particle
space.** -/
theorem exists_lorentz_unitary (L : orthochronousLorentzGroup 3) :
    ∃ U : oneParticleSpace m ≃ₗᵢ[ℂ] oneParticleSpace m,
      ∀ f, U (oneParticleVector m f) = oneParticleVector m (lorentz L.val f) :=
  Gram.exists_unitary (oneParticleGram m) (lorentz L.val)
    (fun f => ⟨lorentz L.val⁻¹ f, lorentz_lorentz_inv L.val f⟩) (twoPoint_lorentz m L)

end FreeField

end ProjectAinos.QuantumFieldTheory
