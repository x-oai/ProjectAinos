/-
Copyright (c) 2026 Masahiko G. Yamada. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProjectAinos.QuantumFieldTheory.FreeField.Wedge
public import ProjectAinos.SmoothGeometry.Fourier.SchwartzTruncation
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Locality of the free field at spacelike separation

The two-point function of real tests with spacelike separated supports is symmetric,
`W(f, g) = W(g, f)`, and the commutator vanishes (`twoPoint_comm_of_spacelikeSeparated`,
`commutator_eq_zero_of_spacelikeSeparated`). The supports need not be compact.

* **Two small tests.** If `f` and `g` are supported in balls of radius `nearRadius ε` about
  points `x` and `y` with `‖x⃗ − y⃗‖ − |x₀ − y₀| ≥ ε`, then a translation to the midpoint and a
  rotation of `x⃗ − y⃗` onto the first axis (`alignment`, a Householder reflection) place them in
  opposite wedges, and `twoPoint_comm_of_wedge` applies (`twoPoint_comm_of_near`).
* **Compact supports.** Compact spacelike separated supports are uniformly separated
  (`exists_separation`), and a smooth partition of unity splits each test into real pieces in
  small balls (`exists_cutoffs`); the two-point function is sesquilinear
  (`twoPoint_comm_of_spacelikeSeparated_of_compact`).
* **General tests.** The truncations `truncate n f` of `SchwartzTruncation` have compact
  supports inside the support of `f`, stay real, and converge to `f` in the Schwartz topology;
  the two-point function is continuous.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap Complex Filter Topology
open scoped SchwartzMap ContDiff Manifold

namespace ProjectAinos.QuantumFieldTheory.FreeField

open SpecialRelativity SmoothGeometry.Minkowski SmoothGeometry.Fourier.SchwartzTruncation

/-! ### Spatial isometries as Lorentz transformations -/

/-- A linear isometry of space, acting on spacetime with the time fixed. -/
def spatialLinear (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) : Spacetime ≃ₗ[ℝ] Spacetime where
  toFun x := vector (time x) (Q (space x))
  invFun x := vector (time x) (Q.symm (space x))
  map_add' x y := by
    rw [← vector_time_space (vector (time x) (Q (space x)) + vector (time y) (Q (space y)))]
    simp only [map_add, time_vector, space_vector]
  map_smul' c x := by
    rw [RingHom.id_apply, ← vector_time_space (c • vector (time x) (Q (space x)))]
    simp only [map_smul, time_vector, space_vector]
  left_inv x := by
    simp only [time_vector, space_vector, LinearIsometryEquiv.symm_apply_apply,
      vector_time_space]
  right_inv x := by
    simp only [time_vector, space_vector, LinearIsometryEquiv.apply_symm_apply,
      vector_time_space]

theorem time_spatialLinear (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) (x : Spacetime) :
    time (spatialLinear Q x) = time x := time_vector _ _

theorem space_spatialLinear (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) (x : Spacetime) :
    space (spatialLinear Q x) = Q (space x) := space_vector _ _

theorem pair_spatialLinear (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) (v w : Spacetime) :
    pair (spatialLinear Q v) (spatialLinear Q w) = pair v w := by
  rw [pair_apply, pair_apply, time_spatialLinear, time_spatialLinear, space_spatialLinear,
    space_spatialLinear, LinearIsometryEquiv.inner_map_map]

/-- A linear isometry of space, as an orthochronous Lorentz transformation. -/
def spatial (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) : orthochronousLorentzGroup 3 :=
  ⟨⟨spatialLinear Q, pair_spatialLinear Q⟩,
    futureCausal_iff_of_time (L := ⟨spatialLinear Q, pair_spatialLinear Q⟩)
      (time_spatialLinear Q)⟩

/-- The unit vector of the first space axis. -/
abbrev firstAxis : Space 3 := EuclideanSpace.single 0 1

/-- The reflection of space that turns `u` into `|u|` times the first axis. -/
def alignment (u : Space 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  Submodule.reflection (ℝ ∙ (u - ‖u‖ • firstAxis))ᗮ

theorem alignment_self (u : Space 3) : alignment u u = ‖u‖ • firstAxis := by
  refine Submodule.reflection_sub ?_
  have h1 : ‖firstAxis‖ = 1 := by simp [firstAxis]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), h1, mul_one]

theorem spatial_apply_zero (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) (x : Spacetime) :
    (spatial Q).val.val x 0 = x 0 := time_spatialLinear Q x

theorem spatial_apply_one (Q : Space 3 ≃ₗᵢ[ℝ] Space 3) (x : Spacetime) :
    (spatial Q).val.val x 1 = Q (space x) 0 := by
  change space (spatialLinear Q x) 0 = _
  rw [space_spatialLinear]

/-! ### Two small tests at spacelike separation -/

/-- The radius of balls about two points at spacelike separation `≥ ε`, small enough that the
tests on the balls lie in opposite wedges after a translation and a rotation. -/
def nearRadius (ε : ℝ) : ℝ := ε / (4 * (‖(space : Spacetime →L[ℝ] Space 3)‖ + 1))

theorem nearRadius_pos {ε : ℝ} (hε : 0 < ε) : 0 < nearRadius ε := by
  unfold nearRadius; positivity

theorem aligned_zero (v w : Spacetime) (t : ℝ) :
    (spatial (alignment (space v))).val.val (t • v + w) 0 = t * v 0 + w 0 := by
  rw [spatial_apply_zero]
  rfl

theorem abs_aligned_one_sub_le (v w : Spacetime) (t : ℝ) :
    |(spatial (alignment (space v))).val.val (t • v + w) 1 - t * ‖space v‖| ≤
      ‖(space : Spacetime →L[ℝ] Space 3)‖ * ‖w‖ := by
  rw [spatial_apply_one, map_add, map_smul, map_add, map_smul, alignment_self]
  have h1 : (t • (‖space v‖ • firstAxis) + alignment (space v) (space w)) 0 =
      t * ‖space v‖ + alignment (space v) (space w) 0 := by
    simp [firstAxis]
  rw [h1, add_sub_cancel_left]
  calc |alignment (space v) (space w) 0| ≤ ‖alignment (space v) (space w)‖ := by
        simpa using PiLp.norm_apply_le (alignment (space v) (space w)) 0
    _ = ‖space w‖ := LinearIsometryEquiv.norm_map _ _
    _ ≤ _ := (space : Spacetime →L[ℝ] Space 3).le_opNorm w

theorem aligned_bound {v : Spacetime} {ε : ℝ} {w : Spacetime} (hw : ‖w‖ ≤ nearRadius ε)
    (t : ℝ) :
    |(spatial (alignment (space v))).val.val (t • v + w) 0| +
        |(spatial (alignment (space v))).val.val (t • v + w) 1 - t * ‖space v‖| ≤
      |t| * |v 0| + ε / 4 := by
  have hC : 0 ≤ ‖(space : Spacetime →L[ℝ] Space 3)‖ := norm_nonneg _
  have hδ : (‖(space : Spacetime →L[ℝ] Space 3)‖ + 1) * nearRadius ε = ε / 4 := by
    unfold nearRadius; field_simp
  have h1 := abs_aligned_one_sub_le v w t
  have hw0 : |w 0| ≤ ‖w‖ := by simpa using norm_le_pi_norm w 0
  have hCw : ‖(space : Spacetime →L[ℝ] Space 3)‖ * ‖w‖ ≤
      ‖(space : Spacetime →L[ℝ] Space 3)‖ * nearRadius ε := mul_le_mul_of_nonneg_left hw hC
  have hz0 : |t * v 0 + w 0| ≤ |t| * |v 0| + ‖w‖ := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]; linarith
  rw [aligned_zero]
  nlinarith

theorem aligned_mem_rightWedge {v : Spacetime} {ε : ℝ} (hε : 0 < ε) (hv : ε ≤ ‖space v‖ - |time v|)
    {w : Spacetime} (hw : ‖w‖ ≤ nearRadius ε) :
    (spatial (alignment (space v))).val.val ((1 / 2 : ℝ) • v + w) ∈ rightWedge := by
  have hb := aligned_bound (v := v) (ε := ε) hw (1 / 2)
  have h1 := neg_abs_le
    ((spatial (alignment (space v))).val.val ((1 / 2 : ℝ) • v + w) 1 - 1 / 2 * ‖space v‖)
  have hv' : ε ≤ ‖space v‖ - |v 0| := hv
  have ht : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [ht] at hb
  change |(spatial (alignment (space v))).val.val ((1 / 2 : ℝ) • v + w) 0| ≤
    (spatial (alignment (space v))).val.val ((1 / 2 : ℝ) • v + w) 1
  linarith [abs_nonneg (v 0)]

theorem aligned_mem_leftWedge {v : Spacetime} {ε : ℝ} (hε : 0 < ε) (hv : ε ≤ ‖space v‖ - |time v|)
    {w : Spacetime} (hw : ‖w‖ ≤ nearRadius ε) :
    (spatial (alignment (space v))).val.val ((-(1 / 2) : ℝ) • v + w) ∈ leftWedge := by
  have hb := aligned_bound (v := v) (ε := ε) hw (-(1 / 2))
  have h1 := le_abs_self
    ((spatial (alignment (space v))).val.val ((-(1 / 2) : ℝ) • v + w) 1 -
      -(1 / 2) * ‖space v‖)
  have hv' : ε ≤ ‖space v‖ - |v 0| := hv
  have ht : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
  rw [ht] at hb
  change |(spatial (alignment (space v))).val.val ((-(1 / 2) : ℝ) • v + w) 0| ≤
    -(spatial (alignment (space v))).val.val ((-(1 / 2) : ℝ) • v + w) 1
  linarith [abs_nonneg (v 0)]

/-- **Two small tests at spacelike separation commute**: tests in balls of radius
`nearRadius ε` about points `x`, `y` with `|x⃗ − y⃗| − |x₀ − y₀| ≥ ε` are, after a translation and
a rotation, in opposite wedges. -/
theorem twoPoint_comm_of_near (m : ℝ) [Fact (0 < m)] {x y : Spacetime} {ε : ℝ} (hε : 0 < ε)
    (hxy : ε ≤ ‖space (x - y)‖ - |time (x - y)|) {f g : Test} (hf : conjugate f = f)
    (hg : conjugate g = g) (hfx : tsupport f ⊆ Metric.ball x (nearRadius ε))
    (hgy : tsupport g ⊆ Metric.ball y (nearRadius ε)) : twoPoint m f g = twoPoint m g f := by
  set v := x - y
  set a : Spacetime := (1 / 2 : ℝ) • (x + y)
  set L := spatial (alignment (space v))
  have hLL : ∀ z, L.val.val ((L.val⁻¹).val z) = z := fun z => by
    change (L.val * L.val⁻¹).val z = z
    rw [mul_inv_cancel]
    rfl
  -- a point of the support of the moved test
  have hpt : ∀ (h : Test) (c : Spacetime) (t : ℝ), tsupport h ⊆ Metric.ball c (nearRadius ε) →
      c - a = t • v → ∀ z, lorentz L.val (translate (-a) h) z ≠ 0 →
        ∃ w, ‖w‖ ≤ nearRadius ε ∧ z = L.val.val (t • v + w) := by
    intro h c t hh hc z hz
    rw [lorentz_apply, translate_apply, sub_neg_eq_add] at hz
    have hmem := hh (subset_tsupport h hz)
    refine ⟨(L.val⁻¹).val z + a - c, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hmem; exact hmem.le
    · rw [← hc]
      conv_lhs => rw [← hLL z]
      congr 1
      abel
  have hca : x - a = (1 / 2 : ℝ) • v := by simp only [a, v]; module
  have hcb : y - a = (-(1 / 2) : ℝ) • v := by simp only [a, v]; module
  have hFW : tsupport (lorentz L.val (translate (-a) f)) ⊆ rightWedge := by
    refine closure_minimal (fun z hz => ?_) isClosed_rightWedge
    obtain ⟨w, hw, rfl⟩ := hpt f x _ hfx hca z hz
    exact aligned_mem_rightWedge hε hxy hw
  have hGW : tsupport (lorentz L.val (translate (-a) g)) ⊆ leftWedge := by
    refine closure_minimal (fun z hz => ?_) isClosed_leftWedge
    obtain ⟨w, hw, rfl⟩ := hpt g y _ hgy hcb z hz
    exact aligned_mem_leftWedge hε hxy hw
  have hF : conjugate (lorentz L.val (translate (-a) f)) = lorentz L.val (translate (-a) f) := by
    rw [conjugate_lorentz, conjugate_translate, hf]
  have hG : conjugate (lorentz L.val (translate (-a) g)) = lorentz L.val (translate (-a) g) := by
    rw [conjugate_lorentz, conjugate_translate, hg]
  have h := twoPoint_comm_of_wedge m hF hG hFW hGW
  rwa [twoPoint_lorentz, twoPoint_lorentz, twoPoint_translate, twoPoint_translate] at h

/-! ### Partitions of tests with a compact support -/

/-- Compact sets at spacelike separation are separated uniformly: `|x⃗ − y⃗| − |x₀ − y₀| ≥ ε`. -/
theorem exists_separation {K L : Set Spacetime} (hK : IsCompact K) (hL : IsCompact L)
    (h : ∀ x ∈ K, ∀ y ∈ L, Spacelike (x - y)) :
    ∃ ε, 0 < ε ∧ ∀ x ∈ K, ∀ y ∈ L, ε ≤ ‖space (x - y)‖ - |time (x - y)| := by
  have hφ : Continuous fun q : Spacetime × Spacetime =>
      ‖space (q.1 - q.2)‖ - |time (q.1 - q.2)| := by fun_prop
  obtain ⟨ε, hε, hle⟩ := (hK.prod hL).exists_forall_le' hφ.continuousOn (a := 0)
    (fun q hq => by
      have hs := h q.1 hq.1 q.2 hq.2
      rw [Spacelike, intervalQuadratic_coordinates] at hs
      have h2 : |time (q.1 - q.2)| < |‖space (q.1 - q.2)‖| := sq_lt_sq.1 (by linarith)
      rw [abs_of_nonneg (norm_nonneg _)] at h2
      linarith)
  exact ⟨ε, hε, fun x hx y hy => hle (x, y) ⟨hx, hy⟩⟩

/-- The product of a test with a compact support and a smooth real function. -/
def cutoff (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test} (hf : HasCompactSupport f) :
    Test :=
  (hf.mul_left (f := fun z => ((φ z : ℝ) : ℂ))).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp hφ).mul (f.smooth ⊤))

theorem cutoff_apply (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
    (hf : HasCompactSupport f) (z : Spacetime) : cutoff φ hφ hf z = φ z * f z := rfl

theorem conjugate_cutoff (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
    (hf : HasCompactSupport f) (hr : conjugate f = f) :
    conjugate (cutoff φ hφ hf) = cutoff φ hφ hf := by
  ext z
  have hz : star (f z) = f z := by rw [← conjugate_apply, hr]
  rw [conjugate_apply, cutoff_apply, star_mul, hz, Complex.star_def, Complex.conj_ofReal,
    mul_comm]

theorem tsupport_cutoff_subset (φ : Spacetime → ℝ) (hφ : ContDiff ℝ ∞ φ) {f : Test}
    (hf : HasCompactSupport f) : tsupport (cutoff φ hφ hf) ⊆ tsupport φ := by
  refine closure_mono fun z hz => ?_
  rw [Function.mem_support, cutoff_apply] at hz
  intro h0
  rw [h0, Complex.ofReal_zero, zero_mul] at hz
  exact hz rfl

/-- **A test with a compact support splits into real pieces in small balls about points of its
support**, by a smooth partition of unity. -/
theorem exists_cutoffs {f : Test} (hf : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → Spacetime) (F : ι → Test),
      (∀ i, c i ∈ tsupport f) ∧ (∀ i, tsupport (F i) ⊆ Metric.ball (c i) δ) ∧
      (conjugate f = f → ∀ i, conjugate (F i) = F i) ∧ f = ∑ i, F i := by
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact hf hδ
  have : Fintype t := htfin.fintype
  have hcover' : tsupport f ⊆ ⋃ i : t, Metric.ball (i : Spacetime) δ := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hcover hz)
    exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, hzc⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Spacetime)
    (isClosed_tsupport f) (fun i : t => Metric.ball (i : Spacetime) δ)
    (fun _ => Metric.isOpen_ball) hcover'
  have hsmooth : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
  refine ⟨t, inferInstance, fun i => i, fun i => cutoff (ρ i) (hsmooth i) hf,
    fun i => htK i.2, fun i => (tsupport_cutoff_subset _ _ hf).trans (hρ i),
    fun hr i => conjugate_cutoff _ _ hf hr, ?_⟩
  ext z
  rw [sum_apply]
  simp only [cutoff_apply]
  rw [← Finset.sum_mul]
  by_cases hz : z ∈ tsupport f
  · have h1 := ρ.sum_eq_one hz
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-! ### Locality -/

variable (m : ℝ) [Fact (0 < m)]

theorem twoPoint_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → Test) (G : κ → Test) :
    twoPoint m (∑ i, F i) (∑ j, G j) = ∑ i, ∑ j, twoPoint m (F i) (G j) := by
  simp only [twoPoint_def, map_sum, sum_inner, inner_sum]
  exact Finset.sum_comm

/-- **Locality for compact supports.** The two-point function of real tests with compact
supports at spacelike separation is symmetric: `W(f, g) = W(g, f)`. The supports are uniformly
separated, and a partition of unity splits the tests into pieces in small balls; each pair of
pieces lies in opposite wedges after a Poincaré transformation (`twoPoint_comm_of_near`). -/
theorem twoPoint_comm_of_spacelikeSeparated_of_compact {f g : Test} (hf : conjugate f = f)
    (hg : conjugate g = g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfg : SpacelikeSeparated f g) : twoPoint m f g = twoPoint m g f := by
  obtain ⟨ε, hε, hsep⟩ := exists_separation hfc hgc hfg
  obtain ⟨ι, _, c, F, hc, hF, hFr, hFsum⟩ := exists_cutoffs hfc (nearRadius_pos hε)
  obtain ⟨κ, _, d, G, hd, hG, hGr, hGsum⟩ := exists_cutoffs hgc (nearRadius_pos hε)
  rw [hFsum, hGsum, twoPoint_sum_sum, twoPoint_sum_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact twoPoint_comm_of_near m hε (hsep _ (hc i) _ (hd j)) (hFr hf i) (hGr hg j) (hF i)
    (hG j)

theorem conjugate_truncate (n : ℕ) {f : Test} (hf : conjugate f = f) :
    conjugate (truncate n f) = truncate n f := by
  ext z
  have hz : star (f z) = f z := by rw [← conjugate_apply, hf]
  rw [conjugate_apply, truncate_apply, star_smul, star_trivial, hz]

/-- **Locality of the free field.** The two-point function of real tests at spacelike
separation is symmetric: `W(f, g) = W(g, f)`. The compactly supported truncations
`truncate n f`, `truncate n g` stay spacelike separated and converge in the Schwartz topology,
and the two-point function is continuous. -/
theorem twoPoint_comm_of_spacelikeSeparated {f g : Test} (hf : conjugate f = f)
    (hg : conjugate g = g) (hfg : SpacelikeSeparated f g) : twoPoint m f g = twoPoint m g f := by
  have hW : ∀ n : ℕ, twoPoint m (truncate n f) (truncate n g) =
      twoPoint m (truncate n g) (truncate n f) := fun n =>
    twoPoint_comm_of_spacelikeSeparated_of_compact m (conjugate_truncate n hf)
      (conjugate_truncate n hg) (hasCompactSupport_truncate n f) (hasCompactSupport_truncate n g)
      fun x hx y hy =>
        hfg x (tsupport_truncate_subset n f hx) y (tsupport_truncate_subset n g hy)
  have h1 : Tendsto ((fun p : Test × Test => twoPoint m p.1 p.2) ∘
      fun n : ℕ => (truncate n f, truncate n g)) atTop (𝓝 (twoPoint m f g)) :=
    ((continuous_twoPoint m).tendsto (f, g)).comp
      ((tendsto_truncate f).prodMk_nhds (tendsto_truncate g))
  have h2 : Tendsto ((fun p : Test × Test => twoPoint m p.1 p.2) ∘
      fun n : ℕ => (truncate n g, truncate n f)) atTop (𝓝 (twoPoint m g f)) :=
    ((continuous_twoPoint m).tendsto (g, f)).comp
      ((tendsto_truncate g).prodMk_nhds (tendsto_truncate f))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply]
  exact (hW n).symm

/-- **Locality of the free field**: the commutator of real tests at spacelike separation
vanishes. -/
theorem commutator_eq_zero_of_spacelikeSeparated {f g : Test} (hf : conjugate f = f)
    (hg : conjugate g = g) (hfg : SpacelikeSeparated f g) : commutator m f g = 0 := by
  rw [commutator, twoPoint_comm_of_spacelikeSeparated m hf hg hfg, sub_self]

end ProjectAinos.QuantumFieldTheory.FreeField
