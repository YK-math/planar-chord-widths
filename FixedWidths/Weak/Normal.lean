module
public import FixedWidths.Weak.Defs

/-!
# Outer normals of planar convex bodies containing a disc
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal Pointwise

/-- A closed convex set between the discs of radius `r > 0` and `R`. -/
structure Between (r R : ℝ) (K : Set Plane) : Prop where
  pos : 0 < r
  convex : Convex ℝ K
  closed : IsClosed K
  lower : closedBall 0 r ⊆ K
  upper : K ⊆ closedBall 0 R

namespace Between
variable {r R : ℝ} {K : Set Plane} (B : Between r R K)
include B

theorem zero_mem : (0 : Plane) ∈ K := B.lower (by simp [B.pos.le])

theorem isCompact : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded B.closed (isBounded_closedBall.subset B.upper)

theorem zero_mem_interior : (0 : Plane) ∈ interior K :=
  interior_mono B.lower (ball_subset_interior_closedBall (mem_ball_self B.pos))

theorem nhds_zero : K ∈ 𝓝 (0 : Plane) := mem_interior_iff_mem_nhds.1 B.zero_mem_interior

theorem r_le_R : r ≤ R := by
  have h : r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ closedBall (0 : Plane) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg B.pos.le]; simp
  have := B.upper (B.lower h)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg B.pos.le] at this
  simpa using this

theorem R_pos : 0 < R := B.pos.trans_le B.r_le_R

theorem norm_le {x : Plane} (hx : x ∈ K) : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (B.upper hx)

theorem frontier_subset : frontier K ⊆ K := B.closed.frontier_subset

theorem r_le_inner {x u : Plane} (h : IsOuterNormal K x u) : r ≤ ⟪x, u⟫ := by
  have h1 : r • u ∈ K := B.lower (by
    rw [mem_closedBall_zero_iff, norm_smul, h.1, Real.norm_of_nonneg B.pos.le, mul_one])
  have h2 := h.2 _ h1
  rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, h.1, one_pow, mul_one] at h2

theorem inner_le {x u : Plane} (hx : x ∈ K) (h : IsOuterNormal K x u) : ⟪x, u⟫ ≤ R := by
  have := real_inner_le_norm x u
  rw [h.1, mul_one] at this
  exact this.trans (B.norm_le hx)

theorem exists_normal {x : Plane} (hx : x ∈ frontier K) : ∃ u, IsOuterNormal K x u := by
  have hx' : x ∉ interior K := hx.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point B.convex.interior isOpen_interior hx'
  set v := (InnerProductSpace.toDual ℝ Plane).symm f with hv
  have hfv : ∀ y, f y = ⟪y, v⟫ := fun y => by
    rw [real_inner_comm, hv, InnerProductSpace.toDual_symm_apply]
  have h0 : 0 < ⟪x, v⟫ := by
    have := hf 0 B.zero_mem_interior
    rwa [map_zero, hfv] at this
  have hv0 : v ≠ 0 := by rintro h; rw [h, inner_zero_right] at h0; exact lt_irrefl _ h0
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hle : ∀ y ∈ K, ⟪y, v⟫ ≤ ⟪x, v⟫ := by
    have h1 : K ⊆ closure (interior K) := by
      rw [B.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, B.zero_mem_interior⟩]
      exact subset_closure
    intro y hy
    have h2 : closure (interior K) ⊆ {y | ⟪y, v⟫ ≤ ⟪x, v⟫} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
      have := hf z hz
      rw [hfv, hfv] at this
      exact this.le
    exact h2 (h1 hy)
  refine ⟨‖v‖⁻¹ • v, ?_, fun y hy => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hle y hy) (inv_nonneg.2 hn.le)

omit B in
theorem mem_frontier_of_normal {x u : Plane} (hx : x ∈ K) (h : IsOuterNormal K x u) :
    x ∈ frontier K := by
  refine ⟨subset_closure hx, fun hi => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hi
  have h1 : x + (ε / 2) • u ∈ K := interior_subset (hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, h.1, Real.norm_of_nonneg (by positivity)]
    linarith))
  have h2 := h.2 _ h1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.1] at h2
  linarith

/-- The boundary points with more than one outer normal. -/
def _root_.FixedWidths.Planar.corners (K : Set Plane) : Set Plane :=
  {x | x ∈ frontier K ∧ ¬ ∃! u, IsOuterNormal K x u}

theorem countable_corners : (corners K).Countable := by
  have key : ∀ x ∈ corners K, ∃ v ∈ TopologicalSpace.denseSeq Plane '' univ,
      ∀ y ∈ K, y ≠ x → ⟪y, v⟫ < ⟪x, v⟫ := by
    rintro x ⟨hx, hnu⟩
    obtain ⟨u, hu⟩ := B.exists_normal hx
    obtain ⟨w, hw, hne⟩ : ∃ w, IsOuterNormal K x w ∧ w ≠ u := by
      by_contra hcon
      push Not at hcon
      exact hnu ⟨u, hu, hcon⟩
    -- `u` and `w` are linearly independent
    have hli : LinearIndependent ℝ ![u, w] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 : a * ⟪x, u⟫ + b * ⟪x, w⟫ = 0 := by
        have := congrArg (fun z => ⟪x, z⟫) hab
        simpa [inner_add_right, real_inner_smul_right] using this
      have h2 : |a| = |b| := by
        have h3 : a • u = -(b • w) := eq_neg_of_add_eq_zero_left hab
        have := congrArg norm h3
        rwa [norm_neg, norm_smul, norm_smul, hu.1, hw.1, mul_one, mul_one] at this
      have p1 := B.pos.trans_le (B.r_le_inner hu)
      have p2 := B.pos.trans_le (B.r_le_inner hw)
      rcases abs_eq_abs.1 h2 with h | h
      · have : b * (⟪x, u⟫ + ⟪x, w⟫) = 0 := by rw [← h1, h]; ring
        have hb : b = 0 := by
          rcases mul_eq_zero.1 this with h | h
          · exact h
          · linarith
        exact ⟨h.trans hb, hb⟩
      · by_cases hb : b = 0
        · exact ⟨by rw [h, hb, neg_zero], hb⟩
        · exfalso; apply hne
          have h3 : b • w = b • u := by
            have := hab; rw [h, neg_smul] at this
            exact (neg_add_eq_zero.1 this).symm
          exact smul_right_injective _ hb h3
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hopen : IsOpen {v : Plane | 0 < b.repr v 0 ∧ 0 < b.repr v 1} := by
      have c : ∀ i, Continuous fun v : Plane => b.repr v i := fun i =>
        ((LinearMap.proj i ∘ₗ b.equivFun.toLinearMap : Plane →ₗ[ℝ] ℝ)).continuous_of_finiteDimensional
      exact (isOpen_lt continuous_const (c 0)).inter (isOpen_lt continuous_const (c 1))
    have hnon : {v : Plane | 0 < b.repr v 0 ∧ 0 < b.repr v 1}.Nonempty := by
      refine ⟨b 0 + b 1, ?_⟩
      simp [Finsupp.single_apply]
    obtain ⟨v, hv, hv'⟩ := (TopologicalSpace.denseRange_denseSeq Plane).exists_mem_open hopen hnon
      |>.imp fun n hn => (⟨mem_univ n, hn⟩ : _ ∧ _)
    refine ⟨_, ⟨v, hv, rfl⟩, fun y hy hyx => ?_⟩
    set z := TopologicalSpace.denseSeq Plane v
    have hz : z = b.repr z 0 • u + b.repr z 1 • w := by
      have := b.sum_repr z
      rw [Fin.sum_univ_two] at this
      simpa [b] using this.symm
    have h1 := hu.2 y hy
    have h2 := hw.2 y hy
    obtain ⟨g1, g2⟩ := hv'
    by_contra hcon
    push Not at hcon
    rw [hz, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right] at hcon
    have k1 := mul_le_mul_of_nonneg_left h1 g1.le
    have k2 := mul_le_mul_of_nonneg_left h2 g2.le
    have e1 : ⟪y, u⟫ = ⟪x, u⟫ := by
      refine le_antisymm h1 (le_of_mul_le_mul_left ?_ g1); linarith
    have e2 : ⟪y, w⟫ = ⟪x, w⟫ := by
      refine le_antisymm h2 (le_of_mul_le_mul_left ?_ g2); linarith
    apply hyx
    rw [← sub_eq_zero]
    refine InnerProductSpace.ext_inner_right_basis (𝕜 := ℝ) b fun i => ?_
    rw [inner_zero_left, inner_sub_left]
    fin_cases i <;> simp [b, e1, e2]
  choose! f hf hmax using key
  refine Set.countable_of_injective_of_countable_image (f := f) (fun x hx y hy hxy => ?_)
    ((countable_univ.image _).mono (image_subset_iff.2 fun x hx => mem_preimage.2 (hf x hx)))
  by_contra hne
  have h1 := hmax x hx y (B.frontier_subset hy.1) (Ne.symm hne)
  have h2 := hmax y hy x (B.frontier_subset hx.1) hne
  rw [hxy] at h1
  exact lt_asymm h1 h2

omit B in
theorem gaussMap_spec {x : Plane} (h : ∃! u, IsOuterNormal K x u) :
    IsOuterNormal K x (gaussMap K x) := by
  rw [gaussMap, dif_pos h]; exact h.choose_spec.1

omit B in
theorem gaussMap_eq {x u : Plane} (h : ∃! u, IsOuterNormal K x u) (hu : IsOuterNormal K x u) :
    gaussMap K x = u := h.unique (gaussMap_spec h) hu

/-- Away from the corners the Gauss map gives the outer normal. -/
theorem gaussMap_normal {x : Plane} (hx : x ∈ frontier K) (hc : x ∉ corners K) :
    IsOuterNormal K x (gaussMap K x) := by
  refine gaussMap_spec ?_
  by_contra h
  exact hc ⟨hx, h⟩

end Between

/-- Convergence of bodies up to factors tending to one. For bodies between two fixed discs this is
convergence in the Hausdorff metric. -/
def Conv (K : ℕ → Set Plane) (K₀ : Set Plane) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, t • K₀ ⊆ K n ∧ t • K n ⊆ K₀

theorem Between.conv_const {r R : ℝ} {K : Set Plane} (B : Between r R K) : Conv (fun _ => K) K :=
  fun _ ht => Eventually.of_forall fun _ =>
    have h : _ • K ⊆ K := by
      rintro _ ⟨y, hy, rfl⟩
      exact B.convex.smul_mem_of_zero_mem B.zero_mem hy ⟨ht.1.le, ht.2.le⟩
    ⟨h, h⟩

/-- Outer normals converge to the unique outer normal of the limit. -/
theorem normal_tendsto {K : ℕ → Set Plane} {K₀ : Set Plane} (hK : Conv K K₀) {x u : ℕ → Plane}
    {x₀ : Plane} (hx : Tendsto x atTop (𝓝 x₀)) (hu : ∀ n, IsOuterNormal (K n) (x n) (u n))
    (h : ∃! v, IsOuterNormal K₀ x₀ v) : Tendsto u atTop (𝓝 (gaussMap K₀ x₀)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq
    (x := fun n => u (ns n)) fun n => mem_sphere_zero_iff_norm.2 (hu _).1
  refine ⟨φ, ?_⟩
  have hns' : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hvn : IsOuterNormal K₀ x₀ v := by
    refine ⟨mem_sphere_zero_iff_norm.1 hv, fun y hy => ?_⟩
    have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, t * ⟪y, v⟫ ≤ ⟪x₀, v⟫ := by
      intro t ht
      have h2 : Tendsto (fun n => ⟪x (ns (φ n)), u (ns (φ n))⟫) atTop (𝓝 ⟪x₀, v⟫) :=
        (hx.comp hns').inner hlim
      have h3 : Tendsto (fun n => t * ⟪y, u (ns (φ n))⟫) atTop (𝓝 (t * ⟪y, v⟫)) :=
        (tendsto_const_nhds.inner hlim).const_mul t
      refine le_of_tendsto_of_tendsto h3 h2 ?_
      filter_upwards [hns'.eventually (hK t ht)] with n hn
      have := (hu (ns (φ n))).2 _ (hn.1 (smul_mem_smul_set hy))
      rwa [real_inner_smul_left] at this
    have h4 : Tendsto (fun t : ℝ => t * ⟪y, v⟫) (𝓝[<] 1) (𝓝 (1 * ⟪y, v⟫)) :=
      ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h4
    exact le_of_tendsto h4 (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using h1 t ht)
  rw [Between.gaussMap_eq h hvn]
  exact hlim

theorem Between.continuousOn_gaussMap {r R : ℝ} {K : Set Plane} (B : Between r R K) :
    ContinuousOn (gaussMap K) (frontier K \ corners K) := by
  intro x hx
  refine tendsto_of_seq_tendsto fun y hy => ?_
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  rw [← tendsto_add_atTop_iff_nat N]
  refine normal_tendsto B.conv_const ((tendsto_add_atTop_iff_nat N).2 h1) (fun n => ?_) ?_
  · have := hN (n + N) (by omega)
    exact B.gaussMap_normal this.1 this.2
  · by_contra h; exact hx.2 ⟨hx.1, h⟩

theorem Between.measurableSet_smooth {r R : ℝ} {K : Set Plane} (B : Between r R K) :
    MeasurableSet (frontier K \ corners K) :=
  isClosed_frontier.measurableSet.diff B.countable_corners.measurableSet

theorem Between.corners_null {r R : ℝ} {K : Set Plane} (B : Between r R K) :
    μH[1] (corners K) = 0 := by
  haveI := noAtoms_hausdorff Plane one_pos
  exact B.countable_corners.measure_zero _

end FixedWidths.Planar
