module
public import FixedWidths.Weak.AreaForm

/-!
# Weak continuity of the chord measure
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

theorem Between.gauge_compare {r R r' R' : ℝ} {A A' : Set Plane} (B : Between r R A)
    (B' : Between r' R' A') {t : ℝ} (ht : 0 < t) (h : t • A ⊆ A') (y : Plane) :
    t * gauge A' y ≤ gauge A y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hg := B.gauge_pos hy
  have h1 : (gauge A y)⁻¹ • y ∈ A := B.gauge_le_one_iff.1 (by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne'])
  have h2 := B'.gauge_le_one_iff.2 (h (smul_mem_smul_set h1))
  rw [smul_smul, gauge_smul_of_nonneg (by positivity), smul_eq_mul, mul_assoc, mul_left_comm,
    inv_mul_le_iff₀ hg, mul_one] at h2
  exact h2

section
variable {r R : ℝ} {K : ℕ → Set Plane} {K₀ : Set Plane} (B : ∀ n, Between r R (K n))
  (B₀ : Between r R K₀) (hK : Conv K K₀)
include B B₀ hK

theorem gauge_tendsto (y : Plane) : Tendsto (fun n => gauge (K n) y) atTop (𝓝 (gauge K₀ y)) := by
  set g := gauge K₀ y
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : Tendsto (fun t : ℝ => t * g) (𝓝[<] 1) (𝓝 (1 * g)) :=
      ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h1
    obtain ⟨t, h2, ht⟩ := ((h1.eventually (lt_mem_nhds ha)).and hI).exists
    filter_upwards [hK t ht] with n hn
    exact h2.trans_le ((B n).gauge_compare B₀ ht.1 hn.2 y)
  · have h1 : Tendsto (fun t : ℝ => t * a) (𝓝[<] 1) (𝓝 (1 * a)) :=
      ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at h1
    obtain ⟨t, h2, ht⟩ := ((h1.eventually (lt_mem_nhds ha)).and hI).exists
    filter_upwards [hK t ht] with n hn
    exact lt_of_mul_lt_mul_left ((B₀.gauge_compare (B n) ht.1 hn.1 y).trans_lt h2) ht.1.le

theorem rad_tendsto {y : Plane} (hy : y ≠ 0) :
    Tendsto (fun n => rad (K n) y) atTop (𝓝 (rad K₀ y)) :=
  ((gauge_tendsto B B₀ hK y).inv₀ (B₀.gauge_pos hy).ne').smul_const y

theorem indicator_tendsto {f : ℕ → Plane → ℝ} {f₀ : Plane → ℝ} {y : Plane} (hy : y ∉ frontier K₀)
    (hf : Tendsto (fun n => f n y) atTop (𝓝 (f₀ y))) :
    Tendsto (fun n => (K n).indicator (f n) y) atTop (𝓝 (K₀.indicator f₀ y)) := by
  have hg := gauge_tendsto B B₀ hK y
  by_cases hm : y ∈ K₀
  · have h1 : gauge K₀ y < 1 := lt_of_le_of_ne (B₀.gauge_le_one_iff.2 hm) fun h =>
      hy (B₀.gauge_eq_one_iff.1 h)
    rw [indicator_of_mem hm]
    refine hf.congr' ?_
    filter_upwards [hg.eventually (gt_mem_nhds h1)] with n hn
    rw [indicator_of_mem ((B n).gauge_le_one_iff.1 hn.le)]
  · have h1 : 1 < gauge K₀ y := not_le.1 fun h => hm (B₀.gauge_le_one_iff.1 h)
    rw [indicator_of_notMem hm]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.eventually (lt_mem_nhds h1)] with n hn
    rw [indicator_of_notMem fun h => hn.not_ge ((B n).gauge_le_one_iff.2 h)]

theorem pot_tendsto {q : ℝ} (hq : 3 < q) {x : ℕ → Plane} {x₀ : Plane} (hx : ∀ n, x n ∈ K n)
    (hlim : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun n => pot q (K n) (x n)) atTop (𝓝 (pot q K₀ x₀)) := by
  unfold pot
  simp_rw [← integral_indicator (B _).closed.measurableSet]
  rw [← integral_indicator B₀.closed.measurableSet]
  refine tendsto_integral_of_dominated_convergence
    ((closedBall (0 : Plane) R).indicator fun _ => (2 * R) ^ (q - 3)) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact ((by fun_prop : Measurable fun y => ‖x n - y‖ ^ (q - 3)).indicator
      (B n).closed.measurableSet).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  · refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ K n
    · rw [indicator_of_mem hy, indicator_of_mem ((B n).upper hy), Real.norm_of_nonneg (by positivity)]
      exact (B n).kernel_le hq.le (hx n) hy
    · rw [indicator_of_notMem hy, norm_zero]
      have := (B n).R_pos
      exact indicator_nonneg (fun _ _ => by positivity) _
  · have h0 : ∀ᵐ y : Plane, y ∉ frontier K₀ :=
      measure_eq_zero_iff_ae_notMem.1 (B₀.convex.addHaar_frontier volume)
    filter_upwards [h0] with y hy
    refine indicator_tendsto B B₀ hK (f := fun n y => ‖x n - y‖ ^ (q - 3)) hy ?_
    exact ((hlim.sub_const y).norm).rpow_const (Or.inr (by linarith))

/-- **Weak continuity** of the chord measure. -/
theorem tendsto_integral_chordMeasure (p : ℝ) {q : ℝ} (hq : 3 < q) {φ : Plane → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ u, |φ u| ≤ C) :
    Tendsto (fun n => ∫ u, φ u ∂chordMeasure p q (K n)) atTop
      (𝓝 (∫ u, φ u ∂chordMeasure p q K₀)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hr := B₀.pos
  have hR := B₀.R_pos
  simp_rw [fun n => (B n).integral_chordMeasure p hq.le hφ hC, B₀.integral_chordMeasure p hq.le hφ hC,
    ← integral_indicator (B _).closed.measurableSet]
  rw [← integral_indicator B₀.closed.measurableSet]
  have hall : ∀ᵐ y : Plane, ∀ n, y ≠ 0 ∧ rad (K n) y ∈ frontier (K n) \ corners (K n) :=
    ae_all_iff.2 fun n => (B n).ae_smooth
  refine tendsto_integral_of_dominated_convergence
    ((closedBall (0 : Plane) R).indicator fun _ => C * densBound p q r R) (fun n => ?_) ?_ (fun n => ?_) ?_
  · have h1 := (B n).measurable_nrm.comp (B n).measurable_rad
    have h2 := (B n).measurable_dens p hq.le
    exact (((hφ.measurable.comp h1).mul h2).indicator (B n).closed.measurableSet).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  · filter_upwards [hall] with y hy
    have hb := (B n).dens_bound p hq.le (hy n).2
    by_cases hyK : y ∈ K n
    · rw [indicator_of_mem hyK, indicator_of_mem ((B n).upper hyK), norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg hb.1]
      exact mul_le_mul (hC _) hb.2 hb.1 hC0
    · rw [indicator_of_notMem hyK, norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg hC0 (hb.1.trans hb.2)) _
  · have h0 : ∀ᵐ y : Plane, y ∉ frontier K₀ :=
      measure_eq_zero_iff_ae_notMem.1 (B₀.convex.addHaar_frontier volume)
    filter_upwards [h0, hall, B₀.ae_smooth] with y hy hyn hy0
    have hrad := rad_tendsto B B₀ hK hy0.1
    have hnrm : Tendsto (fun n => nrm (K n) (rad (K n) y)) atTop (𝓝 (nrm K₀ (rad K₀ y))) := by
      have hu : ∃! v, IsOuterNormal K₀ (rad K₀ y) v := by
        by_contra h; exact hy0.2.2 ⟨hy0.2.1, h⟩
      have := normal_tendsto hK hrad (fun n => (B n).nrm_spec (hyn n).2) hu
      rwa [show nrm K₀ (rad K₀ y) = gaussMap K₀ (rad K₀ y) from indicator_of_mem hy0.2 _]
    refine indicator_tendsto B B₀ hK (f := fun n y => φ (nrm (K n) (rad (K n) y)) * dens p q (K n) y)
      (f₀ := fun y => φ (nrm K₀ (rad K₀ y)) * dens p q K₀ y) hy ?_
    refine ((hφ.tendsto _).comp hnrm).mul ?_
    have hs : 0 < ⟪rad K₀ y, nrm K₀ (rad K₀ y)⟫ := hr.trans_le (B₀.r_le_inner (B₀.nrm_spec hy0.2))
    refine ((hrad.inner hnrm).rpow_const (Or.inl hs.ne')).mul (Tendsto.const_mul 4 ?_)
    exact pot_tendsto B B₀ hK hq (fun n => (B n).frontier_subset (hyn n).2.1) hrad

end

theorem conv_of_hausdorff {r R : ℝ} {K : ℕ → Set Plane} {K₀ : Set Plane}
    (B : ∀ n, Between r R (K n)) (B₀ : Between r R K₀)
    (h : Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0)) : Conv K K₀ := by
  have key : ∀ {A A' : Set Plane}, Between r R A → Between r R A' → ∀ t ∈ Ioo (0 : ℝ) 1,
      hausdorffDist A A' < r * (1 - t) → t • A ⊆ A' := by
    intro A A' hA hA' t ht hd
    rintro _ ⟨x, hx, rfl⟩
    have hfin : hausdorffEDist A A' ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨0, hA.zero_mem⟩ ⟨0, hA'.zero_mem⟩ hA.isCompact.isBounded hA'.isCompact.isBounded
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hd hfin
    have h1t : 0 < 1 - t := by linarith [ht.2]
    -- `t x = t y + (1 - t) z` with `z` in the small disc
    have hz : (t / (1 - t)) • (x - y) ∈ A' := hA'.lower (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg ht.1.le h1t.le),
        ← dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ h1t]
      nlinarith [ht.1, ht.2, dist_nonneg (x := x) (y := y)])
    have := hA'.convex hy hz ht.1.le h1t.le (by ring)
    rwa [smul_smul, mul_div_cancel₀ _ h1t.ne', ← smul_add, add_sub_cancel] at this
  intro t ht
  have h0 : 0 < r * (1 - t) := mul_pos B₀.pos (by linarith [ht.2])
  filter_upwards [h.eventually (gt_mem_nhds h0)] with n hn
  exact ⟨key B₀ (B n) t ht (by rwa [hausdorffDist_comm]), key (B n) B₀ t ht hn⟩

end FixedWidths.Planar
