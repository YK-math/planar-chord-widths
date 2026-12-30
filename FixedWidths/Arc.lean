module

public import FixedWidths.Smooth

@[expose] public section

/-!
# The one-dimensional area formula for regular curves

For an injective `C¹` curve `X` with nowhere vanishing derivative, the one-dimensional
Euclidean Hausdorff measure of `X '' S` is `∫ x in S, ‖X' x‖`.
-/

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace FixedWidths

lemma volume_eq_hausdorff_one : (volume : Measure ℝ) = Measure.euclideanHausdorffMeasure 1 := by
  have := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
  rw [Module.finrank_self] at this
  exact this.symm

lemma arc_image_le {X : ℝ → Plane} {S : Set ℝ} {C : ℝ≥0} (h : LipschitzOnWith C X S) :
    Measure.euclideanHausdorffMeasure 1 (X '' S) ≤ C * volume S := by
  rw [volume_eq_hausdorff_one, Measure.euclideanHausdorffMeasure_def,
    Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have := h.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one] at this
  calc _ ≤ _ * ((C : ℝ≥0∞) * _) := by gcongr; simpa using this
    _ = _ := by rw [mul_left_comm]; simp

lemma le_arc_image {X : ℝ → Plane} {S : Set ℝ} {C : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (X x) (X y)) :
    volume S ≤ C * Measure.euclideanHausdorffMeasure 1 (X '' S) := by
  have hinj : InjOn X S := fun x hx y hy e => by
    have := h x hx y hy
    rw [e, dist_self, mul_zero] at this
    exact dist_le_zero.mp this
  let g := Function.invFunOn X S
  have hg : ∀ x ∈ S, g (X x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hS : g '' (X '' S) = S := by
    rw [image_image]
    exact (image_congr hg).trans (image_id' S)
  have hL : LipschitzOnWith C g (X '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hg x hx, hg y hy]; exact h x hx y hy
  have := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [ENNReal.rpow_one, hS] at this
  rw [volume_eq_hausdorff_one, Measure.euclideanHausdorffMeasure_def,
    Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ _ * ((C : ℝ≥0∞) * _) := by gcongr; simpa using this
    _ = _ := by rw [mul_left_comm]; simp

section curve

variable {X v : ℝ → Plane}

/-- Near every parameter, arclength and the integral of the speed agree up to a factor `r > 1`. -/
lemma arc_local (hX : ∀ t, HasDerivAt X (v t) t) (hv : Continuous v) (h0 : ∀ t, v t ≠ 0)
    (t₀ : ℝ) {r : ℝ≥0} (hr : 1 < r) :
    ∃ U ∈ 𝓝 t₀, ∀ S ⊆ U, MeasurableSet S →
      Measure.euclideanHausdorffMeasure 1 (X '' S) ≤ r * ∫⁻ t in S, ‖v t‖ₑ ∧
      ∫⁻ t in S, ‖v t‖ₑ ≤ r * Measure.euclideanHausdorffMeasure 1 (X '' S) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  set a : ℝ := ‖v t₀‖ with ha
  have ha0 : 0 < a := norm_pos_iff.mpr (h0 t₀)
  set c : ℝ := a * (r - 1) / (r + 1) with hc
  have hc0 : 0 < c := by have := sub_pos.mpr hr'; positivity
  have hca : c < a := by
    rw [hc, div_lt_iff₀ (by positivity)]; nlinarith
  have hrc : a + c = r * (a - c) := by rw [hc]; field_simp; ring
  have hs : HasStrictDerivAt X (v t₀) t₀ :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hX) hv.continuousAt
  have h1 := hs.hasStrictFDerivAt.isLittleO.def hc0
  rw [nhds_prod_eq, eventually_prod_self_iff'] at h1
  have h2 : ∀ᶠ t in 𝓝 t₀, dist (v t) (v t₀) < c := hv.continuousAt.eventually (Metric.ball_mem_nhds _ hc0)
  obtain ⟨U, hU, hU2⟩ := h1
  refine ⟨U ∩ {t | dist (v t) (v t₀) < c}, inter_mem hU h2, fun S hS hSm => ?_⟩
  have hd : ∀ x ∈ S, ∀ y ∈ S, ‖X x - X y - (x - y) • v t₀‖ ≤ c * |x - y| := fun x hx y hy => by
    have := hU2 x (hS hx).1 y (hS hy).1
    simpa using this
  have hsp : ∀ t ∈ S, a - c ≤ ‖v t‖ ∧ ‖v t‖ ≤ a + c := fun t ht => by
    have h3 : ‖v t - v t₀‖ < c := by simpa [dist_eq_norm] using (hS ht).2
    have h4 := abs_norm_sub_norm_le (v t) (v t₀)
    have h5 := abs_le.mp (h4.trans h3.le)
    constructor <;> linarith [h5.1, h5.2]
  have hup : ∫⁻ t in S, ‖v t‖ₑ ≤ ENNReal.ofReal (a + c) * volume S := by
    calc _ ≤ ∫⁻ t in S, ENNReal.ofReal (a + c) := setLIntegral_mono measurable_const fun t ht => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hsp t ht).2
      _ = _ := by simp
  have hlo : ENNReal.ofReal (a - c) * volume S ≤ ∫⁻ t in S, ‖v t‖ₑ := by
    calc _ = ∫⁻ t in S, ENNReal.ofReal (a - c) := by simp
      _ ≤ _ := setLIntegral_mono (by fun_prop) fun t ht => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hsp t ht).1
  have hac : ENNReal.ofReal (a + c) = r * ENNReal.ofReal (a - c) := by
    rw [hrc, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hL : LipschitzOnWith (a + c).toNNReal X S := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
    have h6 := hd x hx y hy
    have h7 : ‖X x - X y‖ ≤ ‖X x - X y - (x - y) • v t₀‖ + ‖(x - y) • v t₀‖ := by
      simpa using norm_add_le (X x - X y - (x - y) • v t₀) ((x - y) • v t₀)
    rw [norm_smul, Real.norm_eq_abs, ← ha] at h7
    nlinarith
  have hA : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (((a - c)⁻¹).toNNReal : ℝ) * dist (X x) (X y) :=
    fun x hx y hy => by
      have hac0 : 0 < a - c := by linarith
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm (X x), Real.dist_eq,
        inv_mul_eq_div, le_div_iff₀ hac0]
      have h6 := hd x hx y hy
      have h7 : ‖(x - y) • v t₀‖ ≤ ‖X x - X y‖ + ‖X x - X y - (x - y) • v t₀‖ := by
        simpa using norm_sub_le (X x - X y) (X x - X y - (x - y) • v t₀)
      rw [norm_smul, Real.norm_eq_abs, ← ha] at h7
      nlinarith
  constructor
  · calc _ ≤ ENNReal.ofReal (a + c) * volume S := arc_image_le hL
      _ = r * (ENNReal.ofReal (a - c) * volume S) := by rw [hac, mul_assoc]
      _ ≤ _ := by gcongr
  · have h8 := le_arc_image hA
    calc _ ≤ _ := hup
      _ = r * (ENNReal.ofReal (a - c) * volume S) := by rw [hac, mul_assoc]
      _ ≤ r * (ENNReal.ofReal (a - c) * (ENNReal.ofReal (a - c)⁻¹ *
            Measure.euclideanHausdorffMeasure 1 (X '' S))) := by gcongr; exact h8
      _ = _ := by
        rw [← mul_assoc (ENNReal.ofReal (a - c)), ← ENNReal.ofReal_mul (by linarith),
          mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one, one_mul]

lemma arc_measure (hX : ∀ t, HasDerivAt X (v t) t) (hv : Continuous v) (h0 : ∀ t, v t ≠ 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hinj : InjOn X S) :
    Measure.euclideanHausdorffMeasure 1 (X '' S) = ∫⁻ t in S, ‖v t‖ₑ := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have key : ∀ r : ℝ≥0, 1 < r →
      Measure.euclideanHausdorffMeasure 1 (X '' S) ≤ r * ∫⁻ t in S, ‖v t‖ₑ ∧
      ∫⁻ t in S, ‖v t‖ₑ ≤ r * Measure.euclideanHausdorffMeasure 1 (X '' S) := by
    intro r hr
    choose U hU hU2 using fun t => arc_local hX hv h0 t hr
    obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
      fun t => interior_mem_nhds.mpr (hU t)
    have hne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with h | h
      · rw [h] at hcov; simp at hcov; exact absurd hcov empty_ne_univ
      · exact h
    obtain ⟨e, rfl⟩ := hs.exists_eq_range hne
    let D : ℕ → Set ℝ := disjointed fun n => interior (U (e n))
    have hDm : ∀ n, MeasurableSet (D n) :=
      fun n => MeasurableSet.disjointed (fun n => isOpen_interior.measurableSet) n
    have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
    have hDu : ⋃ n, D n = univ := by
      rw [iUnion_disjointed, ← hcov]; simp
    have hDs : ∀ n, S ∩ D n ⊆ U (e n) := fun n =>
      inter_subset_right.trans ((disjointed_subset _ n).trans interior_subset)
    have e1 : S = ⋃ n, S ∩ D n := by rw [← inter_iUnion, hDu, inter_univ]
    have hd1 : Pairwise (Function.onFun Disjoint fun n => S ∩ D n) := fun i j hij =>
      (hDd hij).mono inter_subset_right inter_subset_right
    have e2 : Measure.euclideanHausdorffMeasure 1 (X '' S) =
        ∑' n, Measure.euclideanHausdorffMeasure 1 (X '' (S ∩ D n)) := by
      conv_lhs => rw [e1, image_iUnion]
      refine measure_iUnion (fun i j hij => ?_) fun n => ?_
      · refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
        have := hinj hy.1 hx.1 e
        exact Set.disjoint_left.mp (hd1 hij) hx (this ▸ hy)
      · exact (hS.inter (hDm n)).image_of_continuousOn_injOn hXc.continuousOn
          (hinj.mono inter_subset_left)
    have e3 : ∫⁻ t in S, ‖v t‖ₑ = ∑' n, ∫⁻ t in S ∩ D n, ‖v t‖ₑ := by
      conv_lhs => rw [e1]
      exact lintegral_iUnion (fun n => hS.inter (hDm n)) hd1 _
    rw [e2, e3, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact ⟨tsum_le_tsum fun n => (hU2 (e n) _ (hDs n) (hS.inter (hDm n))).1,
      tsum_le_tsum fun n => (hU2 (e n) _ (hDs n) (hS.inter (hDm n))).2⟩
  have lim : ∀ A B : ℝ≥0∞, (∀ r : ℝ≥0, 1 < r → A ≤ r * B) → A ≤ B := fun A B h => by
    have h1 : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞) * B) (𝓝[>] 1) (𝓝 (((1:ℝ≥0) : ℝ≥0∞) * B)) :=
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.mpr tendsto_id) (by simp)).mono_left
        nhdsWithin_le_nhds
    rw [ENNReal.coe_one, one_mul] at h1
    exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with r hr using h r hr)
  exact le_antisymm (lim _ _ fun r hr => (key r hr).1) (lim _ _ fun r hr => (key r hr).2)

/-- Change of variables along a regular injective curve. -/
theorem integral_arc (hX : ∀ t, HasDerivAt X (v t) t) (hv : Continuous v) (h0 : ∀ t, v t ≠ 0)
    {S : Set ℝ} (hS : MeasurableSet S) (hinj : InjOn X S) (f : Plane → ℝ) :
    ∫ x in X '' S, f x ∂(Measure.euclideanHausdorffMeasure 1) = ∫ t in S, ‖v t‖ * f (X t) := by
  have hXc : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have hemb : MeasurableEmbedding (S.domRestrict X) :=
    hXc.continuousOn.measurableEmbedding hS hinj
  have hvm : Measurable fun t => ‖v t‖ₑ := by fun_prop
  have hmap : Measure.map (S.domRestrict X)
      (Measure.comap (↑) ((volume : Measure ℝ).withDensity fun t => ‖v t‖ₑ)) =
      (Measure.euclideanHausdorffMeasure 1).restrict (X '' S) := by
    ext t ht
    have e : ((↑) : S → ℝ) '' (S.domRestrict X ⁻¹' t) = S ∩ X ⁻¹' t := by
      ext x; simp [and_comm]
    have hm : MeasurableSet (S ∩ X ⁻¹' t) := hS.inter (hXc.measurable ht)
    rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht,
      (MeasurableEmbedding.subtypeVal hS).comap_apply, e, withDensity_apply _ hm,
      ← arc_measure hX hv h0 hm (hinj.mono inter_subset_left)]
    congr 1
    ext x; constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, y, h1, rfl⟩
    · rintro ⟨h2, y, h1, rfl⟩; exact ⟨y, ⟨h1, h2⟩, rfl⟩
  rw [← hmap, hemb.integral_map]
  simp only [Set.domRestrict_apply]
  rw [← (MeasurableEmbedding.subtypeVal hS).integral_map (fun t => f (X t)),
    map_comap_subtypeVal hS]
  have : (fun t => ‖v t‖ₑ) = fun t => ((‖v t‖₊ : ℝ≥0) : ℝ≥0∞) := rfl
  rw [this, setIntegral_withDensity_eq_setIntegral_smul₀ (by fun_prop) _ hS]
  simp [NNReal.smul_def]

end curve

end FixedWidths
