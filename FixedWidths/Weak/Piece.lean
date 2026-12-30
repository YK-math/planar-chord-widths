module
public import FixedWidths.Weak.Normal
public import FixedWidths.Weak.Coord

/-!
# Length of a flat piece of boundary and area of the cone over it
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- Comparison of Hausdorff measures of two parametrised sets. -/
theorem hausdorff_image_le {ι X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {I : Set ι} {a : ι → X} {b : ι → Y}
    {L : ℝ≥0} (h : ∀ i ∈ I, ∀ j ∈ I, dist (b i) (b j) ≤ L * dist (a i) (a j)) {d : ℝ}
    (hd : 0 ≤ d) : μH[d] (b '' I) ≤ (L : ℝ≥0∞) ^ d * μH[d] (a '' I) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  let s : X → ι := fun x => if hx : ∃ i ∈ I, a i = x then hx.choose else i₀
  have hs : ∀ x ∈ a '' I, s x ∈ I ∧ a (s x) = x := by
    intro x hx
    simp only [s, dif_pos (show ∃ i ∈ I, a i = x from hx)]
    exact (show ∃ i ∈ I, a i = x from hx).choose_spec
  have hL : LipschitzOnWith L (b ∘ s) (a '' I) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have := h _ (hs x hx).1 _ (hs y hy).1
    rwa [(hs x hx).2, (hs y hy).2] at this
  have himg : b '' I ⊆ (b ∘ s) '' (a '' I) := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨a i, mem_image_of_mem a hi, ?_⟩
    have h1 := hs (a i) (mem_image_of_mem a hi)
    have h2 := h _ h1.1 i hi
    rw [h1.2, dist_self, mul_zero] at h2
    exact dist_le_zero.1 h2
  exact (measure_mono himg).trans (hL.hausdorffMeasure_image_le hd)

/-- The same for the area in the plane. -/
theorem volume_image_le {ι : Type*} {I : Set ι} {a b : ι → Plane} {L : ℝ≥0}
    (h : ∀ i ∈ I, ∀ j ∈ I, dist (b i) (b j) ≤ L * dist (a i) (a j)) :
    volume (b '' I) ≤ (L : ℝ≥0∞) ^ 2 * volume (a '' I) := by
  haveI : IsAddHaarMeasure (μH[2] : Measure Plane) := by
    simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Plane)
  have h1 := hausdorff_image_le h (d := 2) (by norm_num)
  have h2 : (volume : Measure Plane) = addHaarScalarFactor volume (μH[2] : Measure Plane) • μH[2] :=
    isAddLeftInvariant_eq_smul _ _
  rw [h2]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h3 : ((L : ℝ≥0∞) ^ (2 : ℝ)) = (L : ℝ≥0∞) ^ 2 := by
    rw [← ENNReal.rpow_natCast]; norm_num
  rw [h3] at h1
  calc _ ≤ (addHaarScalarFactor volume (μH[2] : Measure Plane) : ℝ≥0∞) *
        ((L : ℝ≥0∞) ^ 2 * μH[2] (a '' I)) := by gcongr
    _ = _ := by ring

/-- The orthonormal frame of angle `θ`. -/
noncomputable def fr (θ : ℝ) (z : ℝ × ℝ) : Plane := toPl (rot θ z)

theorem fr_eq (θ : ℝ) (z : ℝ × ℝ) :
    fr θ z = z.1 • dir θ + z.2 • dir (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [fr, toPl, rot, dir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

theorem measurePreserving_fr (θ : ℝ) : MeasurePreserving (fr θ) volume volume :=
  measurePreserving_toPl.comp (measurePreserving_rot _)

theorem inner_fr (θ : ℝ) (z w : ℝ × ℝ) : ⟪fr θ z, fr θ w⟫ = z.1 * w.1 + z.2 * w.2 := by
  have e : ∀ α, dir α = toPl (Real.cos α, Real.sin α) := fun α => by
    ext i; fin_cases i <;> simp [toPl, dir]
  have h1 := Real.sin_sq_add_cos_sq θ
  simp only [fr, toPl, rot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  simp
  linear_combination (z.1 * w.1 + z.2 * w.2) * h1

/-- Area of the triangle-like cone over a subset of a line. -/
theorem volume_model {S : Set ℝ} (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    volume ((fun z : ℝ × ℝ => fr θ (z.2 * c, z.2 * z.1)) '' (S ×ˢ Ioc 0 1)) =
      ENNReal.ofReal (c / 2) * volume S := by
  set T : Set (ℝ × ℝ) := {y | y.1 ∈ Ioc 0 c ∧ c / y.1 * y.2 ∈ S} with hT
  have himg : (fun z : ℝ × ℝ => fr θ (z.2 * c, z.2 * z.1)) '' (S ×ˢ Ioc 0 1) = fr θ '' T := by
    ext x; constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      simp only at hs ht
      have ht0 := ht.1
      refine ⟨_, ⟨⟨by positivity, ?_⟩, ?_⟩, rfl⟩
      · exact mul_le_of_le_one_left hc.le ht.2
      · have : c / (t * c) * (t * s) = s := by field_simp
        simpa only [this] using hs
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      simp only at ha hb
      have ha0 := ha.1
      refine ⟨(c / a * b, a / c), ⟨hb, by positivity, (div_le_one hc).2 ha.2⟩, ?_⟩
      simp only
      congr 1
      ext <;> simp only <;> field_simp
  have hTm : MeasurableSet T := by
    change MeasurableSet (Prod.fst ⁻¹' Ioc 0 c ∩ (fun y : ℝ × ℝ => c / y.1 * y.2) ⁻¹' S)
    refine (measurable_fst measurableSet_Ioc).inter ?_
    exact (show Measurable fun y : ℝ × ℝ => c / y.1 * y.2 by fun_prop) hS
  have hemb : MeasurableEmbedding (fr θ) := measurableEmbedding_toPl.comp (measurableEmbedding_rot θ)
  rw [himg, ← (measurePreserving_fr θ).measure_preimage_emb hemb,
    hemb.injective.preimage_image, volume_eq_prod, Measure.prod_apply hTm]
  have h1 : ∀ a : ℝ, volume (Prod.mk a ⁻¹' T) =
      (Ioc 0 c).indicator (fun a => ENNReal.ofReal (a / c) * volume S) a := by
    intro a
    by_cases ha : a ∈ Ioc 0 c
    · rw [indicator_of_mem ha]
      have ha0 := ha.1
      have : Prod.mk a ⁻¹' T = (fun b => c / a * b) ⁻¹' S := by
        ext b; simp [hT, ha0, ha.2]
      rw [this, Real.volume_preimage_mul_left (by positivity), abs_of_pos (by positivity), inv_div]
    · rw [indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' T = ∅ := by
        ext b; simp only [hT, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => ha h.1
      rw [this, measure_empty]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_mul_const _ (by fun_prop)]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_div, integral_id]
    congr 1; field_simp; ring
  · exact ((continuous_id.div_const c).integrableOn_Icc (a := 0) (b := c)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact div_nonneg ha.1.le hc.le

/-- The points `t x` with `x ∈ E` and `0 < t ≤ 1`. -/
def coneOver (E : Set Plane) : Set Plane := (fun z : Plane × ℝ => z.2 • z.1) '' (E ×ˢ Ioc 0 1)

/-- **Flat pieces.** If a set is almost flat in the direction `u = dir θ` and at height about `c`,
its length times `c` is almost twice the area of the cone over it. -/
theorem piece_estimate {E : Set Plane} (hE : MeasurableSet E) {θ c R ε : ℝ} (hc : 0 < c)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hER : ∀ x ∈ E, ‖x‖ ≤ R)
    (h1 : ∀ x ∈ E, |⟪x, dir θ⟫ - c| ≤ ε)
    (h2 : ∀ x ∈ E, ∀ y ∈ E, |⟪x - y, dir θ⟫| ≤ ε * ‖x - y‖)
    (hK : ε * (2 + (1 + 2 * R) / c) ≤ 1 / 2) :
    μH[1] E * ENNReal.ofReal c ≤ ENNReal.ofReal (1 + 2 * (ε * (2 + (1 + 2 * R) / c))) ^ 3 *
        (2 * volume (coneOver E)) ∧
      2 * volume (coneOver E) ≤ ENNReal.ofReal (1 + 2 * (ε * (2 + (1 + 2 * R) / c))) ^ 3 *
        (μH[1] E * ENNReal.ofReal c) := by
  set δ := ε * (2 + (1 + 2 * R) / c) with hδ
  have hq : 0 ≤ (1 + 2 * R) / c := by positivity
  have hεδ : ε ≤ δ := by
    calc ε = ε * 1 := (mul_one _).symm
      _ ≤ δ := by rw [hδ]; gcongr; linarith
  have hδ0 : 0 ≤ δ := hε.trans hεδ
  set A : Plane → ℝ := fun x => ⟪x, dir (θ + Real.pi / 2)⟫ with hA
  have hAc : Continuous A := by fun_prop
  have hexp : ∀ x : Plane, x = fr θ (⟪x, dir θ⟫, A x) := by
    intro x
    have hs := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i <;> simp [A, fr, toPl, rot, dir, PiLp.inner_apply, Fin.sum_univ_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · linear_combination (-x 0) * hs
    · linear_combination (-x 1) * hs
  have hfn : ∀ z, ‖fr θ z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    intro z; rw [← real_inner_self_eq_norm_sq, inner_fr]; ring
  have hsub : ∀ z w, fr θ z - fr θ w = fr θ (z - w) := by
    intro z w; rw [fr_eq, fr_eq, fr_eq]; simp only [Prod.fst_sub, Prod.snd_sub, sub_smul]; abel
  have hAsub : ∀ x y, A x - A y = A (x - y) := fun x y => by simp only [A, inner_sub_left]
  have hnorm : ∀ x, ‖x‖ ^ 2 = ⟪x, dir θ⟫ ^ 2 + A x ^ 2 := by
    intro x; conv_lhs => rw [hexp x, hfn]
  have hA1 : ∀ x, |A x| ≤ ‖x‖ := fun x => by
    have := abs_real_inner_le_norm x (dir (θ + Real.pi / 2))
    rwa [norm_dir, mul_one] at this
  have hA2 : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ (1 + ε) * |A (x - y)| := by
    intro x hx y hy
    have g1 := hnorm (x - y)
    have g2 := h2 x hx y hy
    have g3 : ⟪x - y, dir θ⟫ ^ 2 ≤ (ε * ‖x - y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g2 2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs]
    have g4 : (1 - ε ^ 2) * ‖x - y‖ ^ 2 ≤ A (x - y) ^ 2 := by linarith [mul_pow ε ‖x - y‖ 2]
    have g5 : 1 ≤ (1 + ε) ^ 2 * (1 - ε ^ 2) := by
      have k1 : ε ^ 2 ≤ 1 / 2 * ε := by rw [pow_two]; gcongr
      have k2 : ε ^ 3 ≤ 1 / 4 * ε := by
        have : ε ^ 3 = ε ^ 2 * ε := by ring
        rw [this]; gcongr
        calc ε ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
          _ = 1 / 4 := by norm_num
      have k3 : ε ^ 4 ≤ 1 / 8 * ε := by
        have : ε ^ 4 = ε ^ 3 * ε := by ring
        rw [this]; gcongr
        calc ε ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
          _ = 1 / 8 := by norm_num
      have : (1 + ε) ^ 2 * (1 - ε ^ 2) = 1 + 2 * ε - 2 * ε ^ 3 - ε ^ 4 := by ring
      rw [this]; linarith
    calc ‖x - y‖ ^ 2 = 1 * ‖x - y‖ ^ 2 := (one_mul _).symm
      _ ≤ (1 + ε) ^ 2 * (1 - ε ^ 2) * ‖x - y‖ ^ 2 := by gcongr
      _ = (1 + ε) ^ 2 * ((1 - ε ^ 2) * ‖x - y‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  -- the two parametrisations
  set a : Plane × ℝ → Plane := fun z => fr θ (z.2 * c, z.2 * A z.1) with ha
  set b : Plane × ℝ → Plane := fun z => z.2 • z.1 with hb
  have hdiff : ∀ i ∈ E ×ˢ Ioc (0 : ℝ) 1, ∀ j ∈ E ×ˢ Ioc (0 : ℝ) 1,
      ‖(b i - b j) - (a i - a j)‖ ≤ δ * ‖a i - a j‖ := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, s⟩ ⟨hy, hs⟩
    simp only at hx ht hy hs
    have e1 : ∀ (x : Plane) (t : ℝ), t • x = fr θ (t * ⟪x, dir θ⟫, t * A x) := by
      intro x t
      conv_lhs => rw [hexp x]
      rw [fr_eq, fr_eq]; simp only [smul_add, smul_smul]
    simp only [a, b, e1, hsub]
    set N := ‖fr θ ((t * c, t * A x) - (s * c, s * A y))‖ with hN
    have n1 : c * |t - s| ≤ N := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hfn, mul_pow, sq_abs]
      simp only [Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (t * A x - s * A y)]
    have n2 : |t * A x - s * A y| ≤ N := by
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hfn]
      simp only [Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (t * c - s * c)]
    have n3 : |t - s| ≤ N / c := by rw [le_div_iff₀ hc]; linarith
    have n4 : s * |A (x - y)| ≤ N + N / c * R := by
      have : s * A (x - y) = (t * A x - s * A y) - (t - s) * A x := by rw [← hAsub]; ring
      calc s * |A (x - y)| = |s * A (x - y)| := by rw [abs_mul, abs_of_pos hs.1]
        _ ≤ |t * A x - s * A y| + |(t - s) * A x| := by rw [this]; exact abs_sub _ _
        _ ≤ N + N / c * R := by
            rw [abs_mul]; gcongr
            exact (hA1 x).trans (hER x hx)
    have n5 : s * ‖x - y‖ ≤ 2 * (N + N / c * R) := by
      have := hA2 x hx y hy
      calc s * ‖x - y‖ ≤ s * (2 * |A (x - y)|) := by
            have h0 := hs.1.le
            gcongr
            refine this.trans ?_
            gcongr; linarith
        _ = 2 * (s * |A (x - y)|) := by ring
        _ ≤ _ := by gcongr
    have e2 : fr θ ((t * ⟪x, dir θ⟫, t * A x) - (s * ⟪y, dir θ⟫, s * A y) -
        ((t * c, t * A x) - (s * c, s * A y))) =
        ((t - s) * (⟪x, dir θ⟫ - c) + s * ⟪x - y, dir θ⟫) • dir θ := by
      rw [fr_eq, inner_sub_left]
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [show t * A x - s * A y - (t * A x - s * A y) = 0 by ring, zero_smul, add_zero]
      congr 1; ring
    rw [e2, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    calc _ ≤ |(t - s) * (⟪x, dir θ⟫ - c)| + |s * ⟪x - y, dir θ⟫| := abs_add_le _ _
      _ = |t - s| * |⟪x, dir θ⟫ - c| + s * |⟪x - y, dir θ⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos hs.1]
      _ ≤ N / c * ε + s * (ε * ‖x - y‖) := by
          have := hs.1.le
          gcongr
          · exact h1 x hx
          · exact h2 x hx y hy
      _ = N / c * ε + ε * (s * ‖x - y‖) := by ring
      _ ≤ N / c * ε + ε * (2 * (N + N / c * R)) := by gcongr
      _ = δ * N := by rw [hδ]; field_simp; ring
  have hL : ((1 + 2 * δ).toNNReal : ℝ) = 1 + 2 * δ := Real.coe_toNNReal _ (by linarith)
  set Λ : ℝ≥0∞ := ENNReal.ofReal (1 + 2 * δ) with hΛ
  have hΛ' : ((1 + 2 * δ).toNNReal : ℝ≥0∞) = Λ := rfl
  have hΛ1 : 1 ≤ Λ := by rw [hΛ, ← ENNReal.ofReal_one]; gcongr; linarith
  have v1 : volume (b '' (E ×ˢ Ioc 0 1)) ≤ Λ ^ 2 * volume (a '' (E ×ˢ Ioc 0 1)) := by
    rw [← hΛ']
    refine volume_image_le fun i hi j hj => ?_
    rw [hL, dist_eq_norm, dist_eq_norm]
    have := norm_le_norm_add_norm_sub (a i - a j) (b i - b j)
    have h3 := hdiff i hi j hj
    rw [norm_sub_rev] at h3
    have h4 := mul_nonneg hδ0 (norm_nonneg (a i - a j))
    linarith
  have v2 : volume (a '' (E ×ˢ Ioc 0 1)) ≤ Λ ^ 2 * volume (b '' (E ×ˢ Ioc 0 1)) := by
    rw [← hΛ']
    refine volume_image_le fun i hi j hj => ?_
    rw [hL, dist_eq_norm, dist_eq_norm]
    have h4 := norm_le_norm_add_norm_sub (b i - b j) (a i - a j)
    have h3 := hdiff i hi j hj
    have h5 : (1 - δ) * ‖a i - a j‖ ≤ ‖b i - b j‖ := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 2 * δ by linarith)
    have h7 : 1 * ‖a i - a j‖ ≤ (1 + 2 * δ) * (1 - δ) * ‖a i - a j‖ := by
      gcongr
      nlinarith
    linarith
  have hSm : MeasurableSet (A '' E) := by
    refine hE.image_of_continuousOn_injOn hAc.continuousOn fun x hx y hy hxy => ?_
    have := hA2 x hx y hy
    rw [← hAsub, sub_eq_zero.2 hxy, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hmodel : a '' (E ×ˢ Ioc 0 1) =
      (fun z : ℝ × ℝ => fr θ (z.2 * c, z.2 * z.1)) '' ((A '' E) ×ˢ Ioc 0 1) := by
    ext x; constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨(A y, t), ⟨mem_image_of_mem _ hy, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  rw [hmodel, volume_model hSm hc] at v1 v2
  have l1 : volume (A '' E) ≤ μH[1] E := by
    have := hausdorff_image_le (I := E) (a := fun x : Plane => x) (b := A) (L := 1)
      (fun x _ y _ => by
        rw [Real.dist_eq, hAsub, dist_eq_norm, NNReal.coe_one, one_mul]; exact hA1 _)
      (d := 1) zero_le_one
    simpa [hausdorffMeasure_real] using this
  have l2 : μH[1] E ≤ Λ * volume (A '' E) := by
    have := hausdorff_image_le (I := E) (a := A) (b := fun x : Plane => x)
      (L := (1 + 2 * δ).toNNReal)
      (fun x hx y hy => by
        rw [Real.dist_eq, hAsub, dist_eq_norm, hL]
        refine (hA2 x hx y hy).trans ?_
        gcongr; linarith)
      (d := 1) zero_le_one
    rw [hΛ'] at this
    simpa [hausdorffMeasure_real] using this
  have hhalf : 2 * (ENNReal.ofReal (c / 2) * volume (A '' E)) =
      ENNReal.ofReal c * volume (A '' E) := by
    rw [← mul_assoc]; congr 1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  constructor
  · calc μH[1] E * ENNReal.ofReal c ≤ Λ * volume (A '' E) * ENNReal.ofReal c := by gcongr
      _ = Λ * (2 * (ENNReal.ofReal (c / 2) * volume (A '' E))) := by rw [hhalf]; ring
      _ ≤ Λ * (2 * (Λ ^ 2 * volume (coneOver E))) := by gcongr Λ * (2 * ?_); exact v2
      _ = _ := by ring
  · calc 2 * volume (coneOver E) ≤ 2 * (Λ ^ 2 * (ENNReal.ofReal (c / 2) * volume (A '' E))) := by
          gcongr; exact v1
      _ = Λ ^ 2 * (ENNReal.ofReal c * volume (A '' E)) := by rw [← hhalf]; ring
      _ ≤ Λ ^ 3 * (ENNReal.ofReal c * μH[1] E) := by
          gcongr
          norm_num
      _ = _ := by ring

end FixedWidths.Planar
