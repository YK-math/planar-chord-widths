module
public import FixedWidths.Weak.Piece

/-!
# The cone formula on the boundary of a planar convex body

The measure `⟨x, ν(x)⟩ dH¹(x)` on the boundary is twice the image of the area of the body under the
radial projection.
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- The radial projection to the boundary. -/
noncomputable def rad (K : Set Plane) (y : Plane) : Plane := (gauge K y)⁻¹ • y

/-- A measure which is dominated by another one on countably many pieces is dominated. -/
theorem measure_le_of_pieces {α ι : Type*} [Countable ι] [MeasurableSpace α] {μ ν : Measure α}
    {κ : ℝ≥0∞} {s : ι → Set α} (hs : ∀ i, MeasurableSet (s i)) (h0 : μ (⋃ i, s i)ᶜ = 0)
    (h : ∀ i, ∀ E, MeasurableSet E → E ⊆ s i → μ E ≤ κ * ν E) {E : Set α}
    (hE : MeasurableSet E) : μ E ≤ κ * ν E := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [iUnion_of_empty, compl_empty] at h0
    rw [measure_mono_null (subset_univ E) h0]; exact zero_le
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  set d := disjointed (fun n => s (f n)) with hd
  have hdm : ∀ n, MeasurableSet (E ∩ d n) := fun n =>
    hE.inter (MeasurableSet.disjointed (fun n => hs (f n)) n)
  have hU : ⋃ n, d n = ⋃ i, s i := by
    rw [hd, iUnion_disjointed]; exact hf.iUnion_comp s
  have h1 : E ⊆ (⋃ i, s i)ᶜ ∪ ⋃ n, E ∩ d n := by
    intro x hx
    by_cases hxU : x ∈ ⋃ i, s i
    · right; rw [← inter_iUnion, hU]; exact ⟨hx, hxU⟩
    · left; exact hxU
  calc μ E ≤ μ (⋃ i, s i)ᶜ + μ (⋃ n, E ∩ d n) := (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ 0 + ∑' n, μ (E ∩ d n) := by rw [h0]; gcongr; exact measure_iUnion_le _
    _ ≤ ∑' n, κ * ν (E ∩ d n) := by
        rw [zero_add]
        refine ENNReal.tsum_le_tsum fun n => h (f n) _ (hdm n) ?_
        exact inter_subset_right.trans (disjointed_subset _ n)
    _ = κ * ν (⋃ n, E ∩ d n) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion _ hdm]
        exact fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
    _ ≤ κ * ν E := by gcongr; exact iUnion_subset fun n => inter_subset_left

namespace Between
variable {r R : ℝ} {K : Set Plane} (B : Between r R K)
include B

theorem gauge_pos {y : Plane} (hy : y ≠ 0) : 0 < gauge K y :=
  (_root_.gauge_pos (absorbent_nhds_zero B.nhds_zero)
    ((NormedSpace.isVonNBounded_iff ℝ).2 B.isCompact.isBounded)).2 hy

theorem continuous_gauge : Continuous (gauge K) := _root_.continuous_gauge B.convex B.nhds_zero

theorem gauge_le_one_iff {y : Plane} : gauge K y ≤ 1 ↔ y ∈ K := by
  rw [gauge_le_one_iff_mem_closure B.convex B.nhds_zero, B.closed.closure_eq]

theorem gauge_eq_one_iff {y : Plane} : gauge K y = 1 ↔ y ∈ frontier K :=
  gauge_eq_one_iff_mem_frontier B.convex B.nhds_zero

theorem measurable_rad : Measurable (rad K) := by
  have := B.continuous_gauge.measurable
  unfold rad; fun_prop

theorem rad_mem {y : Plane} (hy : y ≠ 0) : rad K y ∈ frontier K := by
  have h := B.gauge_pos hy
  rw [← B.gauge_eq_one_iff, rad, gauge_smul_of_nonneg (inv_nonneg.2 h.le), smul_eq_mul,
    inv_mul_cancel₀ h.ne']

theorem rad_smul {x : Plane} (hx : x ∈ frontier K) {t : ℝ} (ht : 0 < t) :
    gauge K (t • x) = t ∧ rad K (t • x) = x := by
  have h : gauge K (t • x) = t := by
    rw [gauge_smul_of_nonneg ht.le, B.gauge_eq_one_iff.2 hx, smul_eq_mul, mul_one]
  exact ⟨h, by rw [rad, h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩

theorem zero_notMem_frontier : (0 : Plane) ∉ frontier K := fun h => h.2 B.zero_mem_interior

theorem coneOver_eq {E : Set Plane} (hE : E ⊆ frontier K) : coneOver E = K ∩ rad K ⁻¹' E := by
  ext y; constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    simp only at hx ht
    obtain ⟨h1, h2⟩ := B.rad_smul (hE hx) ht.1
    exact ⟨B.gauge_le_one_iff.1 (h1.le.trans ht.2), by simpa only [mem_preimage, h2] using hx⟩
  · rintro ⟨hy, hyE⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [mem_preimage, rad, smul_zero] at hyE
      exact B.zero_notMem_frontier (hE hyE)
    have hg := B.gauge_pos hy0
    exact ⟨(rad K y, gauge K y), ⟨hyE, hg, B.gauge_le_one_iff.2 hy⟩, by
      simp only [rad, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]⟩

/-- The boundary measure `⟨x, ν⟩ dH¹`. -/
noncomputable def bdry (K : Set Plane) : Measure Plane :=
  (μH[1].restrict (frontier K \ corners K)).withDensity fun x => ENNReal.ofReal ⟪x, gaussMap K x⟫

/-- Twice the image of the area. -/
noncomputable def radial (K : Set Plane) : Measure Plane :=
  (2 : ℝ≥0∞) • (volume.restrict K).map (rad K)

theorem radial_apply {E : Set Plane} (hE : MeasurableSet E) (hEK : E ⊆ frontier K) :
    radial K E = 2 * volume (coneOver E) := by
  rw [radial, Measure.smul_apply, Measure.map_apply B.measurable_rad hE,
    Measure.restrict_apply (B.measurable_rad hE), B.coneOver_eq hEK, inter_comm, smul_eq_mul]

omit B in
theorem bdry_apply {E : Set Plane} (hE : MeasurableSet E) (hEK : E ⊆ frontier K \ corners K) :
    bdry K E = ∫⁻ x in E, ENNReal.ofReal ⟪x, gaussMap K x⟫ ∂μH[1] := by
  rw [bdry, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_left.2 hEK]

/-- The flat pieces of the boundary. -/
def piece (K : Set Plane) (ε θ c : ℝ) : Set Plane :=
  {x | x ∈ frontier K \ corners K ∧ ‖gaussMap K x - dir θ‖ ≤ ε ∧ |⟪x, dir θ⟫ - c| ≤ ε}

theorem measurableSet_piece (ε θ c : ℝ) : MeasurableSet (piece K ε θ c) := by
  have h1 : MeasurableSet {x | x ∈ frontier K \ corners K ∧ ‖gaussMap K x - dir θ‖ ≤ ε} := by
    classical
    have := (B.continuousOn_gaussMap.sub (continuousOn_const (c := dir θ))).norm
    have h := this.measurable_piecewise (continuousOn_const (c := ε + 1)) B.measurableSet_smooth
    have h3 := h (measurableSet_Iic (a := ε))
    convert h3 using 1
    ext x
    by_cases hx : x ∈ frontier K \ corners K
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ hx, mem_Iic]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · rw [mem_preimage, piecewise_eq_of_notMem _ _ _ hx, mem_Iic]
      exact ⟨fun h => absurd h.1 hx, fun h => by linarith⟩
  have h2 : MeasurableSet {x : Plane | |⟪x, dir θ⟫ - c| ≤ ε} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  convert h1.inter h2 using 1
  ext x; simp only [piece, mem_setOf_eq, mem_inter_iff, and_assoc]

theorem piece_compare {ε θ c : ℝ} (hε : 0 ≤ ε)
    (hεs : ε * (2 + (1 + 2 * R) * (2 / r)) ≤ 1 / 2) {E : Set Plane} (hE : MeasurableSet E)
    (hEp : E ⊆ piece K ε θ c) :
    bdry K E ≤ ENNReal.ofReal (1 + 2 * (ε * (2 + (1 + 2 * R) * (2 / r)))) ^ 4 * radial K E ∧
    radial K E ≤ ENNReal.ofReal (1 + 2 * (ε * (2 + (1 + 2 * R) * (2 / r)))) ^ 4 * bdry K E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hr := B.pos
  have hR := B.R_pos
  set η := ε * (2 + (1 + 2 * R) * (2 / r)) with hη
  have hsm : E ⊆ frontier K \ corners K := fun x hx => (hEp hx).1
  have hnorm : ∀ x ∈ E, IsOuterNormal K x (gaussMap K x) := fun x hx =>
    B.gaussMap_normal (hsm hx).1 (hsm hx).2
  have hER : ∀ x ∈ E, ‖x‖ ≤ R := fun x hx => B.norm_le (B.frontier_subset (hsm hx).1)
  have hclose : ∀ x ∈ E, |⟪x, gaussMap K x⟫ - c| ≤ (1 + R) * ε := by
    intro x hx
    have h1 := (hEp hx).2.2
    have h2 := abs_real_inner_le_norm x (gaussMap K x - dir θ)
    have h3 : ‖x‖ * ‖gaussMap K x - dir θ‖ ≤ R * ε := by
      have := (hEp hx).2.1
      gcongr
      exact hER x hx
    rw [inner_sub_right] at h2
    calc _ = |(⟪x, gaussMap K x⟫ - ⟪x, dir θ⟫) + (⟪x, dir θ⟫ - c)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (1 + R) * ε := by linarith
  have hηr : (1 + 2 * R) * ε * 2 ≤ η * r := by
    rw [hη]
    have : ε * (2 + (1 + 2 * R) * (2 / r)) * r = 2 * ε * r + (1 + 2 * R) * ε * 2 := by field_simp
    rw [this]; linarith [mul_nonneg hε hr.le]
  have hRε : 0 ≤ R * ε := by positivity
  have hcr : r / 2 ≤ c := by
    have h1 := (abs_le.1 (hclose x₀ hx₀)).2
    have h2 := B.r_le_inner (hnorm x₀ hx₀)
    have h3 : η * r ≤ 1 / 2 * r := by gcongr
    linarith
  have hc : 0 < c := by linarith
  have hKc : ε * (2 + (1 + 2 * R) / c) ≤ η := by
    rw [hη, div_eq_mul_inv]
    have : c⁻¹ ≤ 2 / r := by
      rw [← inv_div]; exact inv_anti₀ (by positivity) hcr
    gcongr
  have hη0 : 0 ≤ η := le_trans (by positivity) hKc
  have h2 : ∀ x ∈ E, ∀ y ∈ E, |⟪x - y, dir θ⟫| ≤ ε * ‖x - y‖ := by
    have key : ∀ x ∈ E, ∀ y ∈ E, ⟪x - y, dir θ⟫ ≤ ε * ‖x - y‖ := by
      intro x hx y hy
      have h1 := (hnorm y hy).2 x (B.frontier_subset (hsm hx).1)
      have h3 := abs_real_inner_le_norm (x - y) (gaussMap K y - dir θ)
      have h4 : ‖x - y‖ * ‖gaussMap K y - dir θ‖ ≤ ‖x - y‖ * ε := by
        have := (hEp hy).2.1; gcongr
      rw [inner_sub_right] at h3
      have h5 := (abs_le.1 (h3.trans h4)).1
      rw [inner_sub_left] at h5 ⊢
      rw [inner_sub_left] at h5
      linarith
    intro x hx y hy
    rw [abs_le]
    refine ⟨?_, key x hx y hy⟩
    have := key y hy x hx
    rw [norm_sub_rev, ← neg_sub x y, inner_neg_left] at this
    linarith
  obtain ⟨p1, p2⟩ := piece_estimate hE hc hR.le hε (by
    have : ε * 2 ≤ η := by rw [hη]; gcongr; linarith [show 0 ≤ (1 + 2 * R) * (2 / r) by positivity]
    linarith) hER (fun x hx => (hEp hx).2.2) h2 (hKc.trans hεs)
  rw [B.radial_apply hE (hsm.trans diff_subset), bdry_apply hE hsm]
  set Λ := ENNReal.ofReal (1 + 2 * η) with hΛ
  have hΛ3 : ENNReal.ofReal (1 + 2 * (ε * (2 + (1 + 2 * R) / c))) ^ 3 ≤ Λ ^ 3 := by
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 3
    linarith
  have q1 : ∫⁻ x in E, ENNReal.ofReal ⟪x, gaussMap K x⟫ ∂μH[1] ≤ Λ * (μH[1] E * ENNReal.ofReal c) := by
    calc _ ≤ ∫⁻ x in E, Λ * ENNReal.ofReal c ∂μH[1] := by
          refine setLIntegral_mono' hE fun x hx => ?_
          rw [hΛ, ← ENNReal.ofReal_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := (abs_le.1 (hclose x hx)).2
          have h3 : η * (r / 2) ≤ η * c := by gcongr
          linarith
      _ = _ := by rw [setLIntegral_const]; ring
  have q2 : μH[1] E * ENNReal.ofReal c ≤ Λ * ∫⁻ x in E, ENNReal.ofReal ⟪x, gaussMap K x⟫ ∂μH[1] := by
    calc _ = ∫⁻ x in E, ENNReal.ofReal c ∂μH[1] := by rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ x in E, Λ * ENNReal.ofReal ⟪x, gaussMap K x⟫ ∂μH[1] := by
          refine setLIntegral_mono' hE fun x hx => ?_
          rw [hΛ, ← ENNReal.ofReal_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := (abs_le.1 (hclose x hx)).1
          have h3 : η * r ≤ η * ⟪x, gaussMap K x⟫ := by
            have := B.r_le_inner (hnorm x hx); gcongr
          linarith
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  constructor
  · calc _ ≤ Λ * (Λ ^ 3 * (2 * volume (coneOver E))) := 
          q1.trans (mul_le_mul_right (p1.trans (mul_le_mul_left hΛ3 _)) _)
      _ = _ := by ring
  · calc _ ≤ Λ ^ 3 * (Λ * ∫⁻ x in E, ENNReal.ofReal ⟪x, gaussMap K x⟫ ∂μH[1]) :=
          p2.trans (mul_le_mul' hΛ3 q2)
      _ = _ := by ring

omit B in
/-- Every unit vector is close to one of countably many directions. -/
theorem exists_dir_near {u : Plane} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ‖u - dir (TopologicalSpace.denseSeq ℝ n)‖ ≤ ε := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ, toPl z = u :=
    ⟨(u 0, u 1), by ext i; fin_cases i <;> simp [toPl]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, u = dir θ := by
    have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u
      rw [hu, Fin.sum_univ_two] at this
      simpa using this.symm
    have hc : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    refine ⟨Complex.arg ⟨u 0, u 1⟩, ?_⟩
    have h2 := Complex.norm_mul_cos_arg (⟨u 0, u 1⟩ : ℂ)
    have h3 := Complex.norm_mul_sin_arg (⟨u 0, u 1⟩ : ℂ)
    rw [hc, one_mul] at h2 h3
    ext i; fin_cases i <;> simp [dir, h2, h3]
  have hcont : Continuous dir := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hopen : IsOpen {t | ‖u - dir t‖ < ε} :=
    isOpen_lt (continuous_const.sub hcont).norm continuous_const
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open hopen
    ⟨θ, by simp [← hθ, hε]⟩
  exact ⟨n, hn.le⟩

omit B in
theorem subset_pieces {r R : ℝ} (B : Between r R K) {ε : ℝ} (hε : 0 < ε) :
    frontier K \ corners K ⊆ ⋃ i : ℕ × ℕ, piece K ε (TopologicalSpace.denseSeq ℝ i.1)
      (TopologicalSpace.denseSeq ℝ i.2) := by
  intro x hx
  obtain ⟨n, hn⟩ := exists_dir_near (B.gaussMap_normal hx.1 hx.2).1 hε
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open
    (isOpen_ball (x := ⟪x, dir (TopologicalSpace.denseSeq ℝ n)⟫) (ε := ε)) ⟨_, mem_ball_self hε⟩
  rw [mem_ball, dist_comm, Real.dist_eq] at hk
  exact mem_iUnion.2 ⟨(n, k), hx, hn, hk.le⟩

/-- Almost every ray meets the boundary in a point with a unique normal. -/
theorem ae_smooth : ∀ᵐ y : Plane, y ≠ 0 ∧ rad K y ∈ frontier K \ corners K := by
  have h1 : (volume : Measure Plane) ({0} ∪ ⋃ x ∈ corners K, (Submodule.span ℝ {x} : Set Plane)) = 0 := by
    refine measure_union_null (measure_singleton _) ?_
    refine (measure_biUnion_null_iff B.countable_corners).2 fun x _ => ?_
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have := finrank_span_finset_le_card (R := ℝ) ({x} : Finset Plane)
    rw [Finset.coe_singleton, Finset.card_singleton, Set.finrank, h, finrank_top,
      finrank_euclideanSpace_fin] at this
    omega
  refine measure_mono_null ?_ h1
  intro y hy
  by_cases hy0 : y = 0
  · left; exact hy0
  · right
    have h2 : rad K y ∈ corners K := by
      by_contra h; exact hy ⟨hy0, B.rad_mem hy0, h⟩
    refine mem_biUnion h2 ?_
    have hg := B.gauge_pos hy0
    refine Submodule.mem_span_singleton.2 ⟨gauge K y, ?_⟩
    rw [rad, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]

theorem radial_null : radial K (frontier K \ corners K)ᶜ = 0 := by
  have h1 : (volume.restrict K) (rad K ⁻¹' (frontier K \ corners K)ᶜ) = 0 := by
    refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
    have h2 : ∀ᵐ y : Plane, rad K y ∈ frontier K \ corners K := B.ae_smooth.mono fun y h => h.2
    exact h2
  rw [radial, Measure.smul_apply, Measure.map_apply B.measurable_rad B.measurableSet_smooth.compl, h1,
    smul_zero]

/-- **Cone formula.** -/
theorem bdry_eq_radial : bdry K = radial K := by
  have hr := B.pos
  have hR := B.R_pos
  set C := 2 + (1 + 2 * R) * (2 / r) with hC
  have hCpos : 0 < C := by positivity
  have hnull : bdry K (frontier K \ corners K)ᶜ = 0 := by
    rw [bdry, withDensity_apply _ B.measurableSet_smooth.compl,
      Measure.restrict_restrict B.measurableSet_smooth.compl, compl_inter_self]
    simp
  have key : ∀ E, MeasurableSet E → ∀ ε, 0 < ε → ε * C ≤ 1 / 2 →
      bdry K E ≤ ENNReal.ofReal (1 + 2 * (ε * C)) ^ 4 * radial K E ∧
      radial K E ≤ ENNReal.ofReal (1 + 2 * (ε * C)) ^ 4 * bdry K E := by
    intro E hE ε hε hεC
    have hsub := compl_subset_compl.2 (subset_pieces B hε)
    exact ⟨measure_le_of_pieces (fun _ => B.measurableSet_piece _ _ _) (measure_mono_null hsub hnull)
        (fun i F hF hFp => (B.piece_compare hε.le hεC hF hFp).1) hE,
      measure_le_of_pieces (fun _ => B.measurableSet_piece _ _ _)
        (measure_mono_null hsub B.radial_null)
        (fun i F hF hFp => (B.piece_compare hε.le hεC hF hFp).2) hE⟩
  have hlim : ∀ a : ℝ≥0∞, Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + 2 * (ε * C)) ^ 4 * a) (𝓝[>] 0)
      (𝓝 a) := by
    intro a
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + 2 * (ε * C)) ^ 4) (𝓝[>] 0) (𝓝 1) := by
      have h2 : Continuous fun ε : ℝ => ENNReal.ofReal (1 + 2 * (ε * C)) ^ 4 :=
        (ENNReal.continuous_pow 4).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
      have := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := ENNReal.Tendsto.mul_const (b := a) h1 (Or.inl one_ne_zero)
    rwa [one_mul] at this
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε * C ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 / C by positivity)] with ε hε
    exact ⟨hε.1, ((lt_div_iff₀ hCpos).1 hε.2).le⟩
  refine Measure.ext fun E hE => le_antisymm ?_ ?_
  · exact ge_of_tendsto (hlim _) (hev.mono fun ε h => (key E hE ε h.1 h.2).1)
  · exact ge_of_tendsto (hlim _) (hev.mono fun ε h => (key E hE ε h.1 h.2).2)

end Between

end FixedWidths.Planar
