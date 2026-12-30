module
public import FixedWidths.Weak.Cone

/-!
# The chord measure as an area integral
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

/-- The Gauss map, set to zero at the corners and off the boundary. -/
noncomputable def nrm (K : Set Plane) : Plane → Plane :=
  (frontier K \ corners K).indicator (gaussMap K)

/-- The Riesz potential as a real number. -/
noncomputable def pot (q : ℝ) (K : Set Plane) (x : Plane) : ℝ := ∫ y in K, ‖x - y‖ ^ (q - 3)

/-- The density of the chord measure with respect to the area. -/
noncomputable def dens (p q : ℝ) (K : Set Plane) (y : Plane) : ℝ :=
  ⟪rad K y, nrm K (rad K y)⟫ ^ (-p) * (4 * pot q K (rad K y))

theorem measurable_potential (q : ℝ) (K : Set Plane) : Measurable (potential q K) := by
  unfold potential
  refine Measurable.lintegral_prod_right' (f := fun z : Plane × Plane =>
    ENNReal.ofReal (‖z.1 - z.2‖ ^ (q - 3))) ?_
  fun_prop

namespace Between
variable {r R : ℝ} {K : Set Plane} (B : Between r R K)
include B

theorem measurable_nrm : Measurable (nrm K) := by
  classical
  have h := B.continuousOn_gaussMap.measurable_piecewise (g := fun _ => (0 : Plane))
    continuousOn_const B.measurableSet_smooth
  convert h using 1
  exact (piecewise_eq_indicator).symm

theorem nrm_spec {x : Plane} (hx : x ∈ frontier K \ corners K) : IsOuterNormal K x (nrm K x) := by
  rw [nrm, indicator_of_mem hx]; exact B.gaussMap_normal hx.1 hx.2

theorem isCompact_diam {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ 2 * R := by
  have := norm_sub_le x y; linarith [B.norm_le hx, B.norm_le hy]

theorem kernel_le {q : ℝ} (hq : 3 ≤ q) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    ‖x - y‖ ^ (q - 3) ≤ (2 * R) ^ (q - 3) :=
  Real.rpow_le_rpow (norm_nonneg _) (B.isCompact_diam hx hy) (by linarith)

theorem integrableOn_kernel {q : ℝ} (hq : 3 ≤ q) {x : Plane} (hx : x ∈ K) :
    IntegrableOn (fun y => ‖x - y‖ ^ (q - 3)) K := by
  refine Measure.integrableOn_of_bounded (M := (2 * R) ^ (q - 3)) B.isCompact.measure_lt_top.ne
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem B.closed.measurableSet] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact B.kernel_le hq hx hy

theorem potential_eq_ofReal {q : ℝ} (hq : 3 ≤ q) {x : Plane} (hx : x ∈ K) :
    potential q K x = ENNReal.ofReal (pot q K x) := by
  rw [pot, ofReal_integral_eq_lintegral_ofReal (B.integrableOn_kernel hq hx)
    (Eventually.of_forall fun y => by positivity)]
  rfl

omit B in
theorem pot_nonneg (q : ℝ) (K : Set Plane) (x : Plane) : 0 ≤ pot q K x :=
  integral_nonneg fun y => by positivity

theorem pot_le {q : ℝ} (hq : 3 ≤ q) {x : Plane} (hx : x ∈ K) :
    pot q K x ≤ (2 * R) ^ (q - 3) * volume.real (closedBall (0 : Plane) R) := by
  have hR := B.R_pos
  have h1 : pot q K x ≤ ∫ y in K, (2 * R) ^ (q - 3) := by
    refine setIntegral_mono_on (B.integrableOn_kernel hq hx)
      (integrableOn_const B.isCompact.measure_lt_top.ne) B.closed.measurableSet fun y hy =>
      B.kernel_le hq hx hy
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  refine h1.trans ?_
  have : volume.real K ≤ volume.real (closedBall (0 : Plane) R) :=
    measureReal_mono B.upper (isCompact_closedBall _ _).measure_lt_top.ne
  gcongr

theorem lintegral_chordMeasure (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {φ : Plane → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ u ∂chordMeasure p q K =
      ∫⁻ y in K, φ (nrm K (rad K y)) * ENNReal.ofReal (dens p q K y) := by
  have hae : ∀ᵐ x ∂(μH[1].restrict (frontier K)), x ∈ frontier K \ corners K := by
    have h1 : ∀ᵐ x ∂(μH[1] : Measure Plane), x ∉ corners K := measure_eq_zero_iff_ae_notMem.1
      B.corners_null
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, ae_restrict_of_ae h1] with x h2 h3
    exact ⟨h2, h3⟩
  have hsw : Measurable fun x => ENNReal.ofReal (⟪x, nrm K x⟫ ^ (-p)) * (2 * potential q K x) := by
    have := B.measurable_nrm
    have := measurable_potential q K
    fun_prop
  have hnm := B.measurable_nrm
  have hrm := B.measurable_rad
  -- replace the Gauss map by its measurable version
  have e1 : (μH[1].restrict (frontier K)).withDensity (fun x =>
      ENNReal.ofReal (⟪x, gaussMap K x⟫ ^ (1 - p)) * (2 * potential q K x)) =
      (bdry K).withDensity fun x => ENNReal.ofReal (⟪x, nrm K x⟫ ^ (-p)) * (2 * potential q K x) := by
    have e2 : bdry K = (μH[1].restrict (frontier K)).withDensity fun x =>
        ENNReal.ofReal ⟪x, nrm K x⟫ := by
      rw [bdry, ← restrict_eq_self_of_ae_mem hae, Measure.restrict_restrict B.measurableSet_smooth,
        inter_eq_left.2 diff_subset]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem B.measurableSet_smooth] with x hx
      rw [nrm, indicator_of_mem hx]
    rw [e2, ← withDensity_mul _ (by fun_prop) hsw]
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with x hx
    have h0 : 0 < ⟪x, nrm K x⟫ := B.pos.trans_le (B.r_le_inner (B.nrm_spec hx))
    have h2 : gaussMap K x = nrm K x := by rw [nrm, indicator_of_mem hx]
    rw [Pi.mul_apply, h2, ← mul_assoc (ENNReal.ofReal ⟪x, nrm K x⟫), ← ENNReal.ofReal_mul h0.le, sub_eq_add_neg,
      Real.rpow_add h0, Real.rpow_one]
  have hae' : ∀ᵐ x ∂((bdry K).withDensity fun x => ENNReal.ofReal (⟪x, nrm K x⟫ ^ (-p)) *
      (2 * potential q K x)), gaussMap K x = nrm K x := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem B.measurableSet_smooth] with x hx
    rw [nrm, indicator_of_mem hx]
  have hc : Measurable fun x => φ (nrm K x) := hφ.comp hnm
  rw [chordMeasure, e1, Measure.map_congr hae', lintegral_map hφ hnm,
    lintegral_withDensity_eq_lintegral_mul _ hsw hc, B.bdry_eq_radial, radial,
    lintegral_smul_measure, lintegral_map (by fun_prop) hrm, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae B.ae_smooth] with y hy
  have hs : 0 ≤ ⟪rad K y, nrm K (rad K y)⟫ := B.pos.le.trans (B.r_le_inner (B.nrm_spec hy.2))
  have hm : rad K y ∈ K := B.frontier_subset hy.2.1
  simp only [Pi.mul_apply, dens]
  rw [B.potential_eq_ofReal hq hm, ENNReal.ofReal_mul (Real.rpow_nonneg hs _),
    ENNReal.ofReal_mul (by norm_num)]
  have : ENNReal.ofReal 4 = 2 * 2 := by norm_num
  rw [this]
  ring

theorem measurable_dens (p : ℝ) {q : ℝ} (hq : 3 ≤ q) : Measurable (dens p q K) := by
  have h1 := B.measurable_nrm
  have h2 := B.measurable_rad
  have h3 : Measurable (pot q K) := by
    have : pot q K = fun x => (potential q K x).toReal := by
      ext x
      rw [pot, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity)
        (Measurable.aestronglyMeasurable (by fun_prop))]
      rfl
    rw [this]
    exact (measurable_potential q K).ennreal_toReal
  unfold dens
  fun_prop

/-- A bound of the density which depends only on the two radii. -/
noncomputable def _root_.FixedWidths.Planar.densBound (p q r R : ℝ) : ℝ :=
  (r ^ (-p) + R ^ (-p)) * (4 * ((2 * R) ^ (q - 3) * volume.real (closedBall (0 : Plane) R)))

theorem dens_bound (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {y : Plane} (hy : rad K y ∈ frontier K \ corners K) :
    0 ≤ dens p q K y ∧ dens p q K y ≤ densBound p q r R := by
  have h1 := B.r_le_inner (B.nrm_spec hy)
  have h2 := B.inner_le (B.frontier_subset hy.1) (B.nrm_spec hy)
  have hr := B.pos
  have hR := B.R_pos
  set s := ⟪rad K y, nrm K (rad K y)⟫ with hs
  have hs0 : 0 < s := hr.trans_le h1
  have h3 : s ^ (-p) ≤ r ^ (-p) + R ^ (-p) := by
    rcases le_total 0 p with hp | hp
    · have := Real.rpow_le_rpow_of_nonpos hr h1 (neg_nonpos.2 hp)
      linarith [Real.rpow_nonneg hR.le (-p)]
    · have := Real.rpow_le_rpow hs0.le h2 (neg_nonneg.2 hp)
      linarith [Real.rpow_nonneg hr.le (-p)]
  have h4 := B.pot_le hq (B.frontier_subset hy.1)
  have h5 := pot_nonneg q K (rad K y)
  refine ⟨by unfold dens; positivity, ?_⟩
  unfold dens densBound
  gcongr

theorem isFiniteMeasure_chordMeasure (p : ℝ) {q : ℝ} (hq : 3 ≤ q) :
    IsFiniteMeasure (chordMeasure p q K) := by
  refine ⟨?_⟩
  have h := B.lintegral_chordMeasure p hq (φ := fun _ => 1) measurable_const
  simp only [lintegral_one, one_mul] at h
  rw [h]
  calc _ ≤ ∫⁻ y in K, ENNReal.ofReal (densBound p q r R) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae B.ae_smooth] with y hy
        exact ENNReal.ofReal_le_ofReal (B.dens_bound p hq hy.2).2
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top B.isCompact.measure_lt_top

/-- Integrals against the chord measure as area integrals. -/
theorem integral_chordMeasure (p : ℝ) {q : ℝ} (hq : 3 ≤ q) {φ : Plane → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ u, |φ u| ≤ C) :
    ∫ u, φ u ∂chordMeasure p q K = ∫ y in K, φ (nrm K (rad K y)) * dens p q K y := by
  haveI := B.isFiniteMeasure_chordMeasure p hq
  have hd := B.measurable_dens p hq
  have hm : Measurable fun y => nrm K (rad K y) := B.measurable_nrm.comp B.measurable_rad
  have e : chordMeasure p q K = ((volume.restrict K).withDensity fun y =>
      ENNReal.ofReal (dens p q K y)).map (fun y => nrm K (rad K y)) := by
    refine Measure.ext fun E hE => ?_
    have h := B.lintegral_chordMeasure p hq (φ := E.indicator 1) (measurable_one.indicator hE)
    rw [lintegral_indicator_one hE] at h
    rw [h, Measure.map_apply hm hE,
      ← lintegral_indicator_one (hm hE),
      lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal
        (measurable_one.indicator (hm hE))]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, mul_comm]; rfl
  rw [e, integral_map hm.aemeasurable
    hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae B.ae_smooth] with y hy
  rw [ENNReal.toReal_ofReal (B.dens_bound p hq hy.2).1, smul_eq_mul, mul_comm]

end Between

end FixedWidths.Planar
