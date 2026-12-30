module
public import FixedWidths.Weak.WeakCont
public import FixedWidths.Cone
public import FixedWidths.SelfAdj

/-!
# The chord measure as a finite Borel measure

The set function `chordMeasure q K` is a fixed multiple of the Borel measure `Planar.chordMeasure 1 q K`,
for which weak continuity is available. Equality on Borel sets therefore gives equality of the integrals
of continuous functions.
-/
@[expose] public section
open Real MeasureTheory Measure Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace FixedWidths

/-- The normalising scalar of the one-dimensional Euclidean Hausdorff measure. -/
noncomputable def lamH : ℝ≥0 :=
  addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 1))) μH[(1:ℕ)]

lemma lamH_pos : 0 < lamH :=
  pos_iff_ne_zero.2 (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 1)

lemma euclid_eq : (euclideanHausdorffMeasure 1 : Measure Plane) = lamH • μH[1] := by
  have h : (μH[((1:ℕ):ℝ)] : Measure Plane) = μH[1] := by rw [Nat.cast_one]
  rw [euclideanHausdorffMeasure_def, ← h, lamH]

/-- The constant between the two normalisations. -/
noncomputable def cH (q : ℝ) : ℝ := q * (q - 1) / π * (lamH / 2)

lemma cH_pos {q : ℝ} (hq : 3 ≤ q) : 0 < cH q := by
  have h1 : 0 < q * (q - 1) := mul_pos (by linarith) (by linarith)
  have h2 : (0:ℝ) < lamH := lamH_pos
  unfold cH; positivity

variable {K L : Set Plane} {r R q : ℝ}

lemma pot_eq_toReal (x : Plane) : potential q K x = (Planar.potential q K x).toReal := by
  unfold potential Planar.potential
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity)
    (Measurable.aestronglyMeasurable (by fun_prop))

theorem chord_eq (B : Planar.Between r R K) (hq : 3 ≤ q) {η : Set Plane} (hη : MeasurableSet η) :
    chordMeasure q K η = cH q * (Planar.chordMeasure 1 q K).real η := by
  have hnm := B.measurable_nrm
  have hpm := Planar.measurable_potential q K
  have hc : ∀ᵐ x ∂(μH[1] : Measure Plane), x ∉ Planar.corners K :=
    measure_eq_zero_iff_ae_notMem.1 B.corners_null
  have hset : (normalPreimage K η : Set Plane) =ᵐ[μH[1]]
      (Planar.nrm K ⁻¹' η ∩ frontier K : Set Plane) := by
    filter_upwards [hc] with x hx
    constructor
    · rintro ⟨hxK, v, hv, hv1, hmax⟩
      have hn : Planar.IsOuterNormal K x v := ⟨hv1, fun y hy => by
        rw [real_inner_comm, real_inner_comm v x]; exact hmax y hy⟩
      have hf : x ∈ frontier K := Planar.Between.mem_frontier_of_normal hxK hn
      refine ⟨?_, hf⟩
      have hu : ∃! u, Planar.IsOuterNormal K x u := by
        by_contra h; exact hx ⟨hf, h⟩
      have : Planar.nrm K x = v := by
        rw [Planar.nrm, indicator_of_mem (show x ∈ frontier K \ Planar.corners K from ⟨hf, hx⟩), Planar.Between.gaussMap_eq hu hn]
      show Planar.nrm K x ∈ η
      rwa [this]
    · rintro ⟨h1, hf⟩
      have hn := B.nrm_spec ⟨hf, hx⟩
      exact ⟨B.frontier_subset hf, _, h1, hn.1, fun y hy => by
        rw [real_inner_comm, real_inner_comm x]; exact hn.2 y hy⟩
  have hae : ∀ᵐ x ∂(μH[1].restrict (frontier K)), Planar.gaussMap K x = Planar.nrm K x := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet, ae_restrict_of_ae hc] with x h2 h3
    rw [Planar.nrm, indicator_of_mem (show x ∈ frontier K \ Planar.corners K from ⟨h2, h3⟩)]
  have e1 : (Planar.chordMeasure 1 q K) η =
      2 * ∫⁻ x in normalPreimage K η, Planar.potential q K x ∂μH[1] := by
    rw [Planar.chordMeasure, Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le hae),
      Measure.map_apply hnm hη, withDensity_apply _ (hnm hη),
      Measure.restrict_restrict (hnm hη), setLIntegral_congr hset, ← lintegral_const_mul _ hpm]
    refine lintegral_congr fun x => ?_
    simp
  have hfin := B.isFiniteMeasure_chordMeasure 1 hq
  have hne : ∫⁻ x in normalPreimage K η, Planar.potential q K x ∂μH[1] ≠ ⊤ := by
    intro h
    have := measure_ne_top (Planar.chordMeasure 1 q K) η
    rw [e1, h] at this
    exact this (by simp)
  have e2 : ∫ x in normalPreimage K η, potential q K x ∂μH[1] =
      (∫⁻ x in normalPreimage K η, Planar.potential q K x ∂μH[1]).toReal := by
    simp_rw [pot_eq_toReal]
    exact integral_toReal hpm.aemeasurable (ae_lt_top hpm hne)
  rw [chordMeasure, euclid_eq, Measure.restrict_smul, integral_smul_nnreal_measure, e2, Measure.real, e1,
    ENNReal.toReal_mul, cH, NNReal.smul_def, smul_eq_mul]
  simp only [ENNReal.toReal_ofNat]
  ring

/-- Equal chord measures integrate continuous functions equally. -/
theorem SameChord.measure_eq (h : SameChord q K L) (hq : 3 ≤ q) {r' R' : ℝ} (B : Planar.Between r R K)
    (B' : Planar.Between r' R' L) : Planar.chordMeasure 1 q K = Planar.chordMeasure 1 q L := by
  haveI := B.isFiniteMeasure_chordMeasure 1 hq
  haveI := B'.isFiniteMeasure_chordMeasure 1 hq
  refine Measure.ext fun η hη => ?_
  have h1 := h η hη
  rw [chord_eq B hq hη, chord_eq B' hq hη] at h1
  exact (measureReal_eq_measureReal_iff).1 (mul_left_cancel₀ (cH_pos hq).ne' h1)

/-- The integral of a continuous function for a smooth body. -/
theorem integral_smooth {h h1 h2 : ℝ → ℝ} (H : IsSmoothSupp h h1 h2) (hq : 3 ≤ q)
    (B : Planar.Between r R (wulff h)) {φ : Plane → ℝ} (hφ : Continuous φ)
    (hV : Continuous fun θ => potential q (wulff h) (bdry h h1 θ)) :
    cH q * ∫ u, φ u ∂Planar.chordMeasure 1 q (wulff h) = q * (q - 1) / π * ∫ θ in (0:ℝ)..2 * π,
      φ (dir θ) * ((h θ + h2 θ) * potential q (wulff h) (bdry h h1 θ)) := by
  haveI := B.isFiniteMeasure_chordMeasure 1 hq
  set g : ℝ → ℝ := fun θ => (h θ + h2 θ) * potential q (wulff h) (bdry h h1 θ) with hg
  have hgc : Continuous g := (H.cont0.add H.cont2).mul hV
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => mul_nonneg (H.curv θ).le
    (integral_nonneg fun y => by positivity)
  have hcq : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  have hdm : Measurable dir := continuous_dir.measurable
  set c : ℝ≥0∞ := ENNReal.ofReal (lamH / 2) with hc
  have hl : (0:ℝ) < lamH / 2 := by have : (0:ℝ) < lamH := lamH_pos; linarith
  have e : c • Planar.chordMeasure 1 q (wulff h) = ((volume.restrict (Ico 0 (2 * π))).withDensity
      fun θ => ENNReal.ofReal (g θ)).map dir := by
    refine Measure.ext fun η hη => ?_
    have e1 := chord_eq B hq hη
    rw [H.chordMeasure_eq q hη, cH, mul_assoc] at e1
    have e2 := mul_left_cancel₀ hcq.ne' e1
    rw [Measure.map_apply hdm hη, withDensity_apply _ (hdm hη), Measure.restrict_restrict (hdm hη),
      inter_comm, ← ofReal_integral_eq_lintegral_ofReal ((hgc.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set
        (inter_subset_left.trans Ico_subset_Icc_self)) (Eventually.of_forall hg0), e2,
      ENNReal.ofReal_mul hl.le, Measure.smul_apply, smul_eq_mul, ofReal_measureReal]
  have e3 : ∫ u, φ u ∂(c • Planar.chordMeasure 1 q (wulff h)) = ∫ θ in (0:ℝ)..2 * π, φ (dir θ) * g θ := by
    rw [e, integral_map hdm.aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hgc.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le two_pi_pos.le, integral_Ico_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [ENNReal.toReal_ofReal (hg0 θ), smul_eq_mul]
    ring
  rw [← e3, integral_smul_measure, hc, ENNReal.toReal_ofReal hl.le, cH, smul_eq_mul]
  ring

/-- Every continuous periodic function of the angle comes from a bounded continuous function on the plane. -/
theorem exists_plane_ext {v : ℝ → ℝ} (hv : Continuous v) (hp : Function.Periodic v (2 * π)) :
    ∃ φ : Plane → ℝ, Continuous φ ∧ (∃ C, ∀ u, |φ u| ≤ C) ∧ ∀ θ, φ (dir θ) = v θ := by
  haveI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let e : AddCircle (2 * π) → Plane := dir_periodic.lift
  have hec : Continuous e := continuous_quot_lift _ continuous_dir
  have hinj : Function.Injective e := by
    intro x y
    induction x using QuotientAddGroup.induction_on with
    | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
    intro h
    have h' : dir a = dir b := h
    have h0 : cos a = cos b := by simpa [dir] using congrFun (congrArg WithLp.ofLp h') 0
    have h1 : sin a = sin b := by simpa [dir] using congrFun (congrArg WithLp.ofLp h') 1
    exact Real.Angle.cos_sin_inj h0 h1
  let f : BoundedContinuousFunction (AddCircle (2 * π)) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨hp.lift, continuous_quot_lift _ hv⟩
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding f
    (hec.isClosedEmbedding hinj)
  refine ⟨g, g.continuous, ⟨‖g‖, fun u => g.norm_coe_le_norm u⟩, fun θ => ?_⟩
  exact congrFun hg (θ : AddCircle (2 * π))

end FixedWidths
