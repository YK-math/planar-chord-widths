module

public import FixedWidths.Arc

@[expose] public section

/-!
# The potential as an integral over the boundary

For a boundary point `x` of a smooth body, `(q - 1) ∫_K |x - y|^(q-3) dy` is the integral of
`|X(α) - x|^(q-3) ⟨dir α, X(α) - x⟩ ρ(α)` over the normal angles `α`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

/-- The plane as `ℝ × ℝ`. -/
noncomputable def planeEquiv : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma planeEquiv_measurePreserving : MeasurePreserving planeEquiv :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

@[simp] lemma planeEquiv_zero (p : ℝ × ℝ) : planeEquiv p 0 = p.1 := rfl
@[simp] lemma planeEquiv_one (p : ℝ × ℝ) : planeEquiv p 1 = p.2 := rfl

namespace IsSmoothSupp

variable {h h1 h2 : ℝ → ℝ} (H : IsSmoothSupp h h1 h2)

/-- The cone map from the boundary point with normal angle `θ`. -/
noncomputable def coneMap (h h1 : ℝ → ℝ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (bdry h h1 θ 0 + p.1 * (bdry h h1 p.2 0 - bdry h h1 θ 0),
    bdry h h1 θ 1 + p.1 * (bdry h h1 p.2 1 - bdry h h1 θ 1))

lemma planeEquiv_coneMap (θ : ℝ) (p : ℝ × ℝ) : planeEquiv (coneMap h h1 θ p) =
    bdry h h1 θ + p.1 • (bdry h h1 p.2 - bdry h h1 θ) := by
  apply plane_ext <;> simp [coneMap]

include H

lemma hasDerivAt_bdry_zero (α : ℝ) :
    HasDerivAt (fun α => bdry h h1 α 0) (-((h α + h2 α) * sin α)) α := by
  have := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    (x := bdry h h1 α)).comp_hasDerivAt α (H.hasDerivAt_bdry α)
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_bdry_one (α : ℝ) :
    HasDerivAt (fun α => bdry h h1 α 1) ((h α + h2 α) * cos α) α := by
  have := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    (x := bdry h h1 α)).comp_hasDerivAt α (H.hasDerivAt_bdry α)
  refine this.congr_deriv ?_
  simp

lemma hasFDerivAt_coneMap (θ : ℝ) (p : ℝ × ℝ) : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
    HasFDerivAt (coneMap h h1 θ) L p ∧
    L.det = p.1 * ((h p.2 + h2 p.2) * ⟪dir p.2, bdry h h1 p.2 - bdry h h1 θ⟫) := by
  refine ⟨(Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![bdry h h1 p.2 0 - bdry h h1 θ 0, p.1 * (-((h p.2 + h2 p.2) * sin p.2));
      bdry h h1 p.2 1 - bdry h h1 θ 1, p.1 * ((h p.2 + h2 p.2) * cos p.2)]).toContinuousLinearMap,
    ?_, ?_⟩
  · rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    have a := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_mul
      (((H.hasDerivAt_bdry_zero p.2).comp_hasFDerivAt p hasFDerivAt_snd).sub_const
        (bdry h h1 θ 0))).const_add (bdry h h1 θ 0)
    have b := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fun_mul
      (((H.hasDerivAt_bdry_one p.2).comp_hasFDerivAt p hasFDerivAt_snd).sub_const
        (bdry h h1 θ 1))).const_add (bdry h h1 θ 1)
    refine (a.prodMk b).congr_fderiv ?_
    ext <;> simp
  · rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
      inner_dir]
    simp; ring

lemma inner_diff_pos {θ α : ℝ} (hα : α ∈ Ioo θ (θ + 2 * π)) :
    0 < ⟪dir α, bdry h h1 α - bdry h h1 θ⟫ := by
  rw [inner_sub_right, inner_dir_bdry_self, sub_pos]
  rcases le_or_gt (α - θ) π with h3 | h3
  · exact H.inner_bdry_lt (by linarith) (by linarith [hα.1, pi_pos]) hα.1.ne
  · have := H.inner_bdry_lt (φ := α) (θ := θ + 2 * π) (by linarith [hα.2, pi_pos]) (by linarith)
      hα.2.ne'
    rwa [H.bdry_periodic θ] at this

/-- Three points of the boundary are never collinear. -/
lemma not_between {α α' : ℝ} {x : Plane} {t : ℝ} (h0 : 0 ≤ t) (h1' : t < 1)
    (hlt : ⟪dir α, x⟫ < h α)
    (e : bdry h h1 α = x + t • (bdry h h1 α' - x)) : False := by
  have a := inner_dir_bdry_self (h := h) (h1 := h1) α
  have b := H.inner_bdry_le α α'
  rw [e, inner_add_right, inner_smul_right, inner_sub_right] at a
  nlinarith

lemma injOn_coneMap (θ : ℝ) :
    InjOn (coneMap h h1 θ) (Ioo 0 1 ×ˢ Ioo θ (θ + 2 * π)) := by
  rintro ⟨s, α⟩ ⟨hs, hα⟩ ⟨s', α'⟩ ⟨hs', hα'⟩ e
  have e1 := congrArg planeEquiv e
  rw [planeEquiv_coneMap, planeEquiv_coneMap] at e1
  simp only at e1 hs hα hs' hα'
  have e2 : s • (bdry h h1 α - bdry h h1 θ) = s' • (bdry h h1 α' - bdry h h1 θ) :=
    add_left_cancel e1
  have key : ∀ {s s' α α' : ℝ}, 0 < s' → s' < s → α ∈ Ioo θ (θ + 2 * π) →
      s • (bdry h h1 α - bdry h h1 θ) = s' • (bdry h h1 α' - bdry h h1 θ) → False := by
    intro s s' α α' hs' hlt hα e2
    have hs : 0 < s := hs'.trans hlt
    refine H.not_between (x := bdry h h1 θ) (α := α) (α' := α') (t := s' / s) (by positivity)
      ((div_lt_one hs).mpr hlt) ?_ ?_
    · have := H.inner_diff_pos hα
      rw [inner_sub_right, inner_dir_bdry_self] at this; linarith
    · rw [div_eq_inv_mul, mul_smul, ← e2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        add_sub_cancel]
  rcases lt_trichotomy s s' with hl | hl | hl
  · exact (key hs.1 hl hα' e2.symm).elim
  · subst hl
    have e3 := smul_right_injective _ hs.1.ne' e2
    have := H.injOn_bdry θ ⟨hα.1.le, hα.2⟩ ⟨hα'.1.le, hα'.2⟩ (sub_left_injective e3)
    rw [this]
  · exact (key hs'.1 hl hα e2).elim

lemma coneMap_mem {θ : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo θ (θ + 2 * π)) :
    planeEquiv (coneMap h h1 θ p) ∈ wulff h := by
  rw [planeEquiv_coneMap]
  exact H.isBody_wulff.convex.add_smul_sub_mem (H.bdry_mem θ) (H.bdry_mem p.2)
    ⟨hp.1.1.le, hp.1.2.le⟩

omit H in
lemma bdry_not_interior (θ : ℝ) : bdry h h1 θ ∉ interior (wulff h) := by
  intro hi
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hm : bdry h h1 θ + (ε / 2) • dir θ ∈ wulff h := hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_dir, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; linarith)
  have := hm θ
  rw [inner_add_right, inner_dir_bdry_self, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_dir] at this
  linarith

lemma interior_subset_cone (θ : ℝ) :
    planeEquiv ⁻¹' interior (wulff h) ⊆
      coneMap h h1 θ '' (Ioo 0 1 ×ˢ Ioo θ (θ + 2 * π)) := by
  intro p hp
  set y := planeEquiv p with hy
  set x := bdry h h1 θ with hx
  have hyx : y ≠ x := fun e => bdry_not_interior θ (by rw [← hx, ← e]; exact hp)
  let g : ℝ → Plane := fun t => x + t • (y - x)
  have hg : Continuous g := by fun_prop
  have hK := H.isBody_wulff
  let A : Set ℝ := {t | 1 ≤ t ∧ g t ∈ wulff h}
  have hA1 : (1:ℝ) ∈ A := ⟨le_rfl, by simpa [g] using interior_subset hp⟩
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  have hAb : BddAbove A := by
    refine ⟨(R + R) / ‖y - x‖, fun t ht => ?_⟩
    rw [le_div_iff₀ hn]
    have h3 := norm_sub_le (g t) x
    have h4 : g t - x = t • (y - x) := by simp [g]
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])] at h3
    linarith [hR _ ht.2, hR _ (H.bdry_mem θ)]
  have hAc : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter (hK.compact.isClosed.preimage hg)
  have hT := hAc.csSup_mem ⟨1, hA1⟩ hAb
  set T := sSup A with hTdef
  have hTn : g T ∉ interior (wulff h) := by
    intro hi
    have : ∀ᶠ t in nhds T, g t ∈ interior (wulff h) :=
      hg.continuousAt.eventually (isOpen_interior.mem_nhds hi)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp this
    have h5 : T + ε / 2 ∈ A := ⟨by linarith [hT.1], interior_subset (hb (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith))⟩
    linarith [le_csSup hAb h5]
  have hT1 : 1 < T := lt_of_le_of_ne hT.1 fun e => hTn (by rw [← e]; simpa [g] using hp)
  obtain ⟨α₀, hα₀⟩ := H.exists_bdry_of_mem_frontier hT.2 hTn
  obtain ⟨α, hα, e⟩ := H.bdry_periodic.exists_mem_Ico two_pi_pos α₀ θ
  rw [e] at hα₀
  have hne : α ≠ θ := by
    intro e'
    rw [e'] at hα₀
    have : T • (y - x) = 0 := add_eq_left.mp (show x + T • (y - x) = x from hα₀)
    rcases smul_eq_zero.mp this with h6 | h6
    · linarith
    · exact hyx (sub_eq_zero.mp h6)
  refine ⟨(T⁻¹, α), ⟨⟨by positivity, inv_lt_one_of_one_lt₀ hT1⟩,
    lt_of_le_of_ne hα.1 hne.symm, hα.2⟩, ?_⟩
  apply planeEquiv.injective
  rw [planeEquiv_coneMap]
  simp only
  rw [← hα₀, ← hx, ← hy]
  have : g T - x = T • (y - x) := by simp [g]
  rw [this, smul_smul, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]

theorem potential_eq {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    potential q (wulff h) (bdry h h1 θ) = 1 / (q - 1) *
      ∫ α in θ..θ + 2 * π, ‖bdry h h1 α - bdry h h1 θ‖ ^ (q - 3) *
        ((h α + h2 α) * ⟪dir α, bdry h h1 α - bdry h h1 θ⟫) := by
  set x := bdry h h1 θ with hx
  set Ω : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo θ (θ + 2 * π) with hΩ
  have hΩm : MeasurableSet Ω := measurableSet_Ioo.prod measurableSet_Ioo
  have hK := H.isBody_wulff
  have s1 : potential q (wulff h) x =
      ∫ p in planeEquiv ⁻¹' wulff h, ‖x - planeEquiv p‖ ^ (q - 3) :=
    (planeEquiv_measurePreserving.setIntegral_preimage_emb planeEquiv.measurableEmbedding
      (fun y => ‖x - y‖ ^ (q - 3)) (wulff h)).symm
  have hae : (planeEquiv ⁻¹' wulff h : Set (ℝ × ℝ)) =ᵐ[volume] coneMap h h1 θ '' Ω := by
    have hsub : coneMap h h1 θ '' Ω ⊆ planeEquiv ⁻¹' wulff h := by
      rintro _ ⟨p, hp, rfl⟩; exact H.coneMap_mem hp
    refine (ae_eq_of_subset_of_measure_ge hsub ?_ ?_ ?_).symm
    · have h0 : volume (planeEquiv ⁻¹' frontier (wulff h)) = 0 := by
        rw [planeEquiv_measurePreserving.measure_preimage_equiv]
        exact hK.convex.addHaar_frontier volume
      calc volume (planeEquiv ⁻¹' wulff h)
          ≤ volume (planeEquiv ⁻¹' interior (wulff h) ∪ planeEquiv ⁻¹' frontier (wulff h)) := by
            refine measure_mono fun p hp => ?_
            by_cases hi : planeEquiv p ∈ interior (wulff h)
            · exact Or.inl hi
            · exact Or.inr ⟨subset_closure hp, hi⟩
        _ ≤ volume (planeEquiv ⁻¹' interior (wulff h)) + 0 := by
            rw [← h0]; exact measure_union_le _ _
        _ ≤ _ := by rw [add_zero]; exact measure_mono (H.interior_subset_cone θ)
    · refine (hΩm.image_of_continuousOn_injOn (fun p _ => ?_) (H.injOn_coneMap θ)).nullMeasurableSet
      obtain ⟨L, hL, -⟩ := H.hasFDerivAt_coneMap θ p
      exact hL.continuousAt.continuousWithinAt
    · rw [planeEquiv_measurePreserving.measure_preimage_equiv]
      exact hK.compact.measure_lt_top.ne
  choose L hL hdet using H.hasFDerivAt_coneMap θ
  rw [s1, setIntegral_congr_set hae,
    integral_image_eq_integral_abs_det_fderiv_smul volume hΩm
      (fun p _ => (hL p).hasFDerivWithinAt) (H.injOn_coneMap θ)]
  have s2 : ∀ p ∈ Ω, |(L p).det| • ‖x - planeEquiv (coneMap h h1 θ p)‖ ^ (q - 3) =
      p.1 ^ (q - 2) * (‖bdry h h1 p.2 - x‖ ^ (q - 3) *
        ((h p.2 + h2 p.2) * ⟪dir p.2, bdry h h1 p.2 - x⟫)) := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1.1
    have h3 := H.inner_diff_pos hp.2
    have h4 := H.curv p.2
    rw [hdet, abs_of_pos (by positivity), planeEquiv_coneMap, ← hx, sub_add_cancel_left, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos hp0, mul_rpow hp0.le (norm_nonneg _), smul_eq_mul,
      show q - 2 = (q - 3) + 1 by ring, rpow_add_one hp0.ne']
    ring
  rw [setIntegral_congr_fun hΩm s2, hΩ, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun s : ℝ => s ^ (q - 2)) (fun α => ‖bdry h h1 α - x‖ ^ (q - 3) *
        ((h α + h2 α) * ⟪dir α, bdry h h1 α - x⟫))]
  congr 1
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    rw [one_rpow, zero_rpow (by linarith), sub_zero]; congr 1; ring
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]

/-- The chord measure of a smooth body in the normal angle. -/
theorem chordMeasure_eq (q : ℝ) {η : Set Plane} (hη : MeasurableSet η) :
    chordMeasure q (wulff h) η = q * (q - 1) / π * ∫ θ in Ico 0 (2 * π) ∩ dir ⁻¹' η,
      (h θ + h2 θ) * potential q (wulff h) (bdry h h1 θ) := by
  unfold chordMeasure
  rw [H.normalPreimage_eq, integral_arc H.hasDerivAt_bdry
    (((H.cont0.add H.cont2).smul continuous_tan))
    (fun t => smul_ne_zero (H.curv t).ne' (norm_ne_zero_iff.mp (by rw [norm_tan]; simp)))
    (measurableSet_Ico.inter (continuous_dir.measurable hη))
    ((by simpa using H.injOn_bdry 0 : InjOn (bdry h h1) (Ico 0 (2 * π))).mono inter_subset_left)]
  congr 2
  ext θ
  rw [norm_smul, norm_tan, mul_one, Real.norm_eq_abs, abs_of_pos (H.curv θ)]

end IsSmoothSupp

/-- Two smooth bodies with the same density have the same chord measure. -/
theorem sameChord_of_density {h h1 h2 g g1 g2 : ℝ → ℝ} (H : IsSmoothSupp h h1 h2)
    (G : IsSmoothSupp g g1 g2) {q : ℝ}
    (e : ∀ θ, (h θ + h2 θ) * potential q (wulff h) (bdry h h1 θ) =
      (g θ + g2 θ) * potential q (wulff g) (bdry g g1 θ)) :
    SameChord q (wulff h) (wulff g) := fun η hη => by
  rw [H.chordMeasure_eq q hη, G.chordMeasure_eq q hη]; simp only [e]

end FixedWidths
