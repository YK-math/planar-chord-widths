module
public import FixedWidths.BLGeom

/-!
# Homogeneity of the chord measure and the size of its total mass
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal

namespace FixedWidths
open Jet

lemma normalPreimage_smul {c : ℝ} (hc : 0 < c) (K η : Set Plane) :
    (fun x : Plane => c • x) ⁻¹' normalPreimage (c • K) η = normalPreimage K η := by
  ext x
  simp only [mem_preimage, normalPreimage, mem_setOf_eq, smul_mem_smul_set_iff₀ hc.ne']
  refine and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h y hy
    have := h (c • y) (smul_mem_smul_set hy)
    rw [inner_smul_right, inner_smul_right] at this
    exact le_of_mul_le_mul_left this hc
  · rintro h _ ⟨y, hy, rfl⟩
    simp only [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (h y hy) hc.le

lemma potential_smul {c : ℝ} (hc : 0 < c) (q : ℝ) (K : Set Plane) (x : Plane) :
    potential q (c • K) (c • x) = c ^ (q - 3) * c ^ 2 * potential q K x := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure Plane) (fun y => ‖c • x - y‖ ^ (q - 3)) K hc
  have e : ∀ y : Plane, ‖c • x - c • y‖ ^ (q - 3) = c ^ (q - 3) * ‖x - y‖ ^ (q - 3) := fun y => by
    rw [← smul_sub, norm_smul, norm_eq_abs, abs_of_pos hc, mul_rpow hc.le (norm_nonneg _)]
  simp only [e, integral_const_mul] at h
  rw [show Module.finrank ℝ Plane = 2 by simp, smul_eq_mul] at h
  unfold potential
  have c2 : c ^ 2 ≠ 0 := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ c2] at h
  rw [← h]; ring

/-- The chord measure is homogeneous of degree `q`. -/
theorem chordMeasure_smul {c : ℝ} (hc : 0 < c) (q : ℝ) (K η : Set Plane) :
    chordMeasure q (c • K) η = c ^ q * chordMeasure q K η := by
  set g : Plane ≃ᵐ Plane := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv with hg
  have ge : (g : Plane → Plane) = fun x => c • x := rfl
  set m : Measure Plane := Measure.euclideanHausdorffMeasure 1 with hm
  have h1 : m = ENNReal.ofReal c • m.map g := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.smul_apply, g.map_apply, ge, preimage_smul₀ hc.ne', hm,
      Measure.euclideanHausdorffMeasure_smul₀ _ (inv_ne_zero hc.ne'), smul_eq_mul, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
    have : ENNReal.ofReal c * ((‖c⁻¹‖₊ ^ 1 : ℝ≥0) : ENNReal) = 1 := by
      have h : ((‖c⁻¹‖₊ ^ 1 : ℝ≥0) : ENNReal) = ENNReal.ofReal c⁻¹ := by
        rw [pow_one, ENNReal.ofReal]; congr 1
        ext; rw [coe_nnnorm, norm_eq_abs, abs_of_pos (inv_pos.2 hc), Real.coe_toNNReal _ (inv_pos.2 hc).le]
      rw [h, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
    rw [this, one_mul]
  unfold chordMeasure
  rw [← hm]
  have h2 : ∫ x in normalPreimage (c • K) η, potential q (c • K) x ∂m =
      c * (c ^ (q - 3) * c ^ 2 * ∫ x in normalPreimage K η, potential q K x ∂m) := by
    conv_lhs => rw [h1]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, setIntegral_map_equiv, ge,
      normalPreimage_smul hc]
    simp only [potential_smul hc, integral_const_mul]
  rw [h2]
  have : c ^ q = c * (c ^ (q - 3) * c ^ 2) := by
    rw [← rpow_natCast c 2, ← rpow_add hc]
    nth_rw 2 [← rpow_one c]
    rw [← rpow_add hc]; congr 1; push_cast; ring
  rw [this]; ring

lemma supp_smul {c : ℝ} (hc : 0 < c) (K : Set Plane) (θ : ℝ) : supp (c • K) θ = c * supp K θ := by
  unfold supp
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hc.le]
  congr 1
  ext t; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by simp [inner_smul_right]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, smul_mem_smul_set hy, by simp [inner_smul_right]⟩

lemma width_smul {c : ℝ} (hc : 0 < c) (K : Set Plane) (θ : ℝ) : width (c • K) θ = c * width K θ := by
  unfold width; rw [supp_smul hc, supp_smul hc, mul_add]

lemma IsBody.smul {c : ℝ} (hc : 0 < c) {K : Set Plane} (hK : IsBody K) : IsBody (c • K) where
  compact := hK.compact.smul c
  convex := hK.convex.smul c
  interior := by rw [interior_smul₀ hc.ne']; exact hK.interior.smul_set

lemma Admissible.smul {c δ : ℝ} (hc : 0 < c) {K : Set Plane} (hK : Admissible δ K) : Admissible δ (c • K) where
  body := hK.body.smul hc
  centered := by
    unfold Centered
    simp only [supp_smul hc, mul_assoc, intervalIntegral.integral_const_mul]
    rw [hK.centered.1, hK.centered.2]; simp
  deviation_le := by
    have : deviation (c • K) = deviation K := by
      unfold deviation
      simp only [supp_smul hc]
      rw [← Real.mul_iSup_of_nonneg hc.le, ← Real.mul_iInf_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']
    rw [this]; exact hK.deviation_le

lemma isBody_disc : IsBody (Metric.closedBall (0:Plane) 1) where
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  interior := ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩

lemma supp_disc (θ : ℝ) : supp (Metric.closedBall (0:Plane) 1) θ = 1 := by
  have hd : ‖dir θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [dir]
  refine le_antisymm (isBody_disc.supp_le fun x hx => ?_) ?_
  · refine (real_inner_le_norm _ _).trans ?_
    rw [hd, one_mul]; simpa using hx
  · have := isBody_disc.inner_le θ (x := dir θ) (by simp [hd])
    rwa [real_inner_self_eq_norm_sq, hd, one_pow] at this

/-- A lower bound for the total mass of the chord measure of a nearly circular body. -/
theorem chord_mass_ge {q r e R : ℝ} {K : Set Plane} (hK : IsBody K) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e ≤ 1 / 2) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1 / 2)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R (supp K)) :
    1 / 2 * (q * (q - 1)) * (Zk ((q - 3) / 2) / (q - 1)) ≤ r⁻¹ * r⁻¹ ^ (q - 3) * r⁻¹ ^ 2 * chordMeasure q K univ := by
  obtain ⟨R', cc, nn, ν, Y⟩ := exists_pair hK hK r0 e0 (by linarith) q7 he gK gK (fun _ _ => rfl)
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  have b1 := between_wulff gK.cpos gK.lo gK.hi
  have t := tendsto_F gK hp hq Y.νl Y.ν0 Y.k (ψ := fun _ => 1) continuous_const (M := 1) (by simp)
  rw [wulff_supp hK] at b1 t
  haveI := b1.isFiniteMeasure_chordMeasure 1 (show 3 ≤ q by linarith)
  have hm : cH q * ∫ _, (1:ℝ) ∂Planar.chordMeasure 1 q K = chordMeasure q K univ := by
    rw [chord_eq b1 (by linarith) MeasurableSet.univ]; simp
  rw [hm] at t
  have hS : 0 < r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 := by positivity
  rw [show q - 3 = 2 * p by rw [hpdef]; ring]
  have hZ := Zk_pos (p := p) (by linarith)
  refine ge_of_tendsto (t.const_mul (r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2)) (Eventually.of_forall fun n => ?_)
  have cF : ∀ u : Jet, Continuous fun θ => F p u θ := fun u => cont_F hp u continuous_id
  have hc : Zk p / (q - 1) = Zk p / (2 * p + 2) := by rw [hq]; ring_nf
  have c0 : 0 < Zk p / (2 * p + 2) := by positivity
  have hF : ∀ θ, 1 / 2 * (Zk p / (2 * p + 2)) * (Y.H1 n).rho θ ≤ F p (Y.H1 n) θ := fun θ => by
    have h := (abs_le.1 (Y.size_init.W_near Y n θ)).1
    have h2 : 1 / 2 * Zk p ≤ W p (Y.H1 n) θ := by
      have := mul_le_mul_of_nonneg_right hW hZ.le
      linarith
    rw [F]
    refine mul_le_mul_of_nonneg_right ?_ ((Y.n1 n).nn θ)
    rw [show 1 / 2 * (Zk p / (2 * p + 2)) = 1 / 2 * Zk p / (2 * p + 2) from (mul_div_assoc _ _ _).symm]
    exact div_le_div_of_nonneg_right h2 (by linarith)
  have i1 : 1 / 2 * (Zk p / (2 * p + 2)) * π ≤ ∫ θ in (0:ℝ)..2 * π, F p (Y.H1 n) θ := by
    calc _ ≤ 1 / 2 * (Zk p / (2 * p + 2)) * ∫ θ in (0:ℝ)..2 * π, (Y.H1 n).f0 θ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : Continuous (Y.H1 n).f0 := by fun_prop
          calc _ = ∫ θ in (0:ℝ)..2 * π, (1 / 2 : ℝ) := by rw [intervalIntegral.integral_const]; simp; ring
            _ ≤ _ := intervalIntegral.integral_mono_on two_pi_pos.le (continuous_const.intervalIntegrable _ _)
                  (h0.intervalIntegrable _ _) fun θ _ => by linarith [(Y.n1 n).lo θ]
      _ = ∫ θ in (0:ℝ)..2 * π, 1 / 2 * (Zk p / (2 * p + 2)) * (Y.H1 n).rho θ := by
          rw [intervalIntegral.integral_const_mul, integral_rho]
      _ ≤ _ := intervalIntegral.integral_mono_on two_pi_pos.le 
            ((continuous_const.mul (Y.H1 n).cont_rho).intervalIntegrable _ _) ((cF _).intervalIntegrable _ _) fun θ _ => hF θ
  have e2 : ∀ θ, F p (Y.H1 n) θ = r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 * F p (conv (supp K) gK.cont (trig (cc n) (nn n) 0)) θ := fun θ =>
    F_conv_smul (inv_pos.2 r0) _ _ gK.cont _ θ
  simp only [e2] at i1
  rw [intervalIntegral.integral_const_mul] at i1
  simp only [one_mul]
  have hqq : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  have := mul_le_mul_of_nonneg_left i1 hqq.le
  rw [hc]
  calc _ = q * (q - 1) / π * (1 / 2 * (Zk p / (2 * p + 2)) * π) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring

/-- The chord radius is comparable with the size of the body. -/
theorem chordRadius_ge {q r e R : ℝ} {K : Set Plane} (hK : IsBody K) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e ≤ 1 / 2) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1 / 2)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R (supp K)) :
    0 < chordMeasure q K univ ∧ 0 < chordMeasure q (Metric.closedBall 0 1) univ ∧ r / 16 ≤ chordRadius q K := by
  have gB : Good (1 * (1 - e)) (1 * (1 + e)) 1 (supp (Metric.closedBall (0:Plane) 1)) :=
    { cpos := by linarith
      cont := by simp only [show supp (Metric.closedBall (0:Plane) 1) = fun _ => 1 from funext supp_disc]; fun_prop
      per := supp_per _
      lo := fun t => by rw [supp_disc]; linarith
      hi := fun t => by rw [supp_disc]; linarith
      R0 := zero_le_one
      lip := fun a b => by rw [supp_disc, supp_disc, sub_self, abs_zero]; positivity
      cx := fun t s => by simp only [supp_disc]; linarith [cos_le_one s] }
  have h1 := chord_mass_ge hK r0 e0 e1 q7 he hW gK
  have h2 := chord_mass_le isBody_disc one_pos e0 (by linarith) q7 he (hW.trans (by norm_num)) gB
  have h3 := chord_mass_ge isBody_disc one_pos e0 e1 q7 he hW gB
  have hZ := Zk_pos (p := (q - 3) / 2) (by linarith)
  set X := q * (q - 1) * (Zk ((q - 3) / 2) / (q - 1)) with hX
  have q1 : 0 < q - 1 := by linarith
  have X0 : 0 < X := by positivity
  set mB := chordMeasure q (Metric.closedBall 0 1) univ
  set mK := chordMeasure q K univ
  simp only [inv_one, one_rpow, one_pow, one_mul] at h2 h3
  have hr : r⁻¹ * r⁻¹ ^ (q - 3) * r⁻¹ ^ 2 = (r ^ q)⁻¹ := by
    have r1 := inv_pos.2 r0
    rw [← inv_rpow r0.le, ← rpow_natCast r⁻¹ 2]
    nth_rw 1 [← rpow_one r⁻¹]
    rw [← rpow_add r1, ← rpow_add r1]; congr 1; push_cast; ring
  have rq : 0 < r ^ q := rpow_pos_of_pos r0 q
  rw [hr, inv_mul_eq_div, le_div_iff₀ rq] at h1
  have hB : 0 < mB := by linarith
  have hKp : 0 < mK := lt_of_lt_of_le (by positivity) h1
  refine ⟨hKp, hB, ?_⟩
  have h4 : r ^ q / 16 ≤ mK / mB := by
    rw [le_div_iff₀ hB]
    calc _ ≤ r ^ q / 16 * (8 * X) := by gcongr; linarith
      _ ≤ _ := by linarith
  have q0 : 0 < q := by linarith
  calc r / 16 ≤ r / 16 ^ (1 / q) := by
        gcongr
        calc (16:ℝ) ^ (1 / q) ≤ 16 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one q0]; linarith)
          _ = 16 := rpow_one _
    _ = (r ^ q / 16) ^ (1 / q) := by
        rw [div_rpow rq.le (by norm_num), ← rpow_mul r0.le, mul_one_div_cancel q0.ne', rpow_one]
    _ ≤ _ := rpow_le_rpow (by positivity) h4 (by positivity)

end FixedWidths
