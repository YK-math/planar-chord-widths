module

public import FixedWidths.Segment
public import FixedWidths.Lambda

@[expose] public section

/-!
# The exact equation along a segment

For jet fields `u, w` the difference of the products at `ζ (u + w)` and `ζ (u - w)` is
`2 ζ Z (L w + ζ B(u, w) + ζ S(u, w))` with a remainder `S` of size `O(ζ)`.
-/

open Real MeasureTheory Set

namespace FixedWidths

section
variable {j r : ℝ} (H : Reg j r)

/-- The second derivative as a bilinear map. -/
noncomputable def opBL : JS →L[ℝ] JS →L[ℝ] YS :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (opB H) (opB_add_left H) (opB_smul_left H)
    (opB_add H) (opB_smul H)) opC
    (fun v w => (norm_opB_le H v w).trans_eq (mul_assoc _ _ _).symm)

@[simp] lemma opBL_apply (v w : JS) : opBL H v w = opB H v w := rfl

/-- The averaged remainder. -/
noncomputable def rem (ζ : ℝ) (u w : JS) : YS :=
  (1 / (2 * ζ)) • ∫ t in (-1:ℝ)..1, opT H (ζ • (u + t • w)) w

lemma norm_seg_le {ζ : ℝ} (h0 : 0 ≤ ζ) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) {t : ℝ}
    (ht : |t| ≤ 1) : ‖ζ • (u + t • w)‖ ≤ 4 * ζ := by
  rw [norm_smul, Real.norm_of_nonneg h0]
  have : ‖t • w‖ ≤ 1 * 2 := by
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have := (norm_add_le u (t • w)).trans (add_le_add hu this)
  nlinarith

include H in
lemma continuousOn_opT (w : JS) : ContinuousOn (fun v => opT H v w) (Metric.closedBall 0 1) := by
  have : LipschitzOnWith (Real.toNNReal (opC * ‖w‖)) (fun v => opT H v w)
      (Metric.closedBall 0 1) := LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg opC_pos.le (norm_nonneg _))]
    exact (norm_opT_sub_le H le_rfl (mem_closedBall_zero_iff.mp hv)
      (mem_closedBall_zero_iff.mp hv') w).trans_eq (by ring)
  exact this.continuousOn

lemma intT {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    IntervalIntegrable (fun t : ℝ => opT H (ζ • (u + t • w)) w) volume (-1) 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  refine (continuousOn_opT H w).comp (by fun_prop) fun t ht => ?_
  exact mem_closedBall_zero_iff.mpr ((norm_seg_le h0 hu hw (abs_le.mpr ht)).trans h1)

theorem norm_rem_le {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2)
    (hw : ‖w‖ ≤ 2) : ‖rem H ζ u w‖ ≤ 32 * opC * ζ := by
  have hC := opC_pos
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t : ℝ => opT H (ζ • (u + t • w)) w) (C := opC * ((4 * ζ) ^ 2 * 2)) fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      exact (norm_opT_le H h1 (norm_seg_le h0.le hu hw (abs_le.mpr ⟨ht.1.le, ht.2⟩)) w).trans
        (by gcongr)
  rw [rem, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / (2 * ζ) * (opC * ((4 * ζ) ^ 2 * 2) * |1 - -1|) := by gcongr
    _ = _ := by rw [show |(1:ℝ) - -1| = 2 by norm_num]; field_simp; ring

theorem norm_rem_sub_le {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u u' w w' : JS} (hu : ‖u‖ ≤ 2)
    (hu' : ‖u'‖ ≤ 2) (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) :
    ‖rem H ζ u w - rem H ζ u' w'‖ ≤ 32 * opC * ζ * (‖u - u'‖ + ‖w - w'‖) := by
  have hC := opC_pos
  set N := ‖u - u'‖ + ‖w - w'‖ with hN
  have N0 : 0 ≤ N := by positivity
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t : ℝ => opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w')
    (C := 32 * opC * ζ ^ 2 * N) fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have a1 := norm_seg_le h0.le hu hw ht'
      have a2 := norm_seg_le h0.le hu' hw' ht'
      have a3 : ‖ζ • (u + t • w) - ζ • (u' + t • w')‖ ≤ ζ * N := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg h0.le,
          show u + t • w - (u' + t • w') = (u - u') + t • (w - w') by rw [smul_sub]; abel]
        have : ‖t • (w - w')‖ ≤ 1 * ‖w - w'‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) h0.le
      have a4 : ‖w - w'‖ ≤ N := by rw [hN]; linarith [norm_nonneg (u - u')]
      have e : opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w' =
          (opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w) +
            opT H (ζ • (u' + t • w')) (w - w') := by
        have := opT_add H (ζ • (u' + t • w')) (w - w') w'
        rw [sub_add_cancel] at this
        rw [this]; abel
      rw [e]
      calc _ ≤ opC * (4 * ζ * ‖ζ • (u + t • w) - ζ • (u' + t • w')‖ * ‖w‖) +
            opC * ((4 * ζ) ^ 2 * ‖w - w'‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_opT_sub_le H h1 a1 a2 w)
              (norm_opT_le H h1 a2 _))
        _ ≤ opC * (4 * ζ * (ζ * N) * 2) + opC * ((4 * ζ) ^ 2 * N) := by gcongr
        _ ≤ _ := by
            have : 0 ≤ opC * ζ ^ 2 * N := by positivity
            linarith
  rw [intervalIntegral.integral_sub (intT H h0.le h1 hu hw) (intT H h0.le h1 hu' hw')] at b
  rw [rem, rem, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / (2 * ζ) * (32 * opC * ζ ^ 2 * N * |1 - -1|) := by gcongr
    _ = _ := by rw [show |(1:ℝ) - -1| = 2 by norm_num]; field_simp

/-- The exact equation. -/
theorem opF_seg {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (ju : IsJet j u) (jw : IsJet j w) (x : ℝ) :
    opF j r (ζ • u + ζ • w) x - opF j r (ζ • u - ζ • w) x =
      2 * ζ * Zk r * (opN H 0 w + ζ • opB H u w + ζ • rem H ζ u w) (x : Circ) := by
  have hZ := Zk_ne H
  rw [opF_sub H (ju.smul ζ) (jw.smul ζ) x]
  have e1 : ∀ t : ℝ, ∫ s in -π..π, gI j r s (pt (ζ • u + t • ζ • w) x s) (pt (ζ • w) x s) =
      (ζ * Zk r * (opN H 0 w (x : Circ) + ζ * opB H u w (x : Circ)) +
        (ζ * Zk r * (ζ * opB H w w (x : Circ))) * t) +
        ζ * Zk r * (opT H (ζ • (u + t • w)) w (x : Circ)) := fun t => by
    have a1 : ∫ s in -π..π, gI j r s (pt (ζ • u + t • ζ • w) x s) (pt (ζ • w) x s) =
        Zk r * opN H (ζ • u + t • ζ • w) (ζ • w) (x : Circ) := by
      rw [opN_apply, mul_inv_cancel_left₀ hZ]
    have a2 : ζ • u + t • ζ • w = ζ • (u + t • w) := by rw [smul_add, smul_comm t ζ]
    have a3 : opN H (ζ • (u + t • w)) w =
        opN H 0 w + opB H (ζ • (u + t • w)) w + opT H (ζ • (u + t • w)) w := by
      unfold opT; abel
    rw [a1, a2, opN_smul, a3, opB_smul_left, opB_add_left, opB_smul_left]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [e1]
  have i3 : IntervalIntegrable (fun t : ℝ => opT H (ζ • (u + t • w)) w (x : Circ))
      volume (-1) 1 := by
    have := intT H h0.le h1 hu hw
    exact ⟨(ContinuousMap.evalCLM ℝ (x : Circ) : YS →L[ℝ] ℝ).integrable_comp this.1,
      (ContinuousMap.evalCLM ℝ (x : Circ) : YS →L[ℝ] ℝ).integrable_comp this.2⟩
  have e2 : ∫ t in (-1:ℝ)..1, opT H (ζ • (u + t • w)) w (x : Circ) =
      2 * ζ * rem H ζ u w (x : Circ) := by
    have := (ContinuousMap.evalCLM ℝ (x : Circ) : YS →L[ℝ] ℝ).intervalIntegral_comp_comm
      (intT H h0.le h1 hu hw)
    change ∫ t in (-1:ℝ)..1, opT H (ζ • (u + t • w)) w (x : Circ) =
      (∫ t in (-1:ℝ)..1, opT H (ζ • (u + t • w)) w) (x : Circ) at this
    rw [this, rem, smul_apply, smul_eq_mul]
    field_simp
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (i3.const_mul _), intervalIntegral.integral_const_mul, e2,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end

end FixedWidths
