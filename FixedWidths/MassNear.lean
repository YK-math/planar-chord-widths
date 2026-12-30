module
public import FixedWidths.BLScale

/-!
# The total mass of the chord measure determines the size of a nearly circular body

The first variation of the total mass in the direction of `f` is `∫ f · DF(h, 1)`, and `DF(h, 1)` is a nonnegative
density whose mass is comparable with `q` times the total mass. So the total mass of a body between the radii
`r (1 - e)` and `r (1 + e)` differs from that of the disc of radius `r` by at most a factor `1 ± C q e`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal

namespace FixedWidths
open Jet

namespace Win
variable {p e Q : ℝ} {U w : Jet} (H : Win p e Q U w)
include H

lemma F_le (h14 : 14 * Pair.cK * (√e * Q) ≤ 1) (θ : ℝ) :
    F p ((const 1).lin 1 w) θ ≤ 2 * Zk p / (2 * p + 2) * ((const 1).lin 1 w).rho θ := by
  have hp := H.p2
  have h := (abs_le.1 (H.W_near θ)).2
  have := mul_le_mul_of_nonneg_right h14 (Zk_pos hp).le
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by linarith)) (H.n1.nn θ)

lemma DF_one_nonneg (h14 : 14 * Pair.cK * (√e * Q) ≤ 1) (θ : ℝ) : 0 ≤ DF p ((const 1).lin 1 w) (const 1) θ := by
  have hp := H.p2
  have h := (abs_le.1 (H.W_near θ)).1
  have := mul_le_mul_of_nonneg_right h14 (Zk_pos hp).le
  have hW : 0 ≤ W p ((const 1).lin 1 w) θ := by linarith
  have hD : 0 ≤ DV p ((const 1).lin 1 w) (const 1) θ := by
    refine intervalIntegral.integral_nonneg two_pi_pos.le fun α _ => ?_
    refine mul_nonneg (rpow_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) _) (mul_nonneg (H.n1.nn α) ?_)
    simp only [B, const_f0, const_f1]; linarith [cos_le_one (α - θ)]
  unfold DF
  rw [rho_one]
  exact add_nonneg (mul_nonneg (div_nonneg hW (by linarith)) zero_le_one) (mul_nonneg (H.n1.nn θ) hD)

/-- The mass of the density `DF(h, 1)`. -/
lemma integral_DF_one (h14 : 14 * Pair.cK * (√e * Q) ≤ 1) :
    ∫ θ in (0:ℝ)..2 * π, DF p ((const 1).lin 1 w) (const 1) θ ≤ 2 * ((2 * p + 3) * (2 * Zk p / (2 * p + 2) * (4 * π))) := by
  have hp := H.p2
  set h := (const 1).lin 1 w with hh
  have c1 : Continuous fun θ => DF p h (const 1) θ := cont_DF hp _ _ continuous_id
  have c2 : Continuous fun θ => F p h θ := cont_F hp h continuous_id
  have e1 := H.n1.e1
  have a1 : ∫ θ in (0:ℝ)..2 * π, DF p h (const 1) θ ≤ ∫ θ in (0:ℝ)..2 * π, 2 * (h.f0 θ * DF p h (const 1) θ) := by
    refine intervalIntegral.integral_mono_on two_pi_pos.le (c1.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => ?_
    have := mul_le_mul_of_nonneg_right (H.n1.lo θ) (H.DF_one_nonneg h14 θ)
    nlinarith [H.DF_one_nonneg h14 θ]
  rw [intervalIntegral.integral_const_mul, DF_adj hp h h (const 1)] at a1
  have a2 : ∀ θ, (const 1).f0 θ * DF p h h θ = (2 * p + 3) * F p h θ := fun θ => by
    have : DV p h h θ = W p h θ := rfl
    rw [DF, F, this, const_f0]; field_simp; ring
  simp only [a2] at a1
  rw [intervalIntegral.integral_const_mul] at a1
  have a3 : ∫ θ in (0:ℝ)..2 * π, F p h θ ≤ 2 * Zk p / (2 * p + 2) * (4 * π) := by
    have hZ := Zk_pos hp
    calc _ ≤ ∫ θ in (0:ℝ)..2 * π, 2 * Zk p / (2 * p + 2) * h.rho θ :=
          intervalIntegral.integral_mono_on two_pi_pos.le (c2.intervalIntegrable _ _)
            ((continuous_const.mul h.cont_rho).intervalIntegrable _ _) fun θ _ => H.F_le h14 θ
      _ = 2 * Zk p / (2 * p + 2) * ∫ θ in (0:ℝ)..2 * π, h.f0 θ := by
          rw [intervalIntegral.integral_const_mul, integral_rho]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : Continuous h.f0 := by fun_prop
          calc _ ≤ ∫ θ in (0:ℝ)..2 * π, (2:ℝ) :=
                intervalIntegral.integral_mono_on two_pi_pos.le (h0.intervalIntegrable _ _)
                  (continuous_const.intervalIntegrable _ _) fun θ _ => by linarith [H.n1.hi θ]
            _ = _ := by rw [intervalIntegral.integral_const]; simp; ring
  refine a1.trans ?_
  gcongr
end Win

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν)
include Y

/-- The total masses of the two densities differ by at most a factor `1 ± C q e`. -/
theorem mass_diff (h14 : 14 * Pair.cK * (√e * Q) ≤ 1) (N : ℕ) :
    |(∫ θ in (0:ℝ)..2 * π, F p (Y.H1 N) θ) - ∫ θ in (0:ℝ)..2 * π, F p (Y.H0 N) θ| ≤
      2 * e * (2 * ((2 * p + 3) * (2 * Zk p / (2 * p + 2) * (4 * π)))) := by
  have hp := Y.p2
  have he := Y.e0
  have fb : ∀ t, |(Y.fN N).f0 t| ≤ 2 * e := fun t => by
    rw [Y.fN_f0 N t, abs_le]
    constructor <;> linarith [(Y.n0 N).lo t, (Y.n0 N).hi t, (Y.n1 N).lo t, (Y.n1 N).hi t]
  have h := abs_F_sub_le hp (Y.H0 N) (const 1) (Y.fN N) (D := 0)
    (C := 2 * e * (2 * ((2 * p + 3) * (2 * Zk p / (2 * p + 2) * (4 * π))))) fun x hx => by
      have e1 : (Y.H0 N).lin x (Y.fN N) = (const 1).lin 1 (Y.wx N x) := (Y.kk_one N x).symm
      have W := Y.win N hx
      have c1 : Continuous fun θ => DF p ((const 1).lin 1 (Y.wx N x)) (const 1) θ := cont_DF hp _ _ continuous_id
      rw [e1, sub_zero]
      have c2 : Continuous (Y.fN N).f0 := by fun_prop
      refine (abs_int_mono (g := fun θ => (Y.fN N).f0 θ * DF p ((const 1).lin 1 (Y.wx N x)) (const 1) θ)
        (b := fun θ => 2 * e * DF p ((const 1).lin 1 (Y.wx N x)) (const 1) θ) two_pi_pos.le (by fun_prop) (by fun_prop) fun θ _ => ?_).trans ?_
      · rw [abs_mul, abs_of_nonneg (W.DF_one_nonneg h14 θ)]
        exact mul_le_mul_of_nonneg_right (fb θ) (W.DF_one_nonneg h14 θ)
      · rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (W.integral_DF_one h14) (by positivity)
  rw [show (Y.H0 N).lin 1 (Y.fN N) = Y.H1 N from (Y.H1_eq N).symm, sub_zero] at h
  simpa only [const_f0, one_mul] using h
end BPair

lemma good_disc {r e : ℝ} (r0 : 0 < r) (e0 : 0 < e) (e1 : e < 1) :
    Good (r * (1 - e)) (r * (1 + e)) r (supp (r • Metric.closedBall (0:Plane) 1)) := by
  have h : supp (r • Metric.closedBall (0:Plane) 1) = fun _ => r := funext fun t => by
    rw [supp_smul r0, supp_disc, mul_one]
  have a := mul_pos r0 e0
  exact
    { cpos := mul_pos r0 (by linarith)
      cont := by rw [h]; fun_prop
      per := supp_per _
      lo := fun t => by rw [h]; linarith
      hi := fun t => by rw [h]; linarith
      R0 := r0.le
      lip := fun a b => by rw [h, sub_self, abs_zero]; positivity
      cx := fun t s => by simp only [h]; nlinarith [cos_le_one s] }

/-- A trivial bounded-Lipschitz bound. -/
lemma blClose_trivial {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν] : BLClose μ ν (μ.real univ + ν.real univ) :=
  fun ψ a b h _ => by
    have a0 : 0 ≤ a := (abs_nonneg _).trans (h 0)
    have k : ∀ m : Measure Plane, IsFiniteMeasure m → |∫ u, ψ u ∂m| ≤ m.real univ * a := fun m _ => by
      have := norm_integral_le_of_norm_le_const (μ := m) (f := ψ) (C := a) (Eventually.of_forall h)
      rwa [mul_comm] at this
    have h1 := k μ inferInstance
    have h2 := k ν inferInstance
    have h3 : 0 ≤ (μ.real univ + ν.real univ) * b := by positivity
    calc _ ≤ |∫ u, ψ u ∂μ| + |∫ u, ψ u ∂ν| := abs_sub _ _
      _ ≤ _ := by linarith

/-- **The total mass and the size.** -/
theorem chord_mass_near {q r e R : ℝ} {K : Set Plane} (hK : IsBody K) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e ≤ 1 / 2) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1 / 2)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R (supp K)) :
    0 < chordMeasure q (Metric.closedBall 0 1) univ ∧
    |chordMeasure q K univ / r ^ q - chordMeasure q (Metric.closedBall 0 1) univ| ≤
      64 * (e * q) * chordMeasure q (Metric.closedBall 0 1) univ := by
  have q3 : 3 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have q1 : 0 < q - 1 := by linarith
  set D := r • Metric.closedBall (0:Plane) 1 with hD
  have hDb : IsBody D := isBody_disc.smul r0
  have gD := good_disc r0 e0 (by linarith : e < 1)
  have bK := between_wulff gK.cpos gK.lo gK.hi
  have bD := between_wulff gD.cpos gD.lo gD.hi
  rw [wulff_supp hK] at bK; rw [← hD, wulff_supp hDb] at bD
  have mK := isChordMeas_of_between bK q3
  have mD := isChordMeas_of_between bD q3
  have hBge := chord_mass_ge hDb r0 e0 e1 q7 he hW gD
  have hrq : r⁻¹ * r⁻¹ ^ (q - 3) * r⁻¹ ^ 2 = (r ^ q)⁻¹ := by
    have r1 := inv_pos.2 r0
    rw [← inv_rpow r0.le, ← rpow_natCast r⁻¹ 2]
    nth_rw 1 [← rpow_one r⁻¹]
    rw [← rpow_add r1, ← rpow_add r1]; congr 1; push_cast; ring
  have rq : 0 < r ^ q := rpow_pos_of_pos r0 q
  have hZ := Zk_pos (p := (q - 3) / 2) (by linarith)
  have hBD : chordMeasure q D univ = r ^ q * chordMeasure q (Metric.closedBall 0 1) univ := chordMeasure_smul r0 q _ _
  rw [hrq, hBD, inv_mul_cancel_left₀ rq.ne'] at hBge
  set mB := chordMeasure q (Metric.closedBall 0 1) univ with hmB
  have mB0 : 0 < mB := lt_of_lt_of_le (by positivity) hBge
  refine ⟨mB0, ?_⟩
  have mDp : 0 < chordMeasure q D univ := by rw [hBD]; positivity
  haveI := mK.finite; haveI := mD.finite
  have hs := blClose_trivial (μ := ENNReal.ofReal (cH q) • Planar.chordMeasure 1 q D)
    (ν := ENNReal.ofReal (cH q) • Planar.chordMeasure 1 q K)
  set ε := ((ENNReal.ofReal (cH q) • Planar.chordMeasure 1 q D).real univ +
    (ENNReal.ofReal (cH q) • Planar.chordMeasure 1 q K).real univ) / chordMeasure q D univ with hεd
  have ε0 : 0 ≤ ε := by positivity
  rw [← div_mul_cancel₀ (_ + _) mDp.ne', ← hεd] at hs
  obtain ⟨R', Λ, cc, nn, ν, Y⟩ := exists_bpair hDb hK r0 e0 (by linarith) q7 he (hW.trans (by norm_num)) ε0 gD gK mD mK hs
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  have lim : ∀ {M : Set Plane} {R : ℝ} (hM : IsBody M) (g : Good (r * (1 - e)) (r * (1 + e)) R (supp M)),
      Tendsto (fun n => (r ^ q)⁻¹ * (q * (q - 1) / π * ∫ θ in (0:ℝ)..2 * π, F p (conv (supp M) g.cont (trig (cc n) (nn n) 0)) θ)) atTop
        (𝓝 ((r ^ q)⁻¹ * chordMeasure q M univ)) := fun {M R} hM g => by
    have b1 := between_wulff g.cpos g.lo g.hi
    have t := tendsto_F g hp hq Y.νl Y.ν0 Y.k (ψ := fun _ => 1) continuous_const (M := 1) (by simp)
    rw [wulff_supp hM] at b1 t
    haveI := b1.isFiniteMeasure_chordMeasure 1 q3
    have hm : cH q * ∫ _, (1:ℝ) ∂Planar.chordMeasure 1 q M = chordMeasure q M univ := by
      rw [chord_eq b1 q3 MeasurableSet.univ]; simp
    rw [hm] at t
    simp only [one_mul] at t
    exact t.const_mul _
  have t := ((lim hK gK).sub (lim hDb gD)).abs
  rw [hBD, inv_mul_cancel_left₀ rq.ne', inv_mul_eq_div] at t
  refine le_of_tendsto t (Eventually.of_forall fun n => ?_)
  have e2 : ∀ {M : Set Plane} {R : ℝ} (g : Good (r * (1 - e)) (r * (1 + e)) R (supp M)) (h : Continuous fun t => r⁻¹ * supp M t),
      (r ^ q)⁻¹ * (q * (q - 1) / π * ∫ θ in (0:ℝ)..2 * π, F p (conv (supp M) g.cont (trig (cc n) (nn n) 0)) θ) =
      q * (q - 1) / π * ∫ θ in (0:ℝ)..2 * π, F p (conv (fun t => r⁻¹ * supp M t) h (trig (cc n) (nn n) 0)) θ := fun {M R} g h => by
    simp only [F_conv_smul (inv_pos.2 r0) _ _ g.cont h]
    rw [intervalIntegral.integral_const_mul, ← hrq, show q - 3 = 2 * p by rw [hpdef]; ring]; ring
  rw [e2 gK Y.g1.cont, e2 gD Y.g0.cont, ← mul_sub, abs_mul]
  have hqq : 0 < q * (q - 1) / π := div_pos (mul_pos q0 q1) pi_pos
  have k := Y.mass_diff (hW.trans (by norm_num)) n
  rw [abs_of_pos hqq]
  refine (mul_le_mul_of_nonneg_left k hqq.le).trans ?_
  rw [← hq, show 2 * p + 2 = q - 1 by linarith]
  calc _ = 64 * (e * q) * (1 / 2 * (q * (q - 1)) * (Zk p / (q - 1))) := by field_simp; ring
    _ ≤ _ := by gcongr

end FixedWidths
