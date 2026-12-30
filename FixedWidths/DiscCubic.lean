module

public import FixedWidths.CubicRem
public import FixedWidths.CubicSolve

@[expose] public section

/-!
# The third order term along two solutions

The averaged expansion of the remainder gives a pointwise one, and from it the scalar condition for
the difference of two solutions of the reduced equation.
-/

open Real MeasureTheory Set

namespace FixedWidths

lemma continuousOn_of_lip {f : ℝ → ℝ} {L z : ℝ} (hL : 0 ≤ L) (hz : 0 ≤ z)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * z → |f y - f x| ≤ L * (y * (y - x))) :
    ContinuousOn f (Icc 0 (2 * z)) := by
  have : LipschitzOnWith (Real.toNNReal (L * (2 * z))) f (Icc 0 (2 * z)) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      rcases le_total x y with h | h
      · have d := sub_nonneg.2 h
        rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_nonneg d]
        refine (hf x y hx.1 h hy.2).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy.2 d) hL
      · have d := sub_nonneg.2 h
        rw [abs_of_nonneg d]
        refine (hf y x hy.1 h hx.2).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 d) hL
  exact this.continuousOn

/-- A pointwise expansion from an averaged one. -/
lemma pointwise_of_avg {f : ℝ → ℝ} {a A D L z s ρ : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (ha : |a| ≤ A)
    (hs : 0 < s) (hz : s ≤ z) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * z → |f y - f x| ≤ L * (y * (y - x)))
    (hF : ∀ x, 0 < x → x ≤ 2 * z → |(∫ t in (0:ℝ)..x, f t) - a * x ^ 3 / 4| ≤ D * x ^ 4 / 8) :
    |f s - 3 * a / 4 * s ^ 2| ≤ s ^ 2 * (ρ * (2 * L + A) + 3 * D * s / ρ) := by
  have z0 : 0 < z := hs.trans_le hz
  have cf : ContinuousOn f (Icc 0 (2 * z)) := by
    exact continuousOn_of_lip hL z0.le hf
  have ii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * z → IntervalIntegrable f volume x y := fun x y h0 h h1 =>
    (cf.mono (by rw [uIcc_of_le h]; exact Icc_subset_Icc h0 h1)).intervalIntegrable
  set k := ρ * s with hk
  have k0 : 0 < k := by positivity
  have k1 : k ≤ s := by nlinarith
  have F1 := hF s hs (by linarith)
  have F2 := hF (s + k) (by linarith) (by linarith)
  have F3 : (∫ t in (0:ℝ)..(s + k), f t) = (∫ t in (0:ℝ)..s, f t) + ∫ t in s..(s + k), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl hs.le (by linarith))
      (ii _ _ hs.le (by linarith) (by linarith))).symm
  have F4 : |(∫ t in s..(s + k), f t) - k * f s| ≤ L * (2 * s * k) * k := by
    have e : (∫ t in s..(s + k), f t) - k * f s = ∫ t in s..(s + k), (f t - f s) := by
      rw [intervalIntegral.integral_sub (ii _ _ hs.le (by linarith) (by linarith)) (by simp)]
      simp
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + k)
      (f := fun t => f t - f s) (C := L * (2 * s * k)) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        refine (hf s t hs.le ht.1.le (by linarith [ht.2])).trans ?_
        have : 0 ≤ t - s := by linarith [ht.1]
        gcongr <;> linarith [ht.2]
    rwa [add_sub_cancel_left, abs_of_pos k0, Real.norm_eq_abs] at this
  have P4 : (s + k) ^ 4 ≤ (2 * s) ^ 4 := by gcongr; linarith
  have key : |k * (f s - 3 * a / 4 * s ^ 2)| ≤
      L * (2 * s * k) * k + A * (s * k * k) + 3 * D * s ^ 4 := by
    have e : k * (f s - 3 * a / 4 * s ^ 2) =
        -((∫ t in s..(s + k), f t) - k * f s) + ((∫ t in (0:ℝ)..(s + k), f t) - a * (s + k) ^ 3 / 4)
        - ((∫ t in (0:ℝ)..s, f t) - a * s ^ 3 / 4) + a * ((3 * s * k ^ 2 + k ^ 3) / 4) := by
      rw [F3]; ring
    have a1 : |a * ((3 * s * k ^ 2 + k ^ 3) / 4)| ≤ A * (s * k * k) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (3 * s * k ^ 2 + k ^ 3) / 4)]
      have : (3 * s * k ^ 2 + k ^ 3) / 4 ≤ s * k * k := by nlinarith [pow_pos k0 2]
      have A0 := (abs_nonneg a).trans ha
      gcongr
    have a2 : D * (s + k) ^ 4 / 8 ≤ D * (2 * s) ^ 4 / 8 := by gcongr
    have a3 : 0 ≤ D * s ^ 4 := by positivity
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le F4) F2)) F1)) a1 |>.trans ?_)
    nlinarith
  rw [abs_mul, abs_of_pos k0] at key
  refine le_of_mul_le_mul_left (key.trans (le_of_eq ?_)) k0
  rw [hk]; field_simp

section
variable {j r : ℝ} (H : Reg j r)

lemma opT_sub (v w w' : JS) : opT H v (w - w') = opT H v w - opT H v w' := by
  have := opT_add H v (w - w') w'
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- The remainder is linear in the direction. -/
theorem norm_rem_le' {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2)
    (hw : ‖w‖ ≤ 2) : ‖rem H ζ u w‖ ≤ 16 * opC * ζ * ‖w‖ := by
  have hC := opC_pos
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t : ℝ => opT H (ζ • (u + t • w)) w) (C := opC * ((4 * ζ) ^ 2 * ‖w‖)) fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      exact norm_opT_le H h1 (norm_seg_le h0.le hu hw (abs_le.mpr ⟨ht.1.le, ht.2⟩)) w
  rw [rem, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / (2 * ζ) * (opC * ((4 * ζ) ^ 2 * ‖w‖) * |1 - -1|) := by gcongr
    _ = _ := by rw [show |(1:ℝ) - -1| = 2 by norm_num]; field_simp; ring

theorem norm_rem_sub_le' {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u u' w w' : JS} (hu : ‖u‖ ≤ 2)
    (hu' : ‖u'‖ ≤ 2) (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) :
    ‖rem H ζ u w - rem H ζ u' w'‖ ≤
      opC * ζ * (4 * (‖u - u'‖ + ‖w - w'‖) * ‖w‖ + 16 * ‖w - w'‖) := by
  have hC := opC_pos
  set N := ‖u - u'‖ + ‖w - w'‖ with hN
  have N0 : 0 ≤ N := by positivity
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t : ℝ => opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w')
    (C := opC * (4 * ζ * (ζ * N) * ‖w‖) + opC * ((4 * ζ) ^ 2 * ‖w - w'‖)) fun t ht => by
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
      have e : opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w' =
          (opT H (ζ • (u + t • w)) w - opT H (ζ • (u' + t • w')) w) +
            opT H (ζ • (u' + t • w')) (w - w') := by
        rw [opT_sub]; abel
      rw [e]
      calc _ ≤ opC * (4 * ζ * ‖ζ • (u + t • w) - ζ • (u' + t • w')‖ * ‖w‖) +
            opC * ((4 * ζ) ^ 2 * ‖w - w'‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_opT_sub_le H h1 a1 a2 w)
              (norm_opT_le H h1 a2 _))
        _ ≤ _ := by gcongr
  rw [intervalIntegral.integral_sub (intT H h0.le h1 hu hw) (intT H h0.le h1 hu' hw')] at b
  rw [rem, rem, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / (2 * ζ) * ((opC * (4 * ζ * (ζ * N) * ‖w‖) + opC * ((4 * ζ) ^ 2 * ‖w - w'‖)) *
        |1 - -1|) := by gcongr
    _ = _ := by rw [show |(1:ℝ) - -1| = 2 by norm_num]; field_simp; ring

/-- The remainder in the direction of the base field. -/
lemma p_rem (p : YS →L[ℝ] ℝ) {ζ c : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) (hc : |c| ≤ 1) {φ : JS}
    (hφ : ‖φ‖ ≤ 1) : p (rem H ζ φ (c • φ)) =
      c / (2 * ζ) * ∫ t in (-1:ℝ)..1, p (opT H ((ζ * (1 + t * c)) • φ) φ) := by
  have nc : ‖c • φ‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg φ, abs_nonneg c]
  have e := ContinuousLinearMap.intervalIntegral_comp_comm p
    (intT H h0.le h1 (hφ.trans one_le_two) nc)
  rw [rem, map_smul, ← e, smul_eq_mul]
  have : ∀ t : ℝ, p (opT H (ζ • (φ + t • c • φ)) (c • φ)) =
      c * p (opT H ((ζ * (1 + t * c)) • φ) φ) := fun t => by
    rw [opT_smul, map_smul, smul_eq_mul]; congr 3
    rw [mul_smul, add_smul, one_smul, mul_smul]
  simp only [this, intervalIntegral.integral_const_mul]
  ring

lemma opT_lip (p : YS →L[ℝ] ℝ) {P : ℝ} (hP : ∀ y, |p y| ≤ P * ‖y‖) (P0 : 0 ≤ P) {φ : JS}
    (hφ : ‖φ‖ ≤ 1) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    |p (opT H (y • φ) φ) - p (opT H (x • φ) φ)| ≤ P * opC * (y * (y - x)) := by
  have hC := opC_pos
  have n : ∀ t, 0 ≤ t → ‖t • φ‖ ≤ t := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht]; exact mul_le_of_le_one_right ht hφ
  have y0 := h0.trans h
  have a := norm_opT_sub_le H hy (n y y0) ((n x h0).trans h) φ
  rw [← sub_smul] at a
  rw [← map_sub]
  calc _ ≤ P * (opC * (y * ‖(y - x) • φ‖ * ‖φ‖)) := (hP _).trans (by gcongr)
    _ ≤ P * (opC * (y * (y - x) * 1)) := by
        have := n (y - x) (by linarith)
        gcongr
    _ = _ := by ring

end

set_option maxHeartbeats 1600000 in
/-- **The third order term along the direction of the resonant mode.** -/
theorem rem_dir {n h : ℕ} (hn : n = 2 * h) (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ z > 0, 4 * z ≤ 1 ∧ ∀ (r : ℝ) (H : Reg (n:ℝ) r), ∀ ζ c, 0 < ζ → ζ ≤ z → |c| ≤ 1 →
      |p1 h (rem H ζ (mode n h 0) (c • mode n h 0)) - c * ζ * (a3c n r * (3 + c ^ 2) / 4)| ≤
        ε * ζ * |c| := by
  obtain ⟨D, D0, z, z0, z1, X⟩ := rem_cubic hn hh
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC := opC_pos
  have nφ : ‖mode n h 0‖ ≤ 1 := by
    refine (norm_mode_le (M := 1) _ _ le_rfl ?_).trans (by norm_num)
    rw [show 2 * ((h:ℤ):ℝ) = n by rw [hn]; push_cast; ring, div_self n0.ne', abs_one]
  have nφ2 : ‖mode n h 0‖ ≤ 2 := nφ.trans one_le_two
  set A := D * z + 64 * opC with hA
  have A0 : 0 < A := by positivity
  set L := 2 * opC with hL
  have L0 : 0 < L := by positivity
  set M := 2 * L + A with hM
  have M0 : 0 < M := by positivity
  set ρ := min 1 (ε / 8 / M) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 := min_le_left _ _
  have ρ2 : ρ * M ≤ ε / 8 := by
    have := min_le_right 1 (ε / 8 / M); rwa [← hρ, le_div_iff₀ M0] at this
  set s₀ := min z (ε / 8 * ρ / (3 * D + 1)) with hs₀
  have s0 : 0 < s₀ := by positivity
  refine ⟨s₀ / 2, by positivity, by linarith [min_le_left z (ε / 8 * ρ / (3 * D + 1))],
    fun r H ζ c h0 hζ hc => ?_⟩
  have sz : s₀ ≤ z := min_le_left _ _
  set φ := mode n h 0 with hφ
  set a := a3c n r with ha
  set f : ℝ → ℝ := fun s => p1 h (opT H (s • φ) φ) with hf
  have ha' : |a| ≤ A := by
    have a1 := X r H z z0 le_rfl
    have a2 := (abs_p1_le h _).trans (mul_le_mul_of_nonneg_left (norm_rem_le H z0 z1 nφ2 nφ2)
      two_pos.le)
    have a3 : |z * a| ≤ D * z ^ 2 + 2 * (32 * opC * z) := by
      have := abs_sub (p1 h (rem H z φ φ)) (p1 h (rem H z φ φ) - z * a)
      rw [sub_sub_cancel] at this
      linarith
    rw [abs_mul, abs_of_pos z0] at a3
    refine le_of_mul_le_mul_left (a3.trans (le_of_eq ?_)) z0
    rw [hA]; ring
  have hlip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2 * z → |f y - f x| ≤ L * (y * (y - x)) :=
    fun x y h0 h' hy => opT_lip H (p1 _) (abs_p1_le _) two_pos.le nφ h0 h' (by linarith)
  have hF : ∀ x, 0 < x → x ≤ 2 * z → |(∫ t in (0:ℝ)..x, f t) - a * x ^ 3 / 4| ≤ D * x ^ 4 / 8 := by
    intro x x0 hx
    have b := X r H (x / 2) (by positivity) (by linarith)
    have e := p_rem H (p1 h) (ζ := x / 2) (c := 1) (by positivity) (by linarith) (by simp) nφ
    rw [one_smul] at e
    have e2 := intervalIntegral.mul_integral_comp_mul_add (a := -1) (b := 1) (f := f) (x / 2) (x / 2)
    rw [show x / 2 * -1 + x / 2 = 0 by ring, show x / 2 * 1 + x / 2 = x by ring] at e2
    have e3 : (∫ t in (-1:ℝ)..1, p1 h (opT H ((x / 2 * (1 + t * 1)) • φ) φ)) =
        ∫ t in (-1:ℝ)..1, f (x / 2 * t + x / 2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      change _ = p1 h (opT H ((x / 2 * t + x / 2) • φ) φ)
      rw [show x / 2 * (1 + t * 1) = x / 2 * t + x / 2 by ring]
    rw [e, e3] at b
    have e4 : (∫ t in (0:ℝ)..x, f t) - a * x ^ 3 / 4 = x ^ 2 / 2 *
        (1 / (2 * (x / 2)) * (∫ t in (-1:ℝ)..1, f (x / 2 * t + x / 2)) - x / 2 * a) := by
      rw [← e2]; field_simp; ring
    rw [e4, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ x ^ 2 / 2 * (D * (x / 2) ^ 2) := by gcongr
      _ = _ := by ring
  have hpt : ∀ s, 0 < s → s ≤ s₀ → |f s - 3 * a / 4 * s ^ 2| ≤ ε / 4 * s ^ 2 := by
    intro s hs hs1
    refine (pointwise_of_avg L0.le D0 ha' hs (hs1.trans sz) ρ0 ρ1 hlip hF).trans ?_
    have : 3 * D * s / ρ ≤ ε / 8 := by
      rw [div_le_iff₀ ρ0]
      have := hs1.trans (min_le_right z _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    rw [mul_comm (ε / 4)]
    gcongr; linarith
  have h41 : 4 * ζ ≤ 1 := by linarith
  have pos : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ 1 + t * c ∧ 1 + t * c ≤ 2 := fun t ht => by
    have : |t * c| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 ht) (abs_nonneg _) hc
    have := abs_le.1 this
    constructor <;> linarith
  have f0 : f 0 = 0 := by simp only [hf, zero_smul, opT_zero_left, map_zero]
  have hpt' : ∀ t ∈ Icc (-1:ℝ) 1, |f (ζ * (1 + t * c)) - 3 * a / 4 * (ζ * (1 + t * c)) ^ 2| ≤
      ε * ζ ^ 2 := fun t ht => by
    obtain ⟨p, q⟩ := pos t ht
    rcases p.eq_or_lt with p | p
    · rw [← p, mul_zero, f0]; simp; positivity
    · refine (hpt _ (by positivity) (by nlinarith)).trans ?_
      have : (ζ * (1 + t * c)) ^ 2 ≤ (ζ * 2) ^ 2 := by gcongr
      nlinarith
  rw [p_rem H (p1 h) h0 h41 hc nφ]
  have cf : ContinuousOn f (Icc 0 (2 * z)) := by
    exact continuousOn_of_lip L0.le z0.le hlip
  have ci : IntervalIntegrable (fun t : ℝ => f (ζ * (1 + t * c))) volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine cf.comp (by fun_prop) fun t ht => ?_
    obtain ⟨p, q⟩ := pos t ht
    exact ⟨by positivity, by nlinarith⟩
  have iic : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume (-1) 1 := fun h =>
    h.intervalIntegrable _ _
  have I2 : (∫ t in (-1:ℝ)..1, 3 * a / 4 * (ζ * (1 + t * c)) ^ 2) =
      3 * a / 4 * ζ ^ 2 * (2 + 2 * c ^ 2 / 3) := by
    have : ∀ t : ℝ, 3 * a / 4 * (ζ * (1 + t * c)) ^ 2 =
        3 * a / 4 * ζ ^ 2 * (1 + 2 * c * t + c ^ 2 * t ^ 2) := fun t => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (iic (by fun_prop))
      (iic (by fun_prop)), intervalIntegral.integral_add (iic (by fun_prop)) (iic (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_id]
    simp; left; ring
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := fun t : ℝ => f (ζ * (1 + t * c)) - 3 * a / 4 * (ζ * (1 + t * c)) ^ 2)
    (C := ε * ζ ^ 2) fun t ht => by
      rw [uIoc_of_le (by norm_num)] at ht
      exact hpt' t ⟨ht.1.le, ht.2⟩
  rw [intervalIntegral.integral_sub ci (iic (by fun_prop)), I2, Real.norm_eq_abs,
    show |(1:ℝ) - -1| = 2 by norm_num] at b
  have e : c / (2 * ζ) * (∫ t in (-1:ℝ)..1, f (ζ * (1 + t * c))) - c * ζ * (a * (3 + c ^ 2) / 4) =
      c / (2 * ζ) * ((∫ t in (-1:ℝ)..1, f (ζ * (1 + t * c))) -
        3 * a / 4 * ζ ^ 2 * (2 + 2 * c ^ 2 / 3)) := by
    field_simp
  change |c / (2 * ζ) * (∫ t in (-1:ℝ)..1, f (ζ * (1 + t * c))) - _| ≤ _
  rw [e, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * ζ)]
  calc _ ≤ |c| / (2 * ζ) * (ε * ζ ^ 2 * 2) := by gcongr
    _ = _ := by field_simp

end FixedWidths
