module

public import FixedWidths.CubicCoef
public import FixedWidths.CubicSolve
public import FixedWidths.LoopNear
public import FixedWidths.BLScale

@[expose] public section

/-!
# Noncircular bodies with the chord measure of the disc

For every even resonant order `n` and every exponent slightly above the root there is a noncircular
body, arbitrarily close to the disc, with the same chord measure as the disc.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

section
variable {j r : ℝ} (H : Reg j r)

/-- The averaged remainder depends continuously on the amplitude. -/
lemma continuousOn_rem {z : ℝ} (hz : 4 * z ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    ContinuousOn (fun ζ => rem H ζ u w) (Ioc 0 z) := by
  have hC := opC_pos
  have h1 : ContinuousOn (fun ζ : ℝ => 1 / (2 * ζ)) (Ioc 0 z) :=
    continuousOn_const.div (by fun_prop) fun ζ hζ => by have := hζ.1; positivity
  have : LipschitzOnWith (Real.toNNReal (opC * 16))
      (fun ζ : ℝ => ∫ t in (-1:ℝ)..1, opT H (ζ • (u + t • w)) w) (Ioc 0 z) := by
    refine LipschitzOnWith.of_dist_le_mul fun ζ h ζ' h' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      ← intervalIntegral.integral_sub (intT H h.1.le (by linarith [h.2]) hu hw)
        (intT H h'.1.le (by linarith [h'.2]) hu hw)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := opC * (1 * (‖ζ - ζ'‖ * 4) * 2)) fun t ht => ?_).trans_eq (by norm_num; ring)
    rw [uIoc_of_le (by norm_num)] at ht
    have ht' : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
    refine (norm_opT_sub_le H le_rfl
      ((norm_seg_le h.1.le hu hw ht').trans (by linarith [h.2]))
      ((norm_seg_le h'.1.le hu hw ht').trans (by linarith [h'.2])) w).trans ?_
    have e : ‖u + t • w‖ ≤ 4 := by
      have : ‖t • w‖ ≤ 1 * 2 := by rw [norm_smul, Real.norm_eq_abs]; gcongr
      linarith [norm_add_le u (t • w)]
    rw [← sub_smul, norm_smul]
    gcongr
  exact h1.smul this.continuousOn

end

/-- The data of the reduced equation at the disc, with constants which depend on the order only. -/
theorem exists_red {n h : ℕ} (hn : n = 2 * h) (hh : 1 ≤ h) :
    ∃ C z, 1 ≤ C ∧ 0 < z ∧ 4 * z ≤ 1 ∧ ∀ (r : ℝ) (H : Reg (n:ℝ) r)
      (hr : NearRes (2 * h) (2 * r + 3)),
      Red C z (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) (p1 h) (a3c n r) (b3c n r) := by
  have hj : (n:ℝ) = 2 * h := by rw [hn]; push_cast; ring
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨D, D0, z, z0, z1, HD⟩ := rem_cubic hn hh
  have hl := lamC_pos
  have hC := opC_pos
  have a1 : 0 < lamC * n := by positivity
  have hφ : ‖mode (n:ℝ) h 0‖ ≤ 1 := by
    have := norm_mode_le (j := n) (M := 1) h 0 le_rfl (by
      rw [hj, Int.cast_natCast, div_self (by rw [← hj]; exact n0.ne'), abs_one])
    simpa using this
  have hφ2 : ‖mode (n:ℝ) h 0‖ ≤ 2 := hφ.trans one_le_two
  refine ⟨2 + lamC * n + 32 * opC + D, z, by linarith, z0, z1, fun r H hr => ?_⟩
  exact
    { hC := by linarith
      hφ := hφ
      hL := fun y => (NearRes.norm_Lam_le H hh hr hj y).trans (by gcongr; linarith)
      hB := fun v w => (norm_opB_le H v w).trans (by gcongr; linarith)
      hS0 := fun ζ h0 h1 => (norm_rem_le H h0 (by linarith) hφ2 hφ2).trans (by gcongr; linarith)
      hS := fun ζ h0 h1 u u' hu hu' => by
        refine (norm_rem_sub_le H h0 (by linarith) hu hu' hu hu').trans ?_
        have : 0 ≤ ζ * ‖u - u'‖ := by positivity
        nlinarith
      hSc := fun u hu => continuousOn_rem H z1 hu hu
      hp := fun y => (abs_p1_le h y).trans (by gcongr; linarith)
      hpB := (quad_term H hn hh hr).1
      hpS := fun ζ h0 h1 => (HD r H ζ h0 h1).trans (by gcongr; linarith)
      hb := (quad_term H hn hh hr).2 }

section
variable {n h : ℕ} {r C z : ℝ} (H : Reg (n:ℝ) r)

/-- A solution of the reduced equation gives a field with the product of the disc. -/
theorem opF_of_sol (hn : n = 2 * h) (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) {a b : ℝ}
    (hz : 4 * z ≤ 1)
    (R : Red C z (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) (p1 h) a b)
    {ζ : ℝ} (h0 : 0 < ζ) (hζ : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e : YS} (he : ‖e‖ ≤ 8 * C)
    (hG : Red.GR (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) ζ e = e)
    (hm : ζ * p1 h e = Phi (2 * r + 3) n / (n:ℝ) ^ 2) (x : ℝ) :
    opF n r ((2 * ζ) • Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e) x = opF n r 0 x := by
  have hj : (n:ℝ) = 2 * h := by rw [hn]; push_cast; ring
  have h4 : 4 * ζ ≤ 1 := by linarith
  have w2 := R.norm_wR h0 h1 he
  have e2 : p2 h e = 0 := by
    have key : rfY e = e := by
      refine (R.sol_unique h0 hζ h1 he ((norm_rfY_le e).trans he) hG ?_).symm
      have ew : Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ (rfY e) =
          rf (Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e) := by
        rw [Red.wR, Red.wR, NearRes.Lam_rf H hh hr hj, map_add, map_smul, rf_mode, neg_zero]
      rw [Red.GR, ew, rem_rf H h0 h4 w2 w2, opBL_apply, opB_rf, ← map_add, ← map_neg]
      exact congrArg rfY hG
    have := p2_rfY hh e
    rw [key] at this; linarith
  set w := Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e with hw
  have jw : IsJet (n:ℝ) w := (isJet_mode H.j0 _ _).add ((NearRes.isJet_Lam H hh hr hj e).smul _)
  have key : opN H 0 w + ζ • opB H w w + ζ • rem H ζ w w = 0 := by
    have c1 : opN H 0 w = ζ • e := by
      have c2 : opN H 0 (mode n h 0) = (ζ * p1 h e) • cosY h 0 := by
        rw [opN_modeY, hm]; congr 3; omega
      rw [hw, Red.wR, opN_add, opN_smul, NearRes.opL_Lam, prP_eq hh, e2, c2, zero_smul, add_zero,
        smul_sub, smul_smul]
      abel
    have c3 : e = -(opB H w w + rem H ζ w w) := hG.symm
    rw [c1]
    conv_lhs => rw [c3]
    rw [smul_neg, smul_add]; abel
  have := opF_seg H h0 h4 w2 w2 jw jw x
  rw [key, sub_self, ← add_smul, ← two_mul, ContinuousMap.zero_apply, mul_zero] at this
  linarith

/-- The field given by a solution is not circular. -/
theorem exists_jet_of_sol (hn : n = 2 * h) (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) {a b : ℝ}
    (hz : 4 * z ≤ 1)
    (R : Red C z (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) (p1 h) a b)
    {ζ δ : ℝ} (b2 : ζ ≤ 1 / 16) (h0 : 0 < ζ) (hζ : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) (hδ : 16 * ζ ≤ δ)
    {e : YS} (he : ‖e‖ ≤ 8 * C)
    (hG : Red.GR (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) ζ e = e)
    (hm : ζ * p1 h e = Phi (2 * r + 3) n / (n:ℝ) ^ 2) :
    ∃ v : JS, IsJet (n:ℝ) v ∧ ‖v‖ ≤ 1 / 4 ∧ 4 * ‖v‖ / (n:ℝ) ^ 2 ≤ δ ∧
      (∀ x : ℝ, opF n r v x = opF n r 0 x) ∧ 0 < (v ((0:ℝ) : Circ)).1 ∧
      (v ((π / n : ℝ) : Circ)).1 < 0 := by
  have hj : (n:ℝ) = 2 * h := by rw [hn]; push_cast; ring
  have n1 : (1:ℝ) ≤ n := H.j1
  have n0 := H.j0
  have hF := opF_of_sol H hn hh hr hz R h0 hζ h1 he hG hm
  have w2 := R.norm_wR h0 h1 he
  have wc := R.norm_corr h0 he
  set l := ζ • NearRes.Lam H hh hr e with hl
  have hw : Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e = mode n h 0 + l := rfl
  rw [hw] at hF w2
  set v : JS := (2 * ζ) • (mode n h 0 + l) with hv
  have jv : IsJet (n:ℝ) v :=
    ((isJet_mode H.j0 _ _).add ((NearRes.isJet_Lam H hh hr hj e).smul _)).smul _
  have nv : ‖v‖ ≤ 4 * ζ := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 2 * ζ * 2 := by gcongr
      _ = _ := by ring
  have nl : ∀ x : ℝ, |(l x).1| ≤ 2 / 3 := fun x => by
    refine ((norm_fst_le _).trans (l.norm_coe_le_norm _)).trans (wc.trans ?_)
    linarith
  have hd : 4 * ‖v‖ / (n:ℝ) ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ n1
    nlinarith [norm_nonneg v]
  refine ⟨v, jv, by linarith, hd, hF, ?_, ?_⟩
  · have : (v ((0:ℝ) : Circ)).1 = 2 * ζ * (1 + (l ((0:ℝ) : Circ)).1) := by
      change (2 * ζ) * ((mode n h 0 ((0:ℝ) : Circ)).1 + _) = _
      rw [mode_coe]; simp
    rw [this]
    have := (abs_le.1 (nl 0)).1
    exact mul_pos (by positivity) (by linarith)
  · have : (v ((π / n : ℝ) : Circ)).1 = 2 * ζ * (-1 + (l ((π / n : ℝ) : Circ)).1) := by
      change (2 * ζ) * ((mode n h 0 ((π / n : ℝ) : Circ)).1 + _) = _
      rw [mode_coe]
      simp only [Int.cast_natCast, add_zero, ← hj, mul_div_cancel₀ _ n0.ne', cos_pi]
    rw [this]
    have := (abs_le.1 (nl (π / n))).2
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

end

section
variable {j r : ℝ} (H : Reg j r)
include H

lemma wulff_zero : wulff (jh j (0:JS)) = Metric.closedBall 0 1 := by
  have U := isSmoothSupp H (v := 0) IsJet.zero (by simp)
  exact U.isBody_wulff.eq_of_supp isBody_disc fun θ => by
    rw [U.supp_wulff, supp_disc]; simp [jh]

lemma opF_zero (x y : Circ) : opF j r 0 x = opF j r 0 y := by
  unfold opF pt; simp

/-- A field with the product of the disc and with values of both signs gives a noncircular body with
the chord measure of the disc. -/
theorem body_of_jet {v : JS} {δ x₀ x₁ : ℝ} (jv : IsJet j v) (nv : ‖v‖ ≤ 1 / 4)
    (hd : 4 * ‖v‖ / j ^ 2 ≤ δ) (hF : ∀ x : ℝ, opF j r v x = opF j r 0 x)
    (hx₀ : 0 < (v (x₀ : Circ)).1) (hx₁ : (v (x₁ : Circ)).1 < 0) :
    Admissible δ (wulff (jh j v)) ∧ SameChord (2 * r + 3) (wulff (jh j v)) (Metric.closedBall 0 1) ∧
      (∀ θ, supp (wulff (jh j v)) θ = jh j v θ) ∧
      (∃ x y, width (wulff (jh j v)) x ≠ width (wulff (jh j v)) y) ∧
      ¬ Similar (wulff (jh j v)) (Metric.closedBall 0 1) := by
  have j0 := H.j0
  have δ0 : 0 ≤ δ := le_trans (by positivity) hd
  obtain ⟨A1, -, A3, -⟩ := pair_of_jets H (θ := (Fin.elim0 : Fin 0 → ℝ)) (δ := δ) jv IsJet.zero
    nv (by simp) hd (by simpa using δ0) hF (fun i => i.elim0)
  have V := isSmoothSupp H jv nv
  rw [wulff_zero H] at A3
  have sv : ∀ θ, supp (wulff (jh j v)) θ = jh j v θ := V.supp_wulff
  have pv : Function.Periodic (supp (wulff (jh j v))) π := fun x => by
    rw [sv, sv, jh_per]
  set κ := min ((v (x₀ : Circ)).1 / j ^ 2) (-(v (x₁ : Circ)).1 / j ^ 2) with hκ
  have κ0 : 0 < κ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have s0 : 1 + κ ≤ supp (wulff (jh j v)) x₀ := by
    rw [sv, jh]; linarith [min_le_left ((v (x₀ : Circ)).1 / j ^ 2) (-(v (x₁ : Circ)).1 / j ^ 2)]
  have s1 : supp (wulff (jh j v)) x₁ ≤ 1 - κ := by
    have := min_le_right ((v (x₀ : Circ)).1 / j ^ 2) (-(v (x₁ : Circ)).1 / j ^ 2)
    rw [neg_div] at this
    rw [sv, jh]; rw [hκ, neg_div]; linarith
  refine ⟨A1, A3, sv, ⟨x₀, x₁, ?_⟩, ?_⟩
  · rw [width, width, pv, pv]; intro h; linarith
  · refine not_similar_of_far V.isBody_wulff isBody_disc pv (fun x => by simp only [supp_disc]) κ0
      fun ρ s α _ _ => ?_
    simp only [supp_disc, mul_one]
    rcases le_total ρ 1 with h | h
    · exact ⟨x₀, le_trans (by linarith) (le_abs_self _)⟩
    · exact ⟨x₁, le_trans (by linarith) (neg_le_abs _)⟩

end

/-- The gap between the coefficients is continuous on the right half line. -/
lemma continuousOn_coef {n : ℕ} (r₀ : ℝ) (h : 2 ≤ r₀) (hD : Phi (2 * r₀ + 3) (2 * n) ≠ 0) :
    ContinuousAt (fun r => b3c n r - a3c n r) r₀ := by
  have hT : ∀ l, ContinuousAt (fun r => T (2 * r + 3) l) r₀ := fun l =>
    ContinuousAt.comp (f := fun r : ℝ => 2 * r + 3) (g := fun q => T q l)
      ((continuousOn_T l).continuousAt (Ioi_mem_nhds (by linarith))) (by fun_prop)
  have hP : ContinuousAt (fun r => Phi (2 * r + 3) (2 * n)) r₀ :=
    ContinuousAt.comp (f := fun r : ℝ => 2 * r + 3) (g := fun q => Phi q (2 * n))
      ((continuousOn_Phi _).continuousAt (Ioi_mem_nhds (by linarith))) (by fun_prop)
  have hM : ∀ p s : ℤ, ContinuousAt (fun r => mixed (2 * r + 3) p s) r₀ := fun p s => by
    have h1 := hT p.natAbs
    have h2 := hT s.natAbs
    have h3 := hT (p + s).natAbs
    have h4 := hT 1
    unfold mixed Tz
    fun_prop
  have d1 : 2 * r₀ - 1 ≠ 0 := by linarith
  have d2 : 4 * (2 * r₀ - 1) ≠ 0 := by simpa using d1
  have d3 : 2 * r₀ + 3 ≠ 0 := by linarith
  have V0 : ContinuousAt (fun r => v0 (n:ℝ) r) r₀ := by
    unfold v0; exact ContinuousAt.div (by fun_prop) (by fun_prop) d2
  have V1 : ContinuousAt (fun r => v1 (n:ℝ) r) r₀ := by
    unfold v1; exact ContinuousAt.div (by fun_prop) (by fun_prop) d1
  have V2 : ContinuousAt (fun r => v2 (n:ℝ) r) r₀ := by
    unfold v2; exact ContinuousAt.div (by fun_prop) (by fun_prop) d2
  have A : ContinuousAt (fun r => a3c n r) r₀ := by
    unfold a3c
    refine ContinuousAt.mul ?_ (((V0.mul (hT _)).add (V1.mul (hT _))).add (V2.mul (hT _)))
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        div_zero]; exact continuousAt_const
    · have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      exact continuousAt_const.div (by fun_prop) (mul_ne_zero (by positivity) (by linarith))
  have B : ContinuousAt (fun r => b3c n r) r₀ := by
    unfold b3c
    exact continuousAt_const.mul ((((hM _ _).mul (hM _ _)).div hP hD).add
      ((continuousAt_const.mul ((hM _ _).mul (hM _ _))).div (by fun_prop) d3))
  exact B.sub A

/-- The fields of the noncircular solutions above a root. -/
theorem exists_noncircular_jet {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ q, q₀ < q → q < q₀ + ε → ∃ r, q = 2 * r + 3 ∧ Reg (n:ℝ) r ∧
      ∃ v : JS, IsJet (n:ℝ) v ∧ ‖v‖ ≤ 1 / 4 ∧ 4 * ‖v‖ / (n:ℝ) ^ 2 ≤ δ ∧
      (∀ x : ℝ, opF n r v x = opF n r 0 x) ∧ 0 < (v ((0:ℝ) : Circ)).1 ∧
      (v ((π / n : ℝ) : Circ)).1 < 0 := by
  obtain ⟨h, hnh⟩ := hn.two_dvd
  have hh : 1 ≤ h := by omega
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast h2
  have n0 : (0:ℝ) < n := by linarith
  have q7 := seven_le hn h2 hq
  have qu := resonant_le hn hq
  have hD : Phi q₀ (2 * n) ≠ 0 := by
    have := Phi_strictAnti (q := q₀) (by linarith) n (n := h) (by omega)
    rw [← hnh, ← two_mul, hq.2] at this
    exact this.ne
  obtain ⟨r₀, rfl⟩ : ∃ r, q₀ = 2 * r + 3 := ⟨(q₀ - 3) / 2, by ring⟩
  have H₀ := reg_of_resonant hn h2 hq
  -- the gap
  have hk := (kappa_bounds hn h2 hq).2
  have c0 : 1 / 10 ≤ b3c n r₀ - a3c n r₀ := by
    have := coef_at_root hn h2 hq hD
    have e : 4 / (n:ℝ) ^ 6 * kappa (2 * r₀ + 3) n ≤ 4 / (n:ℝ) ^ 6 * (-(1 / 40) * ((n:ℝ) ^ 2) ^ 3) := by
      gcongr
    have e' : 4 / (n:ℝ) ^ 6 * (-(1 / 40) * ((n:ℝ) ^ 2) ^ 3) = -(1 / 10) := by
      field_simp; norm_num
    linarith
  obtain ⟨C, z, hC, z0, z1, HR⟩ := exists_red hnh hh
  obtain ⟨ζ₀, ζ0, hζz, hζC, HS⟩ := exists_reduced_zero (V := JS) (Y := YS) hC z0
    (show (0:ℝ) < 1 / 20 by norm_num)
  set ζ₁ := min ζ₀ (min (1 / 16) (δ / 16)) with hζ₁
  have ζ1 : 0 < ζ₁ := by positivity
  have E1 : ∀ᶠ r in 𝓝 r₀, 1 / 20 < b3c n r - a3c n r :=
    (continuousOn_coef r₀ H₀.r2 hD).eventually (lt_mem_nhds (by linarith))
  have E2 : ∀ᶠ r in 𝓝 r₀, Phi (2 * r + 3) n < min (1 / 4) ((n:ℝ) ^ 2 * (ζ₁ ^ 2 / 80)) := by
    have : ContinuousAt (fun r => Phi (2 * r + 3) n) r₀ :=
      ContinuousAt.comp (f := fun r : ℝ => 2 * r + 3) (g := fun q => Phi q n)
        ((continuousOn_Phi _).continuousAt (Ioi_mem_nhds (by linarith))) (by fun_prop)
    refine this.eventually (gt_mem_nhds ?_)
    change Phi (2 * r₀ + 3) n < _
    rw [hq.2]; positivity
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (E1.and E2)
  refine ⟨min 1 ε, by positivity, fun q hq1 hq2 => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  have m1 := min_le_left 1 ε
  have m2 := min_le_right 1 ε
  obtain ⟨g1, g2⟩ := hε (y := r) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have g3 := g2.trans_le (min_le_left _ _)
  have g4 := g2.trans_le (min_le_right _ _)
  have H : Reg (n:ℝ) r := ⟨n2, by linarith [H₀.lo], by linarith⟩
  have qn : 2 * (n:ℝ) + 1 ≤ 2 * r₀ + 3 := by
    have := resonant_ge hn h2 hq
    rcases h2.eq_or_lt with h | h
    · rw [← h]; push_cast; linarith
    · have : 4 ≤ n := by omega
      have : (4:ℝ) ≤ n := by exact_mod_cast this
      nlinarith
  have pos := Phi_slope hn (by linarith) qn hq1.le
  rw [hq.2] at pos
  have hr : NearRes (2 * h) (2 * r + 3) := by
    rw [← hnh]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_of_pos (by linarith)]; linarith
  have R := HR r H hr
  obtain ⟨ζ, a0, a1, e, he, hG, hm⟩ := HS R g1.le ζ₁ ζ1 (min_le_left _ _)
    (Phi (2 * r + 3) n / (n:ℝ) ^ 2) (div_pos (by linarith) (by positivity)) (by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)
  have b1 : ζ ≤ ζ₀ := a1.trans (min_le_left _ _)
  have b2 : ζ ≤ 1 / 16 := a1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : ζ ≤ δ / 16 := a1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have b4 : 12 * C ^ 2 * ζ ≤ 1 := le_trans (by gcongr) hζC
  exact ⟨r, rfl, H, exists_jet_of_sol H hnh hh hr z1 R b2 a0 (b1.trans hζz) b4 (by linarith) he hG hm⟩

/-- **Noncircular bodies with the chord measure of the disc.** For every even resonant order and
every exponent slightly above the root there is a noncircular body in any prescribed neighbourhood
of the disc whose unnormalised chord measure is that of the unit disc. Its width is not constant. -/
theorem exists_noncircular {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ q, q₀ < q → q < q₀ + ε →
      ∃ K, Admissible δ K ∧ SameChord q K (Metric.closedBall 0 1) ∧
        (∃ x y, width K x ≠ width K y) ∧ ¬ Similar K (Metric.closedBall 0 1) := by
  obtain ⟨ε, ε0, X⟩ := exists_noncircular_jet hn h2 hq hδ
  refine ⟨ε, ε0, fun q h1 h2 => ?_⟩
  obtain ⟨r, rfl, H, v, a1, a2, a3, a4, a5, a6⟩ := X q h1 h2
  obtain ⟨b1, b2, -, b3, b4⟩ := body_of_jet H a1 a2 a3 a4 a5 a6
  exact ⟨_, b1, b2, b3, b4⟩

/-- **One observation is not enough.** Slightly above a root there is a rotation orbit of bodies with
the chord measure of the disc, such that every real observation which is continuous along the orbit
takes the same value at two different centred bodies of the orbit. -/
theorem exists_orbit_one_observation {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ}
    (hq : IsResonant n q₀) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ q, q₀ < q → q < q₀ + ε →
      ∃ K : ℝ → Set Plane, (∀ α, Admissible δ (K α) ∧ SameChord q (K α) (Metric.closedBall 0 1) ∧
          ¬ Similar (K α) (Metric.closedBall 0 1)) ∧
        (∀ α θ, supp (K α) θ = supp (K 0) (θ + α)) ∧
        ∀ P : Set Plane → ℝ, Continuous (fun α => P (K α)) → ∃ α β, K α ≠ K β ∧ P (K α) = P (K β) := by
  obtain ⟨ε, ε0, X⟩ := exists_noncircular_jet hn h2 hq hδ
  refine ⟨ε, ε0, fun q h1 h2 => ?_⟩
  obtain ⟨r, rfl, H, v, a1, a2, a3, a4, a5, a6⟩ := X q h1 h2
  have j0 := H.j0
  have B := fun α : ℝ => body_of_jet H (v := sh α v) (δ := δ) (x₀ := 0 - α) (x₁ := π / n - α)
    (isJet_sh a1 α) ((norm_sh_le α v).trans a2)
    (le_trans (by gcongr; exact norm_sh_le α v) a3)
    (fun x => by rw [opF_sh, a4]; exact opF_zero H _ _)
    (by rw [sh_coe, sub_add_cancel]; exact a5) (by rw [sh_coe, sub_add_cancel]; exact a6)
  refine ⟨fun α => wulff (jh n (sh α v)), fun α => ⟨(B α).1, (B α).2.1, (B α).2.2.2.2⟩,
    fun α θ => ?_, fun P hP => ?_⟩
  · rw [(B α).2.2.1, (B 0).2.2.1, jh, jh, sh_coe, sh_coe, add_zero]
  set f : ℝ → ℝ := fun α => P (wulff (jh n (sh α v))) with hf
  have pf : Function.Periodic f π := fun α => by
    have : sh (α + π) v = sh α v := by
      ext x : 1
      rw [sh_apply, sh_apply, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [hf, this]
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 pi_pos.le) (hP.continuousOn (s := Icc 0 π))
  have hm' : ∀ x, f x ≤ f m := fun x => by
    obtain ⟨y, hy, e⟩ := pf.exists_mem_Ico₀ pi_pos x
    rw [e]; exact hm (Ico_subset_Icc_self hy)
  have cg : Continuous fun α => f α - f (α + π / n) := hP.sub (hP.comp (continuous_add_const _))
  obtain ⟨α, hα⟩ := mem_range_of_exists_le_of_exists_ge cg
    ⟨m - π / n, by rw [sub_add_cancel]; linarith [hm' (m - π / n)]⟩ ⟨m, by linarith [hm' (m + π / n)]⟩
    (c := 0)
  refine ⟨α, α + π / n, fun h => ?_, sub_eq_zero.1 hα⟩
  have e := congrArg (fun K => supp K (0 - α)) h
  simp only [(B α).2.2.1, (B (α + π / n)).2.2.1, jh, sh_coe] at e
  rw [sub_add_cancel, show 0 - α + (α + π / n) = π / n by ring] at e
  have e1 := div_pos a5 (pow_pos j0 2)
  have e2 := div_neg_of_neg_of_pos a6 (pow_pos j0 2)
  linarith

end FixedWidths
