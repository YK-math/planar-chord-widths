module
public import FixedWidths.WidthError

/-!
# The pair attached to two bodies, and widths known up to an error

`exists_pair` turns two bodies with the same chord measure into the analytic data of `Pair`.
`exists_width_error` is the quantitative form of the identification theorem when the chord measures
agree and the widths in two directions are known up to `w`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
open Jet

/-- The analytic pair attached to two bodies with the same chord measure. -/
theorem exists_pair {q r e R1 R2 : ℝ} {K L : Set Plane} (hK : IsBody K) (hL : IsBody L) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e < 1) (q7 : 7 ≤ q) (he : e * q ≤ 1)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R1 (supp K)) (gL : Good (r * (1 - e)) (r * (1 + e)) R2 (supp L))
    (hs : SameChord q K L) : ∃ (R : ℝ) (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (ν : ℕ → ℝ),
      Pair ((q - 3) / 2) e √q R (fun t => r⁻¹ * supp K t) (fun t => r⁻¹ * supp L t)
        (fun n => trig (cc n) (nn n) 0) ν := by
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  have Q2 : √q ^ 2 = q := sq_sqrt (by linarith)
  have Q0 : 0 < √q := sqrt_pos.2 (by linarith)
  have hc : 0 < 1 - e := by linarith
  have g0 := (gK.scale r0 hc).weaken (div_le_div_of_nonneg_right (le_max_left R1 R2) r0.le)
  have g1 := (gL.scale r0 hc).weaken (div_le_div_of_nonneg_right (le_max_right R1 R2) r0.le)
  choose cc nn hnn hker using fun n : ℕ => exists_ker (ν := 1 / ((n:ℝ) + 1)) (by positivity)
  have νl : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sc : ∀ (g : ℝ → ℝ) (hg : Continuous g) (hg' : Continuous fun t => r⁻¹ * g t) (n : ℕ) (θ : ℝ),
      F p (conv (fun t => r⁻¹ * g t) hg' (trig (cc n) (nn n) 0)) θ =
      r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 * F p (conv g hg (trig (cc n) (nn n) 0)) θ := fun g hg hg' n θ => by
    refine F_scale _ _ θ (inv_pos.2 r0) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · show ∫ s in (0:ℝ)..2 * π, r⁻¹ * g s * _ = r⁻¹ * ∫ s in (0:ℝ)..2 * π, g s * _
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
    · show ∫ s in (0:ℝ)..2 * π, r⁻¹ * g s * _ = r⁻¹ * ∫ s in (0:ℝ)..2 * π, g s * _
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
    · show ∫ s in (0:ℝ)..2 * π, r⁻¹ * g s * _ = r⁻¹ * ∫ s in (0:ℝ)..2 * π, g s * _
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
  refine ⟨max R1 R2 / r, cc, nn, fun n : ℕ => 1 / ((n:ℝ) + 1),
    { g0 := g0
      g1 := g1
      e0 := e0
      hQ := by nlinarith
      hQ7 := by rw [Q2]; exact q7
      he := by rw [div_pow, one_pow, le_div_iff₀ (by positivity), Q2]; exact he
      hp := by rw [Q2]; exact hq
      ν0 := fun n => by positivity
      νl := νl
      k := hker
      weak := fun v hv hvp => by
        have t := (tendsto_F_sub hK hL gK gL hs hp hq νl (fun n => by positivity) hker hv hvp).const_mul
          (r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2)
        rw [mul_zero] at t
        refine t.congr fun n => ?_
        rw [mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        simp only [sc _ gK.cont, sc _ gL.cont]
        congr 1 <;> exact intervalIntegral.integral_congr fun θ _ => by ring }⟩

/-- A periodic function without first harmonic which is close to a first harmonic is small. -/
lemma abs_le_of_near_harmonic {f : ℝ → ℝ} (hf : Continuous f) (fp : Function.Periodic f (2 * π)) {a b B : ℝ}
    (hc : ∫ θ in (0:ℝ)..2 * π, f θ * cos θ = 0) (hs : ∫ θ in (0:ℝ)..2 * π, f θ * sin θ = 0)
    (h : ∀ t ∈ Icc 0 (2 * π), |f t - (a * cos t + b * sin t)| ≤ B) (t : ℝ) : |f t| ≤ 5 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 ⟨le_rfl, two_pi_pos.le⟩)
  have key : ∀ (u : ℝ → ℝ), Continuous u → (∀ x, |u x| ≤ 1) →
      |∫ θ in (0:ℝ)..2 * π, (f θ - (a * cos θ + b * sin θ)) * u θ| ≤ B * (2 * π) := fun u hu h1 => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := B)
      (f := fun θ => (f θ - (a * cos θ + b * sin θ)) * u θ) fun x hx => by
        rw [uIoc_of_le two_pi_pos.le] at hx
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (h1 x)).trans (h x ⟨hx.1.le, hx.2⟩)
    rwa [sub_zero, abs_of_pos two_pi_pos] at this
  have ec : ∫ θ in (0:ℝ)..2 * π, cos θ * cos θ = π := by
    have := integral_cos_sq (a := 0) (b := 2 * π)
    simp only [← sq]; rw [this]; simp
  have es : ∫ θ in (0:ℝ)..2 * π, sin θ * sin θ = π := by
    have := integral_sin_sq (a := 0) (b := 2 * π)
    simp only [← sq]; rw [this]; simp
  have esc : ∫ θ in (0:ℝ)..2 * π, sin θ * cos θ = 0 := by
    have := integral_sin_mul_cos₁ (a := 0) (b := 2 * π)
    rw [this]; simp
  have k1 := key cos continuous_cos abs_cos_le_one
  have k2 := key sin continuous_sin abs_sin_le_one
  have e1 : ∫ θ in (0:ℝ)..2 * π, (f θ - (a * cos θ + b * sin θ)) * cos θ = -(a * π) := by
    have : ∀ θ, (f θ - (a * cos θ + b * sin θ)) * cos θ = f θ * cos θ - (a * (cos θ * cos θ) + b * (sin θ * cos θ)) :=
      fun θ => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, ec, esc]
    ring
  have e2 : ∫ θ in (0:ℝ)..2 * π, (f θ - (a * cos θ + b * sin θ)) * sin θ = -(b * π) := by
    have : ∀ θ, (f θ - (a * cos θ + b * sin θ)) * sin θ = f θ * sin θ - (a * (sin θ * cos θ) + b * (sin θ * sin θ)) :=
      fun θ => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs, es, esc]
    ring
  rw [e1, abs_neg, abs_mul, abs_of_pos pi_pos] at k1
  rw [e2, abs_neg, abs_mul, abs_of_pos pi_pos] at k2
  have ha : |a| ≤ 2 * B := le_of_mul_le_mul_right (by linarith) pi_pos
  have hb : |b| ≤ 2 * B := le_of_mul_le_mul_right (by linarith) pi_pos
  obtain ⟨y, hy, hyt⟩ := fp.exists_mem_Ico₀ two_pi_pos t
  rw [hyt]
  have h1 := abs_le.1 (h y ⟨hy.1, hy.2.le⟩)
  have h2 : |a * cos y| ≤ 2 * B := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ha
  have h3 : |b * sin y| ≤ 2 * B := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hb
  have h2 := abs_le.1 h2; have h3 := abs_le.1 h3
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

namespace Pair
variable {p e Q R : ℝ} {h0 h1 : ℝ → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ} (Y : Pair p e Q R h0 h1 φ ν) {M : ℝ}

/-- The full difference is controlled by the size once both functions are centred. -/
theorem Size.abs_f_le (Z : Y.Size M) (hc : ∫ θ in (0:ℝ)..2 * π, Y.f θ * cos θ = 0)
    (hs : ∫ θ in (0:ℝ)..2 * π, Y.f θ * sin θ = 0) (t : ℝ) : |Y.f t| ≤ 660 * (Q ^ 2 * M) := by
  have h : ∀ t ∈ Icc 0 (2 * π), |Y.f t - (Y.f 0 * cos t + Y.f (π / 2) * sin t)| ≤ 132 * (Q ^ 2 * M) := fun t ht => by
    refine le_of_tendsto (((Y.tendsto_fN t).sub (((Y.tendsto_fN 0).mul_const _).add
      ((Y.tendsto_fN (π / 2)).mul_const _))).abs) (Eventually.of_forall fun N => ?_)
    have h1 := abs_le.1 (Z.near_harmonic Y N t ht)
    have h2 := Z.near_harmonic Y N (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
    rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, zero_add] at h2
    have h3 : |((Y.fN N).f0 (π / 2) - (Y.fN N).f1 0) * sin t| ≤ 66 * (Q ^ 2 * M) := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h2
    have h3 := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  exact (abs_le_of_near_harmonic Y.cf' Y.fper hc hs h t).trans (by linarith)

end Pair

/-- The numerical facts about an even root used below. -/
lemma root_facts {j : ℕ} {q : ℝ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j q) :
    (2:ℝ) ≤ j ∧ 8 ≤ (j:ℝ) ^ 3 ∧ 7 ≤ q ∧ q ≤ 2 * (j:ℝ) ^ 2 ∧ q ≤ (j:ℝ) ^ 3 ∧ √q ^ 2 = q ∧ 0 < √q ∧ √q ≤ 2 * j ∧
      √q ^ 3 ≤ 4 * (j:ℝ) ^ 3 := by
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have q7 := seven_le_resonant hj2 hr
  have q2 := resonant_le hj hr
  have Q2 : √q ^ 2 = q := sq_sqrt (by linarith)
  have Q0 : 0 < √q := sqrt_pos.2 (by linarith)
  have Qj : √q ≤ 2 * j := by nlinarith
  have j3 : 2 * (j:ℝ) ^ 2 ≤ (j:ℝ) ^ 3 := by nlinarith [sq_nonneg (j:ℝ)]
  refine ⟨jr, by nlinarith, q7, by linarith, by linarith, Q2, Q0, Qj, ?_⟩
  calc √q ^ 3 = √q ^ 2 * √q := by ring
    _ ≤ 2 * (j:ℝ) ^ 2 * (2 * j) := by rw [Q2]; gcongr; linarith
    _ = _ := by ring

/-- Two scales which are close can be replaced by one. -/
lemma Good.rescale {r rL δ R : ℝ} {g : ℝ → ℝ} (h : Good (rL * (1 - 2 * δ)) (rL * (1 + 2 * δ)) R g) (r0 : 0 < r) (d0 : 0 < δ)
    (d1 : δ ≤ 1 / 48) (h1 : rL - r ≤ δ * r / 2) (h2 : r - rL ≤ δ * r / 2) :
    Good (r * (1 - 3 * δ)) (r * (1 + 3 * δ)) R g := by
  have a : 0 < r * δ := mul_pos r0 d0
  have b := mul_le_mul_of_nonneg_left d1 a.le
  have c := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + 2 * δ)
  have d := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 - 2 * δ)
  have e : 0 ≤ r * δ * δ := by positivity
  refine ⟨mul_pos r0 (by linarith), h.cont, h.per, fun t => le_trans ?_ (h.lo t), fun t => (h.hi t).trans ?_, h.R0, h.lip, h.cx⟩ <;>
    linarith

/-- **Widths up to an error.** Near the disc, bodies with the same chord measure at an even root and
widths agreeing up to `w` in two directions have all widths agreeing up to `C w / |sin (j (θ₁ - θ₀))|`
and support functions agreeing up to `C j² w / |sin (j (θ₁ - θ₀))|`. -/
theorem exists_width_error : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q δ θ0 θ1 w : ℝ) (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → SameChord q K L →
      |width K θ0 - width L θ0| ≤ w → |width K θ1 - width L θ1| ≤ w → ∀ θ,
        |width K θ - width L θ| ≤ C * w / |sin (j * (θ1 - θ0))| ∧
        |supp K θ - supp L θ| ≤ C * (j:ℝ) ^ 2 * w / |sin (j * (θ1 - θ0))| := by
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ := exists_upper_const
  obtain ⟨κ', k0', k1', H⟩ := exists_two_widths
  refine ⟨min (κ / 3) (κ' / 2), by positivity, 660 * 4 * 3000, by norm_num,
    fun j q δ θ0 θ1 w K L hj hj2 hr d0 hd hK hL hs w0 w1 θ => ?_⟩
  obtain ⟨jr, j3, q7, q2, qj, Q2, Q0, Qj, Q3⟩ := root_facts hj hj2 hr
  set s := |sin (j * (θ1 - θ0))| with hsdef
  have s1 : s ≤ 1 := abs_sin_le_one _
  have s0' : 0 ≤ s := abs_nonneg _
  have hda : (j:ℝ) ^ 3 * δ ≤ κ / 3 * s := hd.trans (by gcongr; exact min_le_left _ _)
  have hdb : (j:ℝ) ^ 3 * δ ≤ κ' / 2 * s := hd.trans (by gcongr; exact min_le_right _ _)
  have s0 : 0 < s := by
    have h0 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    refine lt_of_le_of_ne s0' fun h => ?_
    rw [← h, mul_zero] at hda; linarith
  have hw : 0 ≤ w := (abs_nonneg _).trans w0
  rcases hw.eq_or_lt with hw0 | hw0
  · subst hw0
    have : K = L := H j q δ θ0 θ1 K L hj hj2 hr d0 (by linarith) hK hL hs
      (sub_eq_zero.1 (abs_nonpos_iff.1 w0)) (sub_eq_zero.1 (abs_nonpos_iff.1 w1))
    subst this; simp
  have e1 : (j:ℝ) ^ 3 * (3 * δ) ≤ κ * s := by linarith
  have e1' : (j:ℝ) ^ 3 * (3 * δ) ≤ κ := e1.trans (mul_le_of_le_one_right k0.le s1)
  have d1 : δ ≤ 1 / 48 := by nlinarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) θ0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) θ0
  set r := width K θ0 / 2 with hrdef
  set rL := width L θ0 / 2 with hrLdef
  have hrr := abs_le.1 w0
  have hr1 : rL - r ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.1]
  have hr2 : r - rL ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.2]
  have ws : w ≤ w / s := by rw [le_div_iff₀ s0]; exact mul_le_of_le_one_right hw s1
  rcases le_or_gt w (δ * r) with hwr | hwr
  · -- the main case
    have gK' := gK.rescale r0 d0 d1 (by rw [sub_self]; positivity) (by rw [sub_self]; positivity)
    have gL' := gL.rescale r0 d0 d1 (hr1.trans (by gcongr)) (hr2.trans (by gcongr))
    set Q := √q with hQdef
    have e2 : 3 * δ * Q ^ 2 ≤ κ := by
      rw [Q2]; calc _ ≤ 3 * δ * (j:ℝ) ^ 3 := by gcongr
        _ ≤ κ := by linarith
    have e3 : 3 * δ * Q ^ 3 ≤ 4 * κ := by
      calc _ ≤ 3 * δ * (4 * (j:ℝ) ^ 3) := by gcongr
        _ ≤ 4 * κ := by linarith
    obtain ⟨R, cc, nn, ν, Y⟩ := exists_pair hK.body hL.body r0 (by linarith) (by linarith) q7
      (by rw [← Q2]; linarith) gK' gL' hs
    have fe : ∀ t, Y.f t = r⁻¹ * (supp L t - supp K t) := fun t => by simp only [Pair.f]; ring
    have ge : ∀ t, Y.Gf t = r⁻¹ * (width L t - width K t) := fun t => by simp only [Pair.Gf, fe, width]; ring
    have z : ∀ t, |width K t - width L t| ≤ w → |Y.Gf t| ≤ w / r := fun t ht => by
      rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_eq_div, abs_sub_comm]; gcongr
    have ck := Pair.cK_pos
    have s2 : 37828 * Pair.cK * (√(3 * δ) * Q) ≤ 1 / 1000 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, mul_pow (√(3 * δ)), sq_sqrt (by linarith)]
      exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans k3
    have s3 : 2 * cE * cO * (3 * δ * Q ^ 3) ≤ 1 / 1000 := by
      have := cE_pos; have := cO_pos
      refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans ?_
      linarith
    have Z := Y.size_err (fun _ => rfl) hj hj2 (by rw [Q2]; exact hr) (z θ0 w0) (z θ1 w1) k0.le e1 k2 s2 s3 (by positivity)
    rw [← hsdef] at Z
    constructor
    · have h1 := Z.Gf_le Y θ
      rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0, abs_sub_comm] at h1
      refine h1.trans ?_
      have : r * (3000 * (w / r) / s) = 3000 * (w / s) := by field_simp
      rw [this, mul_div_assoc]; gcongr; norm_num
    · have ci : ∀ (u : ℝ → ℝ), Continuous u → ∫ t in (0:ℝ)..2 * π, supp K t * u t = 0 →
          ∫ t in (0:ℝ)..2 * π, supp L t * u t = 0 → ∫ t in (0:ℝ)..2 * π, Y.f t * u t = 0 := fun u hu a b => by
        have ck := gK.cont; have cl := gL.cont
        have : ∀ t, Y.f t * u t = r⁻¹ * (supp L t * u t - supp K t * u t) := fun t => by rw [fe]; ring
        simp only [this]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _), a, b]
        simp
      have h1 := Z.abs_f_le Y (ci cos continuous_cos hK.centered.1 hL.centered.1)
        (ci sin continuous_sin hK.centered.2 hL.centered.2) θ
      rw [fe, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0, abs_sub_comm, Q2] at h1
      refine h1.trans ?_
      have h2 : r * (660 * (q * (3000 * (w / r) / s))) = 660 * 3000 * q * (w / s) := by field_simp
      rw [h2, mul_div_assoc]
      have : 0 ≤ w / s := by positivity
      have := mul_le_mul_of_nonneg_right q2 this
      have h9 := mul_nonneg (sq_nonneg (j:ℝ)) ‹0 ≤ w / s›
      linarith
  · -- the error dominates the deviation
    have h : ∀ t, |supp K t - supp L t| ≤ 6 * w := fun t => by
      have a := gK.lo t; have b := gK.hi t; have c := gL.lo t; have d := gL.hi t
      have c1 := mul_le_mul_of_nonneg_right hr1 (by linarith : 0 ≤ 1 + 2 * δ)
      have c2 := mul_le_mul_of_nonneg_right hr2 (by linarith : 0 ≤ 1 - 2 * δ)
      have c3 : w / 2 * (1 + 2 * δ) ≤ w := by linarith [mul_le_mul_of_nonneg_left d1 hw]
      have c4 : w / 2 * (1 - 2 * δ) ≤ w := by linarith [mul_nonneg hw d0.le]
      rw [abs_le]; constructor <;> linarith
    have hA : 0 ≤ w / s := by positivity
    have j2 : 1 ≤ (j:ℝ) ^ 2 := by nlinarith
    constructor
    · have a := abs_le.1 (h θ); have b := abs_le.1 (h (θ + π))
      have : |width K θ - width L θ| ≤ 12 * w := by
        unfold width; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
      refine this.trans ?_
      rw [mul_div_assoc]; linarith
    · refine (h θ).trans ?_
      rw [mul_div_assoc]
      have h9 := mul_nonneg (sub_nonneg.2 j2) hA
      linarith

/-- The same statement for a finite list of directions, in terms of `resonance`. -/
theorem exists_widths_error : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w : ℝ)
    (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → SameChord q K L → (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * w / resonance φ j ∧
        |supp K θ - supp L θ| ≤ C * (j:ℝ) ^ 2 * w / resonance φ j := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_width_error
  refine ⟨κ, k0, C, C0, fun k _ φ j q δ w K L hj hj2 hr d0 hd hK hL hs hw θ => ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_resonance φ j
  have h1 := two_distInt_le (j * ((φ i - φ 0) / π))
  rw [show π * (j * ((φ i - φ 0) / π)) = j * (φ i - φ 0) by field_simp, hi] at h1
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have r0 : 0 < resonance φ j := by
    refine lt_of_le_of_ne (resonance_nonneg φ j) fun h => ?_
    have : 0 < (j:ℝ) ^ 3 * δ := by positivity
    rw [← h, mul_zero] at hd; linarith
  have h2 : resonance φ j ≤ |sin (j * (φ i - φ 0))| := by linarith
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw 0)
  obtain ⟨a, b⟩ := H j q δ (φ 0) (φ i) w K L hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hs (hw 0) (hw i) θ
  exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩

end FixedWidths
