module
public import FixedWidths.Contract
public import FixedWidths.Scale

/-!
# The upper half of the threshold

Two centred bodies close to a disc, with the same chord measure at an even resonant exponent and
the same width in two directions, coincide.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
open Jet

namespace Jet
variable {p s : ℝ} (u v : Jet) (θ : ℝ)

/-- The densities are homogeneous of degree `2p + 3`. -/
lemma F_scale (hs : 0 < s) (h0 : ∀ t, v.f0 t = s * u.f0 t) (h1 : ∀ t, v.f1 t = s * u.f1 t) (h2 : ∀ t, v.f2 t = s * u.f2 t) :
    F p v θ = s * s ^ (2 * p) * s ^ 2 * F p u θ := by
  have hB : ∀ α, v.B θ α = s * u.B θ α := fun α => by simp only [B, h0, h1]; ring
  have hS : ∀ α, v.S θ α = s * u.S θ α := fun α => by simp only [S, h0, h1]; ring
  have hrho : ∀ α, v.rho α = s * u.rho α := fun α => by simp only [rho, h0, h2]; ring
  have hR : ∀ α, v.R θ α ^ p = s ^ (2 * p) * u.R θ α ^ p := fun α => by
    have : v.R θ α = s ^ 2 * u.R θ α := by simp only [R, hB, hS]; ring
    rw [this, mul_rpow (by positivity) (u.R_nonneg θ α), ← rpow_natCast s 2, ← rpow_mul hs.le]; norm_cast
  have e : ∀ α, v.R θ α ^ p * (v.rho α * v.B θ α) = s ^ (2 * p) * s ^ 2 * (u.R θ α ^ p * (u.rho α * u.B θ α)) := fun α => by
    rw [hR, hrho, hB]; ring
  rw [F, W, F, W]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, hrho]
  ring

end Jet

/-- All values of the support function are comparable. -/
lemma Admissible.ratio {δ : ℝ} {K : Set Plane} (h : Admissible δ K) (s t : ℝ) : supp K s ≤ exp δ * supp K t := by
  have hc := h.body.continuous_supp
  have hcp : IsCompact (range (supp K)) := (supp_per K).compact_of_continuous two_pi_pos.ne' hc
  have h1 : supp K s ≤ ⨆ θ, supp K θ := le_ciSup hcp.bddAbove s
  have h2 : ⨅ θ, supp K θ ≤ supp K t := ciInf_le hcp.bddBelow t
  have h3 : 0 < ⨅ θ, supp K θ := by
    obtain ⟨x, hx⟩ := hcp.sInf_mem (range_nonempty _)
    rw [iInf, ← hx]; exact h.centered.supp_pos h.body x
  have h4 : 0 < ⨆ θ, supp K θ := (h.centered.supp_pos h.body s).trans_le h1
  have h5 := (log_le_iff_le_exp (div_pos h4 h3)).1 h.deviation_le
  rw [div_le_iff₀ h3] at h5
  exact h1.trans (h5.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))

lemma Admissible.good {δ : ℝ} {K : Set Plane} (h : Admissible δ K) (d0 : 0 < δ) (d1 : δ ≤ 1 / 4) (θ : ℝ) :
    0 < width K θ / 2 ∧ ∃ R, Good (width K θ / 2 * (1 - 2 * δ)) (width K θ / 2 * (1 + 2 * δ)) R (supp K) := by
  have hw := h.body.width_pos θ
  have r0 : 0 < width K θ / 2 := by positivity
  obtain ⟨R, hR⟩ := h.body.supp_sub_le
  have hR' : ∀ a b, supp K a ≤ supp K b + |R| * ‖dir a - dir b‖ := fun a b => (hR a b).trans (by
    have := le_abs_self R; gcongr)
  have ex : exp δ ≤ 1 + 2 * δ := by
    have h1 := abs_le.1 (abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos d0]; linarith))
    rw [abs_of_pos d0] at h1; linarith [h1.2]
  refine ⟨r0, |R|, by nlinarith, h.body.continuous_supp, supp_per K, fun t => ?_, fun t => ?_, abs_nonneg _,
    fun a b => ?_, supp_cx h.body⟩
  · have a := h.ratio θ t; have b := h.ratio (θ + π) t
    have p0 := h.centered.supp_pos h.body t
    have h3 : width K θ / 2 ≤ (1 + 2 * δ) * supp K t := by
      have := mul_le_mul_of_nonneg_right ex p0.le
      unfold width; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - 2 * δ)
    nlinarith [mul_nonneg (sq_nonneg δ) p0.le]
  · have a := h.ratio t θ; have b := h.ratio t (θ + π)
    have p0 := h.centered.supp_pos h.body θ
    have p1 := h.centered.supp_pos h.body (θ + π)
    have := mul_le_mul_of_nonneg_right ex (add_pos p0 p1).le
    unfold width; linarith
  · have h1 := hR' a b; have h2 := hR' b a
    rw [norm_sub_rev] at h2
    rw [abs_le]; constructor <;> linarith

lemma Good.scale {c C R r : ℝ} {g : ℝ → ℝ} (h : Good (r * c) (r * C) R g) (hr : 0 < r) (hc : 0 < c) :
    Good c C (R / r) (fun t => r⁻¹ * g t) where
  cpos := hc
  cont := continuous_const.mul h.cont
  per t := by simp only [h.per t]
  lo t := by rw [← div_eq_inv_mul, le_div_iff₀ hr]; linarith [h.lo t]
  hi t := by rw [← div_eq_inv_mul, div_le_iff₀ hr]; linarith [h.hi t]
  R0 := div_nonneg h.R0 hr.le
  lip a b := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hr), div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip a b) (inv_pos.2 hr).le
  cx t s := by
    have := mul_le_mul_of_nonneg_left (h.cx t s) (inv_pos.2 hr).le
    linarith

lemma Good.weaken {c C R R' : ℝ} {g : ℝ → ℝ} (h : Good c C R g) (hR : R ≤ R') : Good c C R' g :=
  ⟨h.cpos, h.cont, h.per, h.lo, h.hi, h.R0.trans hR, fun a b => (h.lip a b).trans (by gcongr), h.cx⟩

lemma seven_le_resonant {j : ℕ} {q : ℝ} (hj : 2 ≤ j) (h : IsResonant j q) : 7 ≤ q := by
  rcases hj.eq_or_lt with h2 | h2
  · subst h2; exact (seven_of_resonant h).ge
  · have := sq_lt_of_resonant (by omega) h
    have h3 : (3:ℝ) ≤ j := by exact_mod_cast h2
    nlinarith

/-- The absolute constant of the upper estimate. -/
theorem exists_upper_const : ∃ κ > 0, κ ≤ 1 / 2 ∧ 2 * Pair.cI * κ ≤ 1 / 1000 ∧ (37828 * Pair.cK) ^ 2 * κ ≤ (1 / 1000) ^ 2 ∧
    8 * cE * cO * κ ≤ 1 / 1000 := by
  have a := Pair.cI_pos; have b := Pair.cK_pos; have c := cE_pos; have d := cO_pos
  have P : ∀ x y : ℝ, 0 < x → 0 < y → ∀ᶠ κ in 𝓝[>] (0:ℝ), x * κ ≤ y := fun x y hx hy => by
    have : Tendsto (fun κ => x * κ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have : Continuous fun κ : ℝ => x * κ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (this.eventually (gt_mem_nhds hy)).mono fun _ h => h.le
  have P0 : ∀ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ := eventually_mem_nhdsWithin
  obtain ⟨κ, h0, h1, h2, h3, h4⟩ := (P0.and ((P 1 (1/2) one_pos (by norm_num)).and
    ((P (2 * Pair.cI) (1/1000) (by positivity) (by norm_num)).and
    ((P ((37828 * Pair.cK) ^ 2) ((1/1000)^2) (by positivity) (by norm_num)).and
    (P (8 * cE * cO) (1/1000) (by positivity) (by norm_num)))))).exists
  exact ⟨κ, h0, by linarith, h2, h3, h4⟩

/-- **Two widths suffice near the disc**, at a scale governed by `|sin (j (θ₁ - θ₀))| / j³`. -/
theorem exists_two_widths : ∃ κ > 0, κ ≤ 1 / 2 ∧
    ∀ (j : ℕ) (q δ θ0 θ1 : ℝ) (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
      (j:ℝ) ^ 3 * (2 * δ) ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → SameChord q K L →
      width K θ0 = width L θ0 → width K θ1 = width L θ1 → K = L := by
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ := exists_upper_const
  refine ⟨κ, k0, k1, fun j q δ θ0 θ1 K L hj hj2 hr d0 hd hK hL hs w0 w1 => ?_⟩
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have q7 := seven_le_resonant hj2 hr
  have q2 := resonant_le hj hr
  have e1 : (j:ℝ) ^ 3 * (2 * δ) ≤ κ := hd.trans (mul_le_of_le_one_right k0.le (abs_sin_le_one _))
  have j3 : 8 ≤ (j:ℝ) ^ 3 := by nlinarith [sq_nonneg ((j:ℝ) - 2), mul_nonneg (by linarith : (0:ℝ) ≤ (j:ℝ) - 2) (sq_nonneg (j:ℝ))]
  have d1 : δ ≤ 1 / 4 := by nlinarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 d1 θ0
  obtain ⟨-, R2, gL⟩ := hL.good d0 d1 θ0
  rw [← w0] at gL
  set r := width K θ0 / 2 with hrdef
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  set Q := √q with hQdef
  have Q2 : Q ^ 2 = q := sq_sqrt (by linarith)
  have Q0 : 0 < Q := sqrt_pos.2 (by linarith)
  have Q1 : 1 ≤ Q := by nlinarith
  have Qj : Q ≤ 2 * j := by nlinarith
  have qj : q ≤ (j:ℝ) ^ 3 := by nlinarith [sq_nonneg (j:ℝ)]
  have e2 : 2 * δ * Q ^ 2 ≤ κ := by rw [Q2]; nlinarith
  have Q3 : Q ^ 3 ≤ 4 * (j:ℝ) ^ 3 := by
    have : Q ^ 3 = Q ^ 2 * Q := by ring
    rw [this, Q2]; nlinarith [sq_nonneg (j:ℝ)]
  have e3 : 2 * δ * Q ^ 3 ≤ 4 * κ := by nlinarith
  have hc : 0 < 1 - 2 * δ := by linarith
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
  have Y : Pair p (2 * δ) Q (max R1 R2 / r) (fun t => r⁻¹ * supp K t) (fun t => r⁻¹ * supp L t)
      (fun n => trig (cc n) (nn n) 0) (fun n : ℕ => 1 / ((n:ℝ) + 1)) :=
    { g0 := g0
      g1 := g1
      e0 := by linarith
      hQ := Q1
      hQ7 := by rw [Q2]; exact q7
      he := by rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; linarith
      hp := by rw [Q2]; exact hq
      ν0 := fun n => by positivity
      νl := νl
      k := hker
      weak := fun v hv hvp => by
        have t := (tendsto_F_sub hK.body hL.body gK gL hs hp hq νl (fun n => by positivity) hker hv hvp).const_mul
          (r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2)
        rw [mul_zero] at t
        refine t.congr fun n => ?_
        rw [mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        simp only [sc _ gK.cont, sc _ gL.cont]
        congr 1 <;> exact intervalIntegral.integral_congr fun θ _ => by ring }
  have z : ∀ θ, width K θ = width L θ → Y.Gf θ = 0 := fun θ hw => by
    unfold width at hw
    simp only [Pair.Gf, Pair.f]
    linear_combination (-r⁻¹) * hw
  have ck := Pair.cK_pos
  have s2 : 37828 * Pair.cK * (√(2 * δ) * Q) ≤ 1 / 1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√(2 * δ)), sq_sqrt (by linarith)]
    exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans k3
  have s3 : 2 * cE * cO * (2 * δ * Q ^ 3) ≤ 1 / 1000 := by
    have := cE_pos; have := cO_pos
    refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans ?_
    linarith
  have key := Y.rigid (fun _ => rfl) hj hj2 (by rw [Q2]; exact hr) (z θ0 w0) (z θ1 w1) k0.le hd k2 s2 s3
  set a : Plane := !₂[r * Y.f 0, r * Y.f (π / 2)] with ha
  have hsupp : ∀ t, supp L t = ⟪dir t, a⟫ + supp K t := fun t => by
    have h1 := key t
    have h2 : Y.f t = r⁻¹ * supp L t - r⁻¹ * supp K t := rfl
    have h3 : r * Y.f t = supp L t - supp K t := by rw [h2]; field_simp
    rw [h1] at h3
    rw [inner_dir, ha]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hLK : (a + ·) '' K = L := (hK.body.translate a).eq_of_supp hL.body fun t => by
    rw [hK.body.supp_translate, hsupp]
  rw [← hLK]
  refine (hK.centered.eq_of_translate hK.body ?_).symm
  rw [hLK]; exact hL.centered

lemma two_distInt_le (x : ℝ) : 2 * distInt x ≤ |sin (π * x)| := by
  have h := distInt_le_half x
  have h0 := distInt_nonneg x
  have e : |sin (π * x)| = sin (π * distInt x) := by
    have h1 : π * x = π * (x - round x) + (round x : ℤ) * π := by ring
    have h2 : |sin (π * x)| = |sin (π * (x - round x))| := by
      rw [h1, sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [h2, distInt, ← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos]
    have h3 : |π * (x - round x)| ≤ π := by
      rw [abs_mul, abs_of_pos pi_pos]; unfold distInt at h; nlinarith [pi_pos]
    rw [← abs_sin_eq_sin_abs_of_abs_le_pi h3]
  rw [e]
  have := mul_le_sin (x := π * distInt x) (by positivity) (by nlinarith [pi_pos])
  have h4 : 2 / π * (π * distInt x) = 2 * distInt x := by field_simp
  linarith

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ)

/-- The scale at which the widths determine the body, at every even root. -/
theorem exists_upper : ∃ κ > 0, κ ≤ 1 / 2 ∧ ∀ (k : ℕ) [NeZero k] (θ : Fin k → ℝ) (j : ℕ) (q δ : ℝ), Even j → 2 ≤ j → IsResonant j q →
    0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance θ j → Determines q δ θ Finset.univ := by
  obtain ⟨κ, k0, k1, H⟩ := exists_two_widths
  refine ⟨κ, k0, k1, fun k _ θ j q δ hj hj2 hr d0 hd K L hK hL hs hw => ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_resonance θ j
  refine H j q δ (θ 0) (θ i) K L hj hj2 hr d0 ?_ hK hL hs (hw 0 (Finset.mem_univ _)) (hw i (Finset.mem_univ _))
  have h1 := two_distInt_le (j * ((θ i - θ 0) / π))
  rw [show π * (j * ((θ i - θ 0) / π)) = j * (θ i - θ 0) by field_simp, hi] at h1
  nlinarith

/-- **Upper half of the threshold**, unconditionally. -/
theorem upperLocal : UpperLocal θ := by
  obtain ⟨κ, k0, k1, H⟩ := exists_upper
  refine ⟨1, one_pos, 1 / κ, by positivity, 0, fun j hj hj2 _ q hr δ d0 _ hd => H k θ j q δ hj hj2 hr d0 ?_⟩
  have : κ * (1 / κ * (j:ℝ) ^ 3 * δ) = (j:ℝ) ^ 3 * δ := by field_simp
  nlinarith

/-- Identification at every single even root. -/
theorem smallRoots : SmallRoots θ := by
  obtain ⟨κ, k0, k1, H⟩ := exists_upper
  intro j hj hj2 q hr hne
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h0 : 0 < resonance θ j := lt_of_le_of_ne (resonance_nonneg θ j) hne.symm
  refine ⟨κ * resonance θ j / (j:ℝ) ^ 3, by positivity, H k θ j q _ hj hj2 hr (by positivity) (le_of_eq ?_)⟩
  field_simp

end FixedWidths
