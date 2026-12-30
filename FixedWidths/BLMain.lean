module
public import FixedWidths.BLGeom
public import FixedWidths.NoiseMain

/-!
# Identification with a bounded-Lipschitz error of the chord measure

The chord measures are allowed to differ by `ε` times the total mass in the bounded-Lipschitz norm, and the
widths by `w`. The bounded-Lipschitz norm is weaker than the setwise distance of `NoiseMain.lean`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

lemma Nearest.facts {j : ℕ} {q : ℝ} (hj2 : 2 ≤ j) (hr : Nearest j q) :
    (2:ℝ) ≤ j ∧ 8 ≤ (j:ℝ) ^ 3 ∧ q ≤ 5 / 2 * (j:ℝ) ^ 3 ∧ √q ^ 2 = q := by
  have jr : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have q7 := hr.seven
  have q2 := hr.le
  have j3 : 2 * (j:ℝ) ^ 2 ≤ (j:ℝ) ^ 3 := by nlinarith [sq_nonneg (j:ℝ)]
  exact ⟨jr, by nlinarith, by linarith, sq_sqrt (by linarith)⟩

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (Q ^ 2))
  {w s : ℝ} (O : Y.Obs cc nn j w s)
  (c1 : 2000 * cL * (1 + 40320 * cS) * ((j:ℝ) ^ 3 * e) ≤ 3 / 4 * s)
  (c2 : 112 * cS * (√e * Q) ≤ 1)

lemma tendsto_FF (cL w E s c : ℝ) : Tendsto (fun η => c * FF cL (w + η) E s) (𝓝[>] 0) (𝓝 (c * FF cL w E s)) := by
  have h : Continuous fun η => c * FF cL (w + η) E s := by unfold FF; fun_prop
  have := h.tendsto 0
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma Obs.mono {Y : BPair p e Q R E h0 h1 Λ φ ν} {w' : ℝ} (O : Y.Obs cc nn j w s) (h : w ≤ w') : Y.Obs cc nn j w' s :=
  ⟨O.1.trans h, O.2.1, O.2.2.1, fun M B Z y => (O.2.2.2 M B Z y).trans (by have := O.2.1; gcongr)⟩

include hφ hj hj2 hr O c1 c2 in
/-- The even part, also without any error. -/
theorem Gf_bound' (y : ℝ) : |Y.Gf y| ≤ 7 * FF cL w E s := by
  have hw : 0 ≤ w := O.1
  refine ge_of_tendsto (tendsto_FF cL w E _ 7) (eventually_mem_nhdsWithin.mono fun η hη => ?_)
  have hη : 0 < η := hη
  exact Y.Gf_bound hφ hj hj2 hr (O.mono (by linarith)) c1 c2 (by linarith) y

include hφ hj hj2 hr O c1 c2 in
/-- The full difference, also without any error. -/
theorem f_bound' (hc : ∫ θ in (0:ℝ)..2 * π, Y.f θ * cos θ = 0)
    (hsn : ∫ θ in (0:ℝ)..2 * π, Y.f θ * sin θ = 0) (t : ℝ) :
    |Y.f t| ≤ 5 * FF cL w E s + cP * ((j:ℝ) ^ 4 * e * FF cL w E s + (j:ℝ) ^ 2 * E) := by
  have hw : 0 ≤ w := O.1
  refine ge_of_tendsto ((tendsto_FF cL w E s 5).add (((tendsto_FF cL w E s ((j:ℝ) ^ 4 * e)).add_const
    ((j:ℝ) ^ 2 * E)).const_mul cP)) (eventually_mem_nhdsWithin.mono fun η hη => ?_)
  have hη : 0 < η := hη
  exact Y.f_bound hφ hj hj2 hr (O.mono (by linarith)) c1 c2 (by linarith) hc hsn t
end BPair

open BPair in
/-- **The common estimate.** Both bodies lie between the radii `r (1 - e)` and `r (1 + e)`. The component of the
nearest even degree `j` is observed either by two widths, or by the multiplier `Φ_j(q)` itself. -/
theorem exists_bl_core : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q r e s W ε R1 R2 : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < r → 0 < e →
      (j:ℝ) ^ 3 * e ≤ κ * s → 0 < s → s ≤ 1 → IsBody K → IsBody L → Centered K → Centered L →
      Good (r * (1 - e)) (r * (1 + e)) R1 (supp K) → Good (r * (1 - e)) (r * (1 + e)) R2 (supp L) →
      IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε → BLClose μ ν (ε * chordMeasure q K univ) →
      ((∃ θ0 θ1, s = |sin (j * (θ1 - θ0))| ∧ |width K θ0 - width L θ0| ≤ W ∧ |width K θ1 - width L θ1| ≤ W) ∨
        (0 ≤ W ∧ s = |Phi q j| / (6 * j))) → ∀ θ,
        |width K θ - width L θ| ≤ C * ((W + r * ε) / s) ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * e) * (W / s) + ((j:ℝ) ^ 2 + 1 / s) * (r * ε)) := by
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ := exists_upper_const
  have clp := cL_pos
  have csp := cS_pos
  have ckp := Pair.cK_pos
  have cpp := cP_pos
  have pp := pi_pos
  set κ1 := 1 / (8000 * cL * (1 + 40320 * cS)) with hκ1
  set κ2 := 1 / (112 * cS) ^ 2 with hκ2
  have k01 : 0 < κ1 := by positivity
  have k02 : 0 < κ2 := by positivity
  set A := 216 + 898000 * cL * (16 * π) with hA
  have A0 : 0 < A := by positivity
  refine ⟨min 1 (min κ1 (min κ κ2 / 3)), by positivity, 7 * A + cP * (A + 16 * π), by positivity,
    fun j q r e s W ε R1 R2 K L μ ν hj hj2 hr r0 e0 hd' s0 s1 hK hL cK cL' gK gL hμ hν hε hs hO θ => ?_⟩
  obtain ⟨jr, j3, qj, Q2⟩ := hr.facts hj2
  have q7 := hr.seven
  have hd : (j:ℝ) ^ 3 * e ≤ min κ1 (min κ κ2 / 3) * s :=
    hd'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le)
  have e6 : (j:ℝ) ^ 3 * e ≤ s := (hd'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) s0.le)).trans_eq (one_mul s)
  have e4 : (j:ℝ) ^ 3 * e ≤ κ1 * s := hd.trans (by gcongr; exact min_le_left _ _)
  have e2 : (j:ℝ) ^ 3 * e ≤ min κ κ2 / 3 :=
    (hd.trans (mul_le_of_le_one_right (by positivity) s1)).trans (min_le_right _ _)
  have e1 : e * q ≤ κ := by
    have h1 : e * q ≤ e * (5 / 2 * (j:ℝ) ^ 3) := by gcongr
    linarith [min_le_left κ κ2]
  have e5 : e * q ≤ κ2 := by
    have h1 : e * q ≤ e * (5 / 2 * (j:ℝ) ^ 3) := by gcongr
    linarith [min_le_right κ κ2]
  have hW : 0 ≤ W := by
    rcases hO with ⟨θ0, -, -, h, -⟩ | h
    · exact (abs_nonneg _).trans h
    · exact h.1
  have rε : 0 ≤ r * ε := mul_nonneg r0.le hε
  set Q := √q with hQdef
  have s2 : 37828 * Pair.cK * (√e * Q) ≤ 1 / 1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√e), sq_sqrt e0.le, Q2]
    exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans k3
  have hW1 : 14 * Pair.cK * (√e * Q) ≤ 1 := by
    have : 0 ≤ Pair.cK * (√e * Q) := by positivity
    linarith
  have c2 : 112 * cS * (√e * Q) ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√e), sq_sqrt e0.le, Q2]
    refine (mul_le_mul_of_nonneg_left e5 (by positivity)).trans ?_
    rw [hκ2, mul_one_div_cancel (by positivity)]; norm_num
  have c1 : 2000 * cL * (1 + 40320 * cS) * ((j:ℝ) ^ 3 * e) ≤ 3 / 4 * s := by
    refine (mul_le_mul_of_nonneg_left e4 (by positivity)).trans ?_
    have : 2000 * cL * (1 + 40320 * cS) * (κ1 * s) = 1 / 4 * s := by rw [hκ1]; field_simp; norm_num
    rw [this]; linarith
  obtain ⟨R, Λ, cc, nn, ν', Y⟩ := exists_bpair hK hL r0 e0 (by nlinarith) q7 (by linarith) hW1 hε gK gL hμ hν hs
  have fe : ∀ t, Y.f t = r⁻¹ * (supp L t - supp K t) := fun t => by simp only [BPair.f]; ring
  have ge : ∀ t, Y.Gf t = r⁻¹ * (width L t - width K t) := fun t => by simp only [BPair.Gf, fe, width]; ring
  have z : ∀ t, |width K t - width L t| ≤ W → |Y.Gf t| ≤ W / r := fun t ht => by
    rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_eq_div, abs_sub_comm]
    exact div_le_div_of_nonneg_right ht r0.le
  have hr' : Nearest j (Q ^ 2) := by rw [Q2]; exact hr
  have O : Y.Obs cc nn j (W / r) s := by
    rcases hO with ⟨θ0, θ1, rfl, w0, w1⟩ | ⟨-, h⟩
    · exact Y.obs_of_widths (fun _ => rfl) hj hj2 hr' (z θ0 w0) (z θ1 w1) s0
    · have hP : Phi (Q ^ 2) j ≠ 0 := by
        rw [Q2]; rintro h0
        rw [h, h0, abs_zero, zero_div] at s0; exact lt_irrefl _ s0
      have := Y.obs_of_phi (fun _ => rfl) hj hj2 hr' hP
      rw [Q2, ← h] at this
      exact this.mono (by positivity)
  have key : r * FF cL (W / r) (16 * π * ε) s ≤ A * ((W + r * ε) / s) := by
    have e : r * FF cL (W / r) (16 * π * ε) s = (216 * W + 898000 * cL * (16 * π) * (r * ε)) / s := by
      unfold FF; field_simp
    rw [e, ← mul_div_assoc A]
    have h0 : 0 ≤ 898000 * cL * (16 * π) * W := by positivity
    have h2 : A * (W + r * ε) = 216 * W + 216 * (r * ε) + 898000 * cL * (16 * π) * W +
      898000 * cL * (16 * π) * (r * ε) := by rw [hA]; ring
    gcongr; linarith
  have key0 : 0 ≤ A * ((W + r * ε) / s) := by positivity
  constructor
  · have h1 := Y.Gf_bound' (fun _ => rfl) hj hj2 hr' O c1 c2 θ
    rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0, abs_sub_comm] at h1
    have : 0 ≤ cP * (A + 16 * π) * ((W + r * ε) / s) := by positivity
    linarith
  · have ci : ∀ (u : ℝ → ℝ), Continuous u → ∫ t in (0:ℝ)..2 * π, supp K t * u t = 0 →
        ∫ t in (0:ℝ)..2 * π, supp L t * u t = 0 → ∫ t in (0:ℝ)..2 * π, Y.f t * u t = 0 := fun u hu a b => by
      have ck := gK.cont; have cl := gL.cont
      have : ∀ t, Y.f t * u t = r⁻¹ * (supp L t * u t - supp K t * u t) := fun t => by rw [fe]; ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _), a, b]
      simp
    have h1 := Y.f_bound' (fun _ => rfl) hj hj2 hr' O c1 c2
      (ci cos continuous_cos cK.1 cL'.1) (ci sin continuous_sin cK.2 cL'.2) θ
    rw [fe, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0, abs_sub_comm] at h1
    refine h1.trans ?_
    set F := FF cL (W / r) (16 * π * ε) s
    set x := W / s with hx
    set y := r * ε with hy
    have x0 : 0 ≤ x := by positivity
    have ex : (W + y) / s = x + 1 / s * y := by rw [hx]; field_simp
    rw [ex] at key key0
    have y1 : 0 ≤ 1 / s * y := by positivity
    have j4 : (j:ℝ) ^ 4 * e * (1 / s * y) ≤ (j:ℝ) ^ 2 * y := by
      have h2 : (j:ℝ) ^ 3 * e / s ≤ 1 := by rw [div_le_one s0]; exact e6
      calc _ = j * ((j:ℝ) ^ 3 * e / s) * y := by field_simp
        _ ≤ (j:ℝ) ^ 2 * 1 * y := by gcongr; nlinarith
        _ = _ := by ring
    have h3 : r * (5 * F + cP * ((j:ℝ) ^ 4 * e * F + (j:ℝ) ^ 2 * (16 * π * ε))) =
        5 * (r * F) + cP * ((j:ℝ) ^ 4 * e * (r * F) + 16 * π * ((j:ℝ) ^ 2 * y)) := by rw [hy]; ring
    rw [h3]
    have j2y : 0 ≤ (j:ℝ) ^ 2 * y := by positivity
    have jx : 0 ≤ (j:ℝ) ^ 4 * e * x := by positivity
    calc _ ≤ 5 * (A * (x + 1 / s * y)) + cP * ((j:ℝ) ^ 4 * e * (A * (x + 1 / s * y)) + 16 * π * ((j:ℝ) ^ 2 * y)) := by gcongr
      _ = 5 * A * x + 5 * A * (1 / s * y) + cP * A * ((j:ℝ) ^ 4 * e * x) + cP * A * ((j:ℝ) ^ 4 * e * (1 / s * y)) +
          cP * (16 * π) * ((j:ℝ) ^ 2 * y) := by ring
      _ ≤ 5 * A * x + 5 * A * (1 / s * y) + cP * A * ((j:ℝ) ^ 4 * e * x) + cP * A * ((j:ℝ) ^ 2 * y) +
          cP * (16 * π) * ((j:ℝ) ^ 2 * y) := by gcongr
      _ = 5 * A * (x + 1 / s * y) + cP * A * ((j:ℝ) ^ 4 * e * x) + cP * (A + 16 * π) * ((j:ℝ) ^ 2 * y) := by ring
      _ ≤ (7 * A + cP * (A + 16 * π)) * (x + 1 / s * y) + (7 * A + cP * (A + 16 * π)) * ((j:ℝ) ^ 4 * e * x) +
          (7 * A + cP * (A + 16 * π)) * ((j:ℝ) ^ 2 * y) := by
          have h4 : 0 ≤ cP * (A + 16 * π) := by positivity
          have h5 : cP * A ≤ cP * (A + 16 * π) := by gcongr; linarith
          gcongr <;> linarith
      _ = _ := by ring

/-- Two bodies whose sizes differ by little have support functions which differ by little. -/
lemma supp_sub_le_of_size {r rL δ T R1 R2 : ℝ} {K L : Set Plane} (d0 : 0 < δ) (d1 : δ ≤ 1 / 48)
    (gK : Good (r * (1 - 2 * δ)) (r * (1 + 2 * δ)) R1 (supp K)) (gL : Good (rL * (1 - 2 * δ)) (rL * (1 + 2 * δ)) R2 (supp L))
    (hT : 4 * δ * r ≤ T) (h : |rL - r| ≤ T) (t : ℝ) : |supp K t - supp L t| ≤ 3 * T := by
  have a := gK.lo t; have b := gK.hi t; have c := gL.lo t; have d := gL.hi t
  have hT0 : 0 ≤ T := (abs_nonneg _).trans h
  have h' := abs_le.1 h
  have c1 := mul_le_mul_of_nonneg_right h'.2 (by linarith : 0 ≤ 1 + 2 * δ)
  have c2 := mul_le_mul_of_nonneg_right (by linarith [h'.1] : r - rL ≤ T) (by linarith : 0 ≤ 1 - 2 * δ)
  have c3 : T * (1 + 2 * δ) ≤ 2 * T := by linarith [mul_le_mul_of_nonneg_left d1 hT0]
  have c4 : T * (1 - 2 * δ) ≤ T := by linarith [mul_nonneg hT0 d0.le]
  rw [abs_le]; constructor <;> linarith

lemma width_sub_le_of_supp {K L : Set Plane} {T : ℝ} (h : ∀ t, |supp K t - supp L t| ≤ T) (θ : ℝ) :
    |width K θ - width L θ| ≤ 2 * T := by
  have a := abs_le.1 (h θ); have b := abs_le.1 (h (θ + π))
  unfold width; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **Two widths and the chord measure, with a bounded-Lipschitz error**, at every exponent `q ≥ 7`. -/
theorem exists_bl_error_nearest : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q δ θ0 θ1 w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K univ) →
      |width K θ0 - width L θ0| ≤ w → |width K θ1 - width L θ1| ≤ w → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K θ0 * ε) / |sin (j * (θ1 - θ0))| ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / |sin (j * (θ1 - θ0))|) + ((j:ℝ) ^ 2 + 1 / |sin (j * (θ1 - θ0))|) * (width K θ0 * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_core
  refine ⟨min (κ / 3) (1 / 6), by positivity, 3 * C + 24, by positivity,
    fun j q δ θ0 θ1 w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs w0 w1 θ => ?_⟩
  obtain ⟨jr, j3, qj, Q2⟩ := hr.facts hj2
  set s := |sin (j * (θ1 - θ0))| with hsdef
  have s1 : s ≤ 1 := abs_sin_le_one _
  have s0' : 0 ≤ s := abs_nonneg _
  have hda : (j:ℝ) ^ 3 * δ ≤ κ / 3 * s := hd.trans (by gcongr; exact min_le_left _ _)
  have hdb : (j:ℝ) ^ 3 * δ ≤ 1 / 6 * s := hd.trans (by gcongr; exact min_le_right _ _)
  have s0 : 0 < s := by
    have h0 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    linarith
  have hw : 0 ≤ w := (abs_nonneg _).trans w0
  have d1 : δ ≤ 1 / 48 := by nlinarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) θ0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) θ0
  set r := width K θ0 / 2 with hrdef
  set rL := width L θ0 / 2 with hrLdef
  have hrr := abs_le.1 w0
  have hr1 : rL - r ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.1]
  have hr2 : r - rL ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.2]
  set w' := w + width K θ0 * ε with hw'
  have rε : 0 ≤ r * ε := mul_nonneg r0.le hε
  have ww : w + r * ε ≤ w' := by rw [hw', show width K θ0 = 2 * r by rw [hrdef]; ring]; linarith
  have w0' : 0 ≤ w' := by linarith
  have w1' : w ≤ w' := by linarith
  have hB : 0 ≤ w' / s := by positivity
  have j2 : 1 ≤ (j:ℝ) ^ 2 := by nlinarith
  rw [mul_div_assoc]
  have wB : w ≤ w / s := by rw [le_div_iff₀ s0]; exact mul_le_of_le_one_right hw s1
  have wE : 0 ≤ width K θ0 * ε := mul_nonneg (hK.body.width_pos _).le hε
  have rE : r * ε ≤ width K θ0 * ε := by gcongr; linarith
  rcases le_or_gt w (δ * r) with hwr | hwr
  · have gK' := gK.rescale r0 d0 d1 (by rw [sub_self]; positivity) (by rw [sub_self]; positivity)
    have gL' := gL.rescale r0 d0 d1 (hr1.trans (by gcongr)) (hr2.trans (by gcongr))
    obtain ⟨a, b⟩ := H j q r (3 * δ) s w ε R1 R2 K L μ ν hj hj2 hr r0 (by linarith) (by linarith) s0 s1 hK.body hL.body
      hK.centered hL.centered gK' gL' hμ hν hε hs (Or.inl ⟨θ0, θ1, rfl, w0, w1⟩) θ
    have h1 : (w + r * ε) / s ≤ w' / s := by gcongr
    exact ⟨a.trans (by gcongr; linarith), b.trans (by
      calc _ ≤ C * (3 * (1 + (j:ℝ) ^ 4 * δ) * (w / s) + 3 * ((j:ℝ) ^ 2 + 1 / s) * (width K θ0 * ε)) := by
            gcongr
            · linarith [mul_nonneg (pow_nonneg (by linarith : (0:ℝ) ≤ j) 4) d0.le]
            · linarith [(by positivity : 0 ≤ (j:ℝ) ^ 2 + 1 / s)]
        _ = 3 * C * ((1 + (j:ℝ) ^ 4 * δ) * (w / s) + ((j:ℝ) ^ 2 + 1 / s) * (width K θ0 * ε)) := by ring
        _ ≤ _ := by gcongr; linarith)⟩
  · have h : ∀ t, |supp K t - supp L t| ≤ 3 * (4 * w) := supp_sub_le_of_size d0 d1 gK gL (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have ws : w' ≤ w' / s := by rw [le_div_iff₀ s0]; exact mul_le_of_le_one_right w0' s1
    have hC : 24 * (w' / s) ≤ (3 * C + 24) * (w' / s) := by gcongr; linarith
    constructor
    · exact (width_sub_le_of_supp h θ).trans (by linarith)
    · refine (h θ).trans ?_
      have h8 : 0 ≤ ((j:ℝ) ^ 2 + 1 / s) * (width K θ0 * ε) := by positivity
      have h9 : 0 ≤ (j:ℝ) ^ 4 * δ * (w / s) := by positivity
      calc _ ≤ 24 * (w / s) := by linarith
        _ ≤ 24 * ((1 + (j:ℝ) ^ 4 * δ) * (w / s) + ((j:ℝ) ^ 2 + 1 / s) * (width K θ0 * ε)) := by linarith
        _ ≤ _ := by gcongr; linarith

/-- The same at a resonant exponent. -/
theorem exists_bl_error : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q δ θ0 θ1 w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K univ) →
      |width K θ0 - width L θ0| ≤ w → |width K θ1 - width L θ1| ≤ w → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K θ0 * ε) / |sin (j * (θ1 - θ0))| ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / |sin (j * (θ1 - θ0))|) + ((j:ℝ) ^ 2 + 1 / |sin (j * (θ1 - θ0))|) * (width K θ0 * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_error_nearest
  exact ⟨κ, k0, C, C0, fun j q δ θ0 θ1 w ε K L μ ν hj hj2 hr => H j q δ θ0 θ1 w ε K L μ ν hj hj2 (hr.nearest hj hj2)⟩

/-- The same for a finite list of directions. -/
theorem exists_bls_error_nearest : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K univ) →
      (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K (φ 0) * ε) / resonance φ j ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / resonance φ j) + ((j:ℝ) ^ 2 + 1 / resonance φ j) * (width K (φ 0) * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_error_nearest
  refine ⟨κ, k0, C, C0, fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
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
  have hE : 0 ≤ width K (φ 0) * ε := mul_nonneg (hK.body.width_pos _).le hε
  have hW : 0 ≤ w + width K (φ 0) * ε := add_nonneg hw0 hE
  obtain ⟨a, b⟩ := H j q δ (φ 0) (φ i) w ε K L μ ν hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hμ hν hε hs (hw 0) (hw i) θ
  exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩

/-- The same at a resonant exponent. -/
theorem exists_bls_error : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K univ) →
      (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K (φ 0) * ε) / resonance φ j ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / resonance φ j) + ((j:ℝ) ^ 2 + 1 / resonance φ j) * (width K (φ 0) * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bls_error_nearest
  exact ⟨κ, k0, C, C0, fun k _ φ j q δ w ε K L μ ν hj hj2 hr => H k φ j q δ w ε K L μ ν hj hj2 (hr.nearest hj hj2)⟩

end FixedWidths
