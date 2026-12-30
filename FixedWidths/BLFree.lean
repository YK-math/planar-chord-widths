module
public import FixedWidths.BLMain
public import FixedWidths.MassNear

/-!
# Every exponent `q ≥ 7`: the chord measure observes the nearest even component through its multiplier

Away from a resonant exponent the multiplier `Φ_j(q)` of the nearest even degree `j` is not zero, and the chord
measure alone determines the body, with an error of the size `ε / (|Φ_j(q)| / j)`. No width is used. The widths and
the multiplier are then combined: the strength of the observation is `resonance φ j + |Φ_j(q)| / j`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

lemma Good.rescale' {r rL δ ρ e R : ℝ} {g : ℝ → ℝ} (h : Good (rL * (1 - 2 * δ)) (rL * (1 + 2 * δ)) R g) (r0 : 0 < r) (d0 : 0 < δ)
    (d1 : δ ≤ 1 / 48) (hρ : |rL - r| ≤ ρ * r) (he : 2 * δ + 2 * ρ ≤ e) (e1 : e < 1) :
    Good (r * (1 - e)) (r * (1 + e)) R g := by
  have h' := abs_le.1 hρ
  have a : 0 < r * δ := mul_pos r0 d0
  have ρ0 : 0 ≤ ρ * r := (abs_nonneg _).trans hρ
  have c := mul_le_mul_of_nonneg_right h'.2 (by linarith : 0 ≤ 1 + 2 * δ)
  have d := mul_le_mul_of_nonneg_right (by linarith [h'.1] : r - rL ≤ ρ * r) (by linarith : 0 ≤ 1 - 2 * δ)
  have e2 := mul_le_mul_of_nonneg_left he r0.le
  have f := mul_le_mul_of_nonneg_left d1 ρ0
  have f' := mul_nonneg ρ0 d0.le
  refine ⟨mul_pos r0 (by linarith), h.cont, h.per, fun t => le_trans ?_ (h.lo t), fun t => (h.hi t).trans ?_, h.R0, h.lip, h.cx⟩ <;>
    linarith

/-- The masses determine the ratio of the sizes. -/
lemma size_le_of_mass {q r rL a ε mK mL mB : ℝ} (q1 : 1 ≤ q) (r0 : 0 < r) (rL0 : 0 < rL) (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (ε0 : 0 ≤ ε) (hB : 0 < mB)
    (hK : |mK / r ^ q - mB| ≤ a * mB) (hL : |mL / rL ^ q - mB| ≤ a * mB) (h : mL ≤ (1 + ε) * mK) :
    rL ≤ r * (1 + (4 * a + 3 * ε) / q) := by
  have q0 : 0 < q := by linarith
  have rq : 0 < r ^ q := rpow_pos_of_pos r0 q
  have rLq : 0 < rL ^ q := rpow_pos_of_pos rL0 q
  have h1 : mK ≤ (1 + a) * mB * r ^ q := by rw [← div_le_iff₀ rq]; linarith [(abs_le.1 hK).2]
  have h2 : (1 - a) * mB * rL ^ q ≤ mL := by rw [← le_div_iff₀ rLq]; linarith [(abs_le.1 hL).1]
  have t0 : 0 < rL / r := div_pos rL0 r0
  have h3 := one_add_mul_self_le_rpow_one_add (s := rL / r - 1) (by linarith) q1
  rw [add_sub_cancel, div_rpow rL0.le r0.le, le_div_iff₀ rq] at h3
  have h4 : (1 - a) * (1 + q * (rL / r - 1)) ≤ (1 + ε) * (1 + a) := by
    have hh : (1 - a) * (1 + q * (rL / r - 1)) * (mB * r ^ q) ≤ (1 + ε) * (1 + a) * (mB * r ^ q) := by
      calc _ = (1 - a) * mB * ((1 + q * (rL / r - 1)) * r ^ q) := by ring
        _ ≤ (1 - a) * mB * rL ^ q := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) hB.le)
        _ ≤ (1 + ε) * mK := h2.trans h
        _ ≤ (1 + ε) * ((1 + a) * mB * r ^ q) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right hh (by positivity)
  have h5 : q * (rL / r - 1) ≤ 4 * a + 3 * ε := by
    rcases le_total (rL / r) 1 with h | h
    · have : q * (rL / r - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q0.le (by linarith)
      linarith
    · have : 0 ≤ q * (rL / r - 1) := mul_nonneg q0.le (by linarith)
      nlinarith
  have h6 : rL / r ≤ 1 + (4 * a + 3 * ε) / q := by
    have : rL / r - 1 ≤ (4 * a + 3 * ε) / q := by rw [le_div_iff₀ q0]; linarith
    linarith
  rwa [div_le_iff₀' r0] at h6

/-- **The sizes from the measures.** -/
theorem exists_size_of_measure : ∃ κ > 0, ∀ (q r rL δ ε R1 R2 : ℝ) (K L : Set Plane) (μ ν : Measure Plane), 7 ≤ q → 0 < δ → δ ≤ 1 / 48 →
    δ * q ≤ κ → 0 < r → 0 < rL → IsBody K → IsBody L → Good (r * (1 - 2 * δ)) (r * (1 + 2 * δ)) R1 (supp K) →
    Good (rL * (1 - 2 * δ)) (rL * (1 + 2 * δ)) R2 (supp L) → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
    BLClose μ ν (ε * chordMeasure q K univ) → |rL - r| ≤ (512 * δ + 2 * ε) * r := by
  have ck := Pair.cK_pos
  refine ⟨min (1 / 256) (1 / (2 * (28 * Pair.cK) ^ 2)), by positivity,
    fun q r rL δ ε R1 R2 K L μ ν q7 d0 d1 hd r0 rL0 hK hL gK gL hμ hν ε0 hs => ?_⟩
  have h1 := hd.trans (min_le_left _ _)
  have h2 := hd.trans (min_le_right _ _)
  have q0 : 0 < q := by linarith
  have hW : 14 * Pair.cK * (√(2 * δ) * √q) ≤ 1 / 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√(2 * δ)), sq_sqrt (by linarith), sq_sqrt q0.le]
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨hB, mK⟩ := chord_mass_near hK r0 (e := 2 * δ) (by linarith) (by linarith) q7 (by linarith) hW gK
  obtain ⟨-, mL⟩ := chord_mass_near hL rL0 (e := 2 * δ) (by linarith) (by linarith) q7 (by linarith) hW gL
  set mB := chordMeasure q (Metric.closedBall 0 1) univ
  have hm := hs (fun _ => 1) 1 0 (by simp) (LipschitzWith.const _)
  haveI := hμ.finite; haveI := hν.finite
  simp only [integral_const, smul_eq_mul, mul_one, NNReal.coe_zero, add_zero] at hm
  rw [hμ.real_eq _ MeasurableSet.univ, hν.real_eq _ MeasurableSet.univ] at hm
  have hm' := abs_le.1 hm
  have a1 : 64 * (2 * δ * q) ≤ 1 / 2 := by linarith
  have a0 : 0 ≤ 64 * (2 * δ * q) := by positivity
  have u := size_le_of_mass (by linarith) r0 rL0 a0 a1 ε0 hB mK mL (by linarith [hm'.1])
  have eq1 : ∀ x, (4 * (64 * (2 * δ * q)) + 3 * x) / q = 512 * δ + 3 * x / q := fun x => by field_simp; ring
  have eq2 : ∀ x, 0 ≤ x → 3 * x / q ≤ x / 2 := fun x hx => by rw [div_le_iff₀ q0]; nlinarith
  rw [eq1] at u
  have u' : rL ≤ r * (1 + (512 * δ + ε / 2)) := u.trans (mul_le_mul_of_nonneg_left (by linarith [eq2 ε ε0]) r0.le)
  have rε := mul_nonneg r0.le ε0
  have rd := mul_pos r0 d0
  rw [abs_le]; constructor
  · rcases le_or_gt ε (1 / 2) with he | he
    · have mKp : 0 ≤ chordMeasure q K univ := by
        rw [← hμ.real_eq _ MeasurableSet.univ]; exact measureReal_nonneg
      have v := size_le_of_mass (ε := 2 * ε) (by linarith) rL0 r0 a0 a1 (by linarith) hB mL mK (by
        have h1 := mul_le_mul_of_nonneg_left (by linarith [hm'.2] : (1 - ε) * chordMeasure q K univ ≤ chordMeasure q L univ)
          (by linarith : 0 ≤ 1 + 2 * ε)
        have h2 := mul_nonneg (mul_nonneg ε0 mKp) (by linarith : 0 ≤ 1 - 2 * ε)
        linarith)
      rw [eq1] at v
      have v' : r ≤ rL * (1 + (512 * δ + 2 * ε / 2)) := v.trans (mul_le_mul_of_nonneg_left (by linarith [eq2 (2 * ε) (by linarith)]) rL0.le)
      rcases le_total rL r with hh | hh
      · have := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 512 * δ + 2 * ε / 2)
        linarith
      · linarith
    · nlinarith
  · linarith

/-- **The chord measure alone, away from resonance.** -/
theorem exists_bl_error_free : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q δ θ0 ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (|Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K univ) → ∀ θ,
        |width K θ - width L θ| ≤ C * (width K θ0 * ε) / (|Phi q j| / j) ∧
        |supp K θ - supp L θ| ≤ C * (((j:ℝ) ^ 2 + 1 / (|Phi q j| / j)) * (width K θ0 * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_core
  obtain ⟨κ', k0', H'⟩ := exists_size_of_measure
  refine ⟨min (κ / 6180) (min (κ' / 15) (1 / 36000)), by positivity, 6 * (C + 3108), by positivity,
    fun j q δ θ0 ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs θ => ?_⟩
  obtain ⟨jr, j3, qj, Q2⟩ := hr.facts hj2
  have j0 : (0:ℝ) < j := by linarith
  set s := |Phi q j| / (6 * j) with hsdef
  have es : |Phi q j| / j = 6 * s := by rw [hsdef]; field_simp
  rw [es] at hd ⊢
  have s1 : s ≤ 1 := by rw [hsdef, div_le_one (by positivity)]; exact hr.small
  have s0' : 0 ≤ s := by positivity
  have hda : (j:ℝ) ^ 3 * δ ≤ κ / 6180 * (6 * s) := hd.trans (by gcongr; exact min_le_left _ _)
  have hdb : (j:ℝ) ^ 3 * δ ≤ κ' / 15 * (6 * s) := hd.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hdc : (j:ℝ) ^ 3 * δ ≤ 1 / 36000 * (6 * s) := hd.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have s0 : 0 < s := by
    have h0 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    linarith
  have d1 : δ ≤ 1 / 48000 := by nlinarith
  have dq : δ * q ≤ κ' := by
    have h1 : δ * q ≤ δ * (5 / 2 * (j:ℝ) ^ 3) := by gcongr
    have h2 : κ' / 15 * (6 * s) ≤ κ' / 15 * 6 := by gcongr; linarith
    linarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) θ0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) θ0
  have er : width K θ0 = 2 * (width K θ0 / 2) := by ring
  rw [er]
  set r := width K θ0 / 2 with hrdef
  set rL := width L θ0 / 2 with hrLdef
  have hsz := H' q r rL δ ε R1 R2 K L μ ν hr.seven d0 (by linarith) dq r0 rL0 hK.body hL.body gK gL hμ hν hε hs
  have rε : 0 ≤ r * ε := mul_nonneg r0.le hε
  have rd := mul_pos r0 d0
  have j2 : 1 ≤ (j:ℝ) ^ 2 := by nlinarith
  have hB : 0 ≤ r * ε / s := by positivity
  have goal2 : 6 * (C + 3108) * (2 * r * ε) / (6 * s) = 2 * (C + 3108) * (r * ε / s) := by field_simp
  have goal1 : 2 * (C + 3108) * (((j:ℝ) ^ 2 + 1 / s) * (r * ε)) ≤
      6 * (C + 3108) * (((j:ℝ) ^ 2 + 1 / (6 * s)) * (2 * r * ε)) := by
    have e1 : 6 * (C + 3108) * (((j:ℝ) ^ 2 + 1 / (6 * s)) * (2 * r * ε)) =
        2 * (C + 3108) * ((6 * (j:ℝ) ^ 2 + 1 / s) * (r * ε)) := by field_simp
    rw [e1]; gcongr; linarith [sq_nonneg (j:ℝ)]
  rw [goal2]
  rcases le_or_gt ε δ with hεd | hεd
  · have hsz' : |rL - r| ≤ 514 * δ * r := hsz.trans (by gcongr; linarith)
    have gK' := gK.rescale' (ρ := 0) (e := 1030 * δ) r0 d0 (by linarith) (by simp) (by linarith) (by linarith)
    have gL' := gL.rescale' (e := 1030 * δ) r0 d0 (by linarith) hsz' (by linarith) (by linarith)
    obtain ⟨a, b⟩ := H j q r (1030 * δ) s 0 ε R1 R2 K L μ ν hj hj2 hr r0 (by linarith) (by linarith) s0 s1 hK.body hL.body
      hK.centered hL.centered gK' gL' hμ hν hε hs (Or.inr ⟨le_rfl, rfl⟩) θ
    rw [zero_add] at a
    rw [zero_div, mul_zero, zero_add] at b
    exact ⟨a.trans (by gcongr; linarith), (b.trans (by gcongr; linarith)).trans goal1⟩
  · have hsz' : |rL - r| ≤ 518 * (r * ε) := hsz.trans (by nlinarith)
    have h := supp_sub_le_of_size d0 (by linarith) gK gL (T := 518 * (r * ε)) (by nlinarith) hsz'
    have ws : r * ε ≤ r * ε / s := by rw [le_div_iff₀ s0]; exact mul_le_of_le_one_right rε s1
    have hC : 0 ≤ C * (r * ε / s) := by positivity
    constructor
    · exact (width_sub_le_of_supp h θ).trans (by linarith)
    · refine ((h θ).trans ?_).trans goal1
      have h7 : 0 ≤ 1 / s * (r * ε) := by positivity
      have h8 : 0 ≤ C * (((j:ℝ) ^ 2 + 1 / s) * (r * ε)) := by positivity
      have h9 := mul_le_mul_of_nonneg_right j2 rε
      linarith

/-- **Errors in the measure and in the widths, for every exponent `q ≥ 7`.** Two bodies near the disc whose chord
measures have bounded-Lipschitz distance at most `ε F_q(K, ·)(plane)` and whose widths in the given directions
differ by at most `w`. The widths in all directions and the support functions are bounded with the strength
`r_j + |Φ_j| / j` of the observation. The constants `κ`, `C` are absolute. -/
theorem exists_bl_error_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K Set.univ) →
      (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K (φ 0) * ε) / (resonance φ j + |Phi q j| / j) ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
          ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * (width K (φ 0) * ε)) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bls_error_nearest
  obtain ⟨κ', k0', C', C0', H'⟩ := exists_bl_error_free
  refine ⟨min κ κ' / 2, by positivity, 2 * (C + C'), by positivity,
    fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a0 := resonance_nonneg φ j
  set a := resonance φ j
  set b := |Phi q j| / j with hb
  have b0 : 0 ≤ b := by positivity
  have hj3 : 0 < (j:ℝ) ^ 3 * δ := by positivity
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw 0)
  have wε : 0 ≤ width K (φ 0) * ε := mul_nonneg (hK.body.width_pos _).le hε
  set W := width K (φ 0) * ε
  have ab : 0 < a + b := by
    by_contra hh
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ min κ κ' / 2) (not_lt.1 hh)
    linarith
  have key : ∀ {c D x : ℝ}, 0 < c → 0 ≤ D → D ≤ C + C' → 0 ≤ x → x ≤ w + W → a + b ≤ 2 * c →
      D * x / c ≤ 2 * (C + C') * (w + W) / (a + b) := fun {c D x} hc hD hD' hx hx' hab => by
    rw [div_le_div_iff₀ hc ab]
    calc _ ≤ (C + C') * (w + W) * (2 * c) := by gcongr
      _ = _ := by ring
  have key2 : ∀ {c D x : ℝ}, 0 < c → 0 ≤ D → D ≤ C + C' → 0 ≤ x → x ≤ w → a + b ≤ 2 * c →
      D * ((1 + (j:ℝ) ^ 4 * δ) * (x / c) + ((j:ℝ) ^ 2 + 1 / c) * W) ≤
        2 * (C + C') * ((1 + (j:ℝ) ^ 4 * δ) * (w / (a + b)) + ((j:ℝ) ^ 2 + 1 / (a + b)) * W) :=
      fun {c D x} hc hD hD' hx hx' hab => by
    have h0 : 1 / c ≤ 2 * (1 / (a + b)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hc ab]; linarith
    have h1 : x / c ≤ 2 * (w / (a + b)) := by
      calc _ = x * (1 / c) := by ring
        _ ≤ w * (2 * (1 / (a + b))) := by gcongr
        _ = _ := by ring
    have h2 : (j:ℝ) ^ 2 + 1 / c ≤ 2 * ((j:ℝ) ^ 2 + 1 / (a + b)) := by linarith [sq_nonneg (j:ℝ)]
    calc _ ≤ (C + C') * ((1 + (j:ℝ) ^ 4 * δ) * (2 * (w / (a + b))) + 2 * ((j:ℝ) ^ 2 + 1 / (a + b)) * W) := by gcongr
      _ = _ := by ring
  rcases le_total b a with h | h
  · have h1 : (j:ℝ) ^ 3 * δ ≤ κ * a := hd.trans (by
      calc _ ≤ κ / 2 * (2 * a) := by gcongr; exacts [min_le_left _ _, by linarith]
        _ = _ := by ring)
    have ha : 0 < a := by
      by_contra hh
      have := mul_nonpos_of_nonneg_of_nonpos k0.le (not_lt.1 hh); linarith
    obtain ⟨A, B⟩ := H k φ j q δ w ε K L μ ν hj hj2 hr d0 h1 hK hL hμ hν hε hs hw θ
    exact ⟨A.trans (key ha C0.le (by linarith) (by linarith) le_rfl (by linarith)),
      B.trans (key2 ha C0.le (by linarith) hw0 le_rfl (by linarith))⟩
  · have h1 : (j:ℝ) ^ 3 * δ ≤ κ' * b := hd.trans (by
      calc _ ≤ κ' / 2 * (2 * b) := by gcongr; exacts [min_le_right _ _, by linarith]
        _ = _ := by ring)
    have hb0 : 0 < b := by
      by_contra hh
      have := mul_nonpos_of_nonneg_of_nonpos k0'.le (not_lt.1 hh); linarith
    obtain ⟨A, B⟩ := H' j q δ (φ 0) ε K L μ ν hj hj2 hr d0 h1 hK hL hμ hν hε hs θ
    have B' := key2 hb0 C0'.le (by linarith) le_rfl hw0 (by linarith)
    rw [zero_div, mul_zero, zero_add] at B'
    exact ⟨A.trans (key hb0 C0'.le (by linarith) wε (by linarith) (by linarith)), B.trans B'⟩

end FixedWidths
