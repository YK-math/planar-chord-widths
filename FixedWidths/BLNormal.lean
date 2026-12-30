module
public import FixedWidths.BLFree

/-!
# The normalised form: probability measures and widths corrected by the total mass

The two chord measures are compared after division by their total masses, in the bounded-Lipschitz norm, and the
widths after division by the chord radius `(F_q(K) / F_q(B)) ^ (1/q)`. The second statement returns to the
original scale; the term with the difference of the two chord radii is explicit.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped Pointwise NNReal

namespace FixedWidths
open Jet

lemma IsChordMeas.smul {c q : ℝ} (hc : 0 < c) {K : Set Plane} {μ : Measure Plane} (h : IsChordMeas q K μ) :
    IsChordMeas q (c • K) (ENNReal.ofReal (c ^ q) • μ) where
  finite := by haveI := h.finite; exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  real_eq η hη := by
    rw [chordMeasure_smul hc, ← h.real_eq η hη, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (rpow_nonneg hc.le q), ← measureReal_def]

lemma chordRadius_rpow {q : ℝ} (q0 : 0 < q) {K : Set Plane} (h : 0 < chordMeasure q K univ)
    (hB : 0 < chordMeasure q (Metric.closedBall 0 1) univ) :
    (chordRadius q K)⁻¹ ^ q = chordMeasure q (Metric.closedBall 0 1) univ * (chordMeasure q K univ)⁻¹ := by
  unfold chordRadius
  have h0 := div_pos h hB
  rw [inv_rpow (rpow_nonneg h0.le _), ← rpow_mul h0.le, one_div_mul_cancel q0.ne', rpow_one, inv_div, div_eq_mul_inv]

lemma integral_probOf {μ : Measure Plane} (ψ : Plane → ℝ) : ∫ u, ψ u ∂probOf μ = (μ.real univ)⁻¹ * ∫ u, ψ u ∂μ := by
  rw [probOf, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl

/-- The size of a normalised admissible body. -/
theorem exists_size_const_nearest : ∃ κ > 0, ∀ (j : ℕ) (q δ : ℝ) (K : Set Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
    (j:ℝ) ^ 3 * δ ≤ κ → Admissible δ K →
      0 < chordMeasure q K univ ∧ 0 < chordMeasure q (Metric.closedBall 0 1) univ ∧ 0 < chordRadius q K ∧
      ∀ θ, 0 < supp K θ / chordRadius q K ∧ supp K θ / chordRadius q K ≤ 32 := by
  have ck := Pair.cK_pos
  refine ⟨min (1 / 48) (1 / (2 * (28 * Pair.cK) ^ 2)) / 3, by positivity, fun j q δ K hj hj2 hr d0 hd hK => ?_⟩
  obtain ⟨jr, j3, qj, Q2⟩ := hr.facts hj2
  have q7 := hr.seven
  have h1 : 3 * ((j:ℝ) ^ 3 * δ) ≤ 1 / 48 := by linarith [min_le_left (1 / 48) (1 / (2 * (28 * Pair.cK) ^ 2))]
  have h2 : 3 * ((j:ℝ) ^ 3 * δ) ≤ 1 / (2 * (28 * Pair.cK) ^ 2) := by linarith [min_le_right (1 / 48) (1 / (2 * (28 * Pair.cK) ^ 2))]
  have h3 : δ * q ≤ 3 * ((j:ℝ) ^ 3 * δ) := by
    have : δ * q ≤ δ * (5 / 2 * (j:ℝ) ^ 3) := by gcongr
    have : 0 < (j:ℝ) ^ 3 * δ := by positivity
    linarith
  have d1 : δ ≤ 1 / 48 := by nlinarith
  obtain ⟨r0, R, gK⟩ := hK.good d0 (by linarith) 0
  set r := width K 0 / 2
  obtain ⟨a, b, c⟩ := chordRadius_ge hK.body r0 (e := 2 * δ) (by linarith) (by linarith) q7 (by linarith) (by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√(2 * δ)), sq_sqrt (by linarith), Q2]
    rw [le_div_iff₀ (by positivity)] at h2
    have h4 : δ * q * (2 * (28 * Pair.cK) ^ 2) ≤ 1 := le_trans (by gcongr) h2
    linarith) gK
  have S0 : 0 < chordRadius q K := by linarith
  refine ⟨a, b, S0, fun θ => ⟨div_pos (gK.cpos.trans_le (gK.lo θ)) S0, ?_⟩⟩
  rw [div_le_iff₀ S0]
  have := gK.hi θ
  have : r * (1 + 2 * δ) ≤ r * 2 := by gcongr; linarith
  linarith

/-- **Identification with normalised errors.** `ε` bounds the bounded-Lipschitz distance of the two probability
measures and `w` the difference of the widths after division by the chord radii. The constants are absolute. -/
theorem exists_normal_error_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ)
    (q δ w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ / chordRadius q K - width L θ / chordRadius q L| ≤
          C * (w + ε) / (resonance φ j + |Phi q j| / j) ∧
        |supp K θ / chordRadius q K - supp L θ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
            ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * ε) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_error_all
  obtain ⟨κ', k0', H'⟩ := exists_size_const_nearest
  refine ⟨min κ (κ' / 7), by positivity, C * 64, by positivity,
    fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
  obtain ⟨jr, j3, qj, Q2⟩ := hr.facts hj2
  have q7 := hr.seven
  have r00 : 0 ≤ (resonance φ j + |Phi q j| / j) := add_nonneg (resonance_nonneg φ j) (by positivity)
  have r1 : resonance φ j + |Phi q j| / j ≤ 7 := by
    obtain ⟨i, hi⟩ := exists_eq_resonance φ j
    have h1 : resonance φ j ≤ 1 := by rw [← hi]; unfold distInt; exact (abs_sub_round _).trans (by norm_num)
    have h2 : |Phi q j| / j ≤ 6 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < j))]; exact hr.small
    linarith
  have ha : (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) := hd.trans (by gcongr; exact min_le_left _ _)
  have hb : (j:ℝ) ^ 3 * δ ≤ κ' := by
    refine hd.trans ((mul_le_mul_of_nonneg_left r1 (by positivity)).trans ?_)
    linarith [min_le_right κ (κ' / 7)]
  obtain ⟨mK, mB, sK, hKs⟩ := H' j q δ K hj hj2 hr d0 hb hK
  obtain ⟨mL, -, sL, hLs⟩ := H' j q δ L hj hj2 hr d0 hb hL
  have cK := inv_pos.2 sK
  have cL := inv_pos.2 sL
  have q0 : 0 < q := by linarith
  have eK := chordRadius_rpow q0 mK mB
  have eL := chordRadius_rpow q0 mL mB
  have hm : chordMeasure q ((chordRadius q K)⁻¹ • K) univ = chordMeasure q (Metric.closedBall 0 1) univ := by
    rw [chordMeasure_smul cK, eK, mul_assoc, inv_mul_cancel₀ mK.ne', mul_one]
  have hBL : BLClose (ENNReal.ofReal ((chordRadius q K)⁻¹ ^ q) • μ) (ENNReal.ofReal ((chordRadius q L)⁻¹ ^ q) • ν)
      (ε * chordMeasure q ((chordRadius q K)⁻¹ • K) univ) := fun ψ a b h1 h2 => by
    have := hs ψ a b h1 h2
    rw [integral_probOf, integral_probOf, hμ.real_eq _ MeasurableSet.univ, hν.real_eq _ MeasurableSet.univ] at this
    rw [hm, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (rpow_nonneg cK.le q),
      ENNReal.toReal_ofReal (rpow_nonneg cL.le q), eK, eL, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, ← mul_sub,
      abs_mul, abs_of_pos mB]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left this mB.le
      _ = _ := by ring
  have hdiv : ∀ x y : ℝ, y⁻¹ * x = x / y := fun x y => by rw [inv_mul_eq_div]
  have h := H k φ j q δ w ε _ _ _ _ hj hj2 hr d0 ha (hK.smul cK) (hL.smul cL) (hμ.smul cK) (hν.smul cL) hε hBL
    (fun i => by rw [width_smul cK, width_smul cL, hdiv, hdiv]; exact hw i) θ
  simp only [width_smul cK, width_smul cL, supp_smul cK, supp_smul cL, hdiv] at h
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw 0)
  have h6 : w + width K (φ 0) / chordRadius q K * ε ≤ 64 * (w + ε) := by
    have : width K (φ 0) / chordRadius q K ≤ 64 := by
      unfold width; rw [add_div]; linarith [(hKs (φ 0)).2, (hKs (φ 0 + π)).2]
    have := mul_le_mul_of_nonneg_right this hε
    linarith
  have h7 : width K (φ 0) / chordRadius q K * ε ≤ 64 * ε := by
    gcongr; unfold width; rw [add_div]; linarith [(hKs (φ 0)).2, (hKs (φ 0 + π)).2]
  constructor
  · refine h.1.trans ?_
    rw [mul_assoc C]; gcongr
  · refine h.2.trans ?_
    set L := resonance φ j + |Phi q j| / j
    calc _ ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (64 * (w / L)) + ((j:ℝ) ^ 2 + 1 / L) * (64 * ε)) := by
          gcongr
          linarith [(by positivity : 0 ≤ w / L)]
      _ = _ := by ring

/-- **Return to the original scale.** The additional term is a multiple of the difference of the two chord radii,
which the normalised data do not see. -/
theorem exists_original_scale_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ)
    (q δ w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ chordRadius q K * (C * (w + ε) / (resonance φ j + |Phi q j| / j)) +
          64 * |chordRadius q K - chordRadius q L| ∧
        |supp K θ - supp L θ| ≤
          chordRadius q K * (C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
            ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * ε)) +
          32 * |chordRadius q K - chordRadius q L| := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_error_all
  obtain ⟨κ', k0', H'⟩ := exists_size_const_nearest
  refine ⟨min κ (κ' / 7), by positivity, C, C0,
    fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
  have r00 : 0 ≤ (resonance φ j + |Phi q j| / j) := add_nonneg (resonance_nonneg φ j) (by positivity)
  have r1 : resonance φ j + |Phi q j| / j ≤ 7 := by
    obtain ⟨i, hi⟩ := exists_eq_resonance φ j
    have h1 : resonance φ j ≤ 1 := by rw [← hi]; unfold distInt; exact (abs_sub_round _).trans (by norm_num)
    have h2 : |Phi q j| / j ≤ 6 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < j))]; exact hr.small
    linarith
  have ha : (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) := hd.trans (by gcongr; exact min_le_left _ _)
  have hb : (j:ℝ) ^ 3 * δ ≤ κ' := by
    refine hd.trans ((mul_le_mul_of_nonneg_left r1 (by positivity)).trans ?_)
    linarith [min_le_right κ (κ' / 7)]
  obtain ⟨-, -, sK, -⟩ := H' j q δ K hj hj2 hr d0 hb hK
  obtain ⟨-, -, sL, hLs⟩ := H' j q δ L hj hj2 hr d0 hb hL
  obtain ⟨h1, h2⟩ := H k φ j q δ w ε K L μ ν hj hj2 hr d0 ha hK hL hμ hν hε hs hw θ
  have key : ∀ (x y B M : ℝ), |x / chordRadius q K - y / chordRadius q L| ≤ B → |y / chordRadius q L| ≤ M →
      |x - y| ≤ chordRadius q K * B + M * |chordRadius q K - chordRadius q L| := fun x y B M a b => by
    have e : x - y = chordRadius q K * (x / chordRadius q K - y / chordRadius q L) +
        y / chordRadius q L * (chordRadius q K - chordRadius q L) := by field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos sK]
    gcongr
  refine ⟨key _ _ _ _ h1 ?_, key _ _ _ _ h2 ?_⟩
  · unfold width; rw [add_div, abs_of_pos (add_pos (hLs θ).1 (hLs (θ + π)).1)]
    linarith [(hLs θ).2, (hLs (θ + π)).2]
  · rw [abs_of_pos (hLs θ).1]; exact (hLs θ).2

/-- Every admissible body near a disc has a chord measure in the sense of `IsChordMeas`. -/
theorem exists_isChordMeas {q δ : ℝ} {K : Set Plane} (hq : 3 ≤ q) (d0 : 0 < δ) (d1 : δ ≤ 1 / 48) (hK : Admissible δ K) :
    ∃ μ, IsChordMeas q K μ := by
  obtain ⟨r0, R, gK⟩ := hK.good d0 (by linarith) 0
  have b := between_wulff gK.cpos gK.lo gK.hi
  rw [wulff_supp hK.body] at b
  exact ⟨_, isChordMeas_of_between b hq⟩

/-- The size of a normalised admissible body at a resonant exponent. -/
theorem exists_size_const : ∃ κ > 0, ∀ (j : ℕ) (q δ : ℝ) (K : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
    (j:ℝ) ^ 3 * δ ≤ κ → Admissible δ K →
      0 < chordMeasure q K univ ∧ 0 < chordMeasure q (Metric.closedBall 0 1) univ ∧ 0 < chordRadius q K ∧
      ∀ θ, 0 < supp K θ / chordRadius q K ∧ supp K θ / chordRadius q K ≤ 32 := by
  obtain ⟨κ, k0, H⟩ := exists_size_const_nearest
  exact ⟨κ, k0, fun j q δ K hj hj2 hr => H j q δ K hj hj2 (hr.nearest hj hj2)⟩

/-- **Identification with normalised errors** at a resonant exponent. -/
theorem exists_normal_error : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ / chordRadius q K - width L θ / chordRadius q L| ≤ C * (w + ε) / resonance φ j ∧
        |supp K θ / chordRadius q K - supp L θ / chordRadius q L| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / resonance φ j) + ((j:ℝ) ^ 2 + 1 / resonance φ j) * ε) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_error_all
  refine ⟨κ, k0, C, C0, fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
  have h0 : resonance φ j + |Phi q j| / j = resonance φ j := by rw [hr.2, abs_zero, zero_div, add_zero]
  have h := H k φ j q δ w ε K L μ ν hj hj2 (hr.nearest hj hj2) d0 (by rw [h0]; exact hd) hK hL hμ hν hε hs hw θ
  rwa [h0] at h

/-- **Return to the original scale** at a resonant exponent. -/
theorem exists_original_scale : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ chordRadius q K * (C * (w + ε) / resonance φ j) +
          64 * |chordRadius q K - chordRadius q L| ∧
        |supp K θ - supp L θ| ≤ chordRadius q K * (C * ((1 + (j:ℝ) ^ 4 * δ) * (w / resonance φ j) + ((j:ℝ) ^ 2 + 1 / resonance φ j) * ε)) +
          32 * |chordRadius q K - chordRadius q L| := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_original_scale_all
  refine ⟨κ, k0, C, C0, fun k _ φ j q δ w ε K L μ ν hj hj2 hr d0 hd hK hL hμ hν hε hs hw θ => ?_⟩
  have h0 : resonance φ j + |Phi q j| / j = resonance φ j := by rw [hr.2, abs_zero, zero_div, add_zero]
  have h := H k φ j q δ w ε K L μ ν hj hj2 (hr.nearest hj hj2) d0 (by rw [h0]; exact hd) hK hL hμ hν hε hs hw θ
  rwa [h0] at h

end FixedWidths
