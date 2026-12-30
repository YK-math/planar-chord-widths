module
public import FixedWidths.NoiseGeom

/-!
# Identification with errors in the measure and in the widths

The chord measures are allowed to differ on every Borel set by `ε` times the total mass, and the widths by `w`.
No upper bound on `w` or `ε` is assumed.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

/-- **Two widths and the chord measure, both with errors.** -/
theorem exists_noise_error : ∃ κ > 0, ∃ C > 0,
    ∀ (j : ℕ) (q δ θ0 θ1 w ε : ℝ) (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → 0 ≤ ε →
      (∀ η, MeasurableSet η → |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K univ) →
      |width K θ0 - width L θ0| ≤ w → |width K θ1 - width L θ1| ≤ w → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K θ0 * ε) / |sin (j * (θ1 - θ0))| ∧
        |supp K θ - supp L θ| ≤ C * (j:ℝ) ^ 2 * (w + width K θ0 * ε) / |sin (j * (θ1 - θ0))| := by
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ := exists_upper_const
  obtain ⟨κ', k0', C', C0', H⟩ := exists_width_error
  have hcT : 0 ≤ NPair.cT := by
    have := cN_pos; have := cV_nonneg; unfold NPair.cT; positivity
  set A := 1 + 16 * π * NPair.cT with hA
  have A1 : 1 ≤ A := by rw [hA]; have := pi_pos; have : 0 ≤ 16 * π * NPair.cT := by positivity
                        linarith
  refine ⟨min (κ / 3) κ', by positivity, C' + 660 * 4 * 3000 * A, by positivity,
    fun j q δ θ0 θ1 w ε K L hj hj2 hr d0 hd hK hL hε hs w0 w1 θ => ?_⟩
  obtain ⟨jr, j3, q7, q2, qj, Q2, Q0, Qj, Q3⟩ := root_facts hj hj2 hr
  set s := |sin (j * (θ1 - θ0))| with hsdef
  have s1 : s ≤ 1 := abs_sin_le_one _
  have s0' : 0 ≤ s := abs_nonneg _
  have hda : (j:ℝ) ^ 3 * δ ≤ κ / 3 * s := hd.trans (by gcongr; exact min_le_left _ _)
  have hdb : (j:ℝ) ^ 3 * δ ≤ κ' * s := hd.trans (by gcongr; exact min_le_right _ _)
  have s0 : 0 < s := by
    have h0 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    refine lt_of_le_of_ne s0' fun h => ?_
    rw [← h, mul_zero] at hda; linarith
  have hw : 0 ≤ w := (abs_nonneg _).trans w0
  have e1 : (j:ℝ) ^ 3 * (3 * δ) ≤ κ * s := by linarith
  have e1' : (j:ℝ) ^ 3 * (3 * δ) ≤ κ := e1.trans (mul_le_of_le_one_right k0.le s1)
  have d1 : δ ≤ 1 / 48 := by nlinarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) θ0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) θ0
  rcases hε.eq_or_lt with hε0 | hε0
  · subst hε0
    have hsame : SameChord q K L := fun η hη => by
      have := hs η hη; rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    obtain ⟨a, b⟩ := H j q δ θ0 θ1 w K L hj hj2 hr d0 hdb hK hL hsame w0 w1 θ
    rw [mul_zero, add_zero]
    have hC : C' ≤ C' + 660 * 4 * 3000 * A := by linarith
    exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
  set r := width K θ0 / 2 with hrdef
  set rL := width L θ0 / 2 with hrLdef
  have hrr := abs_le.1 w0
  have hr1 : rL - r ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.1]
  have hr2 : r - rL ≤ w / 2 := by rw [hrdef, hrLdef]; linarith [hrr.2]
  set w' := w + width K θ0 * ε with hw'
  have rε : 0 < r * ε := mul_pos r0 hε0
  have ww : w + r * ε ≤ w' := by rw [hw', show width K θ0 = 2 * r by rw [hrdef]; ring]; linarith
  have w0' : 0 < w' := by linarith
  have w1' : w ≤ w' := by linarith
  have hB : 0 ≤ w' / s := by positivity
  have j2 : 1 ≤ (j:ℝ) ^ 2 := by nlinarith
  have hAB := mul_le_mul_of_nonneg_right A1 hB
  have hCB := mul_nonneg C0'.le hB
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
    have ck := Pair.cK_pos
    have s2 : 37828 * Pair.cK * (√(3 * δ) * Q) ≤ 1 / 1000 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, mul_pow (√(3 * δ)), sq_sqrt (by linarith)]
      exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans k3
    have s3 : 2 * cE * cO * (3 * δ * Q ^ 3) ≤ 1 / 1000 := by
      have := cE_pos; have := cO_pos
      refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans ?_
      linarith
    have hW : 14 * Pair.cK * (√(3 * δ) * Q) ≤ 1 := by
      have : 0 ≤ Pair.cK * (√(3 * δ) * Q) := by positivity
      linarith
    obtain ⟨R, X, Λ, cc, nn, ν, Y⟩ := exists_npair hK.body hL.body r0 (by linarith) (by linarith) q7
      (by rw [← Q2]; linarith) hW hε0 gK' gL' hs
    have fe : ∀ t, Y.f t = r⁻¹ * (supp L t - supp K t) := fun t => by simp only [NPair.f]; ring
    have ge : ∀ t, Y.Gf t = r⁻¹ * (width L t - width K t) := fun t => by simp only [NPair.Gf, fe, width]; ring
    have z : ∀ t, |width K t - width L t| ≤ w → |Y.Gf t| ≤ (w + r * ε) / r := fun t ht => by
      rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_eq_div, abs_sub_comm]
      exact div_le_div_of_nonneg_right (ht.trans (by linarith)) r0.le
    have Z := Y.size_err (fun _ => rfl) hj hj2 (by rw [Q2]; exact hr) (z θ0 w0) (z θ1 w1) k0.le e1 k2 s2 s3 (by positivity)
    rw [← hsdef] at Z
    have key : r * (3000 * ((w + r * ε) / r + NPair.cT * (16 * π * ε)) / s) ≤ 3000 * (A * (w' / s)) := by
      have e : r * (3000 * ((w + r * ε) / r + NPair.cT * (16 * π * ε)) / s) =
          3000 * ((w + r * ε + 16 * π * NPair.cT * (r * ε)) / s) := by field_simp
      rw [e, ← mul_div_assoc A]
      have h1 : 16 * π * NPair.cT * (r * ε) ≤ 16 * π * NPair.cT * w' := by gcongr; linarith
      have h2 : A * w' = w' + 16 * π * NPair.cT * w' := by rw [hA]; ring
      gcongr; linarith
    constructor
    · have h1 := Z.Gf_le Y θ
      rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_le_iff₀ r0, abs_sub_comm] at h1
      refine (h1.trans key).trans ?_
      rw [mul_div_assoc]; linarith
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
      have h2 : ∀ x, r * (660 * (q * x)) = 660 * q * (r * x) := fun x => by ring
      rw [h2, mul_div_assoc ((C' + 660 * 4 * 3000 * A) * (j:ℝ) ^ 2)]
      have h3 : 0 ≤ A * (w' / s) := by positivity
      calc _ ≤ 660 * q * (3000 * (A * (w' / s))) := mul_le_mul_of_nonneg_left key (by positivity)
        _ ≤ 660 * (2 * (j:ℝ) ^ 2) * (3000 * (A * (w' / s))) := by gcongr
        _ ≤ _ := by
          have h4 := mul_nonneg (sq_nonneg (j:ℝ)) hCB
          have h5 := mul_nonneg (sq_nonneg (j:ℝ)) h3
          linarith
  · -- the error dominates the deviation
    have h : ∀ t, |supp K t - supp L t| ≤ 6 * w := fun t => by
      have a := gK.lo t; have b := gK.hi t; have c := gL.lo t; have d := gL.hi t
      have c1 := mul_le_mul_of_nonneg_right hr1 (by linarith : 0 ≤ 1 + 2 * δ)
      have c2 := mul_le_mul_of_nonneg_right hr2 (by linarith : 0 ≤ 1 - 2 * δ)
      have c3 : w / 2 * (1 + 2 * δ) ≤ w := by linarith [mul_le_mul_of_nonneg_left d1 hw]
      have c4 : w / 2 * (1 - 2 * δ) ≤ w := by linarith [mul_nonneg hw d0.le]
      rw [abs_le]; constructor <;> linarith
    have ws : w' ≤ w' / s := by rw [le_div_iff₀ s0]; exact mul_le_of_le_one_right w0'.le s1
    constructor
    · have a := abs_le.1 (h θ); have b := abs_le.1 (h (θ + π))
      have : |width K θ - width L θ| ≤ 12 * w := by
        unfold width; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
      refine this.trans ?_
      rw [mul_div_assoc]; linarith
    · refine (h θ).trans ?_
      rw [mul_div_assoc]
      have h8 := mul_le_mul_of_nonneg_right j2 (by linarith : 0 ≤ (C' + 660 * 4 * 3000 * A) * (w' / s))
      linarith

/-- The same for a finite list of directions. -/
theorem exists_noises_error : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * resonance φ j →
      Admissible δ K → Admissible δ L → 0 ≤ ε →
      (∀ η, MeasurableSet η → |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K univ) →
      (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K (φ 0) * ε) / resonance φ j ∧
        |supp K θ - supp L θ| ≤ C * (j:ℝ) ^ 2 * (w + width K (φ 0) * ε) / resonance φ j := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_noise_error
  refine ⟨κ, k0, C, C0, fun k _ φ j q δ w ε K L hj hj2 hr d0 hd hK hL hε hs hw θ => ?_⟩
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
  have hW : 0 ≤ w + width K (φ 0) * ε := add_nonneg hw0 (mul_nonneg (hK.body.width_pos _).le hε)
  obtain ⟨a, b⟩ := H j q δ (φ 0) (φ i) w ε K L hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hε hs (hw 0) (hw i) θ
  exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩

end FixedWidths
