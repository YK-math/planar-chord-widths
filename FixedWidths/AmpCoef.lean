module

public import FixedWidths.AmpFix
public import FixedWidths.DiscPair

@[expose] public section

/-!
# The coefficient which produces the third harmonic

At a resonant exponent the mixed coefficient `M(j+3, -3)` is at most `-2 j²`.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

section
variable {q : ℝ} {j : ℕ}

lemma T_j_eq (h : IsResonant j q) : T q j = T q 1 + (j:ℝ) ^ 2 - 1 := by
  have h1 := h.2
  have h2 := T_zero_sub_one h.1
  unfold Phi at h1; linarith

lemma T_one_formula (hq : 2 < q) : 2 * (q - 2) * T q 1 = (q - 1) * (3 - q) := by
  have h2 := T_zero_sub_one hq
  have h0 : T q 0 * (2 * (q - 2)) = (q - 1) ^ 2 := by
    have : q - 2 ≠ 0 := by linarith
    simp only [T]; field_simp
  have : T q 1 = T q 0 - (q - 1) := by linarith
  rw [this]; linear_combination h0

/-- The ratio of two values at distance three. -/
lemma T_add_three (hq : 2 < q) (l : ℕ) :
    (q - 1 + 2 * l) * (q + 1 + 2 * l) * (q + 3 + 2 * l) * T q (l + 3) =
      (2 * l + 3 - q) * (2 * l + 5 - q) * (2 * l + 7 - q) * T q l := by
  have h1 := T_succ hq l
  have h2 := T_succ hq (l + 1)
  have h3 := T_succ hq (l + 2)
  push_cast at h2 h3
  rw [show l + 1 + 1 = l + 2 by ring] at h2
  rw [show l + 2 + 1 = l + 3 by ring] at h3
  linear_combination (q - 1 + 2 * l) * (q + 1 + 2 * l) * h3 + (q - 1 + 2 * l) * (2 * (l + 2) + 3 - q) * h2 +
    (2 * (l + 2) + 3 - q) * (2 * (l + 1) + 3 - q) * h1

/-- **The third harmonic is driven at order `j²`.** -/
theorem mixed_third_le (hj : Even j) (h4 : 4 ≤ j) (h : IsResonant j q) :
    mixed q (j + 3) (-3) ≤ -(2 * (j:ℝ) ^ 2) := by
  have hq := h.1
  have j4 : (4:ℝ) ≤ j := by exact_mod_cast h4
  have q1 := sq_lt_of_resonant (by omega) h
  have q2 := resonant_le hj h
  have hT := T_j_eq h
  have h1 := T_one_formula hq
  have q16 : 16 < q := by nlinarith
  have e1 : Tz q ((j:ℤ) + 3) = T q (j + 3) := by exact_mod_cast Tz_natCast q (j + 3)
  have e2 : Tz q (-3) = T q 3 := by rw [Tz_neg]; exact_mod_cast Tz_natCast q 3
  have e3 : Tz q ((j:ℤ) + 3 + -3) = T q j := by rw [add_neg_cancel_right]; exact Tz_natCast q j
  have e4 : T q 3 - T q 1 = 8 + Phi q 3 := by
    have := T_zero_sub_one hq
    unfold Phi; push_cast; linarith
  have t1 : -((q - 1) / 2) ≤ T q 1 := by
    have : 2 * (q - 2) * (-((q - 1) / 2)) ≤ 2 * (q - 2) * T q 1 := by rw [h1]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have t2 : T q 1 ≤ -((q - 1) / 2) + 1 := by
    have : 2 * (q - 2) * T q 1 ≤ 2 * (q - 2) * (-((q - 1) / 2) + 1) := by rw [h1]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have tj : 0 ≤ T q j := by rw [hT]; linarith
  have p3 : 0 ≤ 8 + Phi q 3 := by
    rw [Phi_three hq, neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ (by nlinarith)]
    nlinarith
  -- the two neighbouring terms
  have key : ((q - 1) / 2 + 3 * j) * T q (j + 3) + ((q - 1) / 2 - 3 * j - 9) * T q j ≤ 0 := by
    have h3 := T_add_three hq j
    set D := (q - 1 + 2 * (j:ℝ)) * (q + 1 + 2 * j) * (q + 3 + 2 * j)
    have hD : 0 < D := by
      have : 0 < q - 1 := by linarith
      have : 0 < q + 1 := by linarith
      have : 0 < q + 3 := by linarith
      positivity
    refine le_of_mul_le_mul_left ?_ hD
    have e : D * (((q - 1) / 2 + 3 * j) * T q (j + 3) + ((q - 1) / 2 - 3 * j - 9) * T q j) =
        -(8 * (q - 1) * (2 * j + 3) * (4 * (j:ℝ) ^ 2 + 12 * j + 3 * (q - 1) + 2) * T q j) := by
      linear_combination ((q - 1) / 2 + 3 * j) * h3
    rw [e, mul_zero, neg_nonpos]
    have : 0 < q - 1 := by linarith
    positivity
  have e : mixed q (j + 3) (-3) = ((q - 1) / 2 - (j:ℝ) ^ 2 - 3 * j) * (8 + Phi q 3) + 8 * T q 1 +
      (((q - 1) / 2 + 3 * j) * T q (j + 3) + ((q - 1) / 2 - 3 * j - 9) * T q j) := by
    rw [← e4]; unfold mixed; rw [e1, e2, e3]; push_cast; ring
  rw [e]
  have : ((q - 1) / 2 - (j:ℝ) ^ 2 - 3 * j) * (8 + Phi q 3) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) p3
  nlinarith

lemma abs_Phi_three_le (hj : j ≠ 0) (h : IsResonant j q) : |Phi q 3| ≤ 64 / (j:ℝ) ^ 2 := by
  have hq := h.1
  have q1 := sq_lt_of_resonant hj h
  have j0 : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  rw [Phi_three hq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 64 * q),
    abs_of_pos (by nlinarith : 0 < (q + 1) * (q + 3)), div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- The two settings at a resonant exponent. -/
lemma Amp.of (hj : Even j) (h4 : 4 ≤ j) (h : IsResonant j q) : Amp q j where
  hq := seven_le_resonant (by omega) h
  j2 := by omega
  ev := hj
  root := h.2
  lo := (sq_lt_of_resonant (by omega) h).le
  hi := by linarith [resonant_le hj h]

lemma Reg.of {p : ℝ} (hj : Even j) (h4 : 4 ≤ j) (h : IsResonant j (2 * p + 3)) : Reg (j:ℝ) p := by
  have j4 : (4:ℝ) ≤ j := by exact_mod_cast h4
  have q1 := resonant_ge hj (by omega) h
  have q2 := resonant_le hj h
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

end
end FixedWidths
