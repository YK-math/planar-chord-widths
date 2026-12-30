module
public import FixedWidths.Inverse

/-!
# Lower bounds for the odd multipliers

`τ_l = T_l - T_1`, so that `Φ_l = 1 - l² + τ_l`. For odd `l` one has `0 ≤ τ_l ≤ l² - 1` and
`-Φ_l ≥ l² (l² - 1) / (9 (q + l²))`.
-/
@[expose] public section

namespace FixedWidths

/-- `τ_l = T_l - T_1`. -/
noncomputable def tau (q : ℝ) (l : ℕ) : ℝ := T q l - T q 1

section
variable {q : ℝ}

lemma Phi_eq_tau (hq : 2 < q) (l : ℕ) : Phi q l = 1 - (l:ℝ) ^ 2 + tau q l := by
  have := T_zero_sub_one hq; unfold Phi tau; linarith

lemma tau_one : tau q 1 = 0 := sub_self _

lemma abs_T_decay (hq : 7 ≤ q) (l : ℕ) : |T q l| ≤ T q 0 * (q / (q + l ^ 2)) := by
  have hq0 : 0 < q := by linarith
  induction l with
  | zero =>
    rw [abs_of_pos (T_zero_pos (by linarith))]
    simp [hq0.ne']
  | succ l ih =>
    have hl : (0:ℝ) ≤ l := l.cast_nonneg
    have h0 := T_zero_pos (q := q) (by linarith)
    rw [T_add_one, abs_mul]
    have d1 : 0 < q - 1 + 2 * (l:ℝ) := by linarith
    have key : |(2 * l + 3 - q) / (q - 1 + 2 * l)| ≤ (q + l ^ 2) / (q + (l + 1) ^ 2) := by
      rw [abs_div, abs_of_pos d1, div_le_div_iff₀ d1 (by positivity)]
      rcases le_total (2 * (l:ℝ) + 3) q with h | h
      · rw [abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg hl hq0.le, pow_nonneg hl 3, pow_nonneg hl 2]
      · rw [abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg hl hq0.le, pow_nonneg hl 3, pow_nonneg hl 2,
          mul_nonneg (pow_nonneg hl 2) (sub_nonneg.2 hq), mul_nonneg hl (sub_nonneg.2 hq)]
    calc _ ≤ (q + l ^ 2) / (q + (l + 1) ^ 2) * (T q 0 * (q / (q + l ^ 2))) := by gcongr
      _ = _ := by push_cast; field_simp

lemma T_one_neg (hq : 7 ≤ q) : T q 1 ≤ 0 := by
  have h := T_succ (q := q) (by linarith) 0
  have h0 := T_zero_pos (q := q) (by linarith)
  norm_num at h
  nlinarith

lemma abs_T_le_one (hq : 7 ≤ q) {l : ℕ} (hl : 1 ≤ l) : |T q l| ≤ -T q 1 := by
  induction l, hl using Nat.le_induction with
  | base => rw [abs_of_nonpos (T_one_neg hq)]
  | succ l _ ih =>
    rw [T_add_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ratio_abs_le (by linarith) l).le).trans ih

lemma T_zero_le_self (hq : 7 ≤ q) : T q 0 ≤ q := by
  simp only [T]; rw [div_le_iff₀ (by linarith)]; nlinarith

lemma tau_nonneg (hq : 7 ≤ q) {l : ℕ} (hl : 1 ≤ l) : 0 ≤ tau q l := by
  have := (abs_le.1 (abs_T_le_one hq hl)).1; unfold tau; linarith

lemma abs_tau_le (hq : 7 ≤ q) (l : ℕ) : |tau q l| ≤ 2 * q := by
  have h1 := abs_le.1 ((abs_T_le (q := q) (by linarith) l).trans (T_zero_le_self hq))
  have h2 := abs_le.1 ((abs_T_le (q := q) (by linarith) 1).trans (T_zero_le_self hq))
  unfold tau; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma Phi_step_ge (hq : 7 ≤ q) (l : ℕ) :
    4 * (l + 1) * ((l:ℝ) ^ 2 / (q + l ^ 2)) ≤ Phi q l - Phi q (l + 2) := by
  have hq0 : 0 < q := by linarith
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have d1 : 0 < q - 1 + 2 * (l:ℝ) := by linarith
  have d2 : 0 < q + 1 + 2 * (l:ℝ) := by linarith
  rw [Phi_gap (by linarith) l]
  have h1 : T q l - T q (l + 1) = T q l * ((2 * q - 4) / (q - 1 + 2 * l)) := by
    rw [T_add_one]; field_simp; ring
  have h2 := (abs_le.1 (abs_T_decay hq l)).1
  have h3 : T q 0 * (2 * q - 4) = (q - 1) ^ 2 := by 
    have : q - 2 ≠ 0 := by linarith
    simp only [T]; field_simp; ring
  have h4 : -(q / (q + l ^ 2)) ≤ (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by
    rw [h1, le_div_iff₀ d2]
    calc _ ≤ -((q - 1) ^ 2 / (q - 1 + 2 * l) * (q / (q + l ^ 2))) := by
          rw [neg_mul, neg_le_neg_iff, mul_comm (q / (q + (l:ℝ) ^ 2))]
          gcongr
          rw [div_le_iff₀ d1]; nlinarith
      _ = -(T q 0 * (q / (q + l ^ 2))) * ((2 * q - 4) / (q - 1 + 2 * l)) := by rw [← h3]; ring
      _ ≤ _ := by
          have : 0 ≤ (2 * q - 4) / (q - 1 + 2 * l) := div_nonneg (by linarith) d1.le
          gcongr
  have h5 : (l:ℝ) ^ 2 / (q + l ^ 2) = 1 - q / (q + l ^ 2) := by
    have : q + (l:ℝ) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [h5]
  gcongr; linarith

lemma Phi_odd_le (hq : 7 ≤ q) (n : ℕ) :
    ((2 * n + 1 : ℕ):ℝ) ^ 2 * (((2 * n + 1 : ℕ):ℝ) ^ 2 - 1) / (9 * (q + ((2 * n + 1 : ℕ):ℝ) ^ 2)) ≤ -Phi q (2 * n + 1) := by
  have hq0 : 0 < q := by linarith
  induction n with
  | zero => simp [Phi_one (show 2 < q by linarith)]
  | succ n ih =>
    have h := Phi_step_ge hq (2 * n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
    set l := 2 * n + 1 with hl
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    have key : ((l + 2 : ℕ):ℝ) ^ 2 * (((l + 2 : ℕ):ℝ) ^ 2 - 1) / (9 * (q + ((l + 2 : ℕ):ℝ) ^ 2)) ≤
        (l:ℝ) ^ 2 * ((l:ℝ) ^ 2 - 1) / (9 * (q + (l:ℝ) ^ 2)) + 4 * (l + 1) * ((l:ℝ) ^ 2 / (q + l ^ 2)) := by
      push_cast
      calc _ ≤ ((l:ℝ) + 2) ^ 2 * (((l:ℝ) + 2) ^ 2 - 1) / (9 * (q + (l:ℝ) ^ 2)) := by
            have : 0 ≤ ((l:ℝ) + 2) ^ 2 * (((l:ℝ) + 2) ^ 2 - 1) := mul_nonneg (by positivity) (by nlinarith)
            gcongr; linarith
        _ ≤ ((l:ℝ) ^ 2 * ((l:ℝ) ^ 2 - 1) + 36 * (l + 1) * l ^ 2) / (9 * (q + (l:ℝ) ^ 2)) := by
            gcongr
            have : 0 ≤ ((l:ℝ) + 1) * (28 * l ^ 2 - 16 * l - 12) := mul_nonneg (by linarith) (by nlinarith)
            linear_combination this
        _ = _ := by field_simp; ring
    linarith

lemma Phi_odd_ne (hq : 7 ≤ q) {l : ℕ} (hl : Odd l) (h1 : l ≠ 1) : Phi q l ≠ 0 := by
  have h3 : 3 ≤ l := by obtain ⟨m, rfl⟩ := hl; omega
  obtain ⟨m, rfl⟩ := hl
  have := Phi_odd_le hq m
  have h2 : (3:ℝ) ≤ ((2 * m + 1 : ℕ):ℝ) := by exact_mod_cast h3
  have : 0 < ((2 * m + 1 : ℕ):ℝ) ^ 2 * (((2 * m + 1 : ℕ):ℝ) ^ 2 - 1) / (9 * (q + ((2 * m + 1 : ℕ):ℝ) ^ 2)) := by
    have : 0 < ((2 * m + 1 : ℕ):ℝ) ^ 2 - 1 := by nlinarith
    have : 0 < q := by linarith
    positivity
  intro h; linarith

/-- The size needed for the correction term of the odd part. -/
lemma tau_sq_div (hq : 7 ≤ q) {Q : ℝ} (hQ : 0 < Q) (hQq : Q ^ 2 = q) {l : ℕ} (hl : Odd l) (h3 : 3 ≤ l) :
    |tau q l ^ 2 / Phi q l| ≤ 90 * Q ^ 3 / l := by
  obtain ⟨n, rfl⟩ := hl
  have h := Phi_odd_le hq n
  have ht := tau_nonneg hq (l := 2 * n + 1) (by omega)
  have ht2 := (le_abs_self _).trans (abs_tau_le hq (2 * n + 1))
  have he := Phi_eq_tau (q := q) (by linarith) (2 * n + 1)
  set l := 2 * n + 1 with hl
  have h1 : (3:ℝ) ≤ l := by exact_mod_cast h3
  have hl0 : (0:ℝ) < l := by linarith
  have a1 : 8 * (l:ℝ) ^ 2 ≤ 9 * (l ^ 2 - 1) := by nlinarith
  have hP : 0 < -Phi q l := lt_of_lt_of_le (by
    have : 0 < (l:ℝ) ^ 2 - 1 := by nlinarith
    have : 0 < q := by linarith
    positivity) h
  have ht1 : tau q l ≤ l ^ 2 := by linarith
  rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_neg (by linarith), div_le_div_iff₀ hP hl0]
  have hb : (l:ℝ) ^ 4 ≤ 11 * (q + l ^ 2) * (-Phi q l) := by
    rw [div_le_iff₀ (by nlinarith)] at h
    nlinarith [sq_nonneg (l:ℝ), mul_nonneg (show 0 ≤ q + (l:ℝ) ^ 2 by nlinarith) hP.le]
  rcases le_total (l:ℝ) Q with hc | hc
  · have a2 : (l:ℝ) ^ 2 ≤ q := by rw [← hQq]; gcongr
    calc tau q l ^ 2 * l ≤ ((l:ℝ) ^ 2) ^ 2 * Q := by gcongr
      _ = (l:ℝ) ^ 4 * Q := by ring
      _ ≤ 11 * (q + l ^ 2) * (-Phi q l) * Q := by gcongr
      _ ≤ 11 * (q + q) * (-Phi q l) * Q := by gcongr
      _ = 22 * Q ^ 3 * (-Phi q l) := by rw [← hQq]; ring
      _ ≤ _ := by gcongr; norm_num
  · have a2 : q ≤ (l:ℝ) ^ 2 := by rw [← hQq]; gcongr
    have hb2 : (l:ℝ) ^ 2 ≤ 22 * (-Phi q l) := by
      have : (l:ℝ) ^ 4 ≤ 11 * (l ^ 2 + l ^ 2) * (-Phi q l) := hb.trans (by gcongr)
      have h5 : (l:ℝ) ^ 2 * l ^ 2 ≤ l ^ 2 * (22 * (-Phi q l)) := by linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    have : tau q l ^ 2 * l * Q ≤ 90 * Q ^ 3 * (-Phi q l) * Q := by
      calc _ ≤ (2 * q) ^ 2 * l * l := by gcongr
        _ = 4 * q ^ 2 * (l:ℝ) ^ 2 := by ring
        _ ≤ 4 * q ^ 2 * (22 * (-Phi q l)) := by gcongr
        _ = 88 * Q ^ 3 * (-Phi q l) * Q := by rw [← hQq]; ring
        _ ≤ _ := by gcongr; norm_num
    exact le_of_mul_le_mul_right this hQ
end
end FixedWidths
