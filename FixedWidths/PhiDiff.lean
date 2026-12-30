module
public import FixedWidths.SinSum

/-!
# Differences of the multiplier along frequencies of one parity
-/
@[expose] public section
open Real Set Finset

namespace FixedWidths
variable {q : ℝ}

lemma T_zero_le' (hq : 7 ≤ q) : T q 0 ≤ q - 1 := by
  linarith [T_zero_sub_one (q := q) (by linarith), T_one_neg hq]

/-- Two steps change `T` by `O(l+1)`. -/
lemma T_two_step (hq : 7 ≤ q) (l : ℕ) : |T q l - T q (l + 2)| ≤ 8 * (l + 1) := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have hd : 0 < q - 1 + 2 * (l:ℝ) := by linarith
  have hd' : 0 < q - 1 + 2 * ((l + 1 : ℕ):ℝ) := by push_cast; linarith
  have hT := (abs_T_le (q := q) (by linarith) l).trans (T_zero_le' hq)
  have h2 := ratio_abs_le (q := q) (by linarith) (l + 1)
  have e : T q l - T q (l + 2) = ((1 + (2 * ((l + 1 : ℕ):ℝ) + 3 - q) / (q - 1 + 2 * ((l + 1 : ℕ):ℝ))) -
      (4 * l + 2) / (q - 1 + 2 * l) * ((2 * ((l + 1 : ℕ):ℝ) + 3 - q) / (q - 1 + 2 * ((l + 1 : ℕ):ℝ)))) * T q l := by
    rw [show l + 2 = (l + 1) + 1 from rfl, T_add_one (l + 1), T_add_one l]
    have : (2 * (l:ℝ) + 3 - q) / (q - 1 + 2 * l) = (4 * l + 2) / (q - 1 + 2 * l) - 1 := by
      field_simp; ring
    rw [this]; ring
  have e2 : 1 + (2 * ((l + 1 : ℕ):ℝ) + 3 - q) / (q - 1 + 2 * ((l + 1 : ℕ):ℝ)) =
      (4 * l + 6) / (q - 1 + 2 * ((l + 1 : ℕ):ℝ)) := by
    field_simp; push_cast; ring
  rw [e, abs_mul]
  set r := (2 * ((l + 1 : ℕ):ℝ) + 3 - q) / (q - 1 + 2 * ((l + 1 : ℕ):ℝ)) with hr
  have q1 : 0 < q - 1 := by linarith
  have b1 : |1 + r| ≤ (4 * l + 6) / (q - 1) := by
    rw [e2, abs_of_nonneg (by positivity)]; gcongr; push_cast; linarith
  have b2 : |(4 * (l:ℝ) + 2) / (q - 1 + 2 * l) * r| ≤ (4 * l + 2) / (q - 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * (l:ℝ) + 2) / (q - 1 + 2 * l))]
    refine (mul_le_of_le_one_right (by positivity) h2.le).trans ?_
    gcongr; linarith
  calc _ ≤ ((4 * l + 6) / (q - 1) + (4 * l + 2) / (q - 1)) * (q - 1) := by
        gcongr; exact (abs_sub _ _).trans (add_le_add b1 b2)
    _ = _ := by field_simp; ring

lemma Phi_step_abs (hq : 7 ≤ q) (l : ℕ) : |Phi q l - Phi q (l + 2)| ≤ 8 * (l + 1) := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have h := abs_step_le (q := q) (by linarith) l
  have hd : 0 < q + 1 + 2 * (l:ℝ) := by linarith
  rw [Phi_gap (by linarith), abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * (l + 1))]
  have : |1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l)| ≤ 1 + 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos hd]
    gcongr
    rw [div_le_one hd]; linarith
  nlinarith

/-- Second differences along one parity. -/
lemma Phi_second (hq : 7 ≤ q) (l : ℕ) :
    |(Phi q l - Phi q (l + 2)) - (Phi q (l + 2) - Phi q (l + 4))| ≤ 16 + 112 * (l + 1) ^ 2 / q := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have hd : 0 < q + 1 + 2 * (l:ℝ) := by linarith
  have hd' : 0 < q + 5 + 2 * (l:ℝ) := by linarith
  have q0 : 0 < q := by linarith
  have g1 := Phi_gap (q := q) (by linarith) l
  have g2 := Phi_gap (q := q) (by linarith) (l + 2)
  have s2 := abs_step_le (q := q) (by linarith) (l + 2)
  have t1 := T_two_step hq l
  have t2 := T_two_step hq (l + 1)
  push_cast at g2 t2
  rw [show l + 2 + 2 = l + 4 from rfl] at g2
  set D := T q l - T q (l + 1)
  set D' := T q (l + 2) - T q (l + 2 + 1)
  have hD : |D - D'| ≤ 24 * (l + 1) := by
    have : D - D' = (T q l - T q (l + 2)) - (T q (l + 1) - T q (l + 1 + 2)) := by simp only [D, D']; ring_nf
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  have e : (Phi q l - Phi q (l + 2)) - (Phi q (l + 2) - Phi q (l + 4)) =
      -8 * (1 + D' / (q + 5 + 2 * l)) + 4 * (l + 1) * ((D - D') / (q + 1 + 2 * l) + D' / (q + 5 + 2 * l) * (4 / (q + 1 + 2 * l))) := by
    rw [g1, g2, show q + 1 + 2 * ((l:ℝ) + 2) = q + 5 + 2 * l by ring]
    field_simp; ring
  have b0 : |D' / (q + 5 + 2 * l)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd', div_le_one hd']; linarith
  have b1 : |(D - D') / (q + 1 + 2 * l)| ≤ 24 * (l + 1) / q := by
    rw [abs_div, abs_of_pos hd]; gcongr; linarith
  have b2 : |D' / (q + 5 + 2 * l) * (4 / (q + 1 + 2 * l))| ≤ 4 * (l + 1) / q := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / (q + 1 + 2 * (l:ℝ)))]
    calc _ ≤ 1 * (4 / q) := by gcongr; linarith
      _ ≤ _ := by rw [one_mul]; gcongr; linarith
  rw [e]
  calc _ ≤ 8 * (1 + 1) + 4 * (l + 1) * (24 * (l + 1) / q + 4 * (l + 1) / q) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, show |(-8:ℝ)| = 8 by norm_num]
          gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_one]; linarith
        · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * (l + 1))]
          gcongr; exact (abs_add_le _ _).trans (add_le_add b1 b2)
    _ = _ := by ring

lemma step_alt (hq : 7 ≤ q) (l : ℕ) :
    |(-1) ^ l * (T q l - T q (l + 1)) - (q - 1)| ≤ 4 * l * (l + 1) := by
  induction l with
  | zero => rw [← T_zero_sub_one (q := q) (by linarith)]; simp
  | succ l ih =>
    have h := T_two_step hq l
    have e : (-1) ^ (l + 1) * (T q (l + 1) - T q (l + 1 + 1)) - (q - 1) =
        ((-1) ^ l * (T q l - T q (l + 1)) - (q - 1)) - (-1) ^ l * (T q l - T q (l + 2)) := by
      rw [show l + 1 + 1 = l + 2 from rfl]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ih (?_ : _ ≤ 8 * ((l:ℝ) + 1))).trans (le_of_eq ?_))
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h
    · push_cast; ring

/-- The increments at odd frequencies are of order `l³/q`. -/
lemma Phi_step_odd (hq : 7 ≤ q) {l : ℕ} (hl : Odd l) :
    |Phi q l - Phi q (l + 2)| ≤ 96 * l ^ 3 / q := by
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl.pos
  have q0 : 0 < q := by linarith
  have h := (abs_le.1 (step_alt hq l)).2
  have h' := abs_step_le (q := q) (by linarith) l
  rw [hl.neg_one_pow] at h
  have hu := (abs_le.1 (step_alt hq l)).1
  rw [hl.neg_one_pow] at hu
  have hd : 0 < q + 1 + 2 * (l:ℝ) := by linarith
  have n1 : 0 ≤ 1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by
    have := (abs_le.1 h').1
    have : -1 ≤ (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by rw [le_div_iff₀ hd]; linarith
    linarith
  have n2 : 1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l) ≤ 12 * l ^ 2 / q := by
    have : 1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l) = (q + 1 + 2 * l + (T q l - T q (l + 1))) / (q + 1 + 2 * l) := by
      field_simp
    rw [this]
    have n3 : q + 1 + 2 * l + (T q l - T q (l + 1)) ≤ 12 * l ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) n3 q0 (by linarith)
  rw [Phi_gap (by linarith), abs_of_nonneg (by positivity)]
  calc _ ≤ 4 * ((l:ℝ) + l) * (12 * l ^ 2 / q) := by gcongr
    _ = _ := by ring

lemma Phi_odd_low (hq : 7 ≤ q) {l : ℕ} (hl : Odd l) (h3 : 3 ≤ l) (hu : (l:ℝ) ^ 2 ≤ q) :
    (l:ℝ) ^ 4 / (21 * q) ≤ |Phi q l| := by
  obtain ⟨n, rfl⟩ := hl
  have h := Phi_odd_le hq n
  refine le_trans ?_ (h.trans (neg_le_abs _))
  have h3' : (3:ℝ) ≤ ((2 * n + 1 : ℕ):ℝ) := by exact_mod_cast h3
  set x := ((2 * n + 1 : ℕ):ℝ)
  have q0 : 0 < q := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (x ^ 2 * 9 * (q + x ^ 2)) ≤ (x ^ 2 - 1) * (21 * q) := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x), sq_nonneg x, mul_nonneg (show 0 ≤ x ^ 2 - 9 by nlinarith) q0.le]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]

lemma Phi_odd_high (hq : 7 ≤ q) {l : ℕ} (hl : Odd l) (h3 : 3 ≤ l) (hu : q ≤ (l:ℝ) ^ 2) :
    (l:ℝ) ^ 2 / 21 ≤ |Phi q l| := by
  obtain ⟨n, rfl⟩ := hl
  have h := Phi_odd_le hq n
  refine le_trans ?_ (h.trans (neg_le_abs _))
  have h3' : (3:ℝ) ≤ ((2 * n + 1 : ℕ):ℝ) := by exact_mod_cast h3
  set x := ((2 * n + 1 : ℕ):ℝ)
  have q0 : 0 < q := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 9 * (q + x ^ 2) ≤ (x ^ 2 - 1) * 21 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
end FixedWidths
