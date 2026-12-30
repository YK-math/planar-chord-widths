module

public import FixedWidths.Near

@[expose] public section

/-!
# A small multiplier bounds the exponent

If `|Φ_j(q)| ≤ j / 4` with an even `j ≥ 4` and `q ≥ 7`, then `q ≤ 2 j²`.
-/

open Real

namespace FixedWidths

lemma exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp (-(2 * x)) ≤ 1 - x := by
  have h := add_one_le_exp (2 * x)
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- A lower bound for the product `T_l / T_0`. -/
lemma exp_le_ratioProd {q : ℝ} {j : ℕ} (hj : 1 ≤ j) (hq : 8 * (j:ℝ) ≤ q) {n : ℕ} (hn : n ≤ j) :
    exp (-(4 * (n:ℝ) ^ 2 / (q - 1))) ≤ ratioProd q n := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have q1 : 0 < q - 1 := by linarith
  induction n with
  | zero => simp [ratioProd]
  | succ n ih =>
    have hn' : (n:ℝ) + 1 ≤ j := by exact_mod_cast hn
    have n0 : (0:ℝ) ≤ n := n.cast_nonneg
    have hx : (4 * (n:ℝ) + 2) / (q - 1) ≤ 1 / 2 := by rw [div_le_iff₀ q1]; linarith
    have a := exp_neg_two_mul_le (x := (4 * (n:ℝ) + 2) / (q - 1)) (by positivity) hx
    have b : 1 - (4 * (n:ℝ) + 2) / (q - 1) ≤ (q - 3 - 2 * n) / (q - 1 + 2 * n) := by
      have : (q - 3 - 2 * (n:ℝ)) / (q - 1 + 2 * n) = 1 - (4 * n + 2) / (q - 1 + 2 * n) := by
        have : q - 1 + 2 * (n:ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [this]
      gcongr
      linarith
    rw [ratioProd, Finset.prod_range_succ]
    refine le_trans (le_of_eq ?_) (mul_le_mul (ih (by omega)) (a.trans b) (exp_pos _).le
      ((exp_pos _).le.trans (ih (by omega))))
    rw [← exp_add]; congr 1; push_cast; ring

/-- A small multiplier of degree `j` bounds the exponent. -/
theorem nearRes_of_small {j : ℕ} {q : ℝ} (hj : Even j) (h4 : 4 ≤ j) (hq : 7 ≤ q)
    (h : |Phi q j| ≤ j / 4) : NearRes j q := by
  refine ⟨hq, ?_, h⟩
  by_contra hc
  push Not at hc
  have j4 : (4:ℝ) ≤ j := by exact_mod_cast h4
  have hJ : 4 * (j:ℝ) ≤ j ^ 2 := by nlinarith
  have q1 : 0 < q - 1 := by linarith
  have a := exp_le_ratioProd (q := q) (by omega) (by nlinarith) (le_refl j)
  have b : (1:ℝ) / 9 ≤ exp (-(4 * (j:ℝ) ^ 2 / (q - 1))) := by
    have e1 : 4 * (j:ℝ) ^ 2 / (q - 1) ≤ 32 / 15 := by
      rw [div_le_iff₀ q1]; nlinarith
    have e2 : exp (-(32 / 15)) ≤ exp (-(4 * (j:ℝ) ^ 2 / (q - 1))) := exp_le_exp.2 (by linarith)
    refine le_trans ?_ e2
    rw [exp_neg, one_div, inv_le_inv₀ (by norm_num) (exp_pos _)]
    have e3 : exp (32 / 15) = (exp 1) ^ 2 * exp (2 / 15) := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have e4 : exp (2 / 15 : ℝ) ≤ 1 / (1 - 2 / 15) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have e5 := exp_one_lt_d9
    have e6 : (exp 1) ^ 2 ≤ 2.72 ^ 2 := by gcongr; linarith
    rw [e3]
    calc _ ≤ (2.72:ℝ) ^ 2 * (1 / (1 - 2 / 15)) := by gcongr
      _ ≤ 9 := by norm_num
  have t := T_eq (q := q) j
  rw [hj.neg_one_pow, one_mul] at t
  have t0 : T q 0 = q / 2 + 1 / (2 * (q - 2)) := by
    have : q - 2 ≠ 0 := by linarith
    simp only [T]; field_simp; ring
  have t1 : 1 / (2 * (q - 2)) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have t2 := half_le_T_zero (by linarith : 2 < q)
  have t3 : 1 / 9 * (q / 2) ≤ T q j := by
    rw [t]; exact mul_le_mul (b.trans a) t2 (by linarith) ((exp_pos _).le.trans a)
  have p := (abs_le.1 h).2
  unfold Phi at p
  nlinarith

end FixedWidths
