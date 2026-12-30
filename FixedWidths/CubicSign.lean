module

public import FixedWidths.Mixed

@[expose] public section

/-! # The sign of the cubic coefficient at the disc

`kappa q j` is the closed formula for the cubic coefficient of the residual equation of degree `j`
at the disc, written with the numbers `T_l`. This file proves only that the formula is negative of
exact order `j ^ 6` at all even roots. That the formula is the third order coefficient of the
residual equation is not part of this file. -/

open Real

namespace FixedWidths

/-- The value at the first root. -/
theorem kappa_first_root : kappa 7 2 = -63 / 10 := by
  simp only [kappa, kb3, kd0, kd2, kc3, kA, kB, kS, Phi, T, show 2 * 2 = 4 from rfl]
  norm_num

lemma kappa_poly {q J : ℝ} (h1 : J ≤ q) (h2 : q ≤ 2 * J) (hJ : 16 ≤ J) :
    12 * J ^ 2 * (q ^ 2 - 3 * q) + 12 * J ^ 3 * (3 - 2 * q) - 3 * J * (q ^ 2 - 3 * q) * (q - J) +
      (2 * (q + 2) * J - (q - 1) * (q - J)) ^ 2 ≤ -(29 / 10) * J ^ 4 := by
  have e : 12 * J ^ 2 * (q ^ 2 - 3 * q) + 12 * J ^ 3 * (3 - 2 * q) -
      3 * J * (q ^ 2 - 3 * q) * (q - J) + (2 * (q + 2) * J - (q - 1) * (q - J)) ^ 2 =
      -4 * J ^ 4 + 16 * J ^ 3 + 25 * J ^ 2 - q * (q - 2 * J) ^ 2 * (5 * J - q) - 4 * (q - J) * J ^ 3
      - (q - J) * (2 * q ^ 2 - 7 * q * J + 20 * J ^ 2) - (2 * J - q) * (8 * J + q) := by ring
  have J0 : 0 < J := by linarith
  have a1 : 0 ≤ q * (q - 2 * J) ^ 2 * (5 * J - q) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have a2 : 0 ≤ 4 * (q - J) * J ^ 3 := mul_nonneg (by linarith) (by positivity)
  have a3 : 0 ≤ (q - J) * (2 * q ^ 2 - 7 * q * J + 20 * J ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (q - 2 * J)])
  have a4 : 0 ≤ (2 * J - q) * (8 * J + q) := mul_nonneg (by linarith) (by linarith)
  have a5 : 16 * J ^ 3 ≤ J ^ 4 := by nlinarith [pow_pos J0 3]
  have a6 : 256 * J ^ 2 ≤ J ^ 4 := by nlinarith [pow_pos J0 2]
  have a7 := pow_pos J0 4
  rw [e]; linarith

/-- The two bounds in terms of `q`, `J = j²`, `R = T_0 - T_{2j}`. -/
lemma kappa_bounds_aux {q J R t K : ℝ} (hJ : 16 ≤ J) (h1 : J < q) (h2 : q ≤ 2 * J - 1)
    (ht : t = (q - 1) ^ 2 / (2 * (q - 2))) (h3 : q - J ≤ R) (h4 : R ≤ t)
    (hK : 8 * K = (q * (q - 1) * (q - 2)
        - 4 * ((q - 1) / 2 * ((q - 1) / 2 - 1) * t + (q - 3) ^ 2 / 4 / (q - 4) * t)
        - 3 * (((q - 1) / 2) ^ 2 * t - (q - 3) ^ 2 / 4 / (q - 4) * t)
        + 4 * ((q - 1) / 2 * ((q - 1) / 2 - 1) * (t + J - q)
            + ((q - 3) ^ 2 / 4 - J) / (q - 4) * (t + J - q))
        + 2 * (((q - 1) / 2) ^ 2 * t - (q - 3) ^ 2 / 4 / (q - 4) * t)
        + (((q - 1) / 2) ^ 2 * (t - R) - ((q - 3) ^ 2 / 4 - 4 * J) / (q - 4) * (t - R))
        - 4 * J + 3 * J ^ 2) - 2 * q * J ^ 2
        + ((q + 2) * J - (q - 1) / 2 * R) ^ 2 / (4 * J + R - q)) :
    -2 * J ^ 3 ≤ K ∧ K ≤ -(1 / 40) * J ^ 3 := by
  have q4 : 0 < q - 4 := by linarith
  have q2 : 0 < q - 2 := by linarith
  set ε := 1 / (q - 4) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 12 := by
    rw [hε]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hR0 : 0 ≤ R := by linarith
  have tq : t ≤ q := by rw [ht, div_le_iff₀ (by linarith)]; nlinarith
  -- the polynomial part
  have key : 8 * K = (q ^ 2 - 3 * q) * J + (3 - 2 * q) * J ^ 2 - (q ^ 2 - 3 * q) * R / 4
      + (q - 3 * J - 3 * R / 4 + ε * (J - q) + ε * R / 4 - 4 * J * ε * (R + J - q))
      + ((q + 2) * J - (q - 1) / 2 * R) ^ 2 / (4 * J + R - q) := by
    rw [hK, ht, hε]
    congr 1
    field_simp
    ring
  set X := (q + 2) * J - (q - 1) / 2 * R with hX
  set D := 4 * J + R - q with hD
  have D3 : 3 * J ≤ D := by linarith
  have J0 : 0 < J := by linarith
  have X0 : 0 ≤ X := by
    have : (q - 1) / 2 * R ≤ (q - 1) / 2 * q :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hX]; nlinarith
  have X1 : X ≤ (2 * (q + 2) * J - (q - 1) * (q - J)) / 2 := by
    have : (q - 1) / 2 * (q - J) ≤ (q - 1) / 2 * R :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    rw [hX]; linarith
  have b1 : ε * (J - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ε0.le (by linarith)
  have b2 : 0 ≤ 4 * J * ε * (R + J - q) := mul_nonneg (by positivity) (by linarith)
  have b3 : ε * R ≤ 1 / 12 * R := mul_le_mul_of_nonneg_right ε1 hR0
  have b4 : 0 ≤ ε * R := by positivity
  have qq : 0 ≤ q ^ 2 - 3 * q := by nlinarith
  have b5 : (q ^ 2 - 3 * q) * (q - J) ≤ (q ^ 2 - 3 * q) * R := mul_le_mul_of_nonneg_left h3 qq
  constructor
  · have c1 : 0 ≤ X ^ 2 / D := div_nonneg (sq_nonneg _) (by linarith)
    have c2 : (q ^ 2 - 3 * q) * R ≤ (q ^ 2 - 3 * q) * (2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) qq
    have c3 : 4 * J * ε * (R + J - q) ≤ 4 * J * (1 / 12) * J := by
      have : R + J - q ≤ J := by linarith
      have h : 4 * J * ε ≤ 4 * J * (1 / 12) := by gcongr
      calc _ ≤ 4 * J * ε * J := by gcongr
        _ ≤ _ := by gcongr
    have c4 : ε * (q - J) ≤ 1 / 12 * J :=
      mul_le_mul ε1 (by linarith) (by linarith) (by norm_num)
    have c5 : q * J ^ 2 ≤ 2 * J * J ^ 2 := by gcongr; linarith
    have c6 : 16 * J ^ 2 ≤ J ^ 3 := by nlinarith [pow_pos J0 2]
    have c7 : 256 * J ≤ J ^ 3 := by nlinarith [pow_pos J0 2]
    have c8 : 0 ≤ (q ^ 2 - 3 * q) * J := mul_nonneg qq J0.le
    have c9 := pow_pos J0 3
    have c10 := pow_pos J0 2
    linarith
  · have c1 : X ^ 2 / D ≤ ((2 * (q + 2) * J - (q - 1) * (q - J)) / 2) ^ 2 / (3 * J) := by
      gcongr
    have c2 := kappa_poly h1.le (by linarith) hJ
    have c3 : 8 * K ≤ (q ^ 2 - 3 * q) * J + (3 - 2 * q) * J ^ 2 - (q ^ 2 - 3 * q) * (q - J) / 4
        + ((2 * (q + 2) * J - (q - 1) * (q - J)) / 2) ^ 2 / (3 * J) := by linarith
    have c4 : 12 * J * (8 * K) ≤ -(29 / 10) * J ^ 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left c3 (by positivity)) (le_trans (le_of_eq ?_) c2)
      field_simp
      ring
    have c5 : J * (96 * K) ≤ J * (-(29 / 10) * J ^ 3) := by linarith
    have c6 := le_of_mul_le_mul_left c5 J0
    have c7 := pow_pos J0 3
    linarith

/-- The formula for `κ_j` is negative of exact order `j ^ 6` at all even roots. -/
theorem kappa_bounds {j : ℕ} {q : ℝ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    -2 * ((j:ℝ) ^ 2) ^ 3 ≤ kappa q j ∧ kappa q j ≤ -(1 / 40) * ((j:ℝ) ^ 2) ^ 3 := by
  rcases eq_or_ne j 2 with rfl | hne
  · rw [seven_of_resonant h, kappa_first_root]; norm_num
  have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
  have h4r : (4:ℝ) ≤ j := by exact_mod_cast h4
  have hJ : 16 ≤ (j:ℝ) ^ 2 := by nlinarith
  have a1 := sq_lt_of_resonant (by omega) h
  have a2 := resonant_le hj h
  have a3 := resonant_ge hj h2 h
  have a4 : 2 * ((2 * j : ℕ):ℝ) + 1 ≤ q := by push_cast; nlinarith
  have a5 := (ratioProd_mono (l := 2 * j) a4 h.1 le_rfl).1
  have a6 : 0 ≤ T q (2 * j) := by
    rw [T_eq, (even_two_mul j).neg_one_pow, one_mul]
    exact mul_nonneg a5 (T_zero_pos h.1).le
  have a7 : T q j = T q 0 + (j:ℝ) ^ 2 - q := by
    have := h.2; unfold Phi at this; linarith
  have a8 : 0 ≤ T q j := by
    have := half_le_T_zero h.1
    rw [a7]; nlinarith
  have a9 := abs_T_mono h.1 (by omega : j ≤ 2 * j)
  rw [abs_of_nonneg a6, abs_of_nonneg a8] at a9
  refine kappa_bounds_aux (R := T q 0 - T q (2 * j)) (t := T q 0) hJ a1 a2 rfl (by linarith)
    (by linarith) ?_
  have p1 : q ≠ 0 := by linarith
  have p2 : Phi q (2 * j) = -(4 * (j:ℝ) ^ 2 + (T q 0 - T q (2 * j)) - q) := by
    unfold Phi; push_cast; ring
  have p3 : 4 * (j:ℝ) ^ 2 + (T q 0 - T q (2 * j)) - q ≠ 0 := by
    have : 0 < 4 * (j:ℝ) ^ 2 + (T q 0 - T q (2 * j)) - q := by linarith
    exact this.ne'
  have p4 : q - 4 ≠ 0 := by have : 0 < q - 4 := by linarith
                            exact this.ne'
  simp only [kappa, kb3, kd0, kd2, kc3, kA, kB, kS, p2, a7]
  set D := 4 * (j:ℝ) ^ 2 + (T q 0 - T q (2 * j)) - q with hD
  clear_value D
  set t := T q 0
  set t2 := T q (2 * j)
  push_cast
  field_simp
  ring

end FixedWidths
