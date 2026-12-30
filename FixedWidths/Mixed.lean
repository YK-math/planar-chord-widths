module

public import FixedWidths.Roots

@[expose] public section

/-!
# The mixed coefficient

The explicit second-order coefficient `M(p, s)`, its value at `(2 j, -j)`, its sign at a
resonant exponent, and the size of the linear responses.
-/

open Real

namespace FixedWidths

/-- `T_{|l|}`. -/
noncomputable def Tz (q : ℝ) (l : ℤ) : ℝ := T q l.natAbs

/-- The mixed coefficient (19) of the addendum. -/
noncomputable def mixed (q : ℝ) (p s : ℤ) : ℝ :=
  ((q - 1) / 2 - p ^ 2 - p * s) * Tz q s + ((q - 1) / 2 - s ^ 2 - p * s) * Tz q p +
    ((q - 1) / 2 + p * s) * Tz q (p + s) + (p ^ 2 + s ^ 2 + p * s - 1 - (q - 1) / 2) * T q 1

@[simp] lemma Tz_natCast (q : ℝ) (l : ℕ) : Tz q l = T q l := by simp [Tz]

@[simp] lemma Tz_neg (q : ℝ) (l : ℤ) : Tz q (-l) = Tz q l := by simp [Tz]

variable {q : ℝ}

/-- A closed formula for the mixed coefficient. -/
theorem mixed_two (hq : 2 < q) (j : ℕ) :
    mixed q (2 * j) (-j) = 2 * j ^ 2 * (q + 1 - 2 * j ^ 2) + (q - 1 - 4 * j ^ 2) * Phi q j -
      ((q - 1) / 2 + j ^ 2) * (T q 0 - T q (2 * j)) := by
  have h1 : Tz q (2 * (j:ℤ)) = T q (2 * j) := by exact_mod_cast Tz_natCast q (2 * j)
  have h2 : Tz q (2 * (j:ℤ) + -(j:ℤ)) = T q j := by
    rw [show 2 * (j:ℤ) + -(j:ℤ) = j by ring]; exact Tz_natCast q j
  have h3 : T q 1 = T q 0 - (q - 1) := by have := T_zero_sub_one hq; linarith
  have h0 : T q 0 * (2 * (q - 2)) = (q - 1) ^ 2 := by
    have : q - 2 ≠ 0 := by linarith
    simp only [T]; field_simp
  unfold mixed Phi
  rw [h1, h2, h3, Tz_neg, Tz_natCast]
  push_cast
  linear_combination h0 / 2

/-- The product `T_j / T_0` is at most `1/2` at a resonant exponent. -/
lemma ratioProd_le_half {j : ℕ} (hj : j ≠ 0) (h1 : 2 * (j:ℝ) < q - 1) (h2 : q ≤ 2 * j ^ 2 + 1) :
    ratioProd q j ≤ 1 / 2 := by
  have hj0 : (0:ℝ) < (j:ℝ) ^ 2 := by positivity
  have key : ∀ n ≤ j, ratioProd q n * (1 + (n:ℝ) ^ 2 / j ^ 2) ≤ 1 ∧ 0 ≤ ratioProd q n := by
    intro n hn
    induction n with
    | zero => simp [ratioProd]
    | succ n ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have hn' : (n:ℝ) + 1 ≤ j := by exact_mod_cast hn
      have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
      have hd : 0 < q - 1 + 2 * (n:ℝ) := by linarith
      have hnum : 0 < q - 3 - 2 * (n:ℝ) := by linarith
      have e : ratioProd q (n + 1) =
          ratioProd q n * ((q - 3 - 2 * n) / (q - 1 + 2 * n)) := by
        rw [ratioProd, Finset.prod_range_succ]; rfl
      rw [e]
      refine ⟨?_, mul_nonneg b (div_nonneg hnum.le hd.le)⟩
      refine le_trans ?_ a
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ b
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      set t := (j:ℝ) ^ 2 with ht
      have f1 : (((n + 1 : ℕ) : ℝ)) ^ 2 / t = (n:ℝ) ^ 2 / t + (2 * n + 1) / t := by
        push_cast; rw [← add_div]; congr 1; ring
      rw [f1]
      have f2 : (q - 3 - 2 * n) * ((2 * n + 1) / t) ≤ 4 * n + 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hj0]
        nlinarith
      have f3 : 0 ≤ (n:ℝ) ^ 2 / t := by positivity
      nlinarith
  have := (key j le_rfl).1
  rw [div_self hj0.ne'] at this
  linarith

lemma two_mul_lt_of_resonant {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    2 * (j:ℝ) < q - 1 := by
  rcases eq_or_ne j 2 with rfl | hne
  · rw [seven_of_resonant h]; norm_num
  · have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have := two_mul_le_sq h4
    have := sq_lt_of_resonant (by omega) h
    linarith

/-- `q_j ≥ (5/4) j²`. -/
lemma resonant_ge {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    5 / 4 * (j:ℝ) ^ 2 ≤ q := by
  have h1 := two_mul_lt_of_resonant hj h2 h
  have h3 := resonant_le hj h
  have h4 := ratioProd_le_half (by omega) h1 (by linarith)
  have h5 := T_eq (q := q) j
  rw [hj.neg_one_pow, one_mul] at h5
  have h6 := h.2
  have h7 := T_zero_pos h.1
  have h8 : q / 2 ≤ T q 0 := by
    have : 0 < q - 2 := by linarith [h.1]
    simp only [T]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have h9 := sq_lt_of_resonant (by omega) h
  unfold Phi at h6
  nlinarith

lemma abs_T_mono (hq : 2 < q) {l n : ℕ} (h : l ≤ n) : |T q n| ≤ |T q l| := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ?_ ih
    rw [T_add_one, abs_mul]
    nlinarith [ratio_abs_le hq n, abs_nonneg (T q n)]

lemma half_le_T_zero (hq : 2 < q) : q / 2 ≤ T q 0 := by
  have : 0 < q - 2 := by linarith
  simp only [T]; rw [le_div_iff₀ (by linarith)]; nlinarith

lemma T_zero_le (hq : 7 ≤ q) : T q 0 ≤ q := by
  simp only [T]; rw [div_le_iff₀ (by linarith)]; nlinarith

/-- `T_0 - T_{2j} ≥ j²/4` at the resonant exponent. -/
lemma defect_two_ge {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    (j:ℝ) ^ 2 / 4 ≤ T q 0 - T q (2 * j) := by
  have h1 := resonant_ge hj h2 h
  have h3 := h.2
  have h4 := half_le_T_zero h.1
  have h5 := (le_abs_self _).trans (abs_T_mono h.1 (by omega : j ≤ 2 * j))
  unfold Phi at h3
  rcases abs_cases (T q j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h5 <;> nlinarith [sq_nonneg (j:ℝ)]

/-- The mixed coefficient is uniformly negative: `M(2j, -j) ≤ -j⁴ / 4`. -/
theorem mixed_two_le {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    mixed q (2 * j) (-j) ≤ -((j:ℝ) ^ 4 / 4) := by
  rw [mixed_two h.1, h.2]
  have h1 := resonant_le hj h
  have h3 := defect_two_ge hj h2 h
  have h4 : 0 < (q - 1) / 2 := by linarith [h.1]
  have h5 : (j:ℝ) ^ 2 * (j ^ 2 / 4) ≤ ((q - 1) / 2 + j ^ 2) * (T q 0 - T q (2 * j)) :=
    mul_le_mul (by linarith) h3 (by positivity) (by positivity)
  have h6 : 2 * (j:ℝ) ^ 2 * (q + 1 - 2 * j ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  nlinarith

/-- The value `b_{2,7} = -63/80`, that is `M(4, -2) = -126/5`. -/
theorem mixed_first_root : mixed 7 4 (-2) = -126 / 5 := by
  have t2 : Tz 7 (-2) = T 7 2 := by simp [Tz]
  have t4 : Tz 7 4 = T 7 4 := by simp [Tz]
  have t22 : Tz 7 (4 + -2) = T 7 2 := by simp [Tz]
  unfold mixed
  rw [t2, t4, t22]
  simp only [T]
  norm_num

/-- The two coefficients for the frequency `6 = 3 j` at the first root. -/
theorem mixed_first_root_six : mixed 7 6 (-2) = -351 / 5 ∧ mixed 7 6 2 = -711 / 5 := by
  have t2 : Tz 7 (-2) = T 7 2 := by simp [Tz]
  have t2' : Tz 7 2 = T 7 2 := by simp [Tz]
  have t6 : Tz 7 6 = T 7 6 := by simp [Tz]
  have t4 : Tz 7 (6 + -2) = T 7 4 := by simp [Tz]
  have t8 : Tz 7 (6 + 2) = T 7 8 := by simp [Tz]
  unfold mixed
  rw [t2, t2', t6, t4, t8]
  simp only [T]
  norm_num

/-! ### Even shifts of a bounded number of steps -/

lemma T_step_two (hq : 2 < q) (l : ℕ) : |T q l - T q (l + 2)| ≤ 4 * (l + 1) := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have h := Phi_gap hq l
  have h1 : T q l - T q (l + 2) = 4 * (l + 1) * ((T q l - T q (l + 1)) / (q + 1 + 2 * l)) := by
    unfold Phi at h; push_cast at h; linarith
  have h2 : |(T q l - T q (l + 1)) / (q + 1 + 2 * l)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < q + 1 + 2 * (l:ℝ)), div_le_one (by linarith)]
    have := abs_step_le hq l; linarith
  rw [h1, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 4 * (l + 1))]
  nlinarith

lemma T_shift (hq : 2 < q) (l r : ℕ) :
    |T q l - T q (l + 2 * r)| ≤ 4 * r * (l + 2 * r) := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : (0:ℝ) ≤ r := r.cast_nonneg
    have h := T_step_two hq (l + 2 * r)
    have := abs_sub_le (T q l) (T q (l + 2 * r)) (T q (l + 2 * r + 2))
    rw [show l + 2 * (r + 1) = l + 2 * r + 2 by ring]
    push_cast at h ⊢
    nlinarith

/-- The product formula for the steps gives their sign below `(q - 1) / 2`. -/
lemma step_nonneg (hq : 2 < q) {l : ℕ} (hl : Even l) (h : 2 * (l:ℝ) ≤ q - 1) :
    0 ≤ T q l - T q (l + 1) := by
  have key : ∀ n : ℕ, 2 * (n:ℝ) ≤ q - 1 → 0 ≤ (-1) ^ n * (T q n - T q (n + 1)) := by
    intro n
    induction n with
    | zero => intro _; rw [T_zero_sub_one hq]; simp; linarith
    | succ n ih =>
      intro hn
      have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
      push_cast at hn
      have h1 := T_succ hq n
      have h2 := T_succ hq (n + 1)
      push_cast at h2
      have a : q + 1 + 2 * (n:ℝ) ≠ 0 := by linarith
      have e : T q (n + 1) - T q (n + 1 + 1) =
          (2 * n + 3 - q) / (q + 1 + 2 * n) * (T q n - T q (n + 1)) := by
        rw [div_mul_eq_mul_div, eq_div_iff a]
        linear_combination -h2 + h1
      rw [e, pow_succ]
      have : (-1) ^ n * -1 * ((2 * n + 3 - q) / (q + 1 + 2 * n) * (T q n - T q (n + 1))) =
          (q - 3 - 2 * n) / (q + 1 + 2 * n) * ((-1) ^ n * (T q n - T q (n + 1))) := by ring
      rw [this]
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (ih (by linarith))
  simpa [hl.neg_one_pow] using key l h

/-- `-Φ_{j+2r}` is between two multiples of `j` for `1 ≤ r ≤ k`. -/
lemma Phi_near {j r : ℕ} (hj : Even j) (hr : 1 ≤ r) (h : IsResonant j q)
    (hs : 2 * ((j:ℝ) + 2 * r) ≤ q - 1) :
    4 * (j:ℝ) ≤ -Phi q (j + 2 * r) ∧ -Phi q (j + 2 * r) ≤ 8 * r * (j + 2 * r) := by
  have step : ∀ n : ℕ, n + 1 ≤ r → 4 * ((j:ℝ) + 2 * n + 1) ≤
      Phi q (j + 2 * n) - Phi q (j + 2 * n + 2) ∧
      Phi q (j + 2 * n) - Phi q (j + 2 * n + 2) ≤ 8 * ((j:ℝ) + 2 * n + 1) := fun n hn => by
    have hn' : (n:ℝ) + 1 ≤ r := by exact_mod_cast hn
    have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have g := Phi_gap h.1 (j + 2 * n)
    have s0 := step_nonneg h.1 (l := j + 2 * n) (hj.add (even_two_mul n))
      (by push_cast; linarith)
    have s1 := (abs_le.mp (abs_step_le h.1 (j + 2 * n))).2
    rw [g]
    push_cast
    have hd : 0 < q + 1 + 2 * ((j:ℝ) + 2 * n) := by linarith [h.1]
    have a : 0 ≤ (T q (j + 2 * n) - T q (j + 2 * n + 1)) / (q + 1 + 2 * ((j:ℝ) + 2 * n)) :=
      div_nonneg s0 hd.le
    have b : (T q (j + 2 * n) - T q (j + 2 * n + 1)) / (q + 1 + 2 * ((j:ℝ) + 2 * n)) ≤ 1 := by
      rw [div_le_one hd]; linarith
    constructor <;> nlinarith
  have key : ∀ n : ℕ, n ≤ r → 4 * (n:ℝ) * j ≤ -Phi q (j + 2 * n) ∧
      -Phi q (j + 2 * n) ≤ 8 * n * (j + 2 * n) := by
    intro n
    induction n with
    | zero => intro _; simp [h.2]
    | succ n ih =>
      intro hn
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨c, d⟩ := step n hn
      have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
      have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
      rw [show j + 2 * (n + 1) = j + 2 * n + 2 by ring]
      push_cast
      constructor <;> nlinarith
  obtain ⟨a, b⟩ := key r le_rfl
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  have : (0:ℝ) ≤ j := j.cast_nonneg
  exact ⟨by nlinarith, b⟩

/-- `Φ_l ≤ -7 j²` for `l ≥ 3 j`. -/
lemma Phi_far {j l : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hl : 3 * j ≤ l) (h : IsResonant j q) :
    Phi q l ≤ -(7 * (j:ℝ) ^ 2) := by
  have h1 := resonant_le hj h
  have h3 := T_lt h.1 (by omega : l ≠ 0)
  have h4 : 3 * (j:ℝ) ≤ l := by exact_mod_cast hl
  have h5 : (0:ℝ) ≤ j := j.cast_nonneg
  unfold Phi; nlinarith

/-- All mixed coefficients with `|p| ≤ B j`, `|s| ≤ B j` are `O(j⁴)`. -/
lemma abs_mixed_le {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) {B : ℝ} (hB : 1 ≤ B)
    {p s : ℤ} (hp : |(p:ℝ)| ≤ B * j) (hs : |(s:ℝ)| ≤ B * j) :
    |mixed q p s| ≤ 24 * B ^ 2 * (j:ℝ) ^ 4 := by
  have hq := h.1
  have h1 := resonant_le hj h
  have h7 : 7 ≤ q := by
    rcases eq_or_ne j 2 with rfl | hne
    · rw [seven_of_resonant h]
    · have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
      have h5 : (4:ℝ) ≤ j := by exact_mod_cast h4
      have := sq_lt_of_resonant (by omega) h
      nlinarith
  have hjR : (2:ℝ) ≤ j := by exact_mod_cast h2
  have hT : ∀ l : ℕ, |T q l| ≤ 2 * (j:ℝ) ^ 2 := fun l =>
    (abs_T_le hq l).trans ((T_zero_le h7).trans (by linarith))
  have hTz : ∀ l : ℤ, |Tz q l| ≤ 2 * (j:ℝ) ^ 2 := fun l => hT _
  set J := (j:ℝ) ^ 2 with hJ
  have hJ1 : 4 ≤ J := by nlinarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hBJ : J ≤ B ^ 2 * J := by nlinarith
  have pp : (p:ℝ) ^ 2 ≤ B ^ 2 * J := by
    rw [← sq_abs, hJ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have ss : (s:ℝ) ^ 2 ≤ B ^ 2 * J := by
    rw [← sq_abs, hJ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ps : |(p:ℝ) * s| ≤ B ^ 2 * J := by
    rw [abs_mul]
    calc _ ≤ (B * j) * (B * j) := mul_le_mul hp hs (abs_nonneg _) (by positivity)
      _ = _ := by rw [hJ]; ring
  obtain ⟨ps1, ps2⟩ := abs_le.mp ps
  have p0 := sq_nonneg (p:ℝ)
  have s0 := sq_nonneg (s:ℝ)
  have m : ∀ {c t : ℝ}, |c| ≤ 3 * (B ^ 2 * J) → |t| ≤ 2 * J → |c * t| ≤ 6 * (B ^ 2 * J) * J :=
    fun hc ht => by
      rw [abs_mul]
      calc _ ≤ 3 * (B ^ 2 * J) * (2 * J) := mul_le_mul hc ht (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have a1 := m (c := (q - 1) / 2 - p ^ 2 - p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz s)
  have a2 := m (c := (q - 1) / 2 - s ^ 2 - p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz p)
  have a3 := m (c := (q - 1) / 2 + p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz (p + s))
  have a4 := m (c := p ^ 2 + s ^ 2 + p * s - 1 - (q - 1) / 2)
    (by rw [abs_le]; constructor <;> linarith) (hT 1)
  have e : 24 * B ^ 2 * (j:ℝ) ^ 4 = 24 * (B ^ 2 * J) * J := by rw [hJ]; ring
  rw [e]
  unfold mixed
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

lemma mixed_shift_eq (q : ℝ) (j r : ℕ) :
    mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) - mixed q (2 * j) (-j) =
      -(6 * r * j + 4 * r ^ 2) * T q j + 2 * r * j * T q (2 * j + 2 * r) -
      2 * r * j * T q (j + 2 * r) + (6 * r * j + 4 * r ^ 2) * T q 1 -
      ((q - 1) / 2 + j ^ 2) * (T q (2 * j) - T q (2 * j + 2 * r)) -
      ((q - 1) / 2 - 2 * j ^ 2) * (T q j - T q (j + 2 * r)) := by
  have e1 : Tz q ((2 * j + 2 * r : ℕ) : ℤ) = T q (2 * j + 2 * r) := Tz_natCast q _
  have e2 : Tz q (((2 * j + 2 * r : ℕ) : ℤ) + -(j:ℤ)) = T q (j + 2 * r) := by
    rw [← Tz_natCast]; congr 1; push_cast; ring
  have e3 : Tz q (2 * (j:ℤ)) = T q (2 * j) := by exact_mod_cast Tz_natCast q (2 * j)
  have e4 : Tz q (2 * (j:ℤ) + -(j:ℤ)) = T q j := by
    rw [← Tz_natCast]; congr 1; ring
  unfold mixed
  rw [e1, e2, e3, e4, Tz_neg, Tz_natCast]
  push_cast; ring

lemma abs_mul_le' {c t C D : ℝ} (hc : |c| ≤ C) (ht : |t| ≤ D) : |c * t| ≤ C * D := by
  rw [abs_mul]; exact mul_le_mul hc ht (abs_nonneg _) ((abs_nonneg _).trans hc)

lemma seven_le {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) : 7 ≤ q := by
  rcases eq_or_ne j 2 with rfl | hne
  · rw [seven_of_resonant h]
  · have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have h5 : (4:ℝ) ≤ j := by exact_mod_cast h4
    have := sq_lt_of_resonant (by omega) h
    nlinarith

/-- `M(2j + 2r, -j) = M(2j, -j) + O_k(j³)`. -/
lemma mixed_shift {j r : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hrj : 2 * r ≤ j) (h : IsResonant j q) :
    |mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) - mixed q (2 * j) (-j)| ≤ 128 * r * (j:ℝ) ^ 3 := by
  have hq := h.1
  have h1 := resonant_le hj h
  have h7 := seven_le hj h2 h
  have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
  have hrR : 2 * (r:ℝ) ≤ j := by exact_mod_cast hrj
  have hr0 : (0:ℝ) ≤ r := r.cast_nonneg
  have hT : ∀ l : ℕ, |T q l| ≤ 2 * (j:ℝ) ^ 2 := fun l =>
    (abs_T_le hq l).trans ((T_zero_le h7).trans (by linarith))
  have d1 := T_shift hq (2 * j) r
  have d2 := T_shift hq j r
  push_cast at d1
  have hrj2 : (r:ℝ) * r * 2 ≤ r * j := by nlinarith
  have hrj0 : 0 ≤ (r:ℝ) * j := by positivity
  have d1' : |T q (2 * j) - T q (2 * j + 2 * r)| ≤ 12 * ((r:ℝ) * (j:ℝ)) := d1.trans (by linarith)
  have d2' : |T q j - T q (j + 2 * r)| ≤ 12 * ((r:ℝ) * (j:ℝ)) := d2.trans (by linarith)
  have c1 : |6 * (r:ℝ) * (j:ℝ) + 4 * (r:ℝ) ^ 2| ≤ 8 * ((r:ℝ) * (j:ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have c1' : |-(6 * (r:ℝ) * (j:ℝ) + 4 * (r:ℝ) ^ 2)| ≤ 8 * ((r:ℝ) * (j:ℝ)) := by rwa [abs_neg]
  have c2 : |2 * (r:ℝ) * (j:ℝ)| ≤ 2 * ((r:ℝ) * (j:ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have a1 := abs_mul_le' c1' (hT j)
  have a2 := abs_mul_le' c2 (hT (2 * j + 2 * r))
  have a3 := abs_mul_le' c2 (hT (j + 2 * r))
  have a4 := abs_mul_le' c1 (hT 1)
  have hJ : 0 ≤ (j:ℝ) ^ 2 := by positivity
  have a5 := abs_mul_le' (c := (q - 1) / 2 + (j:ℝ) ^ 2) (C := 2 * (j:ℝ) ^ 2)
    (by rw [abs_le]; constructor <;> linarith) d1'
  have a6 := abs_mul_le' (c := (q - 1) / 2 - 2 * (j:ℝ) ^ 2) (C := 2 * (j:ℝ) ^ 2)
    (by rw [abs_le]; constructor <;> linarith) d2'
  rw [mixed_shift_eq]
  have e : 128 * r * (j:ℝ) ^ 3 = 8 * (r * j) * (2 * j ^ 2) + 2 * (r * j) * (2 * j ^ 2) +
      2 * (r * j) * (2 * j ^ 2) + 8 * (r * j) * (2 * j ^ 2) + 2 * j ^ 2 * (12 * (r * j)) +
      2 * j ^ 2 * (12 * (r * j)) + 40 * (r * j ^ 3) := by ring
  have : 0 ≤ (r:ℝ) * j ^ 3 := by positivity
  rw [e]
  rw [abs_le] at a1 a2 a3 a4 a5 a6 ⊢
  constructor <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- The response coefficient `A_{r,-}`, for the frequency `p = 2 j + 2 r`. -/
noncomputable def respMinus (q : ℝ) (j r : ℕ) : ℝ :=
  mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) / (2 * j ^ 4 * (Phi q (j + 2 * r) / j ^ 2))

/-- The response coefficient `A_{r,+}`. -/
noncomputable def respPlus (q : ℝ) (j r : ℕ) : ℝ :=
  mixed q ((2 * j + 2 * r : ℕ) : ℤ) j / (2 * j ^ 4 * (Phi q (3 * j + 2 * r) / j ^ 2))

/-- Bounds for the linear responses. -/
theorem response_bounds (k : ℕ) : ∃ c > 0, ∃ C > 0, ∃ j₀ : ℕ, ∀ j : ℕ, Even j → j₀ ≤ j →
    ∀ q, IsResonant j q → ∀ r : ℕ, 1 ≤ r → r ≤ k →
      c ≤ respMinus q j r / j ∧ respMinus q j r / j ≤ C ∧ |respPlus q j r| ≤ C := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (1024 * ((k:ℝ) + 1))
  refine ⟨1 / (256 * (k + 1)), by positivity, 48, by norm_num, j₀,
    fun j hj hj0 q h r hr hrk => ?_⟩
  have hkj : 1024 * ((k:ℝ) + 1) ≤ j := hj₀.trans (by exact_mod_cast hj0)
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h2 : 2 ≤ j := by
    have : (2:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hrj : 2 * r ≤ j := by
    have h1 : (r:ℝ) ≤ k := by exact_mod_cast hrk
    have : 2 * (r:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hrkR : (r:ℝ) ≤ k := by exact_mod_cast hrk
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrjR : 2 * (r:ℝ) ≤ j := by exact_mod_cast hrj
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have hjp : (0:ℝ) < j := by linarith
  have hj3 : (0:ℝ) < (j:ℝ) ^ 3 := by positivity
  have hj2 : (0:ℝ) < (j:ℝ) ^ 2 := by positivity
  have hsq := sq_lt_of_resonant (by omega) h
  obtain ⟨p1, p2⟩ := Phi_near hj hr h (by nlinarith)
  have p3 := Phi_far hj h2 (by omega : 3 * j ≤ 3 * j + 2 * r) h
  have m1 := mixed_two_le hj h2 h
  have m2 := (abs_le.mp (mixed_shift hj h2 hrj h)).2
  have m3 : mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) ≤ -((j:ℝ) ^ 4 / 8) := by
    have : 128 * (r:ℝ) * (j:ℝ) ^ 3 ≤ (j:ℝ) ^ 4 / 8 := by
      have : 128 * (r:ℝ) ≤ j / 8 := by linarith
      calc _ ≤ (j:ℝ) / 8 * (j:ℝ) ^ 3 := mul_le_mul_of_nonneg_right this hj3.le
        _ = _ := by ring
    linarith
  have hB : |(((2 * j + 2 * r : ℕ) : ℤ) : ℝ)| ≤ 3 * j := by
    rw [abs_of_nonneg (by positivity)]; push_cast; linarith
  have m4 := abs_mixed_le hj h2 h (B := 3) (by norm_num) hB (s := -(j:ℤ))
    (by push_cast; rw [abs_neg, abs_of_pos hjp]; linarith)
  have m5 := abs_mixed_le hj h2 h (B := 3) (by norm_num) hB (s := (j:ℤ))
    (by push_cast; rw [abs_of_pos hjp]; linarith)
  set M := mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j)
  set M' := mixed q ((2 * j + 2 * r : ℕ) : ℤ) j
  set P := Phi q (j + 2 * r)
  set P' := Phi q (3 * j + 2 * r)
  have hP : 0 < -P := by linarith
  have hP' : 0 < -P' := by nlinarith
  have e1 : respMinus q j r / j = -M / (2 * j ^ 3 * (-P)) := by
    have : P ≠ 0 := by linarith
    simp only [respMinus, M, P] at *; field_simp
  have e2 : respPlus q j r = -M' / (2 * j ^ 2 * (-P')) := by
    have : P' ≠ 0 := by linarith
    simp only [respPlus, M', P'] at *; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : -P ≤ 16 * (k + 1) * j := p2.trans (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * j ^ 3)
    have h4 := mul_le_mul_of_nonneg_right m3 (by positivity : (0:ℝ) ≤ 256 * ((k:ℝ) + 1))
    nlinarith
  · rw [e1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ 2 * j ^ 3)
    have h4 := (abs_le.mp m4).1
    nlinarith
  · rw [e2, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (j:ℝ) ^ 2 * (-P')),
      div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (by linarith : 7 * (j:ℝ) ^ 2 ≤ -P')
      (by positivity : (0:ℝ) ≤ 2 * j ^ 2)
    nlinarith

end FixedWidths
