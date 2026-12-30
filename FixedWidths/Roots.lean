module

public import FixedWidths.Defs

@[expose] public section

/-!
# The circular multipliers and the resonant exponents

`T q l` is the normalised cosine coefficient of the kernel `|e_y - e_0|^(q-3)`, given by its
recursion, and `Φ_l(q) = q - l² - (T_0 - T_l)`. For every even `j ≥ 2` the function `Φ_j` has
exactly one zero `q_j > 2`; it lies in `(j², 2 j² - 1]`, and `Φ_j` crosses it with slope at
least `1/2`.
-/

open Real

namespace FixedWidths

section

variable {q : ℝ}

lemma T_add_one (l : ℕ) : T q (l + 1) = (2 * l + 3 - q) / (q - 1 + 2 * l) * T q l := rfl

lemma T_zero_pos (hq : 2 < q) : 0 < T q 0 := by
  have : 0 < q - 2 := by linarith
  have : 0 < q - 1 := by linarith
  simp only [T]; positivity

lemma T_succ (hq : 2 < q) (l : ℕ) : (q - 1 + 2 * l) * T q (l + 1) = (2 * l + 3 - q) * T q l := by
  have : 0 < q - 1 + 2 * (l:ℝ) := by have : (0:ℝ) ≤ l := l.cast_nonneg; linarith
  simp only [T]; field_simp

lemma ratio_abs_le (hq : 2 < q) (l : ℕ) : |(2 * l + 3 - q) / (q - 1 + 2 * l)| < 1 := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  rw [abs_div, abs_of_pos (by linarith : 0 < q - 1 + 2 * (l:ℝ)), div_lt_one (by linarith), abs_lt]
  constructor <;> linarith

lemma abs_T_le (hq : 2 < q) (l : ℕ) : |T q l| ≤ T q 0 := by
  induction l with
  | zero => exact (abs_of_pos (T_zero_pos hq)).le
  | succ l ih =>
    rw [T_add_one, abs_mul]
    nlinarith [ratio_abs_le hq l, abs_nonneg (T q l), abs_nonneg ((2 * l + 3 - q) / (q - 1 + 2 * l))]

lemma T_lt (hq : 2 < q) {l : ℕ} (hl : l ≠ 0) : T q l < T q 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  refine (le_abs_self _).trans_lt ?_
  rw [Nat.succ_eq_add_one, T_add_one, abs_mul]
  have := abs_T_le hq n
  nlinarith [ratio_abs_le hq n, abs_nonneg (T q n), T_zero_pos hq,
    abs_nonneg ((2 * n + 3 - q) / (q - 1 + 2 * n))]

lemma T_zero_sub_one (hq : 2 < q) : T q 0 - T q 1 = q - 1 := by
  have h1 : q - 2 ≠ 0 := by linarith
  have h2 : q - 1 ≠ 0 := by linarith
  have h := T_succ hq 0
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at h
  have h0 : T q 0 * (2 * (q - 2)) = (q - 1) ^ 2 := by simp only [T]; field_simp
  apply mul_left_cancel₀ h2
  linear_combination -h + h0

/-- `Φ_0 = q` and `Φ_1 = 0`. -/
lemma Phi_zero : Phi q 0 = q := by simp [Phi]

lemma Phi_one (hq : 2 < q) : Phi q 1 = 0 := by
  have := T_zero_sub_one hq; unfold Phi; push_cast; linarith

/-- `s_l = T_l - T_{l+1}`. -/
lemma abs_step_le (hq : 2 < q) (l : ℕ) : |T q l - T q (l + 1)| ≤ q - 1 := by
  induction l with
  | zero => rw [T_zero_sub_one hq, abs_of_pos (by linarith)]
  | succ l ih =>
    have hl : (0:ℝ) ≤ l := l.cast_nonneg
    have h1 := T_succ hq l
    have h2 := T_succ hq (l + 1)
    push_cast at h2
    have e : T q (l + 1) - T q (l + 1 + 1) =
        (2 * l + 3 - q) / (q + 1 + 2 * l) * (T q l - T q (l + 1)) := by
      have a : q + 1 + 2 * (l:ℝ) ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, eq_div_iff a]
      linear_combination -h2 + h1
    rw [e, abs_mul]
    have b : |(2 * l + 3 - q) / (q + 1 + 2 * l)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < q + 1 + 2 * (l:ℝ)), div_le_one (by linarith),
        abs_le]
      constructor <;> linarith
    nlinarith [abs_nonneg (T q l - T q (l + 1))]

/-- The formula for the gap between the multipliers. -/
theorem Phi_gap (hq : 2 < q) (l : ℕ) :
    Phi q l - Phi q (l + 2) = 4 * (l + 1) * (1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l)) := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have h1 := T_succ hq l
  have h2 := T_succ hq (l + 1)
  push_cast at h2
  have a : q + 1 + 2 * (l:ℝ) ≠ 0 := by linarith
  have e : T q l - T q (l + 2) = 4 * (l + 1) * ((T q l - T q (l + 1)) / (q + 1 + 2 * l)) := by
    rw [← mul_div_assoc, eq_div_iff a]
    linear_combination -h2 + h1
  have : Phi q l - Phi q (l + 2) = 4 * (l + 1) + (T q l - T q (l + 2)) := by
    unfold Phi; push_cast; ring
  rw [this, e]; ring

lemma Phi_gap_pos (hq : 2 < q) (l : ℕ) : Phi q (l + 2) < Phi q l := by
  have hl : (0:ℝ) ≤ l := l.cast_nonneg
  have h := Phi_gap hq l
  have h1 := (abs_le.mp (abs_step_le hq l)).1
  have : -1 < (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  nlinarith

lemma Phi_strictAnti (hq : 2 < q) (l : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Phi q (l + 2 * n) < Phi q l := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    have h := Phi_gap_pos hq (l + 2 * n)
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simpa using h
    · exact h.trans (ih hp.ne')

/-- `T_0 - T_{2n} ≤ (2n)² m / (m + 2)`. -/
lemma defect_le (hq : 2 < q) (n : ℕ) :
    T q 0 - T q (2 * n) ≤ (2 * n) ^ 2 * (q - 1) / (q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    have h := Phi_gap hq (2 * n)
    have h1 := (abs_le.mp (abs_step_le hq (2 * n))).2
    have h2 : (T q (2 * n) - T q (2 * n + 1)) / (q + 1 + 2 * (2 * n : ℕ)) ≤ (q - 1) / (q + 1) := by
      refine (div_le_div_of_nonneg_right h1 (by push_cast; linarith)).trans ?_
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by push_cast; linarith)
    have e : T q (2 * n) - T q (2 * n + 2) = 4 * ((2 * n : ℕ) + 1) *
        ((T q (2 * n) - T q (2 * n + 1)) / (q + 1 + 2 * (2 * n : ℕ))) := by
      unfold Phi at h; push_cast at h ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * ((2 * n : ℕ) + 1))
    rw [← e] at h3
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    have e2 : (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 * (q - 1) / (q + 1) =
        (2 * n) ^ 2 * (q - 1) / (q + 1) + 4 * ((2 * n : ℕ) + 1) * ((q - 1) / (q + 1)) := by
      push_cast; ring
    rw [e2]; linarith

/-- `Φ_2 = q (q - 7) / (q + 1)`. -/
lemma Phi_two (hq : 2 < q) : Phi q 2 = q * (q - 7) / (q + 1) := by
  have h := Phi_gap hq 0
  rw [T_zero_sub_one hq, Phi_zero] at h
  have : q + 1 ≠ 0 := by linarith
  norm_num at h
  rw [show Phi q 2 = q - (4 * (1 + (q - 1) / (q + 1))) by linarith]
  field_simp; ring

/-- `T_l / T_0` as a product of increasing factors, for even `l` with `2 l < q - 1`. -/
noncomputable def ratioProd (q : ℝ) (l : ℕ) : ℝ :=
  ∏ i ∈ Finset.range l, (q - 3 - 2 * i) / (q - 1 + 2 * i)

lemma T_eq (l : ℕ) : T q l = (-1) ^ l * ratioProd q l * T q 0 := by
  induction l with
  | zero => simp [ratioProd]
  | succ l ih =>
    rw [T_add_one, ih, ratioProd, ratioProd, Finset.prod_range_succ, pow_succ]; ring

lemma ratioProd_mono {q₁ q₂ : ℝ} {l : ℕ} (h1 : 2 * (l:ℝ) + 1 ≤ q₁) (hl : 2 < q₁) (h12 : q₁ ≤ q₂) :
    0 ≤ ratioProd q₁ l ∧ ratioProd q₁ l ≤ ratioProd q₂ l ∧ ratioProd q₂ l ≤ 1 := by
  have hi : ∀ i ∈ Finset.range l, (i:ℝ) + 1 ≤ l := fun i hi => by
    exact_mod_cast Finset.mem_range.mp hi
  have p : ∀ q, q₁ ≤ q → ∀ i ∈ Finset.range l, 0 ≤ (q - 3 - 2 * (i:ℝ)) / (q - 1 + 2 * i) :=
    fun q hq i h => by
      have := hi i h
      have : (0:ℝ) ≤ i := i.cast_nonneg
      exact div_nonneg (by linarith) (by linarith)
  refine ⟨Finset.prod_nonneg (p q₁ le_rfl), Finset.prod_le_prod₀ (p q₁ le_rfl) fun i h => ?_,
    Finset.prod_le_one₀ (p q₂ h12) fun i h => ?_⟩
  · have : (0:ℝ) ≤ i := i.cast_nonneg
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have : (0:ℝ) ≤ i := i.cast_nonneg
    rw [div_le_one (by linarith)]; linarith

lemma T_zero_sub_le {q₁ q₂ : ℝ} (h1 : 2 < q₁) (h12 : q₁ ≤ q₂) :
    T q₂ 0 - T q₁ 0 ≤ (q₂ - q₁) / 2 := by
  have e : ∀ q : ℝ, 2 < q → T q 0 = q / 2 + 1 / (2 * (q - 2)) := fun q hq => by
    have : q - 2 ≠ 0 := by linarith
    simp only [T]; field_simp; ring
  rw [e q₁ h1, e q₂ (by linarith)]
  have : 1 / (2 * (q₂ - 2)) ≤ 1 / (2 * (q₁ - 2)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- For even `j` and `q ≥ 2 j + 1` the multiplier `Φ_j` increases with slope at least `1/2`. -/
theorem Phi_slope {j : ℕ} (hj : Even j) {q₁ q₂ : ℝ} (h0 : 2 < q₁) (h1 : 2 * (j:ℝ) + 1 ≤ q₁)
    (h12 : q₁ ≤ q₂) : (q₂ - q₁) / 2 ≤ Phi q₂ j - Phi q₁ j := by
  obtain ⟨a, b, c⟩ := ratioProd_mono h1 h0 h12
  have h2 := T_zero_sub_le h0 h12
  have p1 := T_zero_pos h0
  have p2 := T_zero_pos (h0.trans_le h12)
  have e1 := T_eq (q := q₁) j
  have e2 := T_eq (q := q₂) j
  rw [hj.neg_one_pow, one_mul] at e1 e2
  unfold Phi
  rw [e1, e2]
  have k1 : T q₁ 0 * (1 - ratioProd q₂ j) ≤ T q₁ 0 * (1 - ratioProd q₁ j) :=
    mul_le_mul_of_nonneg_left (by linarith) p1.le
  have k2 : (T q₂ 0 - T q₁ 0) * (1 - ratioProd q₂ j) ≤ (q₂ - q₁) / 2 := by
    have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 - ratioProd q₂ j)
    have : (q₂ - q₁) / 2 * (1 - ratioProd q₂ j) ≤ (q₂ - q₁) / 2 := by nlinarith
    linarith
  nlinarith

lemma continuousOn_T (l : ℕ) : ContinuousOn (fun q => T q l) (Set.Ioi 2) := by
  induction l with
  | zero =>
    simp only [T]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => by
      have : (2:ℝ) < q := hq
      linarith
  | succ l ih =>
    simp only [T]
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_) ih
    have : (2:ℝ) < q := hq
    have : (0:ℝ) ≤ l := l.cast_nonneg
    linarith

lemma continuousOn_Phi (l : ℕ) : ContinuousOn (fun q => Phi q l) (Set.Ioi 2) := by
  unfold Phi
  exact ((continuousOn_id.sub continuousOn_const).sub
    ((continuousOn_T 0).sub (continuousOn_T l)))

end

lemma sq_lt_of_resonant {j : ℕ} {q : ℝ} (hj : j ≠ 0) (h : IsResonant j q) : (j:ℝ) ^ 2 < q := by
  have h1 := T_lt h.1 hj
  have h2 := h.2
  unfold Phi at h2; linarith

lemma seven_of_resonant {q : ℝ} (h : IsResonant 2 q) : q = 7 := by
  obtain ⟨h1, h2⟩ := h
  rw [Phi_two h1, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  · linarith

lemma two_mul_le_sq {j : ℕ} (hj : 4 ≤ j) : 2 * (j:ℝ) + 1 ≤ j ^ 2 := by
  have : (4:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

/-- For every even `j ≥ 2` there is exactly one resonant exponent. -/
theorem existsUnique_resonant {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) : ∃! q, IsResonant j q := by
  have hex : ∃ q, IsResonant j q := by
    have hjR : (2:ℝ) ≤ j := by exact_mod_cast h2
    have hsub : Set.Icc ((j:ℝ) ^ 2) (2 * j ^ 2 - 1) ⊆ Set.Ioi 2 := fun x hx => by
      have := hx.1
      change (2:ℝ) < x; nlinarith
    have hle : (j:ℝ) ^ 2 ≤ 2 * j ^ 2 - 1 := by nlinarith
    have a : Phi ((j:ℝ) ^ 2) j ≤ 0 := by
      have := T_lt (q := (j:ℝ) ^ 2) (by nlinarith) (by omega : j ≠ 0)
      unfold Phi; linarith
    have b : 0 ≤ Phi (2 * (j:ℝ) ^ 2 - 1) j := by
      obtain ⟨n, rfl⟩ := hj.two_dvd
      have := defect_le (q := 2 * ((2 * n : ℕ):ℝ) ^ 2 - 1) (by nlinarith) n
      have e : (2 * (n:ℝ)) ^ 2 * (2 * ((2 * n : ℕ):ℝ) ^ 2 - 1 - 1) /
          (2 * ((2 * n : ℕ):ℝ) ^ 2 - 1 + 1) = ((2 * n : ℕ):ℝ) ^ 2 - 1 := by
        have : (n:ℝ) ≠ 0 := by
          have : n ≠ 0 := by rintro rfl; simp at h2
          exact_mod_cast this
        push_cast; field_simp; ring
      rw [e] at this
      unfold Phi; linarith
    obtain ⟨q, hq, h0⟩ := intermediate_value_Icc hle ((continuousOn_Phi j).mono hsub) ⟨a, b⟩
    exact ⟨q, hsub hq, h0⟩
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, hq, fun p hp => ?_⟩
  rcases eq_or_ne j 2 with rfl | hne
  · rw [seven_of_resonant hq, seven_of_resonant hp]
  · have h4 : 4 ≤ j := by
      obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have hl := two_mul_le_sq h4
    have hq' := sq_lt_of_resonant (by omega) hq
    have hp' := sq_lt_of_resonant (by omega) hp
    rcases le_total p q with h | h
    · have := Phi_slope hj hp.1 (by linarith) h
      rw [hq.2, hp.2] at this; linarith
    · have := Phi_slope hj hq.1 (by linarith) h
      rw [hq.2, hp.2] at this; linarith

theorem resonant_le {j : ℕ} {q : ℝ} (hj : Even j) (h : IsResonant j q) :
    q ≤ 2 * (j:ℝ) ^ 2 - 1 := by
  obtain ⟨n, rfl⟩ := hj.two_dvd
  have h1 := defect_le h.1 n
  have h2 := h.2
  have hq := h.1
  unfold Phi at h2
  rw [le_div_iff₀ (by linarith)] at h1
  push_cast at h2 ⊢
  have : (q - (2 * n) ^ 2) * (q + 1) ≤ (2 * n) ^ 2 * (q - 1) := by nlinarith
  have : q * (q + 1) ≤ q * (2 * (2 * n) ^ 2) := by nlinarith
  have := le_of_mul_le_mul_left this (by linarith)
  linarith

/-- The resonant exponents increase with the even degree. -/
theorem resonant_strictMono {j l : ℕ} {q p : ℝ} (hj : Even j) (hl : Even l) (h2 : 2 ≤ j)
    (hjl : j < l) (h : IsResonant j q) (h' : IsResonant l p) : q < p := by
  by_contra hle
  push Not at hle
  have h4 : 4 ≤ l := by
    obtain ⟨n, rfl⟩ := hj.two_dvd; obtain ⟨n', rfl⟩ := hl.two_dvd; omega
  have := Phi_slope hl h'.1
    ((two_mul_le_sq h4).trans (sq_lt_of_resonant (by omega) h').le) hle
  rw [h'.2] at this
  obtain ⟨n, hn⟩ : ∃ n, l = j + 2 * n := by
    obtain ⟨a, rfl⟩ := hj.two_dvd; obtain ⟨b, rfl⟩ := hl.two_dvd
    exact ⟨b - a, by omega⟩
  have h3 := Phi_strictAnti h.1 j (n := n) (by omega)
  rw [h.2, ← hn] at h3
  linarith

/-- At a resonant exponent `Φ_l`, `l` even, vanishes only for `l = j`. -/
theorem Phi_ne_zero {j l : ℕ} {q : ℝ} (hj : Even j) (hl : Even l) (hne : l ≠ j)
    (h : IsResonant j q) : Phi q l ≠ 0 := by
  obtain ⟨a, rfl⟩ := hj.two_dvd; obtain ⟨b, rfl⟩ := hl.two_dvd
  have h0 := h.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Phi_strictAnti h.1 (2 * b) (n := a - b) (by omega)
    rw [show 2 * b + 2 * (a - b) = 2 * a by omega, h0] at this
    exact this.ne'
  · have := Phi_strictAnti h.1 (2 * a) (n := b - a) (by omega)
    rw [show 2 * a + 2 * (b - a) = 2 * b by omega, h0] at this
    exact this.ne

end FixedWidths
