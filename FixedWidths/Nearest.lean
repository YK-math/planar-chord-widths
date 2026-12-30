module

public import FixedWidths.Near
public import FixedWidths.PhiDiff

@[expose] public section

/-!
# The even degree nearest to resonance, for every exponent `q ≥ 7`

For every real `q ≥ 7` there is an even degree `j` with `|Φ_j(q)| ≤ 6 j` for which all other even multipliers
satisfy the same lower bound as at a resonant exponent, up to a factor `2`, and `q` is comparable with `j²`.
These properties are the definition of `Nearest`; they are what the proofs use. They do not single out one
degree when `q` lies about half way between two resonant exponents.
-/

open Real

namespace FixedWidths

lemma Phi_even_ge_sub {q : ℝ} (hq : 2 < q) (r : ℕ) : q - 8 * (r:ℝ) ^ 2 ≤ Phi q (2 * r) := by
  induction r with
  | zero => simp [Phi_zero]
  | succ r ih =>
    have h := (abs_le.1 (T_step_two hq (2 * r))).2
    have e : Phi q (2 * r) - Phi q (2 * r + 2) = 4 * (2 * r + 1) + (T q (2 * r) - T q (2 * r + 2)) := by
      unfold Phi; push_cast; ring
    rw [show 2 * (r + 1) = 2 * r + 2 by ring]
    push_cast at *; nlinarith

lemma Phi_le_sub {q : ℝ} (hq : 2 < q) (l : ℕ) : Phi q l ≤ q - (l:ℝ) ^ 2 := by
  have h : T q l ≤ T q 0 := by
    rcases eq_or_ne l 0 with rfl | h
    · exact le_rfl
    · exact (T_lt hq h).le
  unfold Phi; linarith

lemma IsResonant.nearest {j : ℕ} {q : ℝ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) : Nearest j q where
  seven := seven_le hj h2 h
  le := by linarith [resonant_le hj h, sq_nonneg (j:ℝ)]
  sq_le := by linarith [sq_lt_of_resonant (by omega) h, h.1]
  small := by rw [h.2, abs_zero]; positivity
  gap l hl _ := by
    obtain ⟨m, rfl⟩ := hj.two_dvd; obtain ⟨n, rfl⟩ := hl.two_dvd
    have := Phi_abs_ge h.1 h.2 n
    push_cast
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 2 * m), ← abs_mul]
    convert this using 2; ring

lemma Nearest.ne_zero {j l : ℕ} {q : ℝ} (h : Nearest j q) (h2 : 2 ≤ j) (hl : Even l) (hne : l ≠ j) : Phi q l ≠ 0 := by
  have a := h.gap l hl hne
  have : 0 < |(l:ℝ) - j| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have : 0 < |(l:ℝ) - j| * (l + j) := by positivity
  exact abs_pos.1 (by linarith)

/-- Every exponent `q ≥ 7` has an even degree nearest to resonance in the sense of `Nearest`. -/
theorem exists_nearest {q : ℝ} (hq : 7 ≤ q) : ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ Nearest j q := by
  have q2 : 2 < q := by linarith
  -- the last nonnegative multiplier
  have ex : ∃ n : ℕ, Phi q (2 * (n + 1)) < 0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt q
    refine ⟨n, (Phi_le_sub q2 _).trans_lt ?_⟩
    push_cast; nlinarith [n.cast_nonneg (α := ℝ)]
  classical
  set a := Nat.find ex with ha
  have a1 : Phi q (2 * (a + 1)) < 0 := Nat.find_spec ex
  have a0 : 0 ≤ Phi q (2 * a) := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero, Phi_zero]; linarith
    · have := Nat.find_min ex (m := a - 1) (by omega)
      rw [show a - 1 + 1 = a by omega] at this
      exact not_lt.1 this
  have an : (0:ℝ) ≤ a := a.cast_nonneg
  have sa := (Phi_le_sub q2 (2 * a))
  push_cast at sa
  have aq : 2 * ((2 * a : ℕ):ℝ) ≤ q - 1 := by
    push_cast
    rcases Nat.lt_or_ge a 2 with h | h
    · have : (a:ℝ) ≤ 1 := by exact_mod_cast (by omega : a ≤ 1)
      linarith
    · have : (2:ℝ) ≤ a := by exact_mod_cast h
      nlinarith
  have g := step_nonneg q2 (even_two_mul a) aq
  have hd : 0 < q + 1 + 2 * ((2 * a : ℕ):ℝ) := by positivity
  have g1 : 4 * (2 * (a:ℝ) + 1) ≤ Phi q (2 * a) - Phi q (2 * (a + 1)) := by
    have := div_nonneg g hd.le
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, Phi_gap q2]; push_cast at *; nlinarith
  have g2 : Phi q (2 * a) - Phi q (2 * (a + 1)) ≤ 8 * (2 * (a:ℝ) + 1) := by
    have h := (abs_le.1 (T_step_two q2 (2 * a))).2
    have e : Phi q (2 * a) - Phi q (2 * a + 2) = 4 * (2 * a + 1) + (T q (2 * a) - T q (2 * a + 2)) := by
      unfold Phi; push_cast; ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, e]
    push_cast at *; linarith
  have lo0 := Phi_even_ge_sub q2 a
  have lo1 := Phi_even_ge_sub q2 (a + 1)
  have s1 := Phi_le_sub q2 (2 * (a + 1))
  push_cast at lo1 s1
  -- monotone comparison on both sides
  have down : ∀ n, n ≤ a → (4 * (a:ℝ) ^ 2 - 4 * (n:ℝ) ^ 2) / 2 ≤ Phi q (2 * n) - Phi q (2 * a) := fun n hn => by
    have := Phi_sub_ge q2 n (a - n)
    rw [show n + (a - n) = a by omega] at this
    push_cast at this; linarith
  have up : ∀ n, a + 1 ≤ n → (4 * (n:ℝ) ^ 2 - 4 * ((a:ℝ) + 1) ^ 2) / 2 ≤ Phi q (2 * (a + 1)) - Phi q (2 * n) := fun n hn => by
    have := Phi_sub_ge q2 (a + 1) (n - (a + 1))
    rw [show a + 1 + (n - (a + 1)) = n by omega] at this
    push_cast at this; linarith
  have conv : ∀ (n m : ℕ), |((2 * n : ℕ):ℝ) - (2 * m : ℕ)| * ((2 * n : ℕ) + (2 * m : ℕ)) = |4 * (n:ℝ) ^ 2 - 4 * (m:ℝ) ^ 2| :=
    fun n m => by
      push_cast
      rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 2 * m), ← abs_mul]
      congr 1; ring
  by_cases hc : 1 ≤ a ∧ Phi q (2 * a) ≤ -Phi q (2 * (a + 1))
  · obtain ⟨h1, hc⟩ := hc
    have h1' : (1:ℝ) ≤ a := by exact_mod_cast h1
    refine ⟨2 * a, even_two_mul a, by omega, hq, ?_, ?_, ?_, fun l hl hne => ?_⟩
    · push_cast; nlinarith
    · push_cast; linarith
    · rw [abs_of_nonneg a0]; push_cast; linarith
    · obtain ⟨n, rfl⟩ := hl.two_dvd
      rw [conv]
      rcases Nat.lt_or_ge n a with h | h
      · have hn : (n:ℝ) ≤ a := by exact_mod_cast h.le
        have d := down n h.le
        rw [abs_sub_comm, abs_of_nonneg (by have := n.cast_nonneg (α := ℝ); nlinarith)]
        have := le_abs_self (Phi q (2 * n)); linarith
      · have hn' : a + 1 ≤ n := by omega
        have hn : (a:ℝ) + 1 ≤ n := by exact_mod_cast hn'
        have d := up n hn'
        rw [abs_of_nonneg (by nlinarith)]
        have := neg_le_abs (Phi q (2 * n)); nlinarith
  · have hc' : -Phi q (2 * (a + 1)) ≤ Phi q (2 * a) := by
      by_contra h; push Not at h
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0] at lo1 h
        simp only [mul_zero, Phi_zero, Nat.cast_zero, zero_add] at lo1 h
        linarith
      · exact hc ⟨h0, h.le⟩
    refine ⟨2 * (a + 1), even_two_mul _, by omega, hq, ?_, ?_, ?_, fun l hl hne => ?_⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
    · rw [abs_of_neg a1]; push_cast; linarith
    · obtain ⟨n, rfl⟩ := hl.two_dvd
      rw [conv]
      push_cast
      rcases Nat.lt_or_ge n (a + 1) with h | h
      · have hn : (n:ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
        have d := down n (by omega)
        rw [abs_sub_comm, abs_of_nonneg (by have := n.cast_nonneg (α := ℝ); nlinarith)]
        have := le_abs_self (Phi q (2 * n)); nlinarith
      · have hn : (a:ℝ) + 1 ≤ n := by exact_mod_cast h
        have d := up n h
        rw [abs_of_nonneg (by nlinarith)]
        have := neg_le_abs (Phi q (2 * n)); linarith

end FixedWidths
