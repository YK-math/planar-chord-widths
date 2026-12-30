module
public import FixedWidths.Nearest

/-!
# The even test function is uniformly of order `1/j`
-/
@[expose] public section
open Real MeasureTheory Set Finset

namespace FixedWidths
open Jet

lemma pair_sum (F : ℕ → ℝ) (h r : ℕ) (hr : r ≤ h) : ∑ m ∈ Finset.Ico (h - r) (h + r + 1), F m =
    F h + ∑ i ∈ Finset.Ico 1 (r + 1), (F (h + i) + F (h - i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a := ih (by omega)
    have e1 := Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1) (fun i => F (h + i) + F (h - i))
    have e2 := Finset.sum_Ico_succ_top (by omega : h - (r + 1) ≤ h + r + 1) F
    have e3 := Finset.sum_eq_sum_Ico_succ_bot (by omega : h - (r + 1) < h + r + 1) F
    rw [show h - (r + 1) + 1 = h - r by omega] at e3
    rw [show h + (r + 1) + 1 = (h + r + 1) + 1 by ring, e2, e3, e1, a, show h + (r + 1) = h + r + 1 by ring]
    ring

lemma sum_two_mul (F : ℕ → ℝ) (M : ℕ) : ∑ l ∈ range (2 * M), F l = ∑ m ∈ range M, (F (2 * m) + F (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

section even
variable {q : ℝ} {h : ℕ} (hq : 7 ≤ q) (h1 : 1 ≤ h) (hr : Nearest (2 * h) q)

/-- Reciprocal of the multiplier at the even frequencies. -/
noncomputable def recPhi (q : ℝ) (h m : ℕ) : ℝ := if m = h then 0 else 1 / Phi q (2 * m)

include hq hr
lemma Psi_ge (m : ℕ) (hm : m ≠ h) : 2 * |(m:ℝ) - h| * (m + h) ≤ |Phi q (2 * m)| := by
  have := hr.gap (2 * m) (even_two_mul m) (by omega)
  push_cast at this
  rw [show (2 * (m:ℝ) - 2 * h) = 2 * (m - h) by ring, abs_mul, abs_two] at this
  linarith

include h1 in
lemma Psi_second {m : ℕ} (hm : m ≤ 2 * h) :
    |(Phi q (2 * m) - Phi q (2 * (m + 1))) - (Phi q (2 * (m + 1)) - Phi q (2 * (m + 1 + 1)))| ≤ 1416 := by
  have h2 := Phi_second hq (2 * m)
  have q0 : 0 < q := by linarith
  have h1' : (1:ℝ) ≤ h := by exact_mod_cast h1
  have hm' : (m:ℝ) ≤ 2 * h := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
  refine h2.trans ?_
  have : 112 * (((2 * m : ℕ):ℝ) + 1) ^ 2 / q ≤ 1400 := by
    have hs := hr.sq_le
    push_cast at hs ⊢
    rw [div_le_iff₀ q0]
    have : (2 * (m:ℝ) + 1) ≤ 5 * h := by linarith
    have : (2 * (m:ℝ) + 1) ^ 2 ≤ (5 * h) ^ 2 := by gcongr
    nlinarith
  linarith

include h1 in
lemma Psi_first (m k : ℕ) (hm : m + k ≤ 2 * h) :
    |(Phi q (2 * m) - Phi q (2 * (m + 1))) - (Phi q (2 * (m + k)) - Phi q (2 * (m + k + 1)))| ≤ 1416 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega)
    have b := Psi_second hq h1 hr (m := m + k) (by omega)
    have := abs_add_le _ _ |>.trans (add_le_add a b)
    rw [show m + (k + 1) = m + k + 1 by ring]
    push_cast
    refine le_trans (le_of_eq ?_) (this.trans (by linarith))
    congr 1; ring

include h1 in
lemma Psi_pair (i : ℕ) (hi : i ≤ h) : |Phi q (2 * (h + i)) + Phi q (2 * (h - i))| ≤ 1416 * (i:ℝ) ^ 2 + 24 * h := by
  induction i with
  | zero =>
    have := hr.small
    push_cast at this
    simp only [add_zero, Nat.sub_zero, ← two_mul, abs_mul, abs_two, CharP.cast_eq_zero]
    push_cast; linarith
  | succ i ih =>
    have a := ih (by omega)
    have b := Psi_first hq h1 hr (h - (i + 1)) (2 * i + 1) (by omega)
    rw [show h - (i + 1) + (2 * i + 1) = h + i by omega, show h - (i + 1) + 1 = h - i by omega] at b
    have := abs_add_le _ _ |>.trans (add_le_add a b)
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (by nlinarith))
    congr 1; ring_nf

lemma Psi_pos {m : ℕ} (hm : m ≠ h) (h1 : 1 ≤ h) : Phi q (2 * m) ≠ 0 := by
  have := Psi_ge hq hr m hm
  have a : 0 < |(m:ℝ) - h| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hm))
  have b : (1:ℝ) ≤ h := by exact_mod_cast h1
  have c : (0:ℝ) ≤ m := m.cast_nonneg
  have : 0 < |Phi q (2 * m)| := lt_of_lt_of_le (by positivity) this
  exact abs_pos.1 this

include h1 in
/-- Lower bounds near the resonance. -/
lemma Psi_near {i m : ℕ} (hi : 1 ≤ i) (hih : i ≤ h) (hm : m = h + i ∨ m = h - i) : 2 * (i:ℝ) * h ≤ |Phi q (2 * m)| := by
  refine le_trans ?_ (Psi_ge hq hr m (by omega))
  have hi0 : (0:ℝ) ≤ i := i.cast_nonneg
  have hih' : (i:ℝ) ≤ h := by exact_mod_cast hih
  rcases hm with rfl | rfl
  · push_cast; rw [add_sub_cancel_left, abs_of_nonneg hi0]
    have : 0 ≤ (i:ℝ) * (h + i) := by positivity
    linarith
  · rw [Nat.cast_sub hih, show (h:ℝ) - i - h = -i by ring, abs_neg, abs_of_nonneg hi0]
    nlinarith [mul_nonneg hi0 (sub_nonneg.2 hih')]

include h1 in
theorem even_sum (M : ℕ) (hM : 2 * h ≤ M) (z : ℝ) :
    |∑ m ∈ Finset.Ico 1 M, recPhi q h m * cos (2 * m * z)| ≤ 447 / h := by
  have h0 : (0:ℝ) < h := by exact_mod_cast h1
  have ne : ∀ i, 1 ≤ i → i ≤ h → h + i ≠ h ∧ h - i ≠ h := fun i _ _ => by omega
  -- low part
  have low : |∑ m ∈ Finset.Ico 1 (2 * h), recPhi q h m * cos (2 * m * z)| ≤ 446 / h := by
    have e0 := pair_sum (fun m => recPhi q h m * cos (2 * m * z)) h (h - 1) (by omega)
    rw [show h - (h - 1) = 1 by omega, show h + (h - 1) + 1 = 2 * h by omega, show h - 1 + 1 = h by omega] at e0
    have e1 : ∀ i ∈ Finset.Ico 1 h, recPhi q h (h + i) * cos (2 * ((h + i : ℕ):ℝ) * z) + recPhi q h (h - i) * cos (2 * ((h - i : ℕ):ℝ) * z) =
        (recPhi q h (h + i) + recPhi q h (h - i)) * (cos (2 * h * z) * cos (2 * i * z)) -
          sin (2 * h * z) * ((recPhi q h (h + i) - recPhi q h (h - i)) * sin (2 * i * z)) := fun i hi => by
      rw [Nat.cast_sub (Finset.mem_Ico.1 hi).2.le, Nat.cast_add, show 2 * ((h:ℝ) + i) * z = 2 * h * z + 2 * i * z by ring,
        show 2 * ((h:ℝ) - i) * z = 2 * h * z - 2 * i * z by ring, cos_add, cos_sub]; ring
    beta_reduce at e0
    rw [e0, sum_congr rfl e1, sum_sub_distrib, ← mul_sum]
    have r0 : recPhi q h h = 0 := by simp [recPhi]
    rw [r0, zero_mul, zero_add]
    have ab : ∀ i, 1 ≤ i → i ≤ h → |recPhi q h (h + i)| ≤ 1 / (2 * i * h) ∧ |recPhi q h (h - i)| ≤ 1 / (2 * i * h) := fun i i1 i2 => by
      have i0 : (0:ℝ) < i := by exact_mod_cast i1
      simp only [recPhi, (ne i i1 i2).1, (ne i i1 i2).2, if_false, abs_div, abs_one]
      exact ⟨one_div_le_one_div_of_le (by positivity) (Psi_near hq h1 hr i1 i2 (Or.inl rfl)),
        one_div_le_one_div_of_le (by positivity) (Psi_near hq h1 hr i1 i2 (Or.inr rfl))⟩
    have A : |∑ i ∈ Finset.Ico 1 h, (recPhi q h (h + i) + recPhi q h (h - i)) * (cos (2 * h * z) * cos (2 * i * z))| ≤ 366 / h := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i : ℕ => 354 / (h:ℝ) ^ 2 + 6 / h * (1 / (i:ℝ) ^ 2)) fun i hi => ?_).trans ?_)
      · obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
        have i0 : (0:ℝ) < i := by exact_mod_cast i1
        have p1 := Psi_near hq h1 hr i1 i2.le (Or.inl rfl)
        have p2 := Psi_near hq h1 hr i1 i2.le (Or.inr rfl)
        have p3 := Psi_pair hq h1 hr i i2.le
        have n1 := Psi_pos hq hr (ne i i1 i2.le).1 h1
        have n2 := Psi_pos hq hr (ne i i1 i2.le).2 h1
        have e2 : recPhi q h (h + i) + recPhi q h (h - i) =
            (Phi q (2 * (h + i)) + Phi q (2 * (h - i))) / (Phi q (2 * (h + i)) * Phi q (2 * (h - i))) := by
          simp only [recPhi, (ne i i1 i2.le).1, (ne i i1 i2.le).2, if_false]; field_simp; ring
        have c1 : |cos (2 * h * z) * cos (2 * i * z)| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
        rw [abs_mul, e2, abs_div, abs_mul (Phi _ _)]
        calc _ ≤ (1416 * (i:ℝ) ^ 2 + 24 * h) / ((2 * i * h) * (2 * i * h)) * 1 := by gcongr
          _ = _ := by field_simp; ring
      · rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum]
        have : ((h - 1 : ℕ):ℝ) ≤ h := by exact_mod_cast Nat.sub_le _ _
        have z : ∑ i ∈ Finset.Ico 1 h, (1:ℝ) / (i:ℝ) ^ 2 ≤ 2 := by
          refine (sum_inv_sq_le le_rfl h1).trans ?_
          have : (0:ℝ) ≤ 2 / h := by positivity
          push_cast; linarith
        calc _ ≤ (h:ℝ) * (354 / (h:ℝ) ^ 2) + 6 / h * 2 := by gcongr
          _ = _ := by field_simp; norm_num
    have B : |∑ i ∈ Finset.Ico 1 h, (recPhi q h (h + i) - recPhi q h (h - i)) * sin (2 * i * z)| ≤ 5 * (16 / h) := by
      have := bv_even (β := fun i => recPhi q h (h + i) - recPhi q h (h - i)) (C := 16 / h) (K := h - 1) (by positivity)
        (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) z
      · rwa [show h - 1 + 1 = h by omega] at this
      · obtain ⟨a, b⟩ := ab i i1 (by omega)
        have i0 : (0:ℝ) < i := by exact_mod_cast i1
        refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
        have : 1 / (2 * (i:ℝ) * h) + 1 / (2 * i * h) = 1 / h / i := by field_simp; norm_num
        rw [this]; gcongr; norm_num
      · have i0 : (0:ℝ) < i := by exact_mod_cast i1
        have st : ∀ m m' : ℕ, (m = h + i ∨ m = h - i) → (m' = h + (i + 1) ∨ m' = h - (i + 1)) → (m' = m + 1 ∨ m = m' + 1) →
            |recPhi q h m - recPhi q h m'| ≤ 8 / h / (i:ℝ) ^ 2 := fun m m' hm hm' hmm => by
          have p1 := Psi_near hq h1 hr i1 (by omega) hm
          have p2 := Psi_near hq h1 hr (by omega) (by omega) hm'
          have k1 : m ≠ h := by omega
          have k2 : m' ≠ h := by omega
          have n1 := Psi_pos hq hr k1 h1
          have n2 := Psi_pos hq hr k2 h1
          have e2 : recPhi q h m - recPhi q h m' = (Phi q (2 * m') - Phi q (2 * m)) / (Phi q (2 * m) * Phi q (2 * m')) := by
            simp only [recPhi, k1, k2, if_false]; field_simp
          have d : |Phi q (2 * m') - Phi q (2 * m)| ≤ 32 * h := by
            have key : ∀ s : ℕ, 2 * s + 1 ≤ 4 * h → |Phi q (2 * s) - Phi q (2 * (s + 1))| ≤ 32 * h := fun s hs => by
              refine (Phi_step_abs hq (2 * s)).trans ?_
              have : ((2 * s : ℕ):ℝ) + 1 ≤ 4 * h := by exact_mod_cast hs
              linarith
            rcases hmm with r | r
            · rw [r, abs_sub_comm]; exact key m (by omega)
            · rw [r]; exact key m' (by omega)
          push_cast at p2
          rw [e2, abs_div, abs_mul]
          calc _ ≤ 32 * (h:ℝ) / ((2 * (i:ℝ) * h) * (2 * ((i:ℝ) + 1) * h)) := by gcongr
            _ ≤ 32 * (h:ℝ) / ((2 * (i:ℝ) * h) * (2 * (i:ℝ) * h)) := by gcongr; linarith
            _ = 8 / h / (i:ℝ) ^ 2 := by field_simp; norm_num
        have a := st (h + i) (h + (i + 1)) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        have b := st (h - i) (h - (i + 1)) (Or.inr rfl) (Or.inr rfl) (Or.inr (by omega))
        have e : recPhi q h (h + i) - recPhi q h (h - i) - (recPhi q h (h + (i + 1)) - recPhi q h (h - (i + 1))) =
          (recPhi q h (h + i) - recPhi q h (h + (i + 1))) - (recPhi q h (h - i) - recPhi q h (h - (i + 1))) := by ring
        beta_reduce
        rw [e]
        refine (abs_sub _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one (2 * h * z))).trans B
    calc _ ≤ 366 / h + 5 * (16 / (h:ℝ)) := add_le_add A this
      _ = _ := by ring
  have high : |∑ m ∈ Finset.Ico (2 * h) M, recPhi q h m * cos (2 * m * z)| ≤ 1 / h := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun m : ℕ => (1:ℝ) / (m:ℝ) ^ 2) fun m hm => ?_).trans
      ((sum_inv_sq_le (by omega) hM).trans ?_))
    · obtain ⟨m1, m2⟩ := Finset.mem_Ico.1 hm
      have m1' : 2 * (h:ℝ) ≤ m := by exact_mod_cast m1
      have m0 : (0:ℝ) < m := by linarith
      have p := Psi_ge hq hr m (by omega)
      rw [abs_of_nonneg (by linarith)] at p
      have : (m:ℝ) ^ 2 ≤ |Phi q (2 * m)| := by nlinarith
      have k : m ≠ h := by omega
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
      simp only [recPhi, k, if_false, abs_div, abs_one]
      exact one_div_le_one_div_of_le (by positivity) this
    · have : (0:ℝ) ≤ 2 / M := by positivity
      push_cast
      have : (2:ℝ) / (2 * h) = 1 / h := by field_simp
      linarith
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ 2 * h) hM]
  calc _ ≤ 446 / (h:ℝ) + 1 / h := (abs_add_le _ _).trans (add_le_add low high)
    _ = _ := by ring
end even

/-- The even test function is of order `1/j`. -/
theorem even_test_sup {c : ℕ → ℝ} {n j : ℕ} {ν q : ℝ} (k : Ker ν (trig c n 0)) (hn : 0 < n) (hj : Even j) (hj2 : 2 ≤ j)
    (hr : Nearest j q) (y t : ℝ) : |(trig (aE q j n c) n y).f0 t| ≤ 896 / j := by
  obtain ⟨h, rfl⟩ := hj.two_dvd
  have h1 : 1 ≤ h := by omega
  have h0 : (1:ℝ) ≤ h := by exact_mod_cast h1
  have hs := hr.sq_le
  have hq7 := hr.seven
  let b : ℕ → ℝ := fun l => if Even l then (if l = 0 then 2 * c 0 / Phi q 0 else 2 / π * recPhi q h (l / 2)) else 0
  have e : trig (aE q (2 * h) n c) n y = trig (fun l => (if l = 0 then 1 else π * c l) * b l) n y := by
    refine ext' fun t => ?_
    rw [trig_f0, trig_f0]
    refine sum_congr rfl fun l hl => ?_
    congr 1
    have hl' := Finset.mem_range.1 hl
    simp only [aE, b, hl', true_and]
    rcases Nat.even_or_odd l with ho | ho
    · obtain ⟨m, rfl⟩ := ho.two_dvd
      by_cases hm0 : m = 0
      · subst hm0
        simp [show (0:ℕ) ≠ 2 * h by omega]
      · have a1 : 2 * m ≠ 0 := by omega
        simp only [ho, true_and, a1, if_true, if_false, recPhi, Nat.mul_div_cancel_left m two_pos]
        by_cases hmh : m = h
        · simp [hmh]
        · have a2 : 2 * m ≠ 2 * h := by omega
          simp only [a2, hmh, if_false, ne_eq, not_false_eq_true, if_true]
          field_simp
    · simp [Nat.not_even_iff_odd.2 ho]
  rw [e, ← conv_ker_trig k hn b (L := 2 * (n + 2 * h)) (by omega) y]
  refine conv_ker_le k (g := (trig c n 0).f0) _ (fun x => ?_) t
  rw [trig_f0, sum_two_mul]
  have e2 : ∀ m ∈ range (n + 2 * h), (b (2 * m) * cos (((2 * m : ℕ):ℝ) * (x - y)) + b (2 * m + 1) * cos (((2 * m + 1 : ℕ):ℝ) * (x - y))) =
      if m = 0 then 2 * c 0 / Phi q 0 else 2 / π * (recPhi q h m * cos (2 * m * (x - y))) := fun m _ => by
    have o1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)
    simp only [b, o1, if_false, zero_mul, add_zero, even_two_mul, if_true]
    by_cases hm : m = 0
    · subst hm; simp
    · have : 2 * m ≠ 0 := by omega
      simp only [hm, this, if_false, Nat.mul_div_cancel_left m two_pos]; push_cast; ring
  rw [sum_congr rfl e2, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have e3 : ∑ m ∈ Finset.Ico (0 + 1) (n + 2 * h), (if m = 0 then 2 * c 0 / Phi q 0 else 2 / π * (recPhi q h m * cos (2 * m * (x - y)))) =
      2 / π * ∑ m ∈ Finset.Ico 1 (n + 2 * h), recPhi q h m * cos (2 * m * (x - y)) := by
    rw [mul_sum, zero_add]
    exact sum_congr rfl fun m hm => by rw [if_neg (by have := (Finset.mem_Ico.1 hm).1; omega)]
  rw [e3, if_pos rfl]
  have a := even_sum hq7 h1 hr (n + 2 * h) (by omega) (x - y)
  have p1 : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
  have b1 : |2 * c 0 / Phi q 0| ≤ 1 / h := by
    rw [k.coeff_zero c n hn, Phi_zero, abs_div, abs_of_pos (by linarith : 0 < q)]
    have : |2 * (1 / (2 * π))| ≤ 1 := by
      rw [abs_of_pos (by positivity), show 2 * (1 / (2 * π)) = 1 / π by field_simp, div_le_one pi_pos]
      linarith [pi_gt_three]
    push_cast at hs
    exact div_le_div₀ zero_le_one this (by linarith) (by nlinarith)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  have := (mul_le_of_le_one_left (abs_nonneg _) p1).trans a
  calc _ ≤ 1 / (h:ℝ) + 447 / h := add_le_add b1 this
    _ = _ := by push_cast; field_simp; norm_num
end FixedWidths
