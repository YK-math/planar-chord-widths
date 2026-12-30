module
public import FixedWidths.PhiDiff
public import FixedWidths.BLEven

/-!
# The odd test function is uniformly bounded together with its derivative
-/
@[expose] public section
open Real MeasureTheory Set Finset

namespace FixedWidths
open Jet

/-- The normalised odd multiplier. -/
noncomputable def bO (q : ℝ) (l : ℕ) : ℝ := (l:ℝ) * ((l:ℝ) ^ 2 - 1) / (q * Phi q l)

section
variable {q : ℝ} (hq : 7 ≤ q)
include hq

lemma bO_le {l : ℕ} (ho : Odd l) (h3 : 3 ≤ l) (hu : (l:ℝ) ^ 2 ≤ q) : |bO q l| ≤ 21 / l := by
  have hl : (3:ℝ) ≤ l := by exact_mod_cast h3
  have q0 : 0 < q := by linarith
  have h := Phi_odd_low hq ho h3 hu
  have hP : 0 < |Phi q l| := lt_of_lt_of_le (by positivity) h
  have hn : 0 ≤ (l:ℝ) ^ 2 - 1 := by nlinarith
  rw [bO, abs_div, abs_mul q, abs_of_pos q0, abs_of_nonneg (by positivity)]
  calc _ ≤ (l:ℝ) * (l:ℝ) ^ 2 / (q * ((l:ℝ) ^ 4 / (21 * q))) := by gcongr; linarith
    _ = _ := by field_simp

lemma bO_sub {l : ℕ} (ho : Odd l) (h3 : 3 ≤ l) (hu : ((l:ℝ) + 2) ^ 2 ≤ q) : |bO q l - bO q (l + 2)| ≤ 42462 / (l:ℝ) ^ 2 := by
  have hl : (3:ℝ) ≤ l := by exact_mod_cast h3
  have q0 : 0 < q := by linarith
  have h := Phi_odd_low hq ho h3 (le_trans (by gcongr; linarith) hu)
  have h' := Phi_odd_low hq (l := l + 2) (by obtain ⟨a, rfl⟩ := ho; exact ⟨a + 1, by ring⟩) (by omega) (by push_cast; exact hu)
  have hs := Phi_step_odd hq ho
  push_cast at h'
  have hP : 0 < |Phi q l| := lt_of_lt_of_le (by positivity) h
  have hP' : 0 < |Phi q (l + 2)| := lt_of_lt_of_le (by positivity) h'
  have n1 := abs_pos.1 hP
  have n2 := abs_pos.1 hP'
  have hn : 0 ≤ (l:ℝ) ^ 2 - 1 := by nlinarith
  have e : bO q l - bO q (l + 2) = -((l:ℝ) * ((l:ℝ) ^ 2 - 1) * (Phi q l - Phi q (l + 2)) / (q * (Phi q l * Phi q (l + 2)))) -
      6 * ((l:ℝ) + 1) ^ 2 / (q * Phi q (l + 2)) := by
    unfold bO; push_cast; field_simp; ring
  rw [e]
  have a : |-((l:ℝ) * ((l:ℝ) ^ 2 - 1) * (Phi q l - Phi q (l + 2)) / (q * (Phi q l * Phi q (l + 2))))| ≤ 42336 / (l:ℝ) ^ 2 := by
    rw [abs_neg, abs_div, abs_mul, abs_mul q, abs_mul (Phi q l), abs_of_pos q0, abs_of_nonneg (by positivity : 0 ≤ (l:ℝ) * ((l:ℝ) ^ 2 - 1))]
    calc _ ≤ (l:ℝ) * (l:ℝ) ^ 2 * (96 * (l:ℝ) ^ 3 / q) / (q * ((l:ℝ) ^ 4 / (21 * q) * (((l:ℝ) + 2) ^ 4 / (21 * q)))) := by
          gcongr; linarith
      _ ≤ (l:ℝ) * (l:ℝ) ^ 2 * (96 * (l:ℝ) ^ 3 / q) / (q * ((l:ℝ) ^ 4 / (21 * q) * (((l:ℝ) + 0) ^ 4 / (21 * q)))) := by
          gcongr; norm_num
      _ = _ := by rw [add_zero]; field_simp; norm_num
  have b : |6 * ((l:ℝ) + 1) ^ 2 / (q * Phi q (l + 2))| ≤ 126 / (l:ℝ) ^ 2 := by
    rw [abs_div, abs_mul q, abs_of_pos q0, abs_of_nonneg (by positivity)]
    calc _ ≤ 6 * ((l:ℝ) + 2) ^ 2 / (q * (((l:ℝ) + 2) ^ 4 / (21 * q))) := by gcongr; norm_num
      _ = 126 / ((l:ℝ) + 2) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  refine (abs_sub _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))

/-- Uniform bound for the truncated odd sums. -/
theorem odd_sum (K : ℕ) (hK : 1 ≤ K → (2 * (K:ℝ) + 1) ^ 2 ≤ q) (z : ℝ) :
    |∑ i ∈ Finset.Ico 1 (K + 1), bO q (2 * i + 1) * sin ((2 * i + 1) * z)| ≤ 5 * 10616 := by
  have hi : ∀ i, 1 ≤ i → i ≤ K → (2 * (i:ℝ) + 1) ^ 2 ≤ q := fun i i1 i2 => by
    have : (i:ℝ) ≤ K := by exact_mod_cast i2
    exact le_trans (by gcongr) (hK (i1.trans i2))
  refine bv_odd (β := fun i => bO q (2 * i + 1)) (by norm_num) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) z
  · have i0 : (0:ℝ) < i := by exact_mod_cast i1
    refine (bO_le hq (odd_two_mul_add_one i) (by omega) (by push_cast; exact hi i i1 i2)).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) i0]; nlinarith
  · have i0 : (0:ℝ) < i := by exact_mod_cast i1
    have h := hi (i + 1) (by omega) (by omega)
    have := bO_sub hq (odd_two_mul_add_one i) (by omega) (le_trans (le_of_eq (by push_cast; ring)) h)
    beta_reduce
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
    refine this.trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
end

lemma sin_half_odd {l : ℕ} (ho : Odd l) (u : ℝ) : sin (l * (π / 2)) * cos (l * (u - π / 2)) = sin (l * u) := by
  obtain ⟨i, rfl⟩ := ho
  have c0 : cos (((2 * i + 1 : ℕ):ℝ) * (π / 2)) = 0 := by
    rw [cos_eq_zero_iff]; exact ⟨i, by push_cast; ring⟩
  have s1 := sin_sq_add_cos_sq (((2 * i + 1 : ℕ):ℝ) * (π / 2))
  rw [c0] at s1
  rw [mul_sub, cos_sub, c0]
  linear_combination sin (((2 * i + 1 : ℕ):ℝ) * u) * s1

lemma sum_head_tail {u : ℕ → ℝ} {n K : ℕ} (hK : 1 ≤ K) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (h1 : ∀ l, l < K → u l ≤ A)
    (h2 : ∀ l, K ≤ l → u l ≤ D / (l:ℝ) ^ 2) : ∑ l ∈ range n, u l ≤ K * A + 2 * D / K := by
  have K0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hd : ∀ m, m ≤ K → ∑ l ∈ range m, u l ≤ K * A := fun m hm => by
    refine (sum_le_card_nsmul _ _ A fun l hl => h1 l ((Finset.mem_range.1 hl).trans_le hm)).trans ?_
    rw [card_range, nsmul_eq_mul]
    have : (m:ℝ) ≤ K := by exact_mod_cast hm
    gcongr
  have pD : 0 ≤ 2 * D / K := by positivity
  rcases le_total n K with h | h
  · linarith [hd n h]
  · rw [← sum_range_add_sum_Ico u h]
    refine add_le_add (hd K le_rfl) ?_
    calc _ ≤ ∑ l ∈ Finset.Ico K n, D * (1 / (l:ℝ) ^ 2) := sum_le_sum fun l hl => by
          rw [mul_one_div]; exact h2 l (Finset.mem_Ico.1 hl).1
      _ ≤ D * (2 / K - 2 / n) := by rw [← mul_sum]; gcongr; exact sum_inv_sq_le hK h
      _ ≤ D * (2 / K) := by gcongr; have : (0:ℝ) ≤ 2 / n := by positivity
                            linarith
      _ = _ := by ring

/-- The coefficients of the odd test function. -/
noncomputable def aO (p : ℝ) (n : ℕ) (c : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l < n ∧ Odd l ∧ l ≠ 1 then tm p l * (tm p l * c l) * (1 - (l:ℝ) ^ 2) / ((2 * p + 3) * Phi (2 * p + 3) l) else 0

section bounds
variable {p Q : ℝ} (hp : 2 ≤ p) (hq : Q ^ 2 = 2 * p + 3) (hQ : 1 ≤ Q)
include hp

lemma abs_tm_le {l : ℕ} (hl : 1 ≤ l) : |tm p l| ≤ 3 ∧ |tm p l| ≤ 3 * (2 * p + 3) / (l:ℝ) ^ 2 := by
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h := abs_le.1 (abs_tau_le (by linarith : (7:ℝ) ≤ 2 * p + 3) l)
  have a : |2 * p + 3 + tau (2 * p + 3) l| ≤ 3 * (2 * p + 3) := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have d : 0 < 2 * p + 2 + (l:ℝ) ^ 2 := by positivity
  rw [tm, abs_div, abs_of_pos d]
  constructor
  · rw [div_le_iff₀ d]; nlinarith
  · exact div_le_div₀ (by linarith) a (by positivity) (by linarith)

section coef
variable {n : ℕ} {c : ℕ → ℝ} (hc : ∀ l, l < n → |c l| ≤ 1)
include hc

lemma aO_eq (l : ℕ) (h : l < n ∧ Odd l ∧ l ≠ 1) : 3 ≤ l ∧ (l:ℝ) * aO p n c l = -(tm p l * (tm p l * c l) * bO (2 * p + 3) l) := by
  have h3 : 3 ≤ l := by obtain ⟨a, ha⟩ := h.2.1; have := h.2.2; omega
  refine ⟨h3, ?_⟩
  rw [aO, if_pos h, bO]; ring

lemma aO_low {l : ℕ} (hu : (l:ℝ) ^ 2 ≤ 2 * p + 3) : (l:ℝ) ^ 2 * |aO p n c l| ≤ 189 := by
  by_cases h : l < n ∧ Odd l ∧ l ≠ 1
  · obtain ⟨h3, e⟩ := aO_eq hp hc l h
    have l0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have t := (abs_tm_le hp (l := l) (by omega)).1
    have b := bO_le (by linarith) h.2.1 h3 hu
    have := hc l h.1
    have e2 : (l:ℝ) * |aO p n c l| = |tm p l| * (|tm p l| * |c l|) * |bO (2 * p + 3) l| := by
      rw [← abs_of_pos l0, ← abs_mul, e, abs_neg, abs_mul, abs_mul, abs_mul]
    rw [pow_two, mul_assoc, e2]
    calc _ ≤ (l:ℝ) * (3 * (3 * 1) * (21 / l)) := by gcongr
      _ = _ := by field_simp; norm_num
  · rw [aO, if_neg h]; norm_num

lemma aO_high {l : ℕ} (hu : 2 * p + 3 ≤ (l:ℝ) ^ 2) : (l:ℝ) ^ 2 * |aO p n c l| ≤ 189 ∧
    (l:ℝ) ^ 2 * |aO p n c l| ≤ 189 * (2 * p + 3) / (l:ℝ) ^ 2 := by
  have q0 : 0 < 2 * p + 3 := by linarith
  have l20 : 0 < (l:ℝ) ^ 2 := by linarith
  by_cases h : l < n ∧ Odd l ∧ l ≠ 1
  · obtain ⟨h3, -⟩ := aO_eq hp hc l h
    have l3 : (3:ℝ) ≤ l := by exact_mod_cast h3
    obtain ⟨t1, t2⟩ := abs_tm_le hp (l := l) (by omega)
    have b := Phi_odd_high (by linarith) h.2.1 h3 hu
    have P0 : 0 < |Phi (2 * p + 3) l| := lt_of_lt_of_le (by positivity) b
    have := hc l h.1
    have s : |1 - (l:ℝ) ^ 2| ≤ (l:ℝ) ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    rw [aO, if_pos h, abs_div, abs_mul, abs_mul, abs_mul, abs_mul (2 * p + 3), abs_of_pos q0]
    constructor
    · calc _ ≤ (l:ℝ) ^ 2 * (3 * (3 * (2 * p + 3) / (l:ℝ) ^ 2 * 1) * (l:ℝ) ^ 2 / ((2 * p + 3) * ((l:ℝ) ^ 2 / 21))) := by gcongr
        _ = _ := by field_simp; norm_num
    · calc _ ≤ (l:ℝ) ^ 2 * (3 * (2 * p + 3) / (l:ℝ) ^ 2 * (3 * (2 * p + 3) / (l:ℝ) ^ 2 * 1) * (l:ℝ) ^ 2 / ((2 * p + 3) * ((l:ℝ) ^ 2 / 21))) := by gcongr
        _ = _ := by field_simp; norm_num
  · rw [aO, if_neg h, abs_zero, mul_zero]; exact ⟨by norm_num, by positivity⟩

lemma aO_sup (y t : ℝ) : |(trig (aO p n c) n y).f0 t| ≤ 126 := by
  rw [trig_f0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_head_tail (K := 3) (A := 0) (D := 189) (by norm_num) le_rfl (by norm_num)
    (fun l hl => ?_) fun l hl => ?_).trans (by norm_num))
  · rw [aO, if_neg, zero_mul, abs_zero]
    rintro ⟨-, ⟨a, ha⟩, h1⟩; omega
  · have l0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    rcases le_total ((l:ℝ) ^ 2) (2 * p + 3) with h | h
    · exact aO_low hp hc h
    · exact (aO_high hp hc h).1

include hq hQ
lemma aO_rho (y t : ℝ) : |(trig (aO p n c) n y).rho t| ≤ 756 * Q := by
  have Q0 : 0 < Q := by linarith
  have k1 := Nat.lt_floor_add_one Q
  have k2 := Nat.floor_le Q0.le
  rw [trig_rho]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_head_tail (K := ⌊Q⌋₊ + 1) (A := 189) (D := 189 * Q ^ 2) (by omega) (by norm_num)
    (by positivity) (fun l hl => ?_) fun l hl => ?_).trans ?_)
  all_goals try
    rw [abs_mul, abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
    have s : |1 - (l:ℝ) ^ 2| * |aO p n c l| ≤ (l:ℝ) ^ 2 * |aO p n c l| := by
      rcases Nat.eq_zero_or_pos l with rfl | h0
      · rw [aO, if_neg (by simp)]; simp
      · have l1 : (1:ℝ) ≤ l := by exact_mod_cast h0
        gcongr
        rw [abs_le]; constructor <;> nlinarith
    refine s.trans ?_
  · have : (l:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast (by omega : l ≤ ⌊Q⌋₊)
    exact aO_low hp hc (by rw [← hq]; gcongr; linarith)
  · have : ((⌊Q⌋₊ + 1 : ℕ):ℝ) ≤ l := by exact_mod_cast hl
    push_cast at this
    rw [hq]
    exact (aO_high hp hc (by rw [← hq]; gcongr; linarith)).2
  · push_cast
    have a : 2 * (189 * Q ^ 2) / ((⌊Q⌋₊:ℝ) + 1) ≤ 378 * Q := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
end coef

include hq hQ in
/-- The derivative of the odd test function is uniformly bounded. -/
theorem aO_deriv {n : ℕ} {c : ℕ → ℝ} {ν : ℝ} (k : Ker ν (trig c n 0)) (hn : 0 < n) (y t : ℝ) :
    |(trig (aO p n c) n y).f1 t| ≤ 1911258 := by
  have hc : ∀ l, l < n → |c l| ≤ 1 := fun l hl => c_le k l (Finset.mem_range.2 hl)
  have Q0 : 0 < Q := by linarith
  have k1 := Nat.lt_floor_add_one Q
  have k2 := Nat.floor_le Q0.le
  have f1 : 1 ≤ ⌊Q⌋₊ := Nat.one_le_floor_iff _ |>.2 hQ
  have q7 : 7 ≤ 2 * p + 3 := by linarith
  set K := (⌊Q⌋₊ - 1) / 2 with hK
  let β : ℕ → ℝ := fun l => if Odd l ∧ 3 ≤ l ∧ l ≤ 2 * K + 1 then bO (2 * p + 3) l * sin (l * (π / 2)) else 0
  let P := trig (fun l => tm p l * (tm p l * (c l * β l))) n (y + π / 2)
  -- the head
  have hd : |P.f0 t| ≤ 36 * 53080 := by
    have i0 : ∀ x, |(trig (fun l => c l * β l) n (y + π / 2)).f0 x| ≤ 53080 := fun x => by
      have e : trig (fun l => c l * β l) n (y + π / 2) =
          trig (fun l => (if l = 0 then 1 else π * c l) * (β l / π)) n (y + π / 2) := by
        refine ext' fun t => ?_
        rw [trig_f0, trig_f0]
        refine sum_congr rfl fun l _ => ?_
        congr 1
        by_cases h : l = 0
        · subst h; simp [β]
        · rw [if_neg h]; field_simp
      rw [e, ← conv_ker_trig k hn _ (L := 2 * (n + K + 1)) (by omega)]
      refine conv_ker_le k (g := (trig c n 0).f0) _ (fun x => ?_) x
      rw [trig_f0, sum_two_mul]
      have e2 : ∀ m ∈ range (n + K + 1), (β (2 * m) / π * cos (((2 * m : ℕ):ℝ) * (x - (y + π / 2))) +
          β (2 * m + 1) / π * cos (((2 * m + 1 : ℕ):ℝ) * (x - (y + π / 2)))) =
          if m ∈ Finset.Ico 1 (K + 1) then 1 / π * (bO (2 * p + 3) (2 * m + 1) * sin ((2 * m + 1) * (x - y))) else 0 := fun m _ => by
        have o1 : ¬ Odd (2 * m) := Nat.not_odd_iff_even.2 (even_two_mul m)
        have z : β (2 * m) = 0 := by simp only [β, o1, false_and, if_false]
        rw [z, zero_div, zero_mul, zero_add]
        by_cases hm : m ∈ Finset.Ico 1 (K + 1)
        · have := Finset.mem_Ico.1 hm
          have w : β (2 * m + 1) = bO (2 * p + 3) (2 * m + 1) * sin (((2 * m + 1 : ℕ):ℝ) * (π / 2)) := if_pos ⟨odd_two_mul_add_one m, by omega, by omega⟩
          have s := sin_half_odd (odd_two_mul_add_one m) (x - y)
          rw [w, if_pos hm, show x - (y + π / 2) = x - y - π / 2 by ring]
          push_cast at s ⊢
          rw [← s]; ring
        · have w : β (2 * m + 1) = 0 := if_neg (by rw [Finset.mem_Ico] at hm; omega)
          rw [w, if_neg hm]; ring
      rw [sum_congr rfl e2, sum_ite_mem, Finset.inter_eq_right.2 (fun m hm => by
        have := Finset.mem_Ico.1 hm; exact Finset.mem_range.2 (by omega)), ← mul_sum, abs_mul, abs_of_pos (by positivity)]
      have a := odd_sum q7 K (fun h => by
        rw [← hq]
        have : ((2 * K + 1 : ℕ):ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast (by omega : 2 * K + 1 ≤ ⌊Q⌋₊)
        push_cast at this
        gcongr; linarith) (x - y)
      have b : 1 / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [pi_gt_three]
      exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (a.trans (by norm_num))
    have i1 := fun x => ((TR_trig hp (fun l => c l * β l) n (y + π / 2)).sup hp i0 x).1
    have i2 := ((TR_trig hp (fun l => tm p l * (c l * β l)) n (y + π / 2)).sup hp i1 t).1
    exact i2.trans (by norm_num)
  have e : (trig (aO p n c) n y).f1 t = P.f0 t + ∑ l ∈ range n, if 2 * K + 1 < l then -(l * aO p n c l * sin (l * (t - y))) else 0 := by
    show ∑ l ∈ range n, -(l * aO p n c l * sin (l * (t - y))) = _
    simp only [P, trig_f0]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    by_cases h : l < n ∧ Odd l ∧ l ≠ 1
    · obtain ⟨h3, w⟩ := aO_eq hp hc l h
      by_cases g : 2 * K + 1 < l
      · have : β l = 0 := if_neg (by omega)
        rw [this, if_pos g]; ring
      · have v : β l = bO (2 * p + 3) l * sin (l * (π / 2)) := if_pos ⟨h.2.1, h3, by omega⟩
        rw [v, if_neg g, w, show t - (y + π / 2) = t - y - π / 2 by ring, ← sin_half_odd h.2.1 (t - y)]; ring
    · have v : β l = 0 := if_neg fun g => h ⟨hl', g.1, by omega⟩
      have w : aO p n c l = 0 := if_neg h
      rw [v, w]; simp
  have tl : |∑ l ∈ range n, if 2 * K + 1 < l then -(l * aO p n c l * sin (l * (t - y))) else 0| ≤ 378 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_head_tail (K := ⌊Q⌋₊ + 1) (A := 0) (D := 189 * Q) (by omega) le_rfl
      (by positivity) (fun l hl => ?_) fun l hl => ?_).trans ?_)
    · split_ifs with h
      · have : aO p n c l = 0 := if_neg (by rintro ⟨-, ⟨a, ha⟩, -⟩; omega)
        rw [this]; simp
      · simp
    · have l0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      have : ((⌊Q⌋₊ + 1 : ℕ):ℝ) ≤ l := by exact_mod_cast hl
      push_cast at this
      have hQl : Q ≤ l := by linarith
      split_ifs with h
      · rw [abs_neg, abs_mul, abs_mul, abs_of_pos l0]
        refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans ?_
        have a := (aO_high hp hc (l := l) (by rw [← hq]; gcongr)).2
        rw [← hq] at a
        rw [le_div_iff₀ (by positivity)] at a ⊢
        have b : (l:ℝ) * (l * |aO p n c l| * (l:ℝ) ^ 2) ≤ l * (189 * Q) := by
          calc _ = (l:ℝ) ^ 2 * |aO p n c l| * (l:ℝ) ^ 2 := by ring
            _ ≤ 189 * Q ^ 2 := a
            _ ≤ _ := by nlinarith
        exact le_of_mul_le_mul_left b l0
      · simp; positivity
    · push_cast
      rw [mul_zero, zero_add, div_le_iff₀ (by positivity)]; nlinarith
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add hd tl).trans (by norm_num))

lemma aO_G {n : ℕ} {c : ℕ → ℝ} (y t : ℝ) : (trig (aO p n c) n y).G t = 0 ∧ (trig (aO p n c) n y).G1 t = 0 := by
  have h : ∀ l, (1 + (-1) ^ l) * aO p n c l = 0 := fun l => by
    by_cases g : l < n ∧ Odd l ∧ l ≠ 1
    · rw [g.2.1.neg_one_pow]; ring
    · rw [aO, if_neg g]; ring
  rw [trig_G, trig_G1]
  constructor
  · exact sum_eq_zero fun l _ => by rw [h]; ring
  · exact sum_eq_zero fun l _ => by linear_combination -(l:ℝ) * sin (l * (t - y)) * h l
end bounds
end FixedWidths
