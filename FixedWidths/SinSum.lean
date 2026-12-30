module
public import FixedWidths.Resolv

/-!
# Uniform bounds for sine sums, and averaging a trigonometric sum
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet

lemma abel_sum (β s : ℕ → ℝ) (m : ℕ) {K : ℕ} (hK : m ≤ K) :
    ∑ i ∈ Finset.Ico m (K + 1), β i * s i = β K * ∑ i ∈ Finset.Ico m (K + 1), s i +
      ∑ i ∈ Finset.Ico m K, (β i - β (i + 1)) * ∑ r ∈ Finset.Ico m (i + 1), s r := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    have hK' : m ≤ K + 1 := by omega
    have e1 := Finset.sum_Ico_succ_top hK' (fun i => β i * s i)
    have e2 := Finset.sum_Ico_succ_top hK' s
    have e3 := Finset.sum_Ico_succ_top hK (fun i => (β i - β (i + 1)) * ∑ r ∈ Finset.Ico m (i + 1), s r)
    rw [e1, e2, e3, ih]
    ring

lemma sum_inv_sq_le {m : ℕ} (hm : 1 ≤ m) {K : ℕ} (hK : m ≤ K) :
    ∑ i ∈ Finset.Ico m K, (1:ℝ) / (i:ℝ) ^ 2 ≤ (2:ℝ) / (m:ℝ) - (2:ℝ) / (K:ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK]
    have h1 : (1:ℝ) ≤ K := by exact_mod_cast hm.trans hK
    have : (1:ℝ) / (K:ℝ) ^ 2 ≤ (2:ℝ) / (K:ℝ) - (2:ℝ) / ((K + 1 : ℕ):ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The sum of a sequence of order `1/i` with increments of order `1/i²` against oscillating terms. -/
theorem bv_sum {β s : ℕ → ℝ} {C δ : ℝ} {K : ℕ} (hC : 0 ≤ C) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (h1 : ∀ i, 1 ≤ i → i ≤ K → |β i| ≤ C / i) (h2 : ∀ i, 1 ≤ i → i < K → |β i - β (i + 1)| ≤ C / (i:ℝ) ^ 2)
    (s1 : ∀ i, 1 ≤ i → |s i| ≤ 3 * i * δ) (s2 : ∀ m k, |∑ i ∈ Finset.Ico m k, s i| * δ ≤ 1) :
    |∑ i ∈ Finset.Ico 1 (K + 1), β i * s i| ≤ 5 * C := by
  rcases d0.eq_or_lt with rfl | hd
  · rw [Finset.sum_eq_zero]
    · simpa using hC
    · intro i hi
      have := s1 i (Finset.mem_Ico.1 hi).1
      rw [mul_zero] at this
      rw [abs_nonpos_iff.1 this, mul_zero]
  have hA : ∀ m k, |∑ i ∈ Finset.Ico m k, s i| ≤ 1 / δ := fun m k => by rw [le_div_iff₀ hd]; exact s2 m k
  -- the initial segment
  have hB : ∀ k, k ≤ K + 1 → |∑ i ∈ Finset.Ico 1 k, β i * s i| ≤ 3 * C * δ * (k - 1 : ℕ) := fun k hk => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (3 * C * δ) fun i hi => ?_).trans ?_)
    · obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
      have i0 : (0:ℝ) < i := by exact_mod_cast i1
      rw [abs_mul]
      calc _ ≤ C / i * (3 * i * δ) := by gcongr; exacts [h1 i i1 (by omega), s1 i i1]
        _ = _ := by field_simp
    · rw [Nat.card_Ico, nsmul_eq_mul, mul_comm]
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 1 / δ ≤ m ∧ (m:ℝ) < 1 / δ + 1 := ⟨⌈1 / δ⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have m1 : 1 ≤ m := by
    have : (1:ℝ) ≤ m := le_trans (by rw [le_div_iff₀ hd]; linarith) hm1
    exact_mod_cast this
  have hmd : δ * (m - 1 : ℕ) ≤ 1 := by
    rw [Nat.cast_sub m1, Nat.cast_one]
    have : (m:ℝ) - 1 ≤ 1 / δ := by linarith
    rwa [le_div_iff₀ hd, mul_comm] at this
  rcases le_or_gt (K + 1) m with hk | hk
  · refine (hB _ le_rfl).trans ?_
    have : ((K + 1 - 1 : ℕ):ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : K + 1 - 1 ≤ m - 1)
    calc _ ≤ 3 * C * δ * (m - 1 : ℕ) := by gcongr
      _ = 3 * C * (δ * (m - 1 : ℕ)) := by ring
      _ ≤ 3 * C * 1 := by gcongr
      _ ≤ _ := by linarith
  · rw [← Finset.sum_Ico_consecutive _ m1 hk.le]
    have a1 := hB m hk.le
    have a2 : |∑ i ∈ Finset.Ico m (K + 1), β i * s i| ≤ 2 * C := by
      rw [abel_sum β s m (by omega)]
      have m0 : (0:ℝ) < m := by exact_mod_cast m1
      have K0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      have b1 : |β K * ∑ i ∈ Finset.Ico m (K + 1), s i| ≤ C / K * (1 / δ) := by
        rw [abs_mul]; gcongr; exacts [h1 K (by omega) le_rfl, hA _ _]
      have b2 : |∑ i ∈ Finset.Ico m K, (β i - β (i + 1)) * ∑ r ∈ Finset.Ico m (i + 1), s r| ≤
          C * (1 / δ) * (2 / m - 2 / K) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have b4 : ∀ i ∈ Finset.Ico m K, |(β i - β (i + 1)) * ∑ r ∈ Finset.Ico m (i + 1), s r| ≤
            C * (1 / δ) * (1 / (i:ℝ) ^ 2) := by
          intro i hi
          obtain ⟨i1, i2⟩ := Finset.mem_Ico.1 hi
          rw [abs_mul]
          calc _ ≤ C / (i:ℝ) ^ 2 * (1 / δ) := by gcongr; exacts [h2 i (by omega) i2, hA _ _]
            _ = _ := by ring
        · refine (Finset.sum_le_sum b4).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_le m1 (by omega)) (by positivity)
      have b3 : 1 / δ * (1 / m) ≤ 1 := by rw [mul_one_div, div_le_one m0]; exact hm1
      calc _ ≤ C / K * (1 / δ) + C * (1 / δ) * (2 / m - 2 / K) := (abs_add_le _ _).trans (add_le_add b1 b2)
        _ = 2 * C * (1 / δ * (1 / m)) - C * (1 / δ) * (1 / K) := by ring
        _ ≤ 2 * C * 1 - 0 := by gcongr; positivity
        _ = _ := by ring
    have a3 : 3 * C * δ * (m - 1 : ℕ) ≤ 3 * C := by
      calc _ = 3 * C * (δ * (m - 1 : ℕ)) := by ring
        _ ≤ 3 * C * 1 := by gcongr
        _ = _ := by ring
    linarith [abs_add_le (∑ i ∈ Finset.Ico 1 m, β i * s i) (∑ i ∈ Finset.Ico m (K + 1), β i * s i)]

lemma abs_sin_nat_mul (n : ℕ) (z : ℝ) : |sin (n * z)| ≤ n * |sin z| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n + 1 : ℕ):ℝ) * z = n * z + z := by push_cast; ring
    rw [e, sin_add]
    have h1 : |sin (n * z) * cos z| ≤ n * |sin z| := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    have h2 : |cos (n * z) * sin z| ≤ |sin z| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    push_cast
    linarith [abs_add_le (sin (n * z) * cos z) (cos (n * z) * sin z)]

lemma tele_bound {c s : ℕ → ℝ} {z : ℝ} (h : ∀ i, 2 * sin z * s i = c i - c (i + 1)) (hc : ∀ i, |c i| ≤ 1) (m k : ℕ) :
    |∑ i ∈ Finset.Ico m k, s i| * |sin z| ≤ 1 := by
  rcases le_total m k with hk | hk
  · have e : 2 * sin z * ∑ i ∈ Finset.Ico m k, s i = c m - c k := by
      rw [Finset.mul_sum]; simp only [h]
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    have h1 : 2 * (|∑ i ∈ Finset.Ico m k, s i| * |sin z|) = |c m - c k| := by
      rw [← e, abs_mul, abs_mul, abs_two]; ring
    linarith [abs_sub (c m) (c k), hc m, hc k]
  · rw [Finset.Ico_eq_empty (by omega)]; simp

/-- Even frequencies. -/
theorem bv_even {β : ℕ → ℝ} {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (h1 : ∀ i, 1 ≤ i → i ≤ K → |β i| ≤ C / i) (h2 : ∀ i, 1 ≤ i → i < K → |β i - β (i + 1)| ≤ C / (i:ℝ) ^ 2)
    (z : ℝ) : |∑ i ∈ Finset.Ico 1 (K + 1), β i * sin (2 * i * z)| ≤ 5 * C := by
  refine bv_sum (δ := |sin z|) hC (abs_nonneg _) (abs_sin_le_one _) h1 h2 (fun i _ => ?_)
    (tele_bound (c := fun i => cos ((2 * i - 1) * z)) (fun i => ?_) fun i => abs_cos_le_one _)
  · have := abs_sin_nat_mul (2 * i) z
    push_cast at this
    have : 0 ≤ i * |sin z| := by positivity
    linarith
  · have e1 : (2 * (i:ℝ) - 1) * z = 2 * i * z - z := by ring
    have e2 : (2 * ((i + 1 : ℕ):ℝ) - 1) * z = 2 * i * z + z := by push_cast; ring
    rw [e1, e2, cos_sub, cos_add]; ring

/-- Odd frequencies. -/
theorem bv_odd {β : ℕ → ℝ} {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (h1 : ∀ i, 1 ≤ i → i ≤ K → |β i| ≤ C / i) (h2 : ∀ i, 1 ≤ i → i < K → |β i - β (i + 1)| ≤ C / (i:ℝ) ^ 2)
    (z : ℝ) : |∑ i ∈ Finset.Ico 1 (K + 1), β i * sin ((2 * i + 1) * z)| ≤ 5 * C := by
  refine bv_sum (δ := |sin z|) hC (abs_nonneg _) (abs_sin_le_one _) h1 h2 (fun i hi => ?_)
    (tele_bound (c := fun i => cos (2 * i * z)) (fun i => ?_) fun i => abs_cos_le_one _)
  · have := abs_sin_nat_mul (2 * i + 1) z
    push_cast at this
    have h3 : (1:ℝ) ≤ i := by exact_mod_cast hi
    have := abs_nonneg (sin z)
    nlinarith
  · have e1 : 2 * (i:ℝ) * z = (2 * i + 1) * z - z := by ring
    have e2 : 2 * ((i + 1 : ℕ):ℝ) * z = (2 * i + 1) * z + z := by push_cast; ring
    beta_reduce
    rw [e2, e1, cos_sub, cos_add]; ring

section ker
variable {ν : ℝ} {c : ℕ → ℝ} {n : ℕ} (k : Ker ν (trig c n 0)) (hn : 0 < n)

lemma int_cos_sin (l m : ℕ) : ∫ s in (0:ℝ)..2 * π, cos (l * s) * sin (m * s) = 0 := by
  have := refl_int (x := 2 * π) (F := fun s => cos (l * s) * sin (m * s)) (fun s => by
    simp only [cos_nat_per, sin_nat_per])
  have e : ∀ t, cos (l * (2 * π - t)) * sin (m * (2 * π - t)) = -(cos (l * t) * sin (m * t)) := fun t => by
    have h1 := cos_nat_per l (-t); have h2 := sin_nat_per m (-t)
    rw [show -t + 2 * π = 2 * π - t by ring] at h1 h2
    rw [h1, h2, mul_neg, mul_neg, cos_neg, sin_neg, mul_neg]
  simp only [e, intervalIntegral.integral_neg] at this
  linarith

include k hn in
/-- Averaging a trigonometric sum against the kernel. -/
lemma conv_ker_trig (b : ℕ → ℝ) {L : ℕ} (hL : n ≤ L) (y : ℝ) :
    conv (trig c n 0).f0 (trig c n 0).c0 (trig b L y) =
      trig (fun l => (if l = 0 then 1 else π * c l) * b l) n y := by
  refine ext' fun x => ?_
  have k0 := k.coeff_zero c n hn
  have e1 : ∀ t, (trig c n 0).f0 t * (trig b L y).f0 (x - t) = ∑ l ∈ range L, ∑ m ∈ range n,
      (b l * c m * cos (l * (x - y)) * (cos (m * t) * cos (l * t)) +
        b l * c m * sin (l * (x - y)) * (cos (m * t) * sin (l * t))) := fun t => by
    rw [trig_f0, trig_f0, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
    rw [show (l:ℝ) * (x - t - y) = l * (x - y) - l * t by ring, cos_sub, sub_zero]; ring
  rw [conv_f0]
  simp only [e1]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  have e2 : ∀ l ∈ range L, ∫ t in (0:ℝ)..2 * π, ∑ m ∈ range n,
      (b l * c m * cos (l * (x - y)) * (cos (m * t) * cos (l * t)) +
        b l * c m * sin (l * (x - y)) * (cos (m * t) * sin (l * t))) =
      if l ∈ range n then (if l = 0 then 1 else π * c l) * b l * cos (l * (x - y)) else 0 := fun l _ => by
    rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    have e3 : ∀ m ∈ range n, ∫ t in (0:ℝ)..2 * π, (b l * c m * cos (l * (x - y)) * (cos (m * t) * cos (l * t)) +
        b l * c m * sin (l * (x - y)) * (cos (m * t) * sin (l * t))) =
        if m = l then (if l = 0 then 1 else π * c l) * b l * cos (l * (x - y)) else 0 := fun m _ => by
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, int_cos_cos, int_cos_sin, mul_zero, add_zero]
      by_cases h : m = l
      · subst h
        by_cases h0 : m = 0
        · subst h0; simp only [ite_true, k0]; field_simp
        · simp only [h0, ite_true, ite_false]; ring
      · simp only [h, ite_false, mul_zero]
    rw [sum_congr rfl e3, sum_ite_eq']
  rw [sum_congr rfl e2, sum_ite_mem, Finset.inter_eq_right.2 (range_subset_range.2 hL), trig_f0]

include k in
lemma conv_ker_le {g : ℝ → ℝ} (u : Jet) {A : ℝ} (hA : ∀ t, |u.f0 t| ≤ A) (x : ℝ) :
    |(conv (trig c n 0).f0 (trig c n 0).c0 u).f0 x| ≤ A := by
  have := k.abs_avg_le (f := fun s => u.f0 (x - s)) (by fun_prop) (fun s => hA _)
  rw [conv_f0]
  simpa only [mul_comm] using this
end ker
end FixedWidths
