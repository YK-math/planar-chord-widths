module
public import FixedWidths.DiscMult

/-!
# Scaled `L¹` norms of the two families of test functions
-/
@[expose] public section
open Real MeasureTheory Set Finset

namespace FixedWidths

/-- `(∑ 1/n²)^(1/2)`. -/
noncomputable def sC : ℝ := √sqSum
lemma sC_nonneg : 0 ≤ sC := sqrt_nonneg _

lemma sq_sum_le {a : ℕ → ℝ} {A : ℝ} (j n : ℕ) (h : ∀ l, |a l| ≤ A * (1 / |(l:ℝ) - j|)) :
    ∑ l ∈ range n, a l ^ 2 ≤ (A * sC) ^ 2 := by
  have h1 := sum_shift_le ((range n).map ⟨fun l : ℕ => (l:ℤ), Nat.cast_injective⟩) (-(j:ℤ))
  rw [sum_map] at h1
  rw [mul_pow, sC, sq_sqrt sqSum_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg A))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h l) 2
  rw [sq_abs, mul_pow, div_pow, sq_abs, one_pow] at h2
  simpa [sub_eq_add_neg] using h2

lemma int_add3 {f g h : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) {a b : ℝ} :
    ∫ t in a..b, (f t + g t + h t) = (∫ t in a..b, f t) + (∫ t in a..b, g t) + ∫ t in a..b, h t := by
  have cfg : Continuous fun t => f t + g t := cf.add cg
  rw [intervalIntegral.integral_add (cfg.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
    intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]

lemma Phi_even_ge {q : ℝ} (hq : 2 < q) {j l : ℕ} (hj : Even j) (hl : Even l) (hr : Phi q j = 0) :
    |(l:ℝ) - j| * (l + j) ≤ 2 * |Phi q l| := by
  obtain ⟨h, rfl⟩ := hj.two_dvd; obtain ⟨n, rfl⟩ := hl.two_dvd
  have := Phi_abs_ge hq hr n
  push_cast
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 2 * h), ← abs_mul]
  convert this using 2; ring

namespace Jet

section
variable {c : ℕ → ℝ} {n : ℕ} {ν : ℝ} (k : Ker ν (trig c n 0)) (y : ℝ)

lemma trig_shift (t : ℝ) : (trig c n y).f0 t = (trig c n 0).f0 (t - y) := by
  rw [trig_f0, trig_f0, sub_zero]

include k
lemma trig_nn (t : ℝ) : 0 ≤ (trig c n y).f0 t := by rw [trig_shift]; exact k.nn _
lemma trig_mass : ∫ t in (0:ℝ)..2 * π, (trig c n y).f0 t = 1 := by
  simp only [trig_shift y]; rw [shift_period y (trig c n 0).per, k.mass]
lemma c_le (l : ℕ) (hl : l ∈ range n) : |c l| ≤ 1 := k.coeff_le c n (mem_range.1 hl)

lemma int_G : ∫ t in (0:ℝ)..2 * π, |(trig c n y).G t| = 2 := by
  have e : ∀ t, |(trig c n y).G t| = (trig c n y).f0 t + (trig c n y).f0 (t + π) := fun t =>
    abs_of_nonneg (add_nonneg (trig_nn k y _) (trig_nn k y _))
  simp only [e]
  have c1 : Continuous fun t => (trig c n y).f0 (t + π) := by fun_prop
  rw [intervalIntegral.integral_add ((trig c n y).c0.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
    shift_per (g := (trig c n y).f0) (trig c n y).per π, trig_mass k]; norm_num
end

/-- Even test coefficients. -/
noncomputable def aE (q : ℝ) (j n : ℕ) (c : ℕ → ℝ) (l : ℕ) : ℝ := if l < n ∧ Even l ∧ l ≠ j then 2 * c l / Phi q l else 0
/-- Odd test coefficients. -/
noncomputable def aO (q : ℝ) (n : ℕ) (c : ℕ → ℝ) (l : ℕ) : ℝ := if l < n ∧ Odd l ∧ l ≠ 1 then c l * tau q l / Phi q l else 0

/-- The constant of the even test functions. -/
noncomputable def cN : ℝ := 64 * π * sC + 2 + 4 * π
/-- The constant of the odd test functions. -/
noncomputable def cO : ℝ := 2 + 180 * π * sC
lemma cN_pos : 0 < cN := by have := sC_nonneg; unfold cN; positivity
lemma cO_pos : 0 < cO := by have := sC_nonneg; unfold cO; positivity

variable {c : ℕ → ℝ} {n j : ℕ} {ν q Q : ℝ} (k : Ker ν (trig c n 0)) (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j q)
  (hq7 : 7 ≤ q) (hQ : 0 < Q) (hQq : Q ^ 2 = q)

lemma abs_one_add_neg_one_pow (l : ℕ) : |1 + (-1:ℝ) ^ l| ≤ 2 := by
  rcases neg_one_pow_eq_or ℝ l with h | h <;> rw [h] <;> norm_num

include k hj hj2 hr in
lemma aE_le (l : ℕ) : |aE q j n c l| * ((l + j) * |(l:ℝ) - j|) ≤ 4 ∧ (l = j → aE q j n c l = 0) := by
  refine ⟨?_, fun h => by simp [aE, h]⟩
  unfold aE
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    have hP := Phi_ne_zero hj h2 h3 hr
    have h4 := Phi_even_ge hr.1 hj h2 hr.2
    have h5 := c_le k l (Finset.mem_range.2 h1)
    rw [abs_div, abs_mul, abs_two, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.2 hP)]
    calc _ ≤ 2 * 1 * ((l + j) * |(l:ℝ) - j|) := by gcongr
      _ ≤ _ := by linarith
  · simp

include k hj hj2 hr hQ hQq hq7 in
theorem NY_even (y : ℝ) : NY Q (trig (aE q j n c) n y) ≤ cN / j := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjQ : (j:ℝ) ≤ Q := by
    refine le_of_sq_le_sq ?_ hQ.le
    rw [hQq]; exact (sq_lt_of_resonant (by omega) hr).le
  have hq2 : q ≤ 2 * (j:ℝ) ^ 2 := by linarith [resonant_le hj hr]
  have hs := sC_nonneg
  have key : ∀ l : ℕ, |aE q j n c l| ≤ 4 / (l + j) * (1 / |(l:ℝ) - j|) := fun l => by
    obtain ⟨h1, h2⟩ := aE_le k hj hj2 hr l
    rcases eq_or_ne l j with h | h
    · rw [h2 h, abs_zero]; positivity
    · have : 0 < |(l:ℝ) - j| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast h))
      have hl0 : (0:ℝ) < l + j := by positivity
      rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]; exact h1
  have b0 : ∫ t in (0:ℝ)..2 * π, |(trig (aE q j n c) n y).G t| ≤ 2 * π * (8 / j * sC) := by
    simp only [trig_G]
    refine l1_cos (fun l => (1 + (-1) ^ l) * aE q j n c l) n y (by positivity) (sq_sum_le j n fun l => ?_)
    rw [abs_mul]
    calc _ ≤ 2 * (4 / (l + j) * (1 / |(l:ℝ) - j|)) := by
          have := key l; have := abs_one_add_neg_one_pow l; gcongr
      _ ≤ 2 * (4 / (0 + j) * (1 / |(l:ℝ) - j|)) := by gcongr; positivity
      _ = _ := by rw [zero_add]; ring
  have b1 : ∫ t in (0:ℝ)..2 * π, |(trig (aE q j n c) n y).G1 t| ≤ 2 * π * (8 * sC) := by
    simp only [trig_G1, sum_neg_distrib, abs_neg]
    refine l1_sin (fun l => (1 + (-1) ^ l) * l * aE q j n c l) n y (by positivity) (sq_sum_le j n fun l => ?_)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    calc _ ≤ 2 * l * (4 / (l + j) * (1 / |(l:ℝ) - j|)) := by
          have := key l; have := abs_one_add_neg_one_pow l; gcongr
      _ = 8 * (l / (l + j)) * (1 / |(l:ℝ) - j|) := by ring
      _ ≤ 8 * 1 * (1 / |(l:ℝ) - j|) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  have b2 : ∫ t in (0:ℝ)..2 * π, |(trig (aE q j n c) n y).rho t| ≤ 2 + 4 * π + 2 * π * (16 * j * sC) := by
    let e : ℕ → ℝ := fun l => if l = j ∧ l < n then 2 * c l else 0
    let d : ℕ → ℝ := fun l => tau q l * aE q j n c l
    have e1 : ∀ t, (trig (aE q j n c) n y).rho t = (trig c n y).G t - (∑ l ∈ range n, e l * cos (l * (t - y))) -
        ∑ l ∈ range n, d l * cos (l * (t - y)) := fun t => by
      rw [trig_rho, trig_G, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [← sub_mul, ← sub_mul]
      congr 1
      simp only [e, d, aE, hl', true_and, and_true]
      rcases Nat.even_or_odd l with ho | ho
      · rcases eq_or_ne l j with h | h
        · subst h; simp [ho.neg_one_pow]; ring
        · have hP := Phi_ne_zero hj ho h hr
          have ht := Phi_eq_tau hr.1 l
          simp only [ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
          field_simp
          linear_combination (-2 * c l) * ht
      · have hne : l ≠ j := by rintro rfl; exact (Nat.not_even_iff_odd.2 ho) hj
        simp [ho.neg_one_pow, hne, Nat.not_even_iff_odd.2 ho]
    have be : ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, e l * cos (l * (t - y))| ≤ 2 * π * 2 := by
      refine l1_cos e n y (by norm_num) ?_
      by_cases hjn : j < n
      · rw [Finset.sum_eq_single j (fun b _ hb => by simp [e, hb]) (fun h => absurd (Finset.mem_range.2 hjn) h)]
        simp only [e, hjn, and_self, ite_true]
        have := abs_le.1 (c_le k j (Finset.mem_range.2 hjn))
        nlinarith [this.1, this.2]
      · rw [Finset.sum_eq_zero fun l hl => ?_]
        · norm_num
        · have := Finset.mem_range.1 hl
          have : l ≠ j := by omega
          simp [e, this]
    have bd : ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, d l * cos (l * (t - y))| ≤ 2 * π * (16 * j * sC) := by
      refine l1_cos d n y (by positivity) (sq_sum_le j n fun l => ?_)
      simp only [d]
      rw [abs_mul]
      calc _ ≤ 2 * (2 * (j:ℝ) ^ 2) * (4 / (l + j) * (1 / |(l:ℝ) - j|)) := by
            have := key l; have := (abs_tau_le hq7 l).trans (by gcongr : 2 * q ≤ 2 * (2 * (j:ℝ) ^ 2)); gcongr
        _ ≤ 2 * (2 * (j:ℝ) ^ 2) * (4 / (0 + j) * (1 / |(l:ℝ) - j|)) := by gcongr; positivity
        _ = _ := by rw [zero_add]; field_simp; ring
    have bg := int_G k y
    simp only [e1]
    have ce : Continuous fun t => |∑ l ∈ range n, e l * cos (l * (t - y))| := by fun_prop
    have cd : Continuous fun t => |∑ l ∈ range n, d l * cos (l * (t - y))| := by fun_prop
    have cg : Continuous fun t => |(trig c n y).G t| := by fun_prop
    calc _ ≤ ∫ t in (0:ℝ)..2 * π, (|(trig c n y).G t| + |∑ l ∈ range n, e l * cos (l * (t - y))| +
          |∑ l ∈ range n, d l * cos (l * (t - y))|) := by
          refine intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (((cg.add ce).add cd).intervalIntegrable _ _) fun t _ => ?_
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = _ := int_add3 cg ce cd
      _ ≤ _ := by rw [bg]; linarith
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  unfold NY
  calc _ ≤ 2 * π * (8 / j * sC) + 2 * π * (8 * sC) / j + (2 + 4 * π + 2 * π * (16 * j * sC)) / (j:ℝ) ^ 2 := by gcongr
    _ ≤ 2 * π * (8 / j * sC) + 2 * π * (8 * sC) / j + ((2 + 4 * π) * j + 2 * π * (16 * j * sC)) / (j:ℝ) ^ 2 := by
        gcongr; exact le_mul_of_one_le_right (by positivity) j1
    _ = _ := by unfold cN; field_simp; ring

include k hq7 hQ hQq in
theorem NY_odd (y : ℝ) : NY Q (trig (aO q n c) n y) ≤ cO * Q := by
  have hs := sC_nonneg
  have hq0 : 0 < q := by linarith
  have od : ∀ l, (1 + (-1:ℝ) ^ l) * aO q n c l = 0 := fun l => by
    unfold aO; split_ifs with h
    · rw [h.2.1.neg_one_pow]; ring
    · ring
  have b0 : ∫ t in (0:ℝ)..2 * π, |(trig (aO q n c) n y).G t| = 0 := by
    simp [trig_G, od]
  have b1 : ∫ t in (0:ℝ)..2 * π, |(trig (aO q n c) n y).G1 t| = 0 := by
    have od' : ∀ l : ℕ, (1 + (-1:ℝ) ^ l) * l * aO q n c l = 0 := fun l => by linear_combination (l:ℝ) * od l
    simp [trig_G1, od']
  have hp2 : 2 ≤ (q - 3) / 2 := by linarith
  have hqp : 2 * ((q - 3) / 2) + 3 = q := by ring
  set p := (q - 3) / 2 with hp
  have b2 : ∫ t in (0:ℝ)..2 * π, |(trig (aO q n c) n y).rho t| ≤ 2 * q + 2 * π * (90 * Q ^ 3 * sC) := by
    let D : ℝ → ℝ := fun t => ∑ l ∈ range n, tau q l * c l * cos (l * (t - y))
    let d : ℕ → ℝ := fun l => tau q l * aO q n c l
    have e1 : ∀ t, (trig (aO q n c) n y).rho t = (D t - D (t + π)) / 2 -
        ∑ l ∈ range n, d l * cos (l * (t - y)) := fun t => by
      simp only [D]
      rw [trig_rho, ← sum_sub_distrib, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      rw [show t + π - y = t - y + π by ring, cos_nat_add_pi]
      have : (1 - (l:ℝ) ^ 2) * aO q n c l = (1 - (-1) ^ l) / 2 * (tau q l * c l) - d l := by
        simp only [d, aO, hl', true_and]
        rcases Nat.even_or_odd l with ho | ho
        · simp [ho.neg_one_pow, Nat.not_odd_iff_even.2 ho]
        · rcases eq_or_ne l 1 with h | h
          · subst h; simp [tau_one]
          · have hP : Phi q l ≠ 0 := by
              have h1 : 3 ≤ l := by obtain ⟨m, rfl⟩ := ho; omega
              obtain ⟨m, rfl⟩ := ho
              have := Phi_odd_le hq7 m
              have h2 : (3:ℝ) ≤ ((2 * m + 1 : ℕ):ℝ) := by exact_mod_cast h1
              have : 0 < ((2 * m + 1 : ℕ):ℝ) ^ 2 * (((2 * m + 1 : ℕ):ℝ) ^ 2 - 1) / (9 * (q + ((2 * m + 1 : ℕ):ℝ) ^ 2)) := by
                have : 0 < ((2 * m + 1 : ℕ):ℝ) ^ 2 - 1 := by nlinarith
                positivity
              linarith
            have ht := Phi_eq_tau (q := q) (by linarith) l
            simp only [ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true]
            field_simp
            linear_combination (-2 * (c l * tau q l)) * ht
      rw [this]; ring
    have cD : Continuous D := by fun_prop
    have hD : ∫ t in (0:ℝ)..2 * π, |D t| ≤ 2 * q := by
      have h1 := int_DV_le hp2 (trig c n y) (trig_nn k y) (trig_mass k y)
      have hZ := Zk_pos hp2
      have h2 : 0 < Zk p / (2 * p + 2) := div_pos hZ (by linarith)
      simp only [DV_trig hp2, hqp, abs_mul, abs_of_pos h2] at h1
      rw [intervalIntegral.integral_const_mul] at h1
      have h3 := T_zero_le_self hq7
      have h4 : ∫ t in (0:ℝ)..2 * π, |D t| ≤ 2 * T q 0 := le_of_mul_le_mul_left (h1.trans (le_of_eq (by ring))) h2
      linarith
    have hD' : ∫ t in (0:ℝ)..2 * π, |D (t + π)| ≤ 2 * q := by
      have : Function.Periodic (fun t => |D t|) (2 * π) := fun t => by
        simp only [D, show t + 2 * π - y = t - y + 2 * π by ring, cos_nat_per]
      rw [shift_per this]; exact hD
    have bd : ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, d l * cos (l * (t - y))| ≤ 2 * π * (90 * Q ^ 3 * sC) := by
      refine l1_cos d n y (by positivity) (sq_sum_le 0 n fun l => ?_)
      simp only [d, aO]
      split_ifs with h
      · obtain ⟨h1, h2, h3⟩ := h
        have h4 := tau_sq_div hq7 hQ hQq h2 (by obtain ⟨m, rfl⟩ := h2; omega)
        have h5 := c_le k l (Finset.mem_range.2 h1)
        rw [show tau q l * (c l * tau q l / Phi q l) = c l * (tau q l ^ 2 / Phi q l) by ring, abs_mul]
        calc _ ≤ 1 * (90 * Q ^ 3 / l) := by gcongr
          _ = _ := by simp; ring
      · rw [mul_zero, abs_zero]; positivity
    simp only [e1]
    have c1 : Continuous fun t => |D t| := by fun_prop
    have c2 : Continuous fun t => |D (t + π)| := by fun_prop
    have c3 : Continuous fun t => |∑ l ∈ range n, d l * cos (l * (t - y))| := by fun_prop
    calc _ ≤ ∫ t in (0:ℝ)..2 * π, ((1 / 2) * |D t| + (1 / 2) * |D (t + π)| + |∑ l ∈ range n, d l * cos (l * (t - y))|) := by
          refine intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_div, abs_two]
          linarith [abs_sub (D t) (D (t + π))]
      _ = (1 / 2) * (∫ t in (0:ℝ)..2 * π, |D t|) + (1 / 2) * (∫ t in (0:ℝ)..2 * π, |D (t + π)|) +
          ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, d l * cos (l * (t - y))| := by
          have c1' : Continuous fun t => (1 / 2) * |D t| := by fun_prop
          have c2' : Continuous fun t => (1 / 2) * |D (t + π)| := by fun_prop
          rw [int_add3 c1' c2' c3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := by linarith
  have hQ1 : 1 ≤ Q := by
    by_contra h; push Not at h
    nlinarith
  unfold NY
  rw [b0, b1, zero_div, zero_add, zero_add, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := b2
    _ = 2 * (Q ^ 2 * 1) + 180 * π * sC * Q ^ 3 := by rw [← hQq]; ring
    _ ≤ 2 * (Q ^ 2 * Q) + 180 * π * sC * Q ^ 3 := by gcongr
    _ = _ := by unfold cO; ring

end Jet
end FixedWidths
