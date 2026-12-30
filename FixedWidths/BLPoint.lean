module
public import FixedWidths.BLClose

/-!
# Point evaluation of the odd part

The odd part of the difference, without its first harmonic, is tested by a single trigonometric polynomial. Its
values and its first derivative are at most of the order `Q ^ 2`, and so is its curvature. This gives the odd part
with the factor `j ^ 4 e` in front of the size of the even part.
-/
@[expose] public section
open Real MeasureTheory Set Finset

namespace FixedWidths
open Jet

/-- The coefficients of the point evaluation. -/
noncomputable def aP (p : ℝ) (n : ℕ) (c : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l < n ∧ Odd l ∧ l ≠ 1 then tm p l * (tm p l * c l) / Phi (2 * p + 3) l else 0

lemma aP_aO {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (c : ℕ → ℝ) (l : ℕ) : (1 - (l:ℝ) ^ 2) * aP p n c l = (2 * p + 3) * aO p n c l := by
  unfold aP aO
  split_ifs with h
  · have q0 : 2 * p + 3 ≠ 0 := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ q0]; ring
  · simp

section bounds
variable {p : ℝ} (hp : 2 ≤ p) {n : ℕ} {c : ℕ → ℝ} (hc : ∀ l, l < n → |c l| ≤ 1)
include hp hc

lemma aP_le (l : ℕ) (hl : 3 ≤ l) : (l:ℝ) * |aP p n c l| ≤ 213 * (2 * p + 3) / (l:ℝ) ^ 2 := by
  have l3 : (3:ℝ) ≤ l := by exact_mod_cast hl
  have q0 : 0 < 2 * p + 3 := by linarith
  have a : (l:ℝ) ^ 2 * |aO p n c l| ≤ 189 := by
    rcases le_total ((l:ℝ) ^ 2) (2 * p + 3) with h | h
    · exact aO_low hp hc h
    · exact (aO_high hp hc h).1
  have b := congrArg abs (aP_aO hp n c l)
  rw [abs_mul, abs_mul, abs_of_pos q0, abs_of_neg (by nlinarith : 1 - (l:ℝ) ^ 2 < 0)] at b
  have x0 := abs_nonneg (aP p n c l)
  have h1 : 8 / 9 * (l:ℝ) ^ 2 * |aP p n c l| ≤ (2 * p + 3) * |aO p n c l| := by
    rw [← b]; gcongr; nlinarith
  rw [le_div_iff₀ (by positivity)]
  have h2 : 8 / 9 * (l:ℝ) ^ 2 * |aP p n c l| * (l:ℝ) ^ 2 ≤ 189 * (2 * p + 3) := by
    calc _ ≤ (2 * p + 3) * |aO p n c l| * (l:ℝ) ^ 2 := by gcongr
      _ = (2 * p + 3) * ((l:ℝ) ^ 2 * |aO p n c l|) := by ring
      _ ≤ (2 * p + 3) * 189 := by gcongr
      _ = _ := by ring
  have h3 : (l:ℝ) * |aP p n c l| * (l:ℝ) ^ 2 ≤ |aP p n c l| * (l:ℝ) ^ 2 * (l:ℝ) ^ 2 := by
    have : (l:ℝ) ≤ (l:ℝ) ^ 2 := by nlinarith
    calc _ = |aP p n c l| * (l:ℝ) * (l:ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith

lemma aP_zero (l : ℕ) (hl : l < 3) : aP p n c l = 0 := by
  rw [aP, if_neg]; rintro ⟨-, ⟨a, ha⟩, h1⟩; omega

lemma aP_f1 (y t : ℝ) : |(trig (aP p n c) n y).f1 t| ≤ 142 * (2 * p + 3) := by
  show |∑ l ∈ range n, -(l * aP p n c l * sin (l * (t - y)))| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_head_tail (K := 3) (A := 0) (D := 213 * (2 * p + 3)) (by norm_num) le_rfl
    (by linarith) (fun l hl => ?_) fun l hl => ?_).trans (le_of_eq (by push_cast; ring)))
  · rw [aP_zero hp hc l hl]; simp
  · rw [abs_neg, abs_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (aP_le hp hc l hl)

lemma aP_f0 (y t : ℝ) : |(trig (aP p n c) n y).f0 t| ≤ 142 * (2 * p + 3) := by
  rw [trig_f0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_head_tail (K := 3) (A := 0) (D := 213 * (2 * p + 3)) (by norm_num) le_rfl
    (by linarith) (fun l hl => ?_) fun l hl => ?_).trans (le_of_eq (by push_cast; ring)))
  · rw [aP_zero hp hc l hl]; simp
  · have l3 : (3:ℝ) ≤ l := by exact_mod_cast hl
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (le_trans ?_ (aP_le hp hc l hl))
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

lemma aP_rho (y t : ℝ) : |(trig (aP p n c) n y).rho t| ≤ 126 * (2 * p + 3) := by
  have h := aO_sup hp hc y t
  have e : (trig (aP p n c) n y).rho t = (2 * p + 3) * (trig (aO p n c) n y).f0 t := by
    rw [trig_rho, trig_f0, mul_sum]
    exact sum_congr rfl fun l _ => by rw [aP_aO hp]; ring
  rw [e, abs_mul, abs_of_pos (by linarith)]
  calc _ ≤ (2 * p + 3) * 126 := by gcongr
    _ = _ := by ring

omit hp hc in
lemma aP_G (y t : ℝ) : (trig (aP p n c) n y).G t = 0 ∧ (trig (aP p n c) n y).G1 t = 0 := by
  have h : ∀ l, (1 + (-1) ^ l) * aP p n c l = 0 := fun l => by
    by_cases g : l < n ∧ Odd l ∧ l ≠ 1
    · rw [g.2.1.neg_one_pow]; ring
    · rw [aP, if_neg g]; ring
  rw [trig_G, trig_G1]
  constructor
  · exact sum_eq_zero fun l _ => by rw [h]; ring
  · exact sum_eq_zero fun l _ => by linear_combination -(l:ℝ) * sin (l * (t - y)) * h l
end bounds

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {M B : ℝ} (Z : Y.Boot cc nn M B) {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (Q ^ 2))

/-- The odd part of the smoothed difference. -/
lemma sN_odd (hc : ∫ θ in (0:ℝ)..2 * π, Y.f θ * cos θ = 0) (hsn : ∫ θ in (0:ℝ)..2 * π, Y.f θ * sin θ = 0) (N : ℕ) (y : ℝ) :
    (Y.sN cc nn N).f0 y - (Y.sN cc nn N).f0 (y + π) = 2 * Y.Dl (trig (aP p (nn N) (cc N)) (nn N) y) := by
  have hf := Y.cf'
  have z : Y.II 1 y = 0 := by
    have e : ∀ t, Y.f t * cos (((1:ℕ):ℝ) * (t - y)) = cos y * (Y.f t * cos t) + sin y * (Y.f t * sin t) := fun t => by
      rw [Nat.cast_one, one_mul, cos_sub]; ring
    unfold II
    simp only [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hc, hsn, mul_zero, mul_zero, add_zero]
  rw [sN, conv_trig, conv_trig, Dl_trig, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  change tm p l * (tm p l * cc N l) * Y.II l y - tm p l * (tm p l * cc N l) * Y.II l (y + π) = 2 * (_ * Y.II l y)
  rw [II_pi]
  rcases Nat.even_or_odd l with ho | ho
  · simp [aP, ho.neg_one_pow, Nat.not_odd_iff_even.2 ho]
  · rcases eq_or_ne l 1 with h | h
    · subst h; rw [z]; simp
    · have h3 : 3 ≤ l := by obtain ⟨a, ha⟩ := ho; omega
      have q7 : 7 ≤ 2 * p + 3 := by linarith [Y.p2]
      have hP : Phi (2 * p + 3) l ≠ 0 := by
        have l0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
        rcases le_total ((l:ℝ) ^ 2) (2 * p + 3) with g | g
        · exact abs_pos.1 (lt_of_lt_of_le (by positivity) (Phi_odd_low q7 ho h3 g))
        · exact abs_pos.1 (lt_of_lt_of_le (by positivity) (Phi_odd_high q7 ho h3 g))
      simp only [aP, hl', ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true]
      field_simp; ring

include hφ Z hj hj2 hr in
/-- The point evaluation of the odd part. -/
theorem Boot.pt_Dl (N : ℕ) (y : ℝ) : |Y.Dl (trig (aP p (nn N) (cc N)) (nn N) y)| ≤
    cL * ((j:ℝ) ^ 4 * e * M + j * (√e * Q * Q * B) + (j:ℝ) ^ 2 * E) := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨q1, q2⟩ := Y.Qj hj hj2 hr
  have k := Y.ker_trig hφ N
  have hc : ∀ l, l < nn N → |cc N l| ≤ 1 := fun l hl => c_le k l (Finset.mem_range.2 hl)
  have s0 := aP_f0 Y.p2 hc y
  have s1 := aP_f1 Y.p2 hc y
  have g2 := aP_rho Y.p2 hc y
  rw [← Y.hp] at s0 s1 g2
  have g2 : ∀ t, |(trig (aP p (nn N) (cc N)) (nn N) y).rho t| ≤ Q ^ 2 * 126 := fun t => (g2 t).trans (le_of_eq (by ring))
  have g0 : ∀ t, |(trig (aP p (nn N) (cc N)) (nn N) y).G t| ≤ 0 := fun t => by rw [(aP_G y t).1, abs_zero]
  have g1 : ∀ t, |(trig (aP p (nn N) (cc N)) (nn N) y).G1 t| ≤ Q * 0 := fun t => by rw [(aP_G y t).2, abs_zero, mul_zero]
  set v := trig (aP p (nn N) (cc N)) (nn N) y
  have hS : ∀ N, Siz 126 Q (Y.U N) v := fun N => ⟨fun t => (g0 t).trans (by norm_num),
    fun t => (g1 t).trans (by rw [mul_zero]; positivity), fun t => (g2 t).trans (le_mul_of_one_le_right (by positivity)
    ((Y.win N (x := 0) (by simp)).U1 t))⟩
  have h := Z.low Y hφ v hS s0 s1
  have hn := NY_of Q0 g0 g1 g2
  have := NY_nonneg (Q := Q) v Q0
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have pi4 := pi_le_four
  have a1 : Q ^ 2 * Q ^ 2 ≤ 25 * (j:ℝ) ^ 4 := by
    calc _ ≤ 5 * (j:ℝ) ^ 2 * (5 * (j:ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ Q ^ 2 * (2 * cE * (e * Q ^ 2) * M * (2 * 4 * (0 + 0 + 126)) + cS * (√e * Q) * 126 * B) +
        E * (142 * Q ^ 2 + 142 * Q ^ 2) := by
        refine h.trans ?_
        gcongr
        exact hn.trans (by gcongr)
    _ = 2016 * cE * e * M * (Q ^ 2 * Q ^ 2) + 126 * cS * (√e * Q * Q * B) * Q + 284 * E * Q ^ 2 := by ring
    _ ≤ 2016 * cE * e * M * (25 * (j:ℝ) ^ 4) + 126 * cS * (√e * Q * Q * B) * (3 * j) + 284 * E * (5 * (j:ℝ) ^ 2) := by gcongr
    _ = 50400 * cE * ((j:ℝ) ^ 4 * e * M) + 378 * cS * (j * (√e * Q * Q * B)) + 1420 * ((j:ℝ) ^ 2 * E) := by ring
    _ ≤ cL * ((j:ℝ) ^ 4 * e * M) + cL * (j * (√e * Q * Q * B)) + cL * ((j:ℝ) ^ 2 * E) := by
        have : 50400 * cE ≤ cL := by unfold cL; linarith
        have : 378 * cS ≤ cL := by unfold cL; linarith
        have : 1420 ≤ cL := by unfold cL; linarith
        gcongr
    _ = _ := by ring
end BPair
end FixedWidths
