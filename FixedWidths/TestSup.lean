module
public import FixedWidths.Upper

/-!
# Uniform bounds for the test functions

Errors of the chord measure in total variation are tested against the even and the odd families of
trigonometric polynomials; this file bounds these families uniformly.
-/
@[expose] public section
open Real MeasureTheory Set Finset

namespace FixedWidths

/-- A periodic function is bounded by its mean and its variation. -/
lemma abs_le_mean_var {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    (hp : Function.Periodic g (2 * π)) (t : ℝ) :
    2 * π * |g t| ≤ (∫ s in (0:ℝ)..2 * π, |g s|) + 2 * π * ∫ s in (0:ℝ)..2 * π, |g' s| := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ two_pi_pos t
  rw [hyt]
  set V := ∫ s in (0:ℝ)..2 * π, |g' s| with hV
  have key : ∀ s ∈ Set.Icc 0 (2 * π), |g y| ≤ |g s| + V := fun s hs => by
    have e : ∫ r in s..y, g' r = g y - g s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)
    have h1 : |∫ r in s..y, g' r| ≤ V := by
      rw [hV, intervalIntegral.integral_of_le two_pi_pos.le]
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g')).trans ?_
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall ?_)
      · exact (hc.abs.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Set.Ioc_subset_Icc_self
      · intro r hr
        rw [Set.uIoc, Set.mem_Ioc] at hr
        exact ⟨lt_of_le_of_lt (le_min hs.1 hy.1) hr.1, hr.2.trans (max_le hs.2 hy.2.le)⟩
    rw [e] at h1
    have a := abs_le.1 h1
    have b := le_abs_self (g s); have c := neg_abs_le (g s)
    rw [abs_le]; constructor <;> linarith [a.1, a.2]
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => |g y|) (g := fun s => |g s| + V) two_pi_pos.le
    (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) key
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at h
  simpa using h

namespace Jet

/-- The even part is bounded by the scaled norm. -/
lemma sup_G_le {Q : ℝ} (hQ : 0 < Q) (v : Jet) (t : ℝ) : |v.G t| ≤ (1 + Q) * NY Q v := by
  have h := abs_le_mean_var (g := v.G) (g' := v.G1) (fun t => v.hasDerivAt_G t) (by fun_prop) (fun t => by
    simp only [G, add_right_comm t (2 * π) π, v.per]) t
  have nn : ∀ g : ℝ → ℝ, 0 ≤ ∫ t in (0:ℝ)..2 * π, |g t| := fun g =>
    intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => abs_nonneg _
  have a := nn v.G; have b := nn v.G1; have c := nn v.rho
  set A := ∫ t in (0:ℝ)..2 * π, |v.G t|
  set B := ∫ t in (0:ℝ)..2 * π, |v.G1 t|
  set C := ∫ t in (0:ℝ)..2 * π, |v.rho t|
  have h1 : |v.G t| ≤ A + B := by
    have h2 : 1 ≤ 2 * π := by linarith [pi_gt_three]
    have h3 : A ≤ 2 * π * A := le_mul_of_one_le_left a h2
    refine le_of_mul_le_mul_left (h.trans ?_) two_pi_pos
    linarith
  have e : (1 + Q) * NY Q v = A + B + (Q * A + B / Q + (1 + Q) * (C / Q ^ 2)) := by
    show (1 + Q) * (A + B / Q + C / Q ^ 2) = _
    field_simp; ring
  rw [e]
  have : 0 ≤ Q * A + B / Q + (1 + Q) * (C / Q ^ 2) := by positivity
  linarith

/-- The constant of the uniform bound of the odd test functions. -/
noncomputable def cV : ℝ := 44 * sqSum
lemma cV_nonneg : 0 ≤ cV := mul_nonneg (by norm_num) sqSum_nonneg

lemma tau_div_le {q : ℝ} (hq : 7 ≤ q) {l : ℕ} (hl : Odd l) (h3 : 3 ≤ l) :
    |tau q l / Phi q l| ≤ 44 * q * (1 / (l:ℝ) ^ 2) := by
  obtain ⟨n, rfl⟩ := hl
  have h := Phi_odd_le hq n
  have ht := tau_nonneg hq (l := 2 * n + 1) (by omega)
  have ht2 := (le_abs_self _).trans (abs_tau_le hq (2 * n + 1))
  have he := Phi_eq_tau (q := q) (by linarith) (2 * n + 1)
  set l := 2 * n + 1 with hl
  have h1 : (3:ℝ) ≤ l := by exact_mod_cast h3
  have hl0 : (0:ℝ) < l := by linarith
  have a1 : 8 * (l:ℝ) ^ 2 ≤ 9 * (l ^ 2 - 1) := by nlinarith
  have hP : 0 < -Phi q l := lt_of_lt_of_le (by
    have : 0 < (l:ℝ) ^ 2 - 1 := by nlinarith
    have : 0 < q := by linarith
    positivity) h
  have ht1 : tau q l ≤ l ^ 2 := by linarith
  have hb : (l:ℝ) ^ 4 ≤ 11 * (q + l ^ 2) * (-Phi q l) := by
    rw [div_le_iff₀ (by nlinarith)] at h
    nlinarith [sq_nonneg (l:ℝ), mul_nonneg (show 0 ≤ q + (l:ℝ) ^ 2 by nlinarith) hP.le]
  rw [abs_div, abs_of_nonneg ht, abs_of_neg (by linarith), mul_one_div, div_le_div_iff₀ hP (by positivity)]
  rcases le_total ((l:ℝ) ^ 2) q with hc | hc
  · calc tau q l * (l:ℝ) ^ 2 ≤ (l:ℝ) ^ 2 * (l:ℝ) ^ 2 := by gcongr
      _ = (l:ℝ) ^ 4 := by ring
      _ ≤ 11 * (q + l ^ 2) * (-Phi q l) := hb
      _ ≤ 11 * (q + q) * (-Phi q l) := by gcongr
      _ ≤ _ := by nlinarith
  · have h5 : (l:ℝ) ^ 2 ≤ 22 * (-Phi q l) := by
      have : (l:ℝ) ^ 2 * (l:ℝ) ^ 2 ≤ (l:ℝ) ^ 2 * (22 * (-Phi q l)) := by
        calc _ = (l:ℝ) ^ 4 := by ring
          _ ≤ 11 * (q + l ^ 2) * (-Phi q l) := hb
          _ ≤ 11 * (l ^ 2 + l ^ 2) * (-Phi q l) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    calc tau q l * (l:ℝ) ^ 2 ≤ 2 * q * (22 * (-Phi q l)) := by gcongr
      _ = _ := by ring

variable {c : ℕ → ℝ} {n : ℕ} {ν : ℝ} (k : Ker ν (trig c n 0))

include k in
/-- The odd test functions are bounded by a multiple of `q`. -/
lemma sup_odd {q : ℝ} (hq : 7 ≤ q) (y t : ℝ) : |(trig (aO q n c) n y).f0 t| ≤ cV * q := by
  have h1 := sum_shift_le ((range n).map ⟨fun l : ℕ => (l:ℤ), Nat.cast_injective⟩) 0
  rw [sum_map] at h1
  simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, Int.cast_zero, add_zero] at h1
  rw [trig_f0]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ l ∈ range n, 44 * q * (1 / (l:ℝ) ^ 2) := by
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
        unfold aO
        split_ifs with h
        · obtain ⟨h1, h2, h3⟩ := h
          have h4 := tau_div_le hq h2 (by obtain ⟨m, rfl⟩ := h2; omega)
          rw [mul_div_assoc, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (c_le k l (Finset.mem_range.2 h1))).trans h4
        · rw [abs_zero]; positivity
    _ = 44 * q * ∑ l ∈ range n, 1 / (l:ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ 44 * q * sqSum := by gcongr
    _ = _ := by unfold cV; ring

include k in
/-- The even test functions are uniformly bounded. -/
lemma sup_even {q Q : ℝ} {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j q) (hq7 : 7 ≤ q) (hQ : 0 < Q)
    (hQq : Q ^ 2 = q) (y t : ℝ) : |(trig (aE q j n c) n y).f0 t| ≤ cN := by
  have h2 := NY_even k hj hj2 hr hq7 hQ hQq y
  have h3 := sup_G_le hQ (trig (aE q j n c) n y) t
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have q2 : Q ^ 2 ≤ 2 * (j:ℝ) ^ 2 := by linarith [resonant_le hj hr]
  have Qj : Q ≤ 3 / 2 * j := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have hc := cN_pos
  have e : (trig (aE q j n c) n y).G t = 2 * (trig (aE q j n c) n y).f0 t := by
    rw [trig_G, trig_f0, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold aE; split_ifs with h
    · rw [h.2.1.neg_one_pow]; ring
    · ring
  rw [e, abs_mul, abs_two] at h3
  have h4 : (1 + Q) * NY Q (trig (aE q j n c) n y) ≤ 2 * j * (cN / j) := by
    have : 1 + Q ≤ 2 * j := by linarith
    have := NY_nonneg (Q := Q) (trig (aE q j n c) n y) hQ
    gcongr
  have h5 : 2 * (j:ℝ) * (cN / j) = 2 * cN := by field_simp
  linarith

end Jet
end FixedWidths
