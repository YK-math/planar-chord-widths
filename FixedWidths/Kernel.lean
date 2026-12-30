module

public import Mathlib

@[expose] public section

/-!
# The Gaussian size of the kernel

`A_s ^ r` with `A_s = 4 - 2 s²/π² + 38 (1 + j|s|) / j²` and `j²/2 ≤ r ≤ j²` is, after
integration against `(1 + j |s|)³`, bounded by a constant times the normalisation
`Z = ∫ (2 + 2 cos s)^r (1 + cos s)`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The majorant of the squared chord length. -/
noncomputable def major (j s : ℝ) : ℝ := 4 - 2 / π ^ 2 * s ^ 2 + 38 * (1 + j * |s|) / j ^ 2

/-- The normalisation. -/
noncomputable def Zk (r : ℝ) : ℝ := ∫ s in -π..π, (2 + 2 * cos s) ^ r * (1 + cos s)

lemma cos_major {s : ℝ} (hs : |s| ≤ π) : 2 + 2 * cos s ≤ 4 - 2 / π ^ 2 * s ^ 2 := by
  have h1 := cos_le_one_sub_mul_cos_sq hs
  have h2 : 0 ≤ 2 / π ^ 2 * s ^ 2 := by positivity
  linarith

lemma two_le_major {j s : ℝ} (hj : 0 < j) (hs : |s| ≤ π) : 2 ≤ major j s := by
  have h1 : 2 / π ^ 2 * s ^ 2 ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : s ^ 2 ≤ π ^ 2 := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    linarith
  have h2 : 0 ≤ 38 * (1 + j * |s|) / j ^ 2 := by positivity
  unfold major; linarith

lemma two_add_two_cos_nonneg (s : ℝ) : 0 ≤ 2 + 2 * cos s := by linarith [neg_one_le_cos s]

lemma one_add_cos_nonneg (s : ℝ) : 0 ≤ 1 + cos s := by linarith [neg_one_le_cos s]

lemma continuous_base (r : ℝ) (hr : 0 ≤ r) : Continuous fun s => (2 + 2 * cos s) ^ r :=
  Continuous.rpow_const (by fun_prop) fun _ => Or.inr hr

/-- The absolute constant of the Gaussian majorant. -/
noncomputable def gaussC : ℝ := 12 * exp (23 / 2 + (23 / 2) ^ 2 * π ^ 2)

lemma gaussC_pos : 0 < gaussC := by unfold gaussC; positivity

lemma major_rpow_le {j s r : ℝ} (hj : 1 ≤ j) (hs : |s| ≤ π) (h1 : j ^ 2 / 2 ≤ r) (h2 : r ≤ j ^ 2) :
    major j s ^ r * (1 + j * |s|) ^ 3 ≤ 4 ^ r * gaussC * (1 + (j * s) ^ 2)⁻¹ := by
  have hj0 : 0 < j := by linarith
  have hr : 0 ≤ r := by nlinarith
  set z := j * |s| with hz
  have hz0 : 0 ≤ z := by positivity
  have hzs : (j * s) ^ 2 = z ^ 2 := by rw [hz, mul_pow, mul_pow, sq_abs]
  have hs2 : s ^ 2 = z ^ 2 / j ^ 2 := by rw [hz, mul_pow, sq_abs]; field_simp
  have hM := two_le_major hj0 hs
  set y : ℝ := -(s ^ 2 / (2 * π ^ 2)) + 19 / 2 * (1 + z) / j ^ 2 with hy
  have e1 : major j s = 4 * (1 + y) := by unfold major; rw [hy, ← hz]; field_simp; ring
  have h1y : 0 ≤ 1 + y := by linarith
  have a1 : major j s ^ r ≤ 4 ^ r * exp (r * y) := by
    rw [e1, mul_rpow (by norm_num) h1y]
    gcongr
    calc _ ≤ (exp y) ^ r := rpow_le_rpow h1y (by linarith [add_one_le_exp y]) hr
      _ = _ := by rw [← exp_mul]; ring_nf
  have a2 : r * y ≤ -(z ^ 2 / (4 * π ^ 2)) + 19 / 2 * (1 + z) := by
    have b1 : j ^ 2 / 2 * (s ^ 2 / (2 * π ^ 2)) ≤ r * (s ^ 2 / (2 * π ^ 2)) := by gcongr
    have b2 : r * (19 / 2 * (1 + z) / j ^ 2) ≤ j ^ 2 * (19 / 2 * (1 + z) / j ^ 2) := by gcongr
    have b3 : j ^ 2 / 2 * (s ^ 2 / (2 * π ^ 2)) = z ^ 2 / (4 * π ^ 2) := by
      rw [hs2]; field_simp; ring
    have b4 : j ^ 2 * (19 / 2 * (1 + z) / j ^ 2) = 19 / 2 * (1 + z) := by field_simp
    rw [hy, mul_add, mul_neg]; linarith
  have a3 : (1 + z) ^ 3 ≤ 6 * exp (1 + z) := by
    have := pow_div_factorial_le_exp (1 + z) (by linarith) 3
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this; linarith
  have a4 : 1 + z ^ 2 ≤ 2 * exp (1 + z) := by
    have := pow_div_factorial_le_exp (1 + z) (by linarith) 2
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this; nlinarith
  have a5 : -(z ^ 2 / (4 * π ^ 2)) + 19 / 2 * (1 + z) + (1 + z) + (1 + z) ≤
      23 / 2 + (23 / 2) ^ 2 * π ^ 2 := by
    have : 0 ≤ (z / (2 * π) - 23 / 2 * π) ^ 2 := sq_nonneg _
    have e : (z / (2 * π) - 23 / 2 * π) ^ 2 =
        z ^ 2 / (4 * π ^ 2) - 23 / 2 * z + (23 / 2) ^ 2 * π ^ 2 := by field_simp; ring
    rw [e] at this; linarith
  rw [hzs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc major j s ^ r * (1 + z) ^ 3 * (1 + z ^ 2)
      ≤ 4 ^ r * exp (r * y) * (6 * exp (1 + z)) * (2 * exp (1 + z)) := by gcongr
    _ = 4 ^ r * (12 * exp (r * y + (1 + z) + (1 + z))) := by
        rw [exp_add (r * y + (1 + z)), exp_add (r * y)]; ring
    _ ≤ 4 ^ r * gaussC := by
        unfold gaussC
        have : r * y + (1 + z) + (1 + z) ≤ 23 / 2 + (23 / 2) ^ 2 * π ^ 2 := by linarith
        gcongr

lemma integral_lorentz_le {j : ℝ} (hj : 0 < j) :
    ∫ s in -π..π, (1 + (j * s) ^ 2)⁻¹ ≤ π / j := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => (1 + x ^ 2)⁻¹) hj.ne',
    integral_inv_one_add_sq, smul_eq_mul, inv_mul_eq_div]
  gcongr
  linarith [arctan_lt_pi_div_two (j * π), neg_pi_div_two_lt_arctan (j * -π)]

lemma Zk_ge {j r : ℝ} (hj : 1 ≤ j) (h2 : r ≤ j ^ 2) (hr1 : 1 ≤ r) :
    4 ^ r / (2 * j) ≤ Zk r := by
  have hj0 : 0 < j := by linarith
  have hr : 0 ≤ r := by linarith
  have hc := continuous_base r hr
  have hc' : Continuous fun s => (2 + 2 * cos s) ^ r * (1 + cos s) := hc.mul (by fun_prop)
  have hpt : ∀ s ∈ Icc (-(1 / j)) (1 / j), 4 ^ r / 4 ≤ (2 + 2 * cos s) ^ r * (1 + cos s) := by
    intro s hs
    have hs1 : |s| ≤ 1 / j := abs_le.mpr hs
    have hs2 : s ^ 2 ≤ 1 / j ^ 2 := by
      rw [← sq_abs, ← one_div_pow]; gcongr
    have hj2 : 1 / j ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hcos := one_sub_sq_div_two_le_cos (x := s)
    have b1 : (4:ℝ) * (1 + -(1 / (4 * j ^ 2))) ≤ 2 + 2 * cos s := by
      have : 1 / (4 * j ^ 2) = 1 / j ^ 2 / 4 := by field_simp
      rw [this]; linarith
    have b2 : -(1:ℝ) ≤ -(1 / (4 * j ^ 2)) := by
      have : 1 / (4 * j ^ 2) = 1 / j ^ 2 / 4 := by field_simp
      rw [this]; linarith
    have b3 := one_add_mul_self_le_rpow_one_add b2 hr1
    have b4 : (1:ℝ) / 4 ≤ 1 + r * -(1 / (4 * j ^ 2)) := by
      have : r * (1 / (4 * j ^ 2)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have b5 : (4:ℝ) ^ r * (1 / 4) ≤ (2 + 2 * cos s) ^ r := by
      calc _ ≤ (4:ℝ) ^ r * (1 + -(1 / (4 * j ^ 2))) ^ r := by gcongr; linarith
        _ = (4 * (1 + -(1 / (4 * j ^ 2)))) ^ r := by rw [mul_rpow (by norm_num) (by linarith)]
        _ ≤ _ := rpow_le_rpow (by nlinarith) b1 hr
    have b6 : 1 ≤ 1 + cos s := by linarith
    calc _ = (4:ℝ) ^ r * (1 / 4) * 1 := by ring
      _ ≤ _ := mul_le_mul b5 b6 zero_le_one (rpow_nonneg (two_add_two_cos_nonneg s) _)
  have hjpi : 1 / j ≤ π := by
    have : 1 / j ≤ 1 := by rw [div_le_one hj0]; exact hj
    linarith [pi_gt_three]
  have hj' : 0 < 1 / j := by positivity
  calc 4 ^ r / (2 * j) = ∫ s in -(1 / j)..1 / j, (4:ℝ) ^ r / 4 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
    _ ≤ ∫ s in -(1 / j)..1 / j, (2 + 2 * cos s) ^ r * (1 + cos s) :=
        intervalIntegral.integral_mono_on (by linarith) (by simp) (hc'.intervalIntegrable _ _) hpt
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hjpi ?_
          (hc'.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall fun s =>
          mul_nonneg (rpow_nonneg (two_add_two_cos_nonneg s) _) (one_add_cos_nonneg s)

/-- An integrand dominated by the Gaussian majorant has normalised integral `O(1)`. -/
theorem normalized_le {j r C : ℝ} (hj : 1 ≤ j) (h1 : j ^ 2 / 2 ≤ r) (h2 : r ≤ j ^ 2) (hr1 : 1 ≤ r)
    {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ s, |s| ≤ π → |f s| ≤ C * (major j s ^ r * (1 + j * |s|) ^ 3)) :
    |(Zk r)⁻¹ * ∫ s in -π..π, f s| ≤ 2 * π * gaussC * C := by
  have hj0 : 0 < j := by linarith
  have hZ := Zk_ge hj h2 hr1
  have h4 : (0:ℝ) < 4 ^ r := by positivity
  have hZ0 : 0 < Zk r := lt_of_lt_of_le (by positivity) hZ
  have hG := gaussC_pos
  have hb : |∫ s in -π..π, f s| ≤ C * (4 ^ r * gaussC) * (π / j) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ s in -π..π, f s‖ ≤ ∫ s in -π..π, C * (4 ^ r * gaussC) * (1 + (j * s) ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos]) ?_ ?_
          · refine Filter.Eventually.of_forall fun s hs => ?_
            have hs' : |s| ≤ π := abs_le.mpr ⟨hs.1.le, hs.2⟩
            refine (hf s hs').trans ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (major_rpow_le hj hs' h1 h2) hC
          · refine Continuous.intervalIntegrable ?_ _ _
            exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun s => by positivity)
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_lorentz_le hj0) (by positivity)
  rw [abs_mul, abs_inv, abs_of_pos hZ0, inv_mul_le_iff₀ hZ0]
  calc _ ≤ _ := hb
    _ = 4 ^ r / (2 * j) * (2 * π * gaussC * C) := by field_simp
    _ ≤ _ := by gcongr

end FixedWidths
