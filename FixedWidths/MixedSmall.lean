module

public import FixedWidths.MixedNear
public import FixedWidths.NearSmall

@[expose] public section

/-!
# The mixed coefficient for a small multiplier, at every even degree
-/

open Real

namespace FixedWidths
variable {q : ℝ}

/-- A small multiplier of an even degree bounds the exponent. -/
theorem nearRes_of_le {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hq : 7 ≤ q)
    (h : |Phi q j| ≤ j / 1000) : NearRes j q := by
  have j0 : (0:ℝ) ≤ j := j.cast_nonneg
  rcases eq_or_ne j 2 with rfl | hne
  · refine ⟨hq, ?_, by linarith⟩
    have h1 := (abs_le.1 h).2
    rw [Phi_two (by linarith), div_le_iff₀ (by linarith)] at h1
    push_cast at *
    nlinarith
  · exact nearRes_of_small hj (by obtain ⟨n, rfl⟩ := hj.two_dvd; omega) hq (by linarith)

/-- The mixed coefficient is at most `-j⁴ / 4` when the multiplier is small. -/
theorem mixed_two_le_of_small {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hq : 7 ≤ q)
    (h : |Phi q j| ≤ j / 1000) : mixed q (2 * j) (-j) ≤ -((j:ℝ) ^ 4 / 4) := by
  have hn := nearRes_of_le hj h2 hq h
  have hj2 : (2:ℝ) ≤ j := by exact_mod_cast h2
  have h1 := hn.le
  have g := hn.ge hj h2
  have h3 := abs_le.1 h
  have h4 := half_le_T_zero hn.two_lt
  have h5 := (le_abs_self _).trans (abs_T_mono hn.two_lt (by omega : j ≤ 2 * j))
  set P := Phi q j with hP
  have hT : T q j = T q 0 - (q - (j:ℝ) ^ 2 - P) := by rw [hP]; unfold Phi; ring
  have hD : q - (j:ℝ) ^ 2 - P ≤ T q 0 - T q (2 * j) ∨ (j:ℝ) ^ 2 + P ≤ T q 0 - T q (2 * j) := by
    rcases abs_cases (T q j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, hT] at h5
    · left; linarith
    · right; linarith
  have h7 : (q - 1 - 4 * (j:ℝ) ^ 2) * P ≤ 4 * (j:ℝ) ^ 2 * (j / 1000) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ?_ h (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith
  rw [mixed_two hn.two_lt]
  rcases eq_or_ne j 2 with rfl | hne
  · push_cast at *
    have q8 : q - 7 ≤ 1 / 100 := by
      have h6 := h3.2
      rw [hP, Phi_two (by linarith), div_le_iff₀ (by linarith)] at h6
      nlinarith
    have hD' : 2 ≤ T q 0 - T q (2 * 2) := by rcases hD with e | e <;> linarith
    nlinarith
  · have h4' : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have j4 : (4:ℝ) ≤ j := by exact_mod_cast h4'
    have hD' : (j:ℝ) ^ 2 / 4 - j / 1000 ≤ T q 0 - T q (2 * j) := by
      rcases hD with e | e <;> nlinarith
    have hJ : 0 ≤ (j:ℝ) ^ 2 / 4 - j / 1000 := by nlinarith
    have h8 : (13 / 8 * (j:ℝ) ^ 2 - 1 / 2) * ((j:ℝ) ^ 2 / 4 - j / 1000) ≤
        ((q - 1) / 2 + j ^ 2) * (T q 0 - T q (2 * j)) :=
      mul_le_mul (by linarith) hD' hJ (by nlinarith)
    have h6 : 2 * (j:ℝ) ^ 2 * (q + 1 - 2 * j ^ 2) ≤ 2 * (j:ℝ) ^ 2 * 1 := by gcongr; linarith
    have j3 : 4 * (j:ℝ) ^ 3 ≤ (j:ℝ) ^ 4 := by rw [pow_succ (j:ℝ) 3, mul_comm]; gcongr
    have j2 : 16 * (j:ℝ) ^ 2 ≤ (j:ℝ) ^ 4 := by
      calc _ = 4 * 4 * (j:ℝ) ^ 2 := by ring
        _ ≤ (j:ℝ) * j * j ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith

end FixedWidths
