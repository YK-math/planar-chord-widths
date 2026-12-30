module

public import FixedWidths.Inverse

@[expose] public section

/-!
# Exponents near a resonant exponent

`NearRes j q` asks that `7 ≤ q ≤ 2 j²` and `|Φ_j(q)| ≤ j / 4`. Every even resonant exponent has this
property. The lower bounds for the other even multipliers keep the constants of the resonant case.
-/

open Real

namespace FixedWidths

/-- The exponent `q` is near the resonant exponent of degree `j`. -/
def NearRes (j : ℕ) (q : ℝ) : Prop := 7 ≤ q ∧ q ≤ 2 * (j:ℝ) ^ 2 ∧ |Phi q j| ≤ j / 4

lemma IsResonant.near {j : ℕ} {q : ℝ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) : NearRes j q :=
  ⟨seven_le hj h2 h, by linarith [resonant_le hj h], by rw [h.2, abs_zero]; positivity⟩

namespace NearRes
variable {j : ℕ} {q : ℝ}

lemma two_lt (h : NearRes j q) : 2 < q := by linarith [h.1]
lemma le (h : NearRes j q) : q ≤ 2 * (j:ℝ) ^ 2 := h.2.1

lemma two_mul_lt (hj : Even j) (h2 : 2 ≤ j) (h : NearRes j q) : 2 * (j:ℝ) < q - 1 := by
  rcases eq_or_ne j 2 with rfl | hne
  · push_cast; linarith [h.1]
  · have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have h4' : (4:ℝ) ≤ j := by exact_mod_cast h4
    have h1 := T_lt h.two_lt (by omega : j ≠ 0)
    have h3 := (abs_le.1 h.2.2).1
    unfold Phi at h3
    nlinarith

lemma ge (hj : Even j) (h2 : 2 ≤ j) (h : NearRes j q) : 5 / 4 * (j:ℝ) ^ 2 ≤ q := by
  rcases eq_or_ne j 2 with rfl | hne
  · push_cast; linarith [h.1]
  · have h4 : 4 ≤ j := by obtain ⟨n, rfl⟩ := hj.two_dvd; omega
    have hj4 : (4:ℝ) ≤ j := by exact_mod_cast h4
    have h1 := h.two_mul_lt hj h2
    have h4 := ratioProd_le_half (by omega) h1 (by linarith [h.le])
    have h5 := T_eq (q := q) j
    rw [hj.neg_one_pow, one_mul] at h5
    have h6 := (abs_le.1 h.2.2).1
    have h7 := T_zero_pos h.two_lt
    have h8 := half_le_T_zero h.two_lt
    unfold Phi at h6
    nlinarith

lemma sq_lt (hj : Even j) (h2 : 2 ≤ j) (h : NearRes j q) : (j:ℝ) ^ 2 < q := by
  have := h.ge hj h2
  have : (2:ℝ) ≤ j := by exact_mod_cast h2
  nlinarith

/-- The spectral gap, with the constant of the resonant case. -/
lemma abs_ge {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) q) {n : ℕ} (hn : n ≠ h) :
    |(2 * (n:ℝ)) ^ 2 - (2 * h) ^ 2| ≤ 2 * |Phi q (2 * n)| := by
  have hq := hr.two_lt
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨p1, p2⟩ := abs_le.1 hr.2.2
  have s := hr.two_mul_lt (even_two_mul h) (by omega)
  push_cast at p1 p2 s
  -- below the half of `q` the gaps are twice as large
  have full : ∀ l : ℕ, Even l → 2 * (l:ℝ) ≤ q - 1 → 4 * ((l:ℝ) + 1) ≤ Phi q l - Phi q (l + 2) := fun l hl hlq => by
    have h0 : (0:ℝ) ≤ l := l.cast_nonneg
    have hd : 0 < q + 1 + 2 * (l:ℝ) := by linarith
    have := div_nonneg (step_nonneg hq hl hlq) hd.le
    rw [Phi_gap hq l]; nlinarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have key : ∀ d : ℕ, n + d ≤ h → (2 * ((n:ℝ) + d)) ^ 2 - (2 * n) ^ 2 ≤ Phi q (2 * n) - Phi q (2 * (n + d)) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd' : (n:ℝ) + d + 1 ≤ h := by exact_mod_cast hd
        have a := ih (by omega)
        have b := full (2 * (n + d)) (even_two_mul _) (by push_cast; linarith)
        rw [show 2 * (n + (d + 1)) = 2 * (n + d) + 2 by ring]
        push_cast at *; nlinarith
    have a := key (h - n) (by omega)
    rw [show n + (h - n) = h by omega, Nat.cast_sub hlt.le, add_sub_cancel] at a
    have hn' : (n:ℝ) + 1 ≤ h := by exact_mod_cast hlt
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    have := le_abs_self (Phi q (2 * n))
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, n = h + 1 + d := ⟨n - (h + 1), by omega⟩
    have a := full (2 * h) (even_two_mul _) (by push_cast; linarith)
    have b := Phi_sub_ge hq (h + 1) d
    rw [show 2 * h + 2 = 2 * (h + 1) by ring] at a
    push_cast at *
    have d0 : (0:ℝ) ≤ d := d.cast_nonneg
    rw [abs_of_nonneg (by nlinarith)]
    have := neg_le_abs (Phi q (2 * (h + 1 + d)))
    nlinarith

lemma even_ge {l : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hl : Even l) (h : NearRes j q) (hne : l ≠ j) :
    |(l:ℝ) - j| * (l + j) ≤ 2 * |Phi q l| := by
  obtain ⟨m, rfl⟩ := hj.two_dvd; obtain ⟨n, rfl⟩ := hl.two_dvd
  have := abs_ge (by omega) h (n := n) (by omega)
  push_cast
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * n + 2 * m), ← abs_mul]
  convert this using 2; ring

lemma ne_zero {l : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hl : Even l) (hne : l ≠ j) (h : NearRes j q) :
    Phi q l ≠ 0 := by
  have a := h.even_ge hj h2 hl hne
  have : 0 < |(l:ℝ) - j| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have : 0 < |Phi q l| := by
    have : 0 < |(l:ℝ) - j| * (l + j) := by positivity
    linarith
  exact abs_pos.1 this

end NearRes

end FixedWidths
