module

public import FixedWidths.CubicRem
public import FixedWidths.CubicSign
public import FixedWidths.LambdaNear

@[expose] public section

/-!
# The third order coefficient of the residual equation is `kappa`
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The contribution of the second order terms. -/
noncomputable def b3c (n : ℕ) (r : ℝ) : ℝ := 1 / (2 * (n:ℝ) ^ 6) *
  (mixed (2 * r + 3) n n * mixed (2 * r + 3) (2 * n) (-n) / Phi (2 * r + 3) (2 * n) +
    2 * (mixed (2 * r + 3) n (-n) * mixed (2 * r + 3) n 0) / (2 * r + 3))

lemma mixed_comm (q : ℝ) (p s : ℤ) : mixed q p s = mixed q s p := by
  unfold mixed; rw [add_comm s p]; ring


lemma mixed_neg_neg (q : ℝ) (p s : ℤ) : mixed q (-p) (-s) = mixed q p s := by
  unfold mixed; rw [← neg_add, Tz_neg, Tz_neg, Tz_neg]; push_cast; ring

/-- At a root the sum of all third order terms is `kappa`. -/
theorem coef_at_root {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {r : ℝ} (h : IsResonant n (2 * r + 3))
    (hD : Phi (2 * r + 3) (2 * n) ≠ 0) :
    a3c n r - b3c n r = 4 / (n:ℝ) ^ 6 * kappa (2 * r + 3) n := by
  have q7 := seven_le hn h2 h
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hT0 : T (2 * r + 3) 0 = (2 * r + 2) ^ 2 / (2 * (2 * r + 1)) := by
    simp only [T]; congr 1 <;> ring
  have hT1 : T (2 * r + 3) 1 = T (2 * r + 3) 0 - (2 * r + 2) := by
    have := T_zero_sub_one h.1; linarith
  have hTn : T (2 * r + 3) n = T (2 * r + 3) 0 + (n:ℝ) ^ 2 - (2 * r + 3) := by
    have := h.2; unfold Phi at this; linarith
  have hT2 : T (2 * r + 3) (2 * n) =
      Phi (2 * r + 3) (2 * n) - (2 * r + 3) + 4 * (n:ℝ) ^ 2 + T (2 * r + 3) 0 := by
    unfold Phi; push_cast; ring
  have z0 : Tz (2 * r + 3) 0 = T (2 * r + 3) 0 := by simp [Tz]
  have z1 : Tz (2 * r + 3) (-(n:ℤ)) = T (2 * r + 3) n := by rw [Tz_neg, Tz_natCast]
  have z2 : Tz (2 * r + 3) (2 * (n:ℤ)) = T (2 * r + 3) (2 * n) := by simp only [Tz]; congr 1
  have e1 : (n:ℤ) + n = 2 * n := by ring
  have e2 : 2 * (n:ℤ) + -n = n := by ring
  have d1 : 2 * r - 1 ≠ 0 := by have : 0 < 2 * r - 1 := by linarith
                                exact this.ne'
  have d2 : 2 * r + 3 ≠ 0 := by linarith
  have d3 : 2 * r + 2 ≠ 0 := by linarith
  have d4 : 2 * r + 1 ≠ 0 := by linarith
  have d6 : r + 1 ≠ 0 := by linarith
  have d7 : 1 + r ≠ 0 := by linarith
  have d5 : 2 * r + 3 - 4 ≠ 0 := by intro h0; apply d1; linarith
  have m1 : mixed (2 * r + 3) n n = (2 * ((r + 1) - 2 * (n:ℝ) ^ 2)) * T (2 * r + 3) n +
      ((r + 1) + (n:ℝ) ^ 2) * T (2 * r + 3) (2 * n) +
      (3 * (n:ℝ) ^ 2 - 1 - (r + 1)) * T (2 * r + 3) 1 := by
    rw [mixed, e1, z2, Tz_natCast]; push_cast; ring
  have m2 : mixed (2 * r + 3) (2 * n) (-n) = ((r + 1) - 2 * (n:ℝ) ^ 2) * T (2 * r + 3) n +
      ((r + 1) + (n:ℝ) ^ 2) * T (2 * r + 3) (2 * n) +
      ((r + 1) - 2 * (n:ℝ) ^ 2) * T (2 * r + 3) n +
      (3 * (n:ℝ) ^ 2 - 1 - (r + 1)) * T (2 * r + 3) 1 := by
    rw [mixed, e2, z2, z1, Tz_natCast]; push_cast; ring
  have m3 : mixed (2 * r + 3) n (-n) = 2 * (r + 1) * T (2 * r + 3) n +
      ((r + 1) - (n:ℝ) ^ 2) * T (2 * r + 3) 0 +
      ((n:ℝ) ^ 2 - 1 - (r + 1)) * T (2 * r + 3) 1 := by
    rw [mixed, add_neg_cancel, z0, z1, Tz_natCast]; push_cast; ring
  have m4 : mixed (2 * r + 3) n 0 = 2 * (r + 1) * T (2 * r + 3) n +
      ((r + 1) - (n:ℝ) ^ 2) * T (2 * r + 3) 0 +
      ((n:ℝ) ^ 2 - 1 - (r + 1)) * T (2 * r + 3) 1 := by
    rw [mixed, add_zero, z0, Tz_natCast]; push_cast; ring
  have hk : a3c n r - b3c n r = 4 / (n:ℝ) ^ 6 * ((v0 n r * T (2 * r + 3) 0 +
      v1 n r * T (2 * r + 3) n + v2 n r * T (2 * r + 3) (2 * n)) / (2 * r + 2) -
      mixed (2 * r + 3) n (-n) * mixed (2 * r + 3) n 0 / (4 * (2 * r + 3)) -
      mixed (2 * r + 3) n n * mixed (2 * r + 3) (2 * n) (-n) / (8 * Phi (2 * r + 3) (2 * n))) := by
    rw [a3c, b3c]; field_simp; ring
  rw [hk, m1, m2, m3, m4]
  congr 1
  simp only [kappa, kb3, kd0, kd2, kc3, kA, kB, kS, v0, v1, v2]
  rw [hT2, hTn, hT1, hT0]
  generalize Phi (2 * r + 3) (2 * n) = D at *
  push_cast
  generalize (n:ℝ) = m at *
  clear hk m1 m2 m3 m4 hT0 hT1 hTn hT2 z0 z1 z2 e1 e2 h
  rw [show 2 * r + 3 - 4 = 2 * r - 1 by ring]
  field_simp
  ring

section
variable {r : ℝ} {n h : ℕ} (H : Reg (n:ℝ) r) (hn : n = 2 * h) (hh : 1 ≤ h)
  (hr : NearRes (2 * h) (2 * r + 3))

include hn in
/-- The second order contribution at the disc. -/
theorem quad_term :
    p1 h (opB H (mode n h 0) (mode n h 0)) = 0 ∧
    p1 h (opB H (mode n h 0) (NearRes.Lam H hh hr (opB H (mode n h 0) (mode n h 0))) +
      opB H (NearRes.Lam H hh hr (opB H (mode n h 0) (mode n h 0))) (mode n h 0)) = b3c n r := by
  have hj : (n:ℝ) = 2 * h := by rw [hn]; push_cast; ring
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have cn : 2 * (h:ℤ) = n := by rw [hn]; push_cast; ring
  have a1 : ((h:ℤ) + h).natAbs = 2 * h := by omega
  have a2 : ((h:ℤ) - h).natAbs = 0 := by omega
  have e1 : opB H (mode n h 0) (mode n h 0) =
      (mixed (2 * r + 3) n n / (2 * (n:ℝ) ^ 4)) • cosY (2 * h) 0 +
      (mixed (2 * r + 3) n (-n) / (2 * (n:ℝ) ^ 4)) • cosY 0 0 := by
    rw [opB_modeY, sub_self, add_zero, sub_zero, show (h:ℤ) + h = 2 * h by ring]
    simp only [cn]
  have b1 : (2 * (h:ℤ)).natAbs = 2 * h := by omega
  have b2 : ¬ 2 * h = h := by omega
  have b3 : ¬ 0 = h := by omega
  have b4 : (2 * (2 * (h:ℤ))).natAbs = 2 * n := by omega
  have p0 : ∀ a, p1 h (cosY h a) = cos a := fun a => by
    rw [p1_cosY, if_pos (by simp)]
  constructor
  · rw [e1, map_add, map_smul, map_smul, p1_cosY, p1_cosY, b1, if_neg b2, Int.natAbs_zero,
      if_neg b3, smul_zero, smul_zero, add_zero]
  have L1 : NearRes.Lam H hh hr (cosY (2 * h) 0) =
      ((n:ℝ) ^ 2 / Phi (2 * r + 3) (2 * n)) • mode n (2 * h) 0 := by
    rw [NearRes.Lam_cosY H hh hr hj, muS, b1, if_neg b2, b4, hj]
  have L2 : NearRes.Lam H hh hr (cosY 0 0) = ((n:ℝ) ^ 2 / (2 * r + 3)) • mode n 0 0 := by
    rw [NearRes.Lam_cosY H hh hr hj, muS, Int.natAbs_zero, if_neg b3, mul_zero, Int.natAbs_zero,
      Phi_zero, hj]
  have f1 : (h:ℤ) + 2 * h = 3 * h := by ring
  have f2 : (h:ℤ) - 2 * h = -h := by ring
  have f3 : 2 * (h:ℤ) + h = 3 * h := by ring
  have f4 : 2 * (h:ℤ) - h = h := by ring
  have g1 : p1 h (cosY (3 * h) 0) = 0 := by rw [p1_cosY, if_neg (by omega)]
  have g2 : p1 h (cosY (-h) 0) = 1 := by rw [p1_cosY, if_pos (by omega), cos_zero]
  have g3 : p1 h (cosY h 0) = 1 := by rw [p0, cos_zero]
  have M1 : opB H (mode n h 0) (mode n (2 * h) 0) =
      (mixed (2 * r + 3) n (2 * n) / (2 * (n:ℝ) ^ 4)) • cosY (3 * h) 0 +
      (mixed (2 * r + 3) n (-(2 * n)) / (2 * (n:ℝ) ^ 4)) • cosY (-h) 0 := by
    rw [opB_modeY, f1, f2, cn, add_zero, sub_zero]
  have M2 : opB H (mode n (2 * h) 0) (mode n h 0) =
      (mixed (2 * r + 3) (2 * n) n / (2 * (n:ℝ) ^ 4)) • cosY (3 * h) 0 +
      (mixed (2 * r + 3) (2 * n) (-n) / (2 * (n:ℝ) ^ 4)) • cosY h 0 := by
    rw [opB_modeY, f3, f4, cn, add_zero, sub_zero]
  have M3 : opB H (mode n h 0) (mode n 0 0) =
      (mixed (2 * r + 3) n 0 / (2 * (n:ℝ) ^ 4)) • cosY h 0 +
      (mixed (2 * r + 3) n 0 / (2 * (n:ℝ) ^ 4)) • cosY h 0 := by
    rw [opB_modeY, cn, mul_zero, neg_zero, add_zero, sub_zero, add_zero, sub_zero]
  have M4 : opB H (mode n 0 0) (mode n h 0) =
      (mixed (2 * r + 3) 0 n / (2 * (n:ℝ) ^ 4)) • cosY h 0 +
      (mixed (2 * r + 3) 0 (-n) / (2 * (n:ℝ) ^ 4)) • cosY (-h) 0 := by
    rw [opB_modeY, cn, mul_zero, zero_add, zero_sub, add_zero, sub_zero]
  have c1 : mixed (2 * r + 3) n (-(2 * n)) = mixed (2 * r + 3) (2 * n) (-n) := by
    rw [mixed_comm, ← mixed_neg_neg, neg_neg]
  have c2 : mixed (2 * r + 3) 0 n = mixed (2 * r + 3) n 0 := mixed_comm _ _ _
  have c3 : mixed (2 * r + 3) 0 (-n) = mixed (2 * r + 3) n 0 := by
    rw [mixed_comm, ← mixed_neg_neg, neg_neg, neg_zero]
  have LB : NearRes.Lam H hh hr (opB H (mode n h 0) (mode n h 0)) =
      (mixed (2 * r + 3) n n / (2 * (n:ℝ) ^ 4)) •
        (((n:ℝ) ^ 2 / Phi (2 * r + 3) (2 * n)) • mode n (2 * h) 0) +
      (mixed (2 * r + 3) n (-n) / (2 * (n:ℝ) ^ 4)) •
        (((n:ℝ) ^ 2 / (2 * r + 3)) • mode n 0 0) := by
    rw [e1, map_add, map_smul, map_smul, L1, L2]
  rw [LB]
  simp only [opB_add, opB_add_left, opB_smul, opB_smul_left, M1, M2, M3, M4, map_add, map_smul,
    g1, g2, g3, c1, c2, c3, smul_eq_mul, mul_zero, mul_one, zero_add]
  rw [b3c]
  field_simp
  ring

end

end FixedWidths
