module

public import FixedWidths.Third

@[expose] public section

/-!
# The trilinear estimate, continued
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

lemma abs_int_mono {g b : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hg : Continuous g) (hb : Continuous b)
    (h : ∀ s ∈ Icc c d, |g s| ≤ b s) : |∫ s in c..d, g s| ≤ ∫ s in c..d, b s :=
  (intervalIntegral.abs_integral_le_integral_abs hcd).trans
    (intervalIntegral.integral_mono_on hcd (hg.abs.intervalIntegrable _ _) (hb.intervalIntegrable _ _) h)

/-- Data of the trilinear estimate. -/
structure Tri (M p e Q : ℝ) (U k f : Jet) : Prop where
  toNearQ : NearQ e Q k
  toMass : Mass Q U
  hp : Q ^ 2 = 2 * p + 3
  kU : ∀ t, k.rho t ≤ U.rho t
  gM : ∀ t, |f.G t| ≤ M
  g1M : ∀ t, |f.G1 t| ≤ Q * M
  rM : ∀ t, |f.rho t| ≤ Q ^ 2 * M * U.rho t

variable {M p e Q : ℝ} {U k f : Jet} (T : Tri M p e Q U k f)
include T

lemma Tri.p2 : 2 ≤ p := by have := T.toNearQ.hQ7; have := T.hp; linarith
lemma Tri.Qp : 0 < Q := T.toNearQ.Q0
lemma Tri.M0 : 0 ≤ M := (abs_nonneg _).trans (T.gM 0)

lemma Tri.mas_le (θ s : ℝ) : f.mas θ s ≤ Q * M * (4 * |Q * s| + 40) := by
  have hQ := T.Qp
  have hM := T.M0
  have key : ∀ a b, a ≤ b → ∫ r in a..b, |f.rho r| ≤ Q ^ 2 * M * (4 * (b - a) + 40 / Q) := fun a b hab => by
    calc ∫ r in a..b, |f.rho r| ≤ ∫ r in a..b, Q ^ 2 * M * U.rho r :=
          intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => T.rM t
      _ = Q ^ 2 * M * ∫ r in a..b, U.rho r := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by have := T.toMass.mass_le hab; gcongr
  have e : Q * M * (4 * |Q * s| + 40) = Q ^ 2 * M * (4 * |s| + 40 / Q) := by
    rw [abs_mul, abs_of_pos hQ]; field_simp
  rw [e, mas]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _), abs_of_nonneg h]
    simpa using key (θ + π) (θ + π + s) (by linarith)
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _), abs_of_nonpos h]
    refine (key (θ + π + s) (θ + π) (by linarith)).trans (le_of_eq (by ring))

lemma Tri.siz_le (θ s : ℝ) : siz Q f θ s ≤ 42 * M * (1 + |Q * s|) := by
  have hQ := T.Qp
  have h1 : |f.G1 θ| / Q ≤ M := by rw [div_le_iff₀ hQ, mul_comm]; exact T.g1M θ
  have h2 : f.mas θ s / Q ≤ M * (4 * |Q * s| + 40) := by
    rw [div_le_iff₀ hQ]; exact (T.mas_le θ s).trans (le_of_eq (by ring))
  have := T.gM θ
  unfold siz
  nlinarith [mul_nonneg T.M0 (abs_nonneg (Q * s))]

lemma Tri.pair_le (θ s : ℝ) : |k.B θ (θ + π + s) * f.B θ (θ + π + s) + k.S θ (θ + π + s) * f.S θ (θ + π + s)| ≤
    2700 * M * (1 + |Q * s|) ^ 3 := by
  have hQ := T.Qp
  have hM := T.M0
  have e1 := T.toNearQ.e1
  have e0 := T.toNearQ.e0
  have x1 : 1 / Q ≤ 1 := (div_le_one hQ).mpr T.toNearQ.hQ
  have lk : ∀ t, |k.f0 t| ≤ 2 := fun t => abs_le.mpr ⟨by linarith [T.toNearQ.lo t], by linarith [T.toNearQ.hi t]⟩
  have kf : ∀ t, |k.f1 t| ≤ 5 / Q := fun t => (T.toNearQ.f1_le t).trans (le_of_eq (by ring))
  set z := |Q * s| with hz
  have z0 : 0 ≤ z := abs_nonneg _
  have b1 : |f.B θ (θ + π + s)| ≤ 42 * M * (1 + z) ^ 2 := by
    refine (f.abs_B_siz θ s hQ).trans ?_
    calc (1 + z) * siz Q f θ s ≤ (1 + z) * (42 * M * (1 + z)) := by have := T.siz_le θ s; gcongr
      _ = _ := by ring
  have b2 : |f.S θ (θ + π + s)| ≤ Q * (42 * M * (1 + z) ^ 2) := by
    refine (f.abs_S_siz θ s T.toNearQ.hQ).trans ?_
    calc Q * (1 + z) * siz Q f θ s ≤ Q * (1 + z) * (42 * M * (1 + z)) := by have := T.siz_le θ s; gcongr
      _ = _ := by ring
  have hs : |s| = z / Q := by rw [hz, abs_mul, abs_of_pos hQ]; field_simp
  have mk : k.mas θ s ≤ (4 * z + 40) / Q := by
    have key : ∀ a b, a ≤ b → ∫ r in a..b, |k.rho r| ≤ 4 * (b - a) + 40 / Q := fun a b hab => by
      calc ∫ r in a..b, |k.rho r| ≤ ∫ r in a..b, U.rho r :=
            intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => by
                rw [abs_of_nonneg (T.toNearQ.toNear.nn t)]; exact T.kU t
        _ ≤ _ := T.toMass.mass_le hab
    have e : (4 * z + 40) / Q = 4 * |s| + 40 / Q := by rw [hs]; ring
    rw [e, mas]
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _), abs_of_nonneg h]
      simpa using key (θ + π) (θ + π + s) (by linarith)
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _), abs_of_nonpos h]
      refine (key (θ + π + s) (θ + π) (by linarith)).trans (le_of_eq (by ring))
  have G0 : |k.G θ| ≤ 4 := (abs_add_le _ _).trans (by linarith [lk θ, lk (θ + π)])
  have G1 : |k.G1 θ| ≤ 10 / Q := (abs_add_le _ _).trans ((add_le_add (kf θ) (kf (θ + π))).trans (le_of_eq (by ring)))
  have b3 : |k.B θ (θ + π + s)| ≤ 14 := by
    have h1 := lk (θ + π + s); have h2 := lk θ; have h3 := kf θ
    have h4 : 5 / Q ≤ 5 := by rw [div_eq_mul_one_div]; linarith
    unfold B
    refine (abs_sub _ _).trans ?_
    have h5 := abs_sub (k.f0 (θ + π + s)) (k.f0 θ * cos (θ + π + s - θ))
    have h6 : |k.f0 θ * cos (θ + π + s - θ)| ≤ 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h2
    have h7 : |k.f1 θ * sin (θ + π + s - θ)| ≤ 5 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (h3.trans h4)
    linarith
  have b4 : |k.S θ (θ + π + s)| ≤ 50 * (1 + z) / Q := by
    refine (k.abs_S_le θ s).trans ?_
    calc |s| * |k.G θ| + |k.G1 θ| + k.mas θ s ≤ z / Q * 4 + 10 / Q + (4 * z + 40) / Q := by
          rw [hs]; gcongr
      _ = (8 * z + 50) / Q := by ring
      _ ≤ _ := by gcongr; linarith
  have y1 : (1 + z) ^ 2 ≤ (1 + z) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ |k.B θ (θ + π + s)| * |f.B θ (θ + π + s)| + |k.S θ (θ + π + s)| * |f.S θ (θ + π + s)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 14 * (42 * M * (1 + z) ^ 2) + 50 * (1 + z) / Q * (Q * (42 * M * (1 + z) ^ 2)) := by gcongr
    _ = 588 * M * (1 + z) ^ 2 + 2100 * M * (1 + z) ^ 3 := by field_simp; ring
    _ ≤ 588 * M * (1 + z) ^ 3 + 2100 * M * (1 + z) ^ 3 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hM (by positivity : 0 ≤ (1 + z) ^ 3)]

omit T in
lemma one_le_six {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : n ≤ 6) : (1 + z) ^ n ≤ (1 + z) ^ 6 :=
  pow_le_pow_right₀ (by linarith) hn

/-- Bound for the first variation in terms of the averaged size. -/
lemma Tri.abs_DV_le (v : Jet) (θ : ℝ) : |DV p k v θ| ≤ gK * 4 ^ p * (winC / Q * Pv Q v θ) := by
  have hQ := T.Qp
  have p2 := T.p2
  have hpi : -π ≤ π := by linarith [pi_pos]
  have cR := k.cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  unfold DV
  rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, v.B_per]) θ]
  refine (abs_int_mono (b := fun s => gK * 4 ^ p * (lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s)) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h2 := v.abs_B_siz θ s hQ
    have h3 := T.toNearQ.toNear.nn (θ + π + s)
    have h4 := T.kU (θ + π + s)
    have h5 := v.siz_nonneg θ s hQ
    have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
    have h7 := one_le_six (abs_nonneg (Q * s)) (n := 1) (by norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg h6, abs_of_nonneg h3]
    have h8 := T.toMass.nn (θ + π + s)
    calc _ ≤ k.R θ (θ + π + s) ^ p * (U.rho (θ + π + s) * ((1 + |Q * s|) ^ 6 * siz Q v θ s)) := by
          rw [pow_one] at h7
          gcongr
          exact h2.trans (by gcongr)
      _ = (k.R θ (θ + π + s) ^ p * (1 + |Q * s|) ^ 6) * (U.rho (θ + π + s) * siz Q v θ s) := by ring
      _ ≤ (gK * 4 ^ p * lor Q s ^ 2) * (U.rho (θ + π + s) * siz Q v θ s) := by gcongr
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have := gK_pos
    have := T.toMass.core v θ
    gcongr

/-- Uniform bound for the first variation in the direction `f`. -/
lemma Tri.abs_DV_f_le (θ : ℝ) : |DV p k f θ| ≤ 42 * M * (gK * 4 ^ p) * (winC / Q) := by
  have hQ := T.Qp
  have p2 := T.p2
  have hM := T.M0
  have hpi : -π ≤ π := by linarith [pi_pos]
  have cR := k.cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  unfold DV
  rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, f.B_per]) θ]
  refine (abs_int_mono (b := fun s => 42 * M * (gK * 4 ^ p) * (lor Q s * U.rho (θ + π + s))) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h2 := f.abs_B_siz θ s hQ
    have h2' := T.siz_le θ s
    have h3 := T.toNearQ.toNear.nn (θ + π + s)
    have h4 := T.kU (θ + π + s)
    have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
    have h7 := one_le_six (abs_nonneg (Q * s)) (n := 2) (by norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg h6, abs_of_nonneg h3]
    have h8 := T.toMass.nn (θ + π + s)
    have h9 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
    have h10 := gK_pos
    calc _ ≤ k.R θ (θ + π + s) ^ p * (U.rho (θ + π + s) * (42 * M * (1 + |Q * s|) ^ 6)) := by
          gcongr
          calc _ ≤ (1 + |Q * s|) * (42 * M * (1 + |Q * s|)) := h2.trans (by gcongr)
            _ = 42 * M * (1 + |Q * s|) ^ 2 := by ring
            _ ≤ _ := by gcongr
      _ = 42 * M * (k.R θ (θ + π + s) ^ p * (1 + |Q * s|) ^ 6) * U.rho (θ + π + s) := by ring
      _ ≤ 42 * M * (gK * 4 ^ p * lor Q s ^ 2) * U.rho (θ + π + s) := by gcongr
      _ ≤ 42 * M * (gK * 4 ^ p * lor Q s) * U.rho (θ + π + s) := by gcongr
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have := gK_pos
    have := T.toMass.win (a := θ + π) (r := 0) hpi
    simp only [sub_zero] at this
    gcongr

/-- Bound for the second variation. -/
lemma Tri.abs_D2V_le (v : Jet) (θ : ℝ) :
    |D2V p k f v θ| ≤ 2701 * (Q ^ 2 * M) * (gK * 4 ^ p) * (winC / Q * Pv Q v θ) := by
  have hQ := T.Qp
  have p2 := T.p2
  have hM := T.M0
  have hpi : -π ≤ π := by linarith [pi_pos]
  have cR := k.cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  have cR1 := k.cont_Rp (p := p - 1) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  unfold D2V
  rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, f.rho_per, k.B_per, k.S_per, f.B_per, f.S_per, v.B_per]) θ]
  refine (abs_int_mono (b := fun s => 2701 * (Q ^ 2 * M) * (gK * 4 ^ p) *
      (lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s)) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h1' := T.toNearQ.weight (a := p - 1) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h2 := v.abs_B_siz θ s hQ
    have h2' := T.pair_le θ s
    have h3 := T.toNearQ.toNear.nn (θ + π + s)
    have h4 := T.kU (θ + π + s)
    have h4' := T.rM (θ + π + s)
    have h5 := v.siz_nonneg θ s hQ
    have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
    have h6' := rpow_nonneg (k.R_nonneg θ (θ + π + s)) (p - 1)
    have h8 := T.toMass.nn (θ + π + s)
    have h10 := gK_pos
    set z := |Q * s| with hz
    have z0 : 0 ≤ z := abs_nonneg _
    have q1 := one_le_six z0 (n := 4) (by norm_num)
    have q2 := one_le_six z0 (n := 1) (by norm_num)
    rw [pow_one] at q2
    have h11 : (4:ℝ) ^ (p - 1) ≤ 4 ^ p := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have t1 : |p * k.R θ (θ + π + s) ^ (p - 1) * (2 * (k.B θ (θ + π + s) * f.B θ (θ + π + s) +
        k.S θ (θ + π + s) * f.S θ (θ + π + s))) * (k.rho (θ + π + s) * v.B θ (θ + π + s))| ≤
        2700 * (Q ^ 2 * M) * (gK * 4 ^ p) * (lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg h6', abs_of_nonneg h3,
        abs_of_nonneg (by linarith : 0 ≤ p)]
      calc _ ≤ p * k.R θ (θ + π + s) ^ (p - 1) * (2 * (2700 * M * (1 + z) ^ 3)) *
            (U.rho (θ + π + s) * ((1 + z) * siz Q v θ s)) := by gcongr
        _ = 2700 * (2 * p * M) * (k.R θ (θ + π + s) ^ (p - 1) * (1 + z) ^ 4) *
            (U.rho (θ + π + s) * siz Q v θ s) := by ring
        _ ≤ 2700 * (Q ^ 2 * M) * (k.R θ (θ + π + s) ^ (p - 1) * (1 + z) ^ 6) *
            (U.rho (θ + π + s) * siz Q v θ s) := by
              have : 2 * p ≤ Q ^ 2 := by linarith [T.hp]
              gcongr
        _ ≤ 2700 * (Q ^ 2 * M) * (gK * 4 ^ (p - 1) * lor Q s ^ 2) *
            (U.rho (θ + π + s) * siz Q v θ s) := by gcongr
        _ ≤ 2700 * (Q ^ 2 * M) * (gK * 4 ^ p * lor Q s ^ 2) *
            (U.rho (θ + π + s) * siz Q v θ s) := by gcongr
        _ = _ := by ring
    have t2 : |k.R θ (θ + π + s) ^ p * (f.rho (θ + π + s) * v.B θ (θ + π + s))| ≤
        1 * (Q ^ 2 * M) * (gK * 4 ^ p) * (lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h6]
      calc _ ≤ k.R θ (θ + π + s) ^ p * (Q ^ 2 * M * U.rho (θ + π + s) * ((1 + z) * siz Q v θ s)) := by gcongr
        _ ≤ k.R θ (θ + π + s) ^ p * (Q ^ 2 * M * U.rho (θ + π + s) * ((1 + z) ^ 6 * siz Q v θ s)) := by gcongr
        _ = (Q ^ 2 * M) * (k.R θ (θ + π + s) ^ p * (1 + z) ^ 6) * (U.rho (θ + π + s) * siz Q v θ s) := by ring
        _ ≤ (Q ^ 2 * M) * (gK * 4 ^ p * lor Q s ^ 2) * (U.rho (θ + π + s) * siz Q v θ s) := by gcongr
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))
  · rw [intervalIntegral.integral_const_mul]
    have := gK_pos
    have := T.toMass.core v θ
    gcongr

omit T in
/-- The constant of the trilinear estimate. -/
noncomputable def cE : ℝ := gK * winC * (42 + 2702 * (40 + winC))
omit T in
lemma cE_pos : 0 < cE := by have := gK_pos; have := winC_pos; unfold cE; positivity

/-- The trilinear estimate. -/
theorem Tri.trilinear (v w : Jet) (hw : ∀ t, |w.f0 t| ≤ e) :
    |∫ θ in (0:ℝ)..2 * π, w.f0 θ * D2F p k f v θ| ≤ cE * (e * Q ^ 2) * (4 ^ p / Q) * M * NY Q v := by
  have hQ := T.Qp
  have p2 := T.p2
  have hM := T.M0
  have e0 := T.toNearQ.e0
  have gp := gK_pos
  have wp := winC_pos
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  set K := gK * 4 ^ p * (winC / Q) with hK
  have K0 : 0 < K := by positivity
  have c1 := k.cont_DV f p2 (f := fun θ : ℝ => θ) continuous_id
  have c2 := k.cont_DV v p2 (f := fun θ : ℝ => θ) continuous_id
  have c3 := k.cont_D2V v f p2 (f := fun θ : ℝ => θ) continuous_id
  have cD : Continuous fun θ => D2F p k v f θ := by unfold D2F; fun_prop
  simp only [fun θ => k.D2F_symm f v θ p2]
  refine (abs_int_mono (b := fun θ => e * K * (42 * M * |v.rho θ| + 2702 * (Q ^ 2 * M) * (U.rho θ * Pv Q v θ))) h2
    (by fun_prop) (by fun_prop) fun θ _ => ?_).trans ?_
  · have a1 := T.abs_DV_f_le θ
    have a2 := T.abs_DV_le v θ
    have a3 := T.abs_D2V_le v θ
    have a4 := T.toNearQ.toNear.nn θ
    have a5 := T.kU θ
    have a6 := T.rM θ
    have a7 := T.toMass.nn θ
    have a8 := v.Pv_nonneg θ hQ
    rw [abs_mul]
    have b : |D2F p k v f θ| ≤ K * (42 * M * |v.rho θ| + 2702 * (Q ^ 2 * M) * (U.rho θ * Pv Q v θ)) := by
      unfold D2F
      refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a4]
      calc _ ≤ 42 * M * (gK * 4 ^ p) * (winC / Q) * |v.rho θ| +
            (Q ^ 2 * M * U.rho θ * (gK * 4 ^ p * (winC / Q * Pv Q v θ)) +
              U.rho θ * (2701 * (Q ^ 2 * M) * (gK * 4 ^ p) * (winC / Q * Pv Q v θ))) := by gcongr
        _ = _ := by rw [hK]; ring
    calc _ ≤ e * (K * (42 * M * |v.rho θ| + 2702 * (Q ^ 2 * M) * (U.rho θ * Pv Q v θ))) := by
          have := hw θ; gcongr
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h3 := T.toMass.int_Pv v
    have g0n : 0 ≤ ∫ t in (0:ℝ)..2 * π, |v.G t| := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
    have g1n : 0 ≤ ∫ t in (0:ℝ)..2 * π, |v.G1 t| := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
    have h4 : ∫ t in (0:ℝ)..2 * π, |v.rho t| ≤ Q ^ 2 * NY Q v := by
      have : Q ^ 2 * NY Q v = Q ^ 2 * (∫ t in (0:ℝ)..2 * π, |v.G t|) + Q * (∫ t in (0:ℝ)..2 * π, |v.G1 t|) +
          ∫ t in (0:ℝ)..2 * π, |v.rho t| := by unfold NY; field_simp
      rw [this]
      have : 0 ≤ Q ^ 2 * (∫ t in (0:ℝ)..2 * π, |v.G t|) + Q * (∫ t in (0:ℝ)..2 * π, |v.G1 t|) := by positivity
      linarith
    calc _ ≤ e * K * (42 * M * (Q ^ 2 * NY Q v) + 2702 * (Q ^ 2 * M) * ((40 + winC) * NY Q v)) := by gcongr
      _ = _ := by rw [hK, cE]; ring

end Jet
end FixedWidths
