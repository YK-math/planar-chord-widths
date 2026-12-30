module
public import FixedWidths.Interp

/-!
# Improvement of the curvature bound
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet

lemma mv01 {g g' : ℝ → ℝ} {C : ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (h : ∀ x ∈ Icc (0:ℝ) 1, |g' x| ≤ C) :
    |g 1 - g 0| ≤ C :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' (fun x _ => (hd x).hasDerivWithinAt)
    fun x hx => h x ⟨hx.1, hx.2.le⟩

namespace Jet
section
variable {M p e Q : ℝ} {U k f : Jet} (T : Tri M p e Q U k f)
include T

lemma Tri.abs_DV_small (w : Jet) (θ : ℝ) {c0 : ℝ} (hc : 0 ≤ c0)
    (hw : ∀ s, |s| ≤ π → |w.B θ (θ + π + s)| ≤ c0 * (1 + |Q * s|)) :
    |DV p k w θ| ≤ c0 * (gK * 4 ^ p) * (winC / Q) := by
  have hQ := T.Qp
  have p2 := T.p2
  have hpi : -π ≤ π := by linarith [pi_pos]
  have cR := k.cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  unfold DV
  rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, w.B_per]) θ]
  refine (abs_int_mono (b := fun s => c0 * (gK * 4 ^ p) * (lor Q s * U.rho (θ + π + s))) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h2 := hw s (abs_le.mpr hs)
    have h3 := T.toNearQ.toNear.nn (θ + π + s)
    have h4 := T.kU (θ + π + s)
    have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
    have h7 := one_le_six (abs_nonneg (Q * s)) (n := 1) (by norm_num)
    rw [pow_one] at h7
    rw [abs_mul, abs_mul, abs_of_nonneg h6, abs_of_nonneg h3]
    have h8 := T.toMass.nn (θ + π + s)
    have h9 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
    have h10 := gK_pos
    calc _ ≤ k.R θ (θ + π + s) ^ p * (U.rho (θ + π + s) * (c0 * (1 + |Q * s|) ^ 6)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = c0 * (k.R θ (θ + π + s) ^ p * (1 + |Q * s|) ^ 6) * U.rho (θ + π + s) := by ring
      _ ≤ c0 * (gK * 4 ^ p * lor Q s ^ 2) * U.rho (θ + π + s) := by gcongr
      _ ≤ c0 * (gK * 4 ^ p * lor Q s) * U.rho (θ + π + s) := by gcongr
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have := gK_pos
    have := T.toMass.win (a := θ + π) (r := 0) hpi
    simp only [sub_zero] at this
    gcongr

lemma Tri.abs_D2V_small (w : Jet) (θ : ℝ) {c0 : ℝ} (hc : 0 ≤ c0)
    (hw : ∀ s, |s| ≤ π → |w.B θ (θ + π + s)| ≤ c0 * (1 + |Q * s|)) :
    |D2V p k f w θ| ≤ 2701 * (Q ^ 2 * M) * c0 * (gK * 4 ^ p) * (winC / Q) := by
  have hQ := T.Qp
  have p2 := T.p2
  have hM := T.M0
  have hpi : -π ≤ π := by linarith [pi_pos]
  have cR := k.cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  have cR1 := k.cont_Rp (p := p - 1) (f := fun _ : ℝ => θ) (g := fun s => θ + π + s) (by linarith) (by fun_prop) (by fun_prop)
  unfold D2V
  rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, f.rho_per, k.B_per, k.S_per, f.B_per, f.S_per, w.B_per]) θ]
  refine (abs_int_mono (b := fun s => 2701 * (Q ^ 2 * M) * c0 * (gK * 4 ^ p) *
      (lor Q s * U.rho (θ + π + s))) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h1' := T.toNearQ.weight (a := p - 1) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    have h2 := hw s (abs_le.mpr hs)
    have h2' := T.pair_le θ s
    have h3 := T.toNearQ.toNear.nn (θ + π + s)
    have h4 := T.kU (θ + π + s)
    have h4' := T.rM (θ + π + s)
    have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
    have h6' := rpow_nonneg (k.R_nonneg θ (θ + π + s)) (p - 1)
    have h8 := T.toMass.nn (θ + π + s)
    have h10 := gK_pos
    have h9 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
    set z := |Q * s| with hz
    have z0 : 0 ≤ z := abs_nonneg _
    have q1 := one_le_six z0 (n := 4) (by norm_num)
    have q2 := one_le_six z0 (n := 1) (by norm_num)
    rw [pow_one] at q2
    have h11 : (4:ℝ) ^ (p - 1) ≤ 4 ^ p := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have t1 : |p * k.R θ (θ + π + s) ^ (p - 1) * (2 * (k.B θ (θ + π + s) * f.B θ (θ + π + s) +
        k.S θ (θ + π + s) * f.S θ (θ + π + s))) * (k.rho (θ + π + s) * w.B θ (θ + π + s))| ≤
        2700 * (Q ^ 2 * M) * c0 * (gK * 4 ^ p) * (lor Q s * U.rho (θ + π + s)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg h6', abs_of_nonneg h3,
        abs_of_nonneg (by linarith : 0 ≤ p)]
      calc _ ≤ p * k.R θ (θ + π + s) ^ (p - 1) * (2 * (2700 * M * (1 + z) ^ 3)) *
            (U.rho (θ + π + s) * (c0 * (1 + z))) := by gcongr
        _ = 2700 * (2 * p * M) * (k.R θ (θ + π + s) ^ (p - 1) * (1 + z) ^ 4) *
            (U.rho (θ + π + s) * c0) := by ring
        _ ≤ 2700 * (Q ^ 2 * M) * (k.R θ (θ + π + s) ^ (p - 1) * (1 + z) ^ 6) *
            (U.rho (θ + π + s) * c0) := by
              have : 2 * p ≤ Q ^ 2 := by linarith [T.hp]
              gcongr
        _ ≤ 2700 * (Q ^ 2 * M) * (gK * 4 ^ (p - 1) * lor Q s ^ 2) * (U.rho (θ + π + s) * c0) := by gcongr
        _ ≤ 2700 * (Q ^ 2 * M) * (gK * 4 ^ p * lor Q s) * (U.rho (θ + π + s) * c0) := by gcongr
        _ = _ := by ring
    have t2 : |k.R θ (θ + π + s) ^ p * (f.rho (θ + π + s) * w.B θ (θ + π + s))| ≤
        1 * (Q ^ 2 * M) * c0 * (gK * 4 ^ p) * (lor Q s * U.rho (θ + π + s)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h6]
      calc _ ≤ k.R θ (θ + π + s) ^ p * (Q ^ 2 * M * U.rho (θ + π + s) * (c0 * (1 + z))) := by gcongr
        _ ≤ k.R θ (θ + π + s) ^ p * (Q ^ 2 * M * U.rho (θ + π + s) * (c0 * (1 + z) ^ 6)) := by gcongr
        _ = (Q ^ 2 * M) * (k.R θ (θ + π + s) ^ p * (1 + z) ^ 6) * (U.rho (θ + π + s) * c0) := by ring
        _ ≤ (Q ^ 2 * M) * (gK * 4 ^ p * lor Q s ^ 2) * (U.rho (θ + π + s) * c0) := by gcongr
        _ ≤ (Q ^ 2 * M) * (gK * 4 ^ p * lor Q s) * (U.rho (θ + π + s) * c0) := by gcongr
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))
  · rw [intervalIntegral.integral_const_mul]
    have := gK_pos
    have := T.toMass.win (a := θ + π) (r := 0) hpi
    simp only [sub_zero] at this
    gcongr
end
variable {p : ℝ}

lemma B_shift (w : Jet) (θ s : ℝ) : w.B θ (θ + π + s) = w.f0 (θ + π + s) + w.f0 θ * cos s + w.f1 θ * sin s := by
  have e : θ + π + s - θ = s + π := by ring
  simp only [B, e, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- The even part under the linearisation at the disc. -/
lemma DV_even_le (hp : 2 ≤ p) (u : Jet) {g : ℝ} (hg : ∀ t, |u.G t| ≤ g) (θ : ℝ) :
    |DV p (const 1) u θ + DV p (const 1) u (θ + π)| ≤ 2 * g * (Zk p / (2 * p + 2) * T (2 * p + 3) 0) := by
  have cw := cont_w hp
  have hpi : -π ≤ π := by linarith [pi_pos]
  have g0 : 0 ≤ g := (abs_nonneg _).trans (hg 0)
  have wn : ∀ s, 0 ≤ (2 + 2 * cos s) ^ p := fun s => rpow_nonneg (two_add_two_cos_nonneg s) _
  have c1 : Continuous fun s => (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) := by fun_prop
  have c2 : Continuous fun s => (2 + 2 * cos s) ^ p * (u.f0 (θ + π + π + s) + u.f0 (θ + π) * cos s) := by fun_prop
  rw [DV_one hp, DV_one hp, ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    ← int_w hp, ← intervalIntegral.integral_const_mul]
  refine abs_int_mono hpi (by fun_prop) (by fun_prop) fun s _ => ?_
  have e : (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) +
      (2 + 2 * cos s) ^ p * (u.f0 (θ + π + π + s) + u.f0 (θ + π) * cos s) =
      (2 + 2 * cos s) ^ p * (u.G (θ + π + s) + u.G θ * cos s) := by
    rw [G, G, show θ + π + π + s = θ + π + s + π by ring]; ring
  rw [e, abs_mul, abs_of_nonneg (wn s), mul_comm (2 * g)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (wn s)
  rw [abs_mul]
  have := (mul_le_of_le_one_right (abs_nonneg (u.G θ)) (abs_cos_le_one s)).trans (hg θ)
  linarith [hg (θ + π + s)]

/-- `t ↦ φ (y - t)`. -/
def refl (φ : Jet) (y : ℝ) : Jet where
  f0 t := φ.f0 (y - t)
  f1 t := -φ.f1 (y - t)
  f2 t := φ.f2 (y - t)
  d1 t := (φ.d1 (y - t)).comp_const_sub y t
  d2 t := ((φ.d2 (y - t)).comp_const_sub y t).fun_neg.congr_deriv (neg_neg _)
  c2 := by fun_prop
  per t := by rw [← φ.per]; congr 1; ring

/-- Integration by parts for `ρ`. -/
lemma rho_ibp (a b : Jet) : ∫ t in (0:ℝ)..2 * π, a.f0 t * b.rho t = ∫ t in (0:ℝ)..2 * π, b.f0 t * a.rho t := by
  have h := integral_deriv_per (G := fun t => a.f0 t * b.f1 t - a.f1 t * b.f0 t)
    (G' := fun t => a.f0 t * b.rho t - b.f0 t * a.rho t) (fun t =>
      (((a.d1 t).fun_mul (b.d2 t)).fun_sub ((a.d2 t).fun_mul (b.d1 t))).congr_deriv (by unfold rho; ring))
    (by fun_prop) (by
      have h1 := a.per 0; have h2 := b.per 0; have h3 := a.per1 0; have h4 := b.per1 0
      rw [zero_add] at h1 h2 h3 h4
      simp only [h1, h2, h3, h4])
  have c1 : Continuous fun t => a.f0 t * b.rho t := by fun_prop
  have c2 : Continuous fun t => b.f0 t * a.rho t := by fun_prop
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at h
  linarith

end Jet

namespace Pair
variable {p e Q R : ℝ} {h0 h1 : ℝ → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ} (Y : Pair p e Q R h0 h1 φ ν)
  {M : ℝ} (Z : Y.Size M) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)

/-- The small slope. -/
noncomputable def c0 (e Q : ℝ) : ℝ := 2 * e + 5 * √e / Q

include Y in
lemma c0_nonneg : 0 ≤ c0 e Q := by have := Y.e0; have := Y.Qp; unfold c0; positivity

include Y in
lemma sig_le : √e * Q ≤ 1 := by
  have hQ := Y.Qp
  have := sqrt_le_sqrt Y.he
  rw [sqrt_sq (by positivity)] at this
  rwa [le_div_iff₀ hQ] at this

include Y in
lemma c0_le : Q ^ 2 * c0 e Q ≤ 7 * (√e * Q) := by
  have hQ := Y.Qp
  have h1 := Y.sig_le
  have h2 : 0 ≤ √e * Q := by positivity
  have h3 : Q ^ 2 * c0 e Q = 2 * (√e * Q) ^ 2 + 5 * (√e * Q) := by
    rw [mul_pow, sq_sqrt Y.e0.le, c0]; field_simp
  rw [h3]; nlinarith

lemma wx_B (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (θ s : ℝ) :
    |(Y.wx N x).B θ (θ + π + s)| ≤ c0 e Q * (1 + |Q * s|) := by
  have hQ := Y.Qp
  have a1 := Y.wx_f0 N (θ + π + s) hx
  have a2 := Y.wx_f0 N θ hx
  have a3 := Y.wx_f1 N θ hx
  have he := Y.e0.le
  rw [B_shift]
  have b1 : |(Y.wx N x).f0 θ * cos s| ≤ e := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans a2
  have b2 : |(Y.wx N x).f1 θ * sin s| ≤ 5 * √e * |s| := by
    rw [abs_mul]; have := abs_sin_le_abs (x := s); gcongr
  have b3 : 5 * √e * |s| = 5 * √e / Q * |Q * s| := by rw [abs_mul, abs_of_pos hQ]; field_simp
  have b4 : 0 ≤ 5 * √e / Q := by positivity
  have b5 := abs_nonneg (Q * s)
  calc _ ≤ e + e + 5 * √e * |s| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 b1)) b2)
    _ ≤ _ := by rw [b3, c0]; nlinarith

/-- `gK * winC`. -/
noncomputable def cK : ℝ := gK * winC
lemma cK_pos : 0 < cK := mul_pos gK_pos winC_pos

include Z in
lemma Size.W_near (N : ℕ) (θ : ℝ) : |W p (Y.H1 N) θ - Zk p| ≤ 14 * cK * (√e * Q) * Zk p := by
  have hQ := Y.Qp
  have hp := Y.p2
  have ck := cK_pos
  have h := mv01 (fun y => hasDerivAt_W (const 1) (Y.wx N 1) y θ hp) (C := (2 * p + 2) * (c0 e Q * (gK * 4 ^ p) * (winC / Q)))
    fun y hy => by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * p + 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (Z.tri Y N (x := 1) (by simp) hy).abs_DV_small _ θ Y.c0_nonneg fun s _ => Y.wx_B N (by simp) θ s
  have e1 : (const 1).lin 1 (Y.wx N 1) = Y.H1 N := by rw [H1_eq]; exact Y.kk_one N 1
  rw [e1, lin_zero, W_one] at h
  have h3 := pow_le_Zk hp Y.hQ Y.hp
  have h4 := Y.c0_nonneg
  have h5 := Y.c0_le
  have hZ := Zk_pos hp
  calc _ ≤ _ := h
    _ = (2 * p + 2) * c0 e Q * cK * (4 ^ p / Q) := by unfold cK; ring
    _ ≤ Q ^ 2 * c0 e Q * cK * (2 * Zk p) := by
          have : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
          gcongr
    _ ≤ 7 * (√e * Q) * cK * (2 * Zk p) := by gcongr
    _ = _ := by ring

include Z in
lemma Size.DV_near (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    |DV p (Y.hx N x) (Y.fN N) θ - DV p (const 1) (Y.fN N) θ| ≤ 37814 * cK * (√e * Q) * M * Zk p := by
  have hQ := Y.Qp
  have hp := Y.p2
  have ck := cK_pos
  have hM := Z.M0
  have h := mv01 (fun y => hasDerivAt_DV (const 1) (Y.fN N) (Y.wx N x) y θ hp)
    (C := 2701 * (Q ^ 2 * M) * c0 e Q * (gK * 4 ^ p) * (winC / Q)) fun y hy => by
      rw [D2V_symm _ _ _ _ hp]
      exact (Z.tri Y N hx hy).abs_D2V_small _ θ Y.c0_nonneg fun s _ => Y.wx_B N hx θ s
  have e1 : (const 1).lin 1 (Y.wx N x) = Y.hx N x := Y.kk_one N x
  rw [e1, lin_zero] at h
  have h3 := pow_le_Zk hp Y.hQ Y.hp
  have h5 := Y.c0_le
  have hZ := Zk_pos hp
  calc _ ≤ _ := h
    _ = 2701 * (Q ^ 2 * c0 e Q) * M * cK * (4 ^ p / Q) := by unfold cK; ring
    _ ≤ 2701 * (7 * (√e * Q)) * M * cK * (2 * Zk p) := by gcongr
    _ = _ := by ring

include hφ in
/-- `DV` at the disc in Fourier form. -/
lemma DV_fN (N : ℕ) (θ : ℝ) : DV p (const 1) (Y.fN N) θ = Zk p / (2 * p + 2) *
    ∑ l ∈ range (nn N), tau (Q ^ 2) l * cc N l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ)) := by
  have hf := Y.cf'
  have hp := Y.p2
  have cw := cont_w hp
  have key : ∀ (l : ℕ) (s : ℝ), ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - (θ + π + s))) =
      cos (l * (0 + π + s)) * (∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ))) +
      sin (l * (0 + π + s)) * ∫ t in (0:ℝ)..2 * π, Y.f t * sin (l * (t - θ)) := fun l s => by
    have c1 : Continuous fun t => cos (l * (0 + π + s)) * (Y.f t * cos (l * (t - θ))) := by fun_prop
    have c2 : Continuous fun t => sin (l * (0 + π + s)) * (Y.f t * sin (l * (t - θ))) := by fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : (l:ℝ) * (t - (θ + π + s)) = l * (t - θ) - l * (0 + π + s) := by ring
    simp only [this]
    rw [cos_sub]; ring
  have odd0 : ∀ l : ℕ, ∫ s in -π..π, (2 + 2 * cos s) ^ p * sin (l * (0 + π + s)) = 0 := fun l => by
    have h := Lk_odd (r := p) (by linarith) ⟨fun s => sin (l * (0 + π + s)), by fun_prop⟩ fun s => by
      simp only [ContinuousMap.coe_mk]
      rw [show (l:ℝ) * (0 + π + -s) = -(l * s) + l * π by ring, show (l:ℝ) * (0 + π + s) = l * s + l * π by ring,
        sin_add_nat_mul_pi, sin_add_nat_mul_pi, sin_neg]; ring
    exact h
  rw [DV_one hp]
  simp only [Y.fN_eq hφ, key]
  have e : ∀ s, (2 + 2 * cos s) ^ p * ((∑ l ∈ range (nn N), cc N l *
        (cos (l * (0 + π + s)) * (∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ))) +
        sin (l * (0 + π + s)) * ∫ t in (0:ℝ)..2 * π, Y.f t * sin (l * (t - θ)))) +
      (∑ l ∈ range (nn N), cc N l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ))) * cos s) =
      ∑ l ∈ range (nn N), (cc N l * (∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ))) *
          ((2 + 2 * cos s) ^ p * (cos (l * (0 + π + s)) + cos (l * 0) * cos s)) +
        cc N l * (∫ t in (0:ℝ)..2 * π, Y.f t * sin (l * (t - θ))) * ((2 + 2 * cos s) ^ p * sin (l * (0 + π + s)))) := fun s => by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_zero, cos_zero]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have c1 : Continuous fun s => cc N l * (∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - θ))) *
          ((2 + 2 * cos s) ^ p * (cos (l * (0 + π + s)) + cos (l * 0) * cos s)) := by fun_prop
  have c2 : Continuous fun s => cc N l * (∫ t in (0:ℝ)..2 * π, Y.f t * sin (l * (t - θ))) *
      ((2 + 2 * cos s) ^ p * sin (l * (0 + π + s))) := by fun_prop
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, odd0, mode_int hp, Y.hp]
  rw [mul_zero, mul_zero, cos_zero]; ring

include Z hφ in
lemma Size.DV_odd (N : ℕ) (θ : ℝ) : |DV p (const 1) (Y.fN N) θ - DV p (const 1) (Y.fN N) (θ + π)| ≤
    4 * cE * cO * (e * Q ^ 3) * M * Zk p := by
  have hQ := Y.Qp
  have hp := Y.p2
  have k := Y.k N
  rw [hφ] at k
  have h1 := Z.linear Y (trig (aO (Q ^ 2) (nn N) (cc N)) (nn N) θ)
  have h2 := NY_odd k Y.hQ7 hQ rfl θ
  have hny := NY_nonneg (Q := Q) (trig (aO (Q ^ 2) (nn N) (cc N)) (nn N) θ) hQ
  have h3 := pow_le_Zk hp Y.hQ Y.hp
  have hM := Z.M0
  have he := Y.e0.le
  have cp := cE_pos
  have cop := cO_pos
  have hZ := Zk_pos hp
  have e1 : DV p (const 1) (Y.fN N) θ - DV p (const 1) (Y.fN N) (θ + π) =
      2 * ∫ t in (0:ℝ)..2 * π, Y.f t * DF p (const 1) (trig (aO (Q ^ 2) (nn N) (cc N)) (nn N) θ) t := by
    rw [Y.test_trig, Y.DV_fN hφ, Y.DV_fN hφ, ← mul_sub, ← sum_sub_distrib, mul_left_comm 2]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [Y.coef_pi]
    rcases Nat.even_or_odd l with ho | ho
    · simp [aO, ho.neg_one_pow, Nat.not_odd_iff_even.2 ho]
    · rcases eq_or_ne l 1 with h | h
      · subst h; simp [tau_one, aO]
      · have hP := Phi_odd_ne Y.hQ7 ho h
        simp only [aO, hl', ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true]
        field_simp; ring
  rw [e1, abs_mul, abs_two]
  calc _ ≤ 2 * (cE * (e * Q ^ 2) * (2 * Zk p) * M * (cO * Q)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_two
        gcongr
    _ = _ := by ring

/-- The improved constant. -/
noncomputable def kap (e Q g : ℝ) : ℝ := 37828 * cK * (√e * Q) + g + 2 * cE * cO * (e * Q ^ 3)

include Z hφ in
lemma Size.DV_small {g : ℝ} (hg : ∀ N t, |(Y.fN N).G t| ≤ g * M) (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    |DV p (Y.hx N x) (Y.fN N) θ| ≤
      (37814 * cK * (√e * Q) + g + 2 * cE * cO * (e * Q ^ 3)) * (Q ^ 2 * M) * (Zk p / (2 * p + 2)) := by
  have hQ := Y.Qp
  have hp := Y.p2
  have hZ := Zk_pos hp
  have hM := Z.M0
  have ck := cK_pos
  have cp := cE_pos
  have cop := cO_pos
  have he := Y.e0.le
  have a1 := Z.DV_near Y N hx θ
  have a2 := DV_even_le hp (Y.fN N) (hg N) θ
  have a3 := Z.DV_odd Y hφ N θ
  have gM : 0 ≤ g * M := (abs_nonneg _).trans (hg 0 0)
  have hd : 0 < 2 * p + 2 := by linarith
  have z1 : Zk p ≤ Q ^ 2 * (Zk p / (2 * p + 2)) := by
    rw [mul_div_assoc', le_div_iff₀ hd]
    have : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
    nlinarith
  have hT : T (2 * p + 3) 0 ≤ Q ^ 2 := by rw [← Y.hp]; exact T_zero_le_self Y.hQ7
  have a2' : 2 * (g * M) * (Zk p / (2 * p + 2) * T (2 * p + 3) 0) ≤ 2 * (g * M) * (Zk p / (2 * p + 2) * Q ^ 2) := by gcongr
  have a1' : 37814 * cK * (√e * Q) * M * Zk p ≤ 37814 * cK * (√e * Q) * M * (Q ^ 2 * (Zk p / (2 * p + 2))) := by gcongr
  have a3' : 4 * cE * cO * (e * Q ^ 3) * M * Zk p ≤ 4 * cE * cO * (e * Q ^ 3) * M * (Q ^ 2 * (Zk p / (2 * p + 2))) := by gcongr
  have b1 := abs_le.1 (a1.trans a1'); have b2 := abs_le.1 (a2.trans a2'); have b3 := abs_le.1 (a3.trans a3')
  rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma fN_rho (N : ℕ) (t : ℝ) : (Y.fN N).rho t = (Y.H1 N).rho t - (Y.H0 N).rho t := by
  rw [H1_eq]; simp only [Pair.hx, rho_lin]; ring

include Z hφ in
lemma Size.point {g : ℝ} (hg : ∀ N t, |(Y.fN N).G t| ≤ g * M) (N : ℕ) (θ : ℝ) :
    |Zk p / (2 * p + 2) * (Y.fN N).rho θ - (F p (Y.H1 N) θ - F p (Y.H0 N) θ)| ≤
      Zk p / (2 * p + 2) * (kap e Q g * (Q ^ 2 * M)) * (Y.U N).rho θ := by
  have hQ := Y.Qp
  have hp := Y.p2
  have hZ := Zk_pos hp
  have hM := Z.M0
  have hd : 0 < 2 * p + 2 := by linarith
  have a1 := Z.W_near Y N θ
  have a2 := mv01 (fun x => hasDerivAt_W (Y.H0 N) (Y.fN N) x θ hp)
    (C := (2 * p + 2) * ((37814 * cK * (√e * Q) + g + 2 * cE * cO * (e * Q ^ 3)) * (Q ^ 2 * M) * (Zk p / (2 * p + 2)))) fun x hx => by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left (Z.DV_small Y hφ hg N hx θ) hd.le
  have e1 : (Y.H0 N).lin 1 (Y.fN N) = Y.H1 N := (Y.H1_eq N).symm
  rw [e1, lin_zero] at a2
  have r0 := (Y.n0 N).nn θ
  have r1 := (Y.n1 N).nn θ
  have rU := Y.U_rho N θ
  have a3 := Z.rM N θ
  have e2 : Zk p / (2 * p + 2) * (Y.fN N).rho θ - (F p (Y.H1 N) θ - F p (Y.H0 N) θ) =
      -((W p (Y.H1 N) θ - Zk p) / (2 * p + 2) * (Y.fN N).rho θ +
        (W p (Y.H1 N) θ - W p (Y.H0 N) θ) / (2 * p + 2) * (Y.H0 N).rho θ) := by
    unfold F; rw [Y.fN_rho]; ring
  rw [e2, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hd, abs_of_nonneg r0]
  have ck := cK_pos
  have Un : (Y.H0 N).rho θ ≤ (Y.U N).rho θ := by rw [rU]; linarith
  have C0 : 0 ≤ (2 * p + 2) * ((37814 * cK * (√e * Q) + g + 2 * cE * cO * (e * Q ^ 3)) * (Q ^ 2 * M) * (Zk p / (2 * p + 2))) :=
    (abs_nonneg _).trans a2
  calc _ ≤ 14 * cK * (√e * Q) * Zk p / (2 * p + 2) * (Q ^ 2 * M * (Y.U N).rho θ) +
        (2 * p + 2) * ((37814 * cK * (√e * Q) + g + 2 * cE * cO * (e * Q ^ 3)) * (Q ^ 2 * M) * (Zk p / (2 * p + 2))) /
          (2 * p + 2) * (Y.U N).rho θ := by gcongr
    _ = _ := by unfold kap; field_simp; ring

include Y in
/-- Smoothing twice in the limit. -/
lemma tendsto_rho {g : ℝ → ℝ} (G : Good (1 - e) (1 + e) R g) (ψ : Jet) (y : ℝ) :
    Tendsto (fun N => ∫ t in (0:ℝ)..2 * π, (ψ.refl y).f0 t * (conv g G.cont (φ N)).rho t) atTop
      (𝓝 ((conv g G.cont ψ).rho y)) := by
  have hR := G.R0
  have hf := G.cont
  have hw : Continuous (ψ.refl y).rho := cont_rho _
  have e : ∀ N, ∫ t in (0:ℝ)..2 * π, (ψ.refl y).f0 t * (conv g G.cont (φ N)).rho t =
    ∫ t in (0:ℝ)..2 * π, (conv g G.cont (φ N)).f0 t * (ψ.refl y).rho t := fun N => rho_ibp _ _
  simp only [e]
  have e2 : (conv g G.cont ψ).rho y = ∫ t in (0:ℝ)..2 * π, g t * (ψ.refl y).rho t := conv_rho _ _ _
  rw [e2, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ N, ‖(∫ θ in (0:ℝ)..2 * π, (conv g G.cont (φ N)).f0 θ * (ψ.refl y).rho θ) -
      ∫ θ in (0:ℝ)..2 * π, g θ * (ψ.refl y).rho θ‖ ≤
      2 * R * ν N * ∫ θ in (0:ℝ)..2 * π, |(ψ.refl y).rho θ| := fun N => by
    have c1 : Continuous fun θ => (conv g G.cont (φ N)).f0 θ * (ψ.refl y).rho θ := by fun_prop
    have c2 : Continuous fun θ => g θ * (ψ.refl y).rho θ := by fun_prop
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, Real.norm_eq_abs]
    refine abs_int_mono two_pi_pos.le (by fun_prop) (by fun_prop) fun s _ => ?_
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((Y.k N).conv_near hf G.per s (Y.ν0 N) hR G.lip) (abs_nonneg _)
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (Y.νl.const_mul (2 * R)).mul_const (∫ θ in (0:ℝ)..2 * π, |(ψ.refl y).rho θ|)

include Z hφ in
/-- The improved curvature bound. -/
theorem Size.rho_small {g : ℝ} (hg : ∀ N t, |(Y.fN N).G t| ≤ g * M) (N : ℕ) (y : ℝ) :
    |(Y.fN N).rho y| ≤ kap e Q g * (Q ^ 2 * M) * (Y.U N).rho y := by
  have hp := Y.p2
  have hZ := Zk_pos hp
  have hd : 0 < 2 * p + 2 := by linarith
  set ψ := (φ N).refl y with hψ
  have hψ0 : ∀ t, 0 ≤ ψ.f0 t := fun t => (Y.k N).nn _
  have hψ1 : ∫ t in (0:ℝ)..2 * π, ψ.f0 t = 1 := by
    rw [← (Y.k N).mass]; exact refl_int y (φ N).per
  have t0 := Y.tendsto_rho Y.g0 (φ N) y
  have t1 := Y.tendsto_rho Y.g1 (φ N) y
  have tw := Y.weak ψ.f0 ψ.c0 ψ.per
  have cF : ∀ h : Jet, Continuous fun θ => ψ.f0 θ * F p h θ := fun h => ψ.c0.mul (cont_F hp h continuous_id)
  have step : ∀ n, |Zk p / (2 * p + 2) * ((∫ t in (0:ℝ)..2 * π, ψ.f0 t * (Y.H1 n).rho t) - ∫ t in (0:ℝ)..2 * π, ψ.f0 t * (Y.H0 n).rho t) -
      ((∫ θ in (0:ℝ)..2 * π, ψ.f0 θ * F p (Y.H1 n) θ) - ∫ θ in (0:ℝ)..2 * π, ψ.f0 θ * F p (Y.H0 n) θ)| ≤
      Zk p / (2 * p + 2) * (kap e Q g * (Q ^ 2 * M)) *
        (1 + (∫ t in (0:ℝ)..2 * π, ψ.f0 t * (Y.H0 n).rho t) + ∫ t in (0:ℝ)..2 * π, ψ.f0 t * (Y.H1 n).rho t) := fun n => by
    have c1 : Continuous fun t => ψ.f0 t * (Y.H1 n).rho t := by fun_prop
    have c0 : Continuous fun t => ψ.f0 t * (Y.H0 n).rho t := by fun_prop
    have cf1 := cF (Y.H1 n)
    have cf0 := cF (Y.H0 n)
    have ca : Continuous fun t => Zk p / (2 * p + 2) * (ψ.f0 t * (Y.H1 n).rho t - ψ.f0 t * (Y.H0 n).rho t) := by fun_prop
    have cb : Continuous fun t => ψ.f0 t * F p (Y.H1 n) t - ψ.f0 t * F p (Y.H0 n) t := cf1.sub cf0
    rw [← hψ1, ← int_add3 ψ.c0 c0 c1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c0.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (cf1.intervalIntegrable _ _) (cf0.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
    refine abs_int_mono two_pi_pos.le (ca.sub cb) (by fun_prop) fun t _ => ?_
    have h := Z.point Y hφ hg n t
    have e1 : Zk p / (2 * p + 2) * (ψ.f0 t * (Y.H1 n).rho t - ψ.f0 t * (Y.H0 n).rho t) -
        (ψ.f0 t * F p (Y.H1 n) t - ψ.f0 t * F p (Y.H0 n) t) =
        ψ.f0 t * (Zk p / (2 * p + 2) * (Y.fN n).rho t - (F p (Y.H1 n) t - F p (Y.H0 n) t)) := by
      rw [Y.fN_rho]; ring
    rw [e1, abs_mul, abs_of_nonneg (hψ0 t)]
    refine (mul_le_mul_of_nonneg_left h (hψ0 t)).trans (le_of_eq ?_)
    rw [Y.U_rho]; ring
  have L := le_of_tendsto_of_tendsto' (((t1.sub t0).const_mul (Zk p / (2 * p + 2))).sub tw).abs
    (((t0.const_add 1).add t1).const_mul (Zk p / (2 * p + 2) * (kap e Q g * (Q ^ 2 * M)))) step
  change |Zk p / (2 * p + 2) * ((Y.H1 N).rho y - (Y.H0 N).rho y) - 0| ≤
    Zk p / (2 * p + 2) * (kap e Q g * (Q ^ 2 * M)) * (1 + (Y.H0 N).rho y + (Y.H1 N).rho y) at L
  rw [sub_zero, ← Y.fN_rho, ← Y.U_rho, abs_mul, abs_of_pos (by positivity), mul_assoc] at L
  exact le_of_mul_le_mul_left L (by positivity)

end Pair
end FixedWidths
