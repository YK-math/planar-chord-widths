module
public import FixedWidths.Dominate

/-!
# The linearisation tested in `W^{1,1}`

For `k = 1 + w` close to the disc, the difference `∫ v DF_k b - ∫ v DF_1 b` is bounded by
`√e Q` times the scaled `W^{1,1}` norm of `v`, in two situations: when `b` has the size of a
difference of support functions (`Win.shell_U`), and when only `b` and `b'` are bounded
(`Win.shell_H`).
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet
open Pair (cK cK_pos)

/-- A segment from the disc to a nearly circular body. -/
structure Win (p e Q : ℝ) (U w : Jet) : Prop where
  near : ∀ y ∈ Icc (0:ℝ) 1, NearQ e Q ((const 1).lin y w)
  kU : ∀ y ∈ Icc (0:ℝ) 1, ∀ t, ((const 1).lin y w).rho t ≤ U.rho t
  mass : Mass Q U
  hp : Q ^ 2 = 2 * p + 3
  e0 : 0 < e
  w0 : ∀ t, |w.f0 t| ≤ e
  w1 : ∀ t, |w.f1 t| ≤ 5 * √e

/-- The scaled `W^{1,1}` norm. -/
noncomputable def B1 (Q : ℝ) (v : Jet) : ℝ :=
  (∫ t in (0:ℝ)..2 * π, |v.f0 t|) + (∫ t in (0:ℝ)..2 * π, |v.f1 t|) / Q

namespace Win
variable {p e Q : ℝ} {U w : Jet} (H : Win p e Q U w)
include H

lemma n1 : NearQ e Q ((const 1).lin 1 w) := H.near 1 (by simp)
lemma hQ : 1 ≤ Q := H.n1.hQ
lemma Q0 : 0 < Q := H.n1.Q0
lemma p2 : 2 ≤ p := by have := H.n1.hQ7; have := H.hp; linarith
lemma c0n : 0 ≤ Pair.c0 e Q := by have := H.e0; have := H.Q0; unfold Pair.c0; positivity
lemma sig : √e * Q ≤ 1 := by
  have hQ := H.Q0
  have := sqrt_le_sqrt H.n1.he
  rw [sqrt_sq (by positivity)] at this
  rwa [le_div_iff₀ hQ] at this
lemma sig0 : 0 < √e * Q := mul_pos (sqrt_pos.2 H.e0) H.Q0
lemma c0le : Q ^ 2 * Pair.c0 e Q ≤ 7 * (√e * Q) := by
  have hQ := H.Q0
  have h1 := H.sig
  have h2 := H.sig0
  have h3 : Q ^ 2 * Pair.c0 e Q = 2 * (√e * Q) ^ 2 + 5 * (√e * Q) := by
    rw [mul_pow, sq_sqrt H.e0.le, Pair.c0]; field_simp
  rw [h3]; nlinarith
lemma e_le_sqrt : e ≤ √e := by
  have h1 := H.n1.e1
  have := sq_sqrt H.e0.le
  have h2 : √e ≤ 1 := sqrt_le_one.2 (by linarith)
  nlinarith [sqrt_nonneg e]

lemma w_B (θ s : ℝ) : |w.B θ (θ + π + s)| ≤ Pair.c0 e Q * (1 + |Q * s|) := by
  have hQ := H.Q0
  have a1 := H.w0 (θ + π + s)
  have a2 := H.w0 θ
  have a3 := H.w1 θ
  have he := H.e0.le
  rw [B_shift]
  have b1 : |w.f0 θ * cos s| ≤ e := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans a2
  have b2 : |w.f1 θ * sin s| ≤ 5 * √e * |s| := by
    rw [abs_mul]; have := abs_sin_le_abs (x := s); gcongr
  have b3 : 5 * √e * |s| = 5 * √e / Q * |Q * s| := by rw [abs_mul, abs_of_pos hQ]; field_simp
  have b4 : 0 ≤ 5 * √e / Q := by positivity
  have b5 := abs_nonneg (Q * s)
  calc _ ≤ e + e + 5 * √e * |s| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 b1)) b2)
    _ ≤ _ := by rw [b3, Pair.c0]; nlinarith

lemma w_S (θ s : ℝ) : |w.S θ (θ + π + s)| ≤ 11 * √e := by
  have a1 := H.w1 (θ + π + s)
  have a2 := H.w0 θ
  have a3 := H.w1 θ
  have h := H.e_le_sqrt
  unfold S
  have b1 : |w.f0 θ * sin (θ + π + s - θ)| ≤ e := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans a2
  have b2 : |w.f1 θ * cos (θ + π + s - θ)| ≤ 5 * √e := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans a3
  have := abs_sub (w.f1 (θ + π + s) + w.f0 θ * sin (θ + π + s - θ)) (w.f1 θ * cos (θ + π + s - θ))
  have := abs_add_le (w.f1 (θ + π + s)) (w.f0 θ * sin (θ + π + s - θ))
  linarith

omit H in
lemma _root_.FixedWidths.Jet.NearQ.B_le {k : Jet} (N : NearQ e Q k) (θ α : ℝ) : |k.B θ α| ≤ 9 := by
  have hQ := N.Q0
  have e1 := N.e1
  have lk : ∀ t, |k.f0 t| ≤ 2 := fun t => abs_le.mpr ⟨by linarith [N.lo t], by linarith [N.hi t]⟩
  have h1 := lk α; have h2 := lk θ
  have h3 : |k.f1 θ| ≤ 5 := (N.f1_le θ).trans (by
    have : 1 / Q ≤ 1 := (div_le_one hQ).mpr N.hQ
    linarith)
  have h6 : |k.f0 θ * cos (α - θ)| ≤ 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h2
  have h7 : |k.f1 θ * sin (α - θ)| ≤ 5 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h3
  unfold B
  have := abs_sub (k.f0 α - k.f0 θ * cos (α - θ)) (k.f1 θ * sin (α - θ))
  have := abs_sub (k.f0 α) (k.f0 θ * cos (α - θ))
  linarith

/-- The potential is nearly constant. -/
lemma W_near (θ : ℝ) : |W p ((const 1).lin 1 w) θ - Zk p| ≤ 14 * cK * (√e * Q) * Zk p := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have h := mv01 (fun y => hasDerivAt_W (const 1) w y θ hp) (C := (2 * p + 2) * (Pair.c0 e Q * (gK * 4 ^ p) * (winC / Q)))
    fun y hy => by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * p + 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have T : Tri 0 p e Q U ((const 1).lin y w) (const 0) :=
        ⟨H.near y hy, H.mass, H.hp, H.kU y hy, by simp [G], by simp [G1], by simp [rho]⟩
      exact T.abs_DV_small _ θ H.c0n fun s _ => H.w_B θ s
  rw [lin_zero, W_one] at h
  have h3 := pow_le_Zk hp H.hQ H.hp
  have h4 := H.c0n
  have h5 := H.c0le
  have hZ := Zk_pos hp
  calc _ ≤ _ := h
    _ = (2 * p + 2) * Pair.c0 e Q * cK * (4 ^ p / Q) := by unfold cK; ring
    _ ≤ Q ^ 2 * Pair.c0 e Q * cK * (2 * Zk p) := by
          have : 2 * p + 2 ≤ Q ^ 2 := by linarith [H.hp]
          gcongr
    _ ≤ 7 * (√e * Q) * cK * (2 * Zk p) := by gcongr
    _ = _ := by ring

/-- `∫ |v| ρ_U`. -/
lemma int_absU (v : Jet) : ∫ t in (0:ℝ)..2 * π, U.rho t * |v.f0 t| ≤ 20 * B1 Q v :=
  H.mass.weight_abs v.d1 v.c1 (by simpa using v.per 0)

omit H in
lemma _root_.FixedWidths.B1_nonneg (hQ : 0 < Q) (v : Jet) : 0 ≤ B1 Q v := by
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  have : 0 ≤ ∫ t in (0:ℝ)..2 * π, |v.f0 t| := intervalIntegral.integral_nonneg h2 fun t _ => abs_nonneg _
  have : 0 ≤ ∫ t in (0:ℝ)..2 * π, |v.f1 t| := intervalIntegral.integral_nonneg h2 fun t _ => abs_nonneg _
  unfold B1; positivity

/-- `∫ (ρ_k - 1) v D` gains `√e Q`. -/
lemma int_rho_sub (v : Jet) {D D' : ℝ → ℝ} (hD : ∀ t, HasDerivAt D (D' t) t) (cD : Continuous D')
    (pD : D (2 * π) = D 0) {A : ℝ} (hA : ∀ t, |D t| ≤ A) (hA' : ∀ t, |D' t| ≤ Q * A) :
    |∫ t in (0:ℝ)..2 * π, (((const 1).lin 1 w).rho t - 1) * (v.f0 t * D t)| ≤ 6 * (√e * Q) * A * B1 Q v := by
  have hQ := H.Q0
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have cD0 : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have key := integral_deriv_per (G := fun t => w.f1 t * (v.f0 t * D t))
    (G' := fun t => w.f2 t * (v.f0 t * D t) + w.f1 t * (v.f1 t * D t + v.f0 t * D' t))
    (fun t => (w.d2 t).fun_mul ((v.d1 t).fun_mul (hD t))) (by fun_prop) (by
      have h1 := w.per1 0; have h3 := v.per 0
      rw [zero_add] at h1 h3; simp only [h1, h3, pD])
  have c1 : Continuous fun t => (((const 1).lin 1 w).rho t - 1) * (v.f0 t * D t) := by fun_prop
  have c2 : Continuous fun t => w.f2 t * (v.f0 t * D t) + w.f1 t * (v.f1 t * D t + v.f0 t * D' t) := by fun_prop
  have hs0 : ∀ x : ℝ, x = x - ∫ t in (0:ℝ)..2 * π, (w.f2 t * (v.f0 t * D t) + w.f1 t * (v.f1 t * D t + v.f0 t * D' t)) :=
    fun x => by rw [key, sub_zero]
  rw [hs0 (∫ t in (0:ℝ)..2 * π, (((const 1).lin 1 w).rho t - 1) * (v.f0 t * D t)),
    ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have hs := sqrt_nonneg e
  have he := H.e_le_sqrt
  refine (abs_int_mono (b := fun t => 6 * √e * A * (Q * |v.f0 t| + |v.f1 t|)) h2 (by fun_prop) (by fun_prop) fun t _ => ?_).trans ?_
  · have e1 : (((const 1).lin 1 w).rho t - 1) * (v.f0 t * D t) -
        (w.f2 t * (v.f0 t * D t) + w.f1 t * (v.f1 t * D t + v.f0 t * D' t)) =
        w.f0 t * v.f0 t * D t - w.f1 t * v.f1 t * D t - w.f1 t * v.f0 t * D' t := by
      rw [rho_lin]; simp only [rho, const_f0, const_f2]; ring
    have a0 := H.w0 t; have a1 := H.w1 t; have a2 := hA t; have a3 := hA' t
    have hQ1 := H.hQ
    rw [e1]
    calc _ ≤ |w.f0 t| * |v.f0 t| * |D t| + |w.f1 t| * |v.f1 t| * |D t| + |w.f1 t| * |v.f0 t| * |D' t| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ √e * |v.f0 t| * A + 5 * √e * |v.f1 t| * A + 5 * √e * |v.f0 t| * (Q * A) := by
          have := a0.trans he
          gcongr
      _ ≤ _ := by
          have b1 : √e * |v.f0 t| * A ≤ Q * (√e * |v.f0 t| * A) := le_mul_of_one_le_left (by positivity) hQ1
          have b2 : 0 ≤ √e * |v.f1 t| * A := by positivity
          linarith
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    refine le_of_eq ?_
    unfold B1; field_simp

/-- The averaged operator against a Lipschitz function. -/
lemma avg_near (θ : ℝ) {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (cg : Continuous g')
    (pg : ∀ t, g (t + 2 * π) = g t) {β : ℝ} (hb : ∀ t, |g t| ≤ β) (hb' : ∀ t, |g' t| ≤ Q * β) :
    |(∫ α in (0:ℝ)..2 * π, ((const 1).lin 1 w).R θ α ^ p * (((const 1).lin 1 w).rho α * g α)) -
      ∫ α in (0:ℝ)..2 * π, (const 1).R θ α ^ p * ((const 1).rho α * g α)| ≤ 162 * cK * (√e * Q) * β * Zk p := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have gk := gK_pos
  have wk := winC_pos
  have β0 : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  have cg0 : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hpi : -π ≤ π := by linarith [pi_pos]
  set h : Jet := const 1 with hh
  have d : ∀ x, HasDerivAt (fun x => ∫ α in (0:ℝ)..2 * π, (h.lin x w).R θ α ^ p * ((h.lin x w).rho α * g α))
      (∫ α in (0:ℝ)..2 * π, (p * (h.lin x w).R θ α ^ (p - 1) *
        (2 * ((h.lin x w).B θ α * w.B θ α + (h.lin x w).S θ α * w.S θ α)) *
        ((h.lin x w).rho α * g α) + (h.lin x w).R θ α ^ p * (w.rho α * g α))) x := fun x => by
    refine hasDerivAt_param (F := fun x α => (h.lin x w).R θ α ^ p * ((h.lin x w).rho α * g α))
      (F' := fun x α => p * (h.lin x w).R θ α ^ (p - 1) *
        (2 * ((h.lin x w).B θ α * w.B θ α + (h.lin x w).S θ α * w.S θ α)) *
          ((h.lin x w).rho α * g α) + (h.lin x w).R θ α ^ p * (w.rho α * g α))
      (fun x => by have := (h.lin x w).cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun α => α) (by linarith) (by fun_prop) (by fun_prop); fun_prop)
      (fun x α => (h.hasDerivAt_Rp_lin w x θ α (by linarith)).fun_mul
        ((h.hasDerivAt_rho_lin w x α).mul_const _))
      (by
        have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : ℝ × ℝ => z.1)
          (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
        have := h.cont_Rp_lin w (p := p - 1) (by linarith) (y := fun z : ℝ × ℝ => z.1)
          (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
        unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop) 0 (2 * π) x
  have m := mv01 d (C := 81 * cK * (√e * Q) * β * (4 ^ p / Q)) fun x hx => ?_
  · rw [lin_zero] at m
    have h3 := pow_le_Zk hp H.hQ H.hp
    have := H.sig0
    calc _ ≤ _ := m
      _ ≤ 81 * cK * (√e * Q) * β * (2 * Zk p) := by gcongr
      _ = _ := by ring
  · have N := H.near x hx
    have kU := H.kU x hx
    set k := h.lin x w with hk
    have cR : Continuous fun α => k.R θ α ^ p := k.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
    have cR1 : Continuous fun α => k.R θ α ^ (p - 1) := k.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
    have key := integral_deriv_per (G := fun α => k.R θ α ^ p * (w.S θ α * g α))
      (G' := fun α => (2 * k.rho α * k.S θ α * p * k.R θ α ^ (p - 1)) * (w.S θ α * g α) +
        k.R θ α ^ p * ((w.rho α - w.B θ α) * g α + w.S θ α * g' α))
      (fun α => ((k.hasDerivAt_R θ α).rpow_const (Or.inr (by linarith))).fun_mul
        ((w.hasDerivAt_S θ α).fun_mul (hg α))) (by fun_prop) (by
          have a := k.R_per θ 0; have b := w.S_per θ 0; have c := pg 0
          rw [zero_add] at a b c; simp only [a, b, c])
    have c1 : Continuous fun α => p * k.R θ α ^ (p - 1) * (2 * (k.B θ α * w.B θ α + k.S θ α * w.S θ α)) *
        (k.rho α * g α) + k.R θ α ^ p * (w.rho α * g α) := by fun_prop
    have c2 : Continuous fun α => (2 * k.rho α * k.S θ α * p * k.R θ α ^ (p - 1)) * (w.S θ α * g α) +
        k.R θ α ^ p * ((w.rho α - w.B θ α) * g α + w.S θ α * g' α) := by fun_prop
    have hs0 : ∀ x : ℝ, x = x - ∫ α in (0:ℝ)..2 * π, ((2 * k.rho α * k.S θ α * p * k.R θ α ^ (p - 1)) * (w.S θ α * g α) +
        k.R θ α ^ p * ((w.rho α - w.B θ α) * g α + w.S θ α * g' α)) := fun x => by rw [key, sub_zero]
    rw [hs0 (∫ α in (0:ℝ)..2 * π, _),
      ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    have e1 : ∀ α, p * k.R θ α ^ (p - 1) * (2 * (k.B θ α * w.B θ α + k.S θ α * w.S θ α)) *
        (k.rho α * g α) + k.R θ α ^ p * (w.rho α * g α) -
        ((2 * k.rho α * k.S θ α * p * k.R θ α ^ (p - 1)) * (w.S θ α * g α) +
        k.R θ α ^ p * ((w.rho α - w.B θ α) * g α + w.S θ α * g' α)) =
        2 * p * k.R θ α ^ (p - 1) * (k.rho α * (k.B θ α * w.B θ α * g α)) +
          k.R θ α ^ p * (w.B θ α * g α - w.S θ α * g' α) := fun α => by ring
    simp only [e1]
    have pg' := deriv_per hg pg
    rw [shift_int (fun t => by simp only [k.R_per, k.rho_per, k.B_per, w.B_per, w.S_per, pg, pg']) θ]
    have cR' : Continuous fun s => k.R θ (θ + π + s) ^ p := cR.comp (by fun_prop)
    have cR1' : Continuous fun s => k.R θ (θ + π + s) ^ (p - 1) := cR1.comp (by fun_prop)
    refine (abs_int_mono (b := fun s => gK * 4 ^ p * β * (63 * (√e * Q)) * (lor Q s * U.rho (θ + π + s)) +
      gK * 4 ^ p * β * (18 * (√e * Q)) * lor Q (s - 0)) hpi (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
    · have h1 := N.weight (a := p) (by linarith) (by linarith [H.hp]) (by linarith [H.hp]) θ (abs_le.mpr hs)
      have h1' := N.weight (a := p - 1) (by linarith) (by linarith [H.hp]) (by linarith [H.hp]) θ (abs_le.mpr hs)
      have h2 := H.w_B θ s
      have h2' := H.w_S θ s
      have h3 := N.toNear.nn (θ + π + s)
      have h4 := kU (θ + π + s)
      have h5 := N.B_le θ (θ + π + s)
      have h6 := rpow_nonneg (k.R_nonneg θ (θ + π + s)) p
      have h6' := rpow_nonneg (k.R_nonneg θ (θ + π + s)) (p - 1)
      have h8 := H.mass.nn (θ + π + s)
      have h9 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
      have hc := H.c0n
      have hc1 := H.c0le
      have hg1 := hb (θ + π + s)
      have hg2 := hb' (θ + π + s)
      have ls := lor_pos Q s
      set z := |Q * s| with hz
      have z0 : 0 ≤ z := abs_nonneg _
      have q1 := one_le_six z0 (n := 1) (by norm_num)
      have q2 := one_le_six z0 (n := 0) (by norm_num)
      rw [pow_one] at q1; rw [pow_zero] at q2
      have h11 : (4:ℝ) ^ (p - 1) ≤ 4 ^ p := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hc2 : Pair.c0 e Q ≤ Q ^ 2 * Pair.c0 e Q := le_mul_of_one_le_left hc (one_le_pow₀ H.hQ)
      have hse := sqrt_nonneg e
      rw [sub_zero]
      have t1 : |2 * p * k.R θ (θ + π + s) ^ (p - 1) * (k.rho (θ + π + s) * (k.B θ (θ + π + s) * w.B θ (θ + π + s) *
          g (θ + π + s)))| ≤ gK * 4 ^ p * β * (63 * (√e * Q)) * (lor Q s * U.rho (θ + π + s)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg h6', abs_of_nonneg h3,
          abs_of_nonneg (by linarith : 0 ≤ p)]
        calc _ ≤ 2 * p * k.R θ (θ + π + s) ^ (p - 1) * (U.rho (θ + π + s) * (9 * (Pair.c0 e Q * (1 + z)) * β)) := by gcongr
          _ ≤ Q ^ 2 * k.R θ (θ + π + s) ^ (p - 1) * (U.rho (θ + π + s) * (9 * (Pair.c0 e Q * (1 + z) ^ 6) * β)) := by
              have : 2 * p ≤ Q ^ 2 := by linarith [H.hp]
              gcongr
          _ = 9 * (Q ^ 2 * Pair.c0 e Q) * (k.R θ (θ + π + s) ^ (p - 1) * (1 + z) ^ 6) * (U.rho (θ + π + s) * β) := by ring
          _ ≤ 9 * (7 * (√e * Q)) * (gK * 4 ^ (p - 1) * lor Q s ^ 2) * (U.rho (θ + π + s) * β) := by gcongr
          _ ≤ 9 * (7 * (√e * Q)) * (gK * 4 ^ p * lor Q s) * (U.rho (θ + π + s) * β) := by gcongr
          _ = _ := by ring
      have t2 : |k.R θ (θ + π + s) ^ p * (w.B θ (θ + π + s) * g (θ + π + s) - w.S θ (θ + π + s) * g' (θ + π + s))| ≤
          gK * 4 ^ p * β * (18 * (√e * Q)) * lor Q s := by
        rw [abs_mul, abs_of_nonneg h6]
        calc _ ≤ k.R θ (θ + π + s) ^ p * (Pair.c0 e Q * (1 + z) * β + 11 * √e * (Q * β)) := by
              gcongr
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul]
              gcongr
          _ ≤ k.R θ (θ + π + s) ^ p * (7 * (√e * Q) * (1 + z) ^ 6 * β + 11 * √e * (Q * β) * (1 + z) ^ 6) := by
              have r1 : 11 * √e * (Q * β) ≤ 11 * √e * (Q * β) * (1 + z) ^ 6 := le_mul_of_one_le_right (by positivity) q2
              have r2 := hc2.trans hc1
              have r3 : Pair.c0 e Q * (1 + z) * β ≤ 7 * (√e * Q) * (1 + z) ^ 6 * β := by gcongr
              exact mul_le_mul_of_nonneg_left (add_le_add r3 r1) h6
          _ = 18 * (√e * Q) * β * (k.R θ (θ + π + s) ^ p * (1 + z) ^ 6) := by ring
          _ ≤ 18 * (√e * Q) * β * (gK * 4 ^ p * lor Q s ^ 2) := by gcongr
          _ ≤ 18 * (√e * Q) * β * (gK * 4 ^ p * lor Q s) := by gcongr
          _ = _ := by ring
      exact (abs_add_le _ _).trans (add_le_add t1 t2)
    · rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have a1 := H.mass.win (a := θ + π) (r := 0) hpi
      simp only [sub_zero] at a1
      have a2 := integral_lor_le hQ (-π) π 0
      have a3 : π ≤ winC := by unfold winC; nlinarith [pi_pos]
      have := H.sig0
      calc _ ≤ gK * 4 ^ p * β * (63 * (√e * Q)) * (winC / Q) + gK * 4 ^ p * β * (18 * (√e * Q)) * (winC / Q) := by
            gcongr
            exact a2.trans (by gcongr)
        _ = _ := by unfold cK; ring

end Win
end FixedWidths
