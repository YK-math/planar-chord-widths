module
public import FixedWidths.BLBase

/-!
# The two shell estimates in `W^{1,1}`
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet
open Pair (cK cK_pos)

/-- Size of a difference of two support functions. -/
structure Siz (M Q : ℝ) (U b : Jet) : Prop where
  gM : ∀ t, |b.G t| ≤ M
  g1M : ∀ t, |b.G1 t| ≤ Q * M
  rM : ∀ t, |b.rho t| ≤ Q ^ 2 * M * U.rho t

lemma W_per_all (p : ℝ) (h : Jet) (θ : ℝ) : W p h (θ + 2 * π) = W p h θ := by
  simp only [W, R_per', B_per']
lemma DV_per_all (p : ℝ) (h u : Jet) (θ : ℝ) : DV p h u (θ + 2 * π) = DV p h u θ := by
  simp only [DV, R_per', B_per']
lemma DF_per_all (p : ℝ) (h u : Jet) (θ : ℝ) : DF p h u (θ + 2 * π) = DF p h u θ := by
  simp only [DF, W_per_all, DV_per_all, rho_per]

section disc
variable {p : ℝ} (hp : 2 ≤ p)
include hp

lemma int_w_sin : ∫ s in -π..π, (2 + 2 * cos s) ^ p * sin s = 0 := by
  have := Lk_odd (r := p) (by linarith) ⟨sin, continuous_sin⟩ sin_neg
  rw [Lk_apply] at this
  exact this

lemma int_w_le : ∫ s in -π..π, (2 + 2 * cos s) ^ p ≤ 2 * Zk p := by
  rw [int_w hp]
  have hZ := Zk_pos hp
  have h1 := T_zero_le_self (q := 2 * p + 3) (by linarith)
  have h2 : 0 < 2 * p + 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith

lemma hasDerivAt_DV_one (b : Jet) (θ : ℝ) : HasDerivAt (fun θ => DV p (const 1) b θ)
    (∫ s in -π..π, (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s)) θ := by
  have cw := cont_w hp
  simp only [DV_one hp]
  refine hasDerivAt_param (F := fun θ s => (2 + 2 * cos s) ^ p * (b.f0 (θ + π + s) + b.f0 θ * cos s))
    (F' := fun θ s => (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s))
    (fun θ => by fun_prop) (fun θ s => ?_) ?_ (-π) π θ
  · refine ((((b.d1 (θ + π + s)).comp_add_const (θ + π) s).comp_add_const θ π).fun_add
      ((b.d1 θ).mul_const (cos s))).const_mul _
  · unfold Function.uncurry
    have := cw.comp (continuous_snd (X := ℝ) (Y := ℝ))
    fun_prop

lemma cont_DV_one' (b : Jet) :
    Continuous fun θ => ∫ s in -π..π, (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  unfold Function.uncurry
  have := (cont_w hp).comp (continuous_snd (X := ℝ) (Y := ℝ))
  fun_prop

/-- Averages against the kernel of the disc. -/
lemma abs_avg_w {f : ℝ → ℝ} (cf : Continuous f) {A : ℝ} (hA : ∀ t, |f t| ≤ A) (θ : ℝ) :
    |∫ s in -π..π, (2 + 2 * cos s) ^ p * (f (θ + π + s) + f θ * cos s)| ≤ 4 * A * Zk p := by
  have cw := cont_w hp
  have hpi : -π ≤ π := by linarith [pi_pos]
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine (abs_int_mono (b := fun s => 2 * A * (2 + 2 * cos s) ^ p) hpi (by fun_prop) (by fun_prop)
    fun s _ => ?_).trans ?_
  · rw [abs_mul, abs_of_nonneg (rpow_nonneg (two_add_two_cos_nonneg s) _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (two_add_two_cos_nonneg s) _)
    have h1 : |f θ * cos s| ≤ A := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans (hA θ)
    linarith [abs_add_le (f (θ + π + s)) (f θ * cos s), hA (θ + π + s)]
  · rw [intervalIntegral.integral_const_mul]
    nlinarith [int_w_le hp]

end disc

namespace Win
variable {p e Q : ℝ} {U w : Jet} (H : Win p e Q U w)
include H

lemma tri {M : ℝ} {b : Jet} (S : Siz M Q U b) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    Tri M p e Q U ((const 1).lin y w) b :=
  ⟨H.near y hy, H.mass, H.hp, H.kU y hy, S.gM, S.g1M, S.rM⟩

lemma tri0 {M : ℝ} {b : Jet} (S : Siz M Q U b) : Tri M p e Q U (const 1) b := by
  simpa only [lin_zero] using H.tri S (y := 0) (by simp)

lemma U1 (t : ℝ) : 1 ≤ U.rho t := by
  have := H.kU 0 (by simp) t
  rwa [lin_zero, rho_one] at this

/-- `DV` for a difference of support functions. -/
lemma DV_near {M : ℝ} {b : Jet} (S : Siz M Q U b) (θ : ℝ) :
    |DV p ((const 1).lin 1 w) b θ - DV p (const 1) b θ| ≤ 37814 * cK * (√e * Q) * M * Zk p := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have hM := (H.tri0 S).M0
  have h := mv01 (fun y => hasDerivAt_DV (const 1) b w y θ hp)
    (C := 2701 * (Q ^ 2 * M) * Pair.c0 e Q * (gK * 4 ^ p) * (winC / Q)) fun y hy => by
      rw [D2V_symm _ _ _ _ hp]
      exact (H.tri S hy).abs_D2V_small _ θ H.c0n fun s _ => H.w_B θ s
  rw [lin_zero] at h
  have h3 := pow_le_Zk hp H.hQ H.hp
  have h5 := H.c0le
  have hZ := Zk_pos hp
  have := H.sig0
  calc _ ≤ _ := h
    _ = 2701 * (Q ^ 2 * Pair.c0 e Q) * M * cK * (4 ^ p / Q) := by unfold cK; ring
    _ ≤ 2701 * (7 * (√e * Q)) * M * cK * (2 * Zk p) := by gcongr
    _ = _ := by ring

lemma DV1_le {M : ℝ} {b : Jet} (S : Siz M Q U b) (θ : ℝ) :
    |DV p (const 1) b θ| ≤ 84 * cK * M * Zk p := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have T := H.tri0 S
  have hM := T.M0
  have h3 := pow_le_Zk hp H.hQ H.hp
  calc _ ≤ _ := T.abs_DV_f_le θ
    _ = 42 * M * cK * (4 ^ p / Q) := by unfold cK; ring
    _ ≤ 42 * M * cK * (2 * Zk p) := by gcongr
    _ = _ := by ring

lemma DV1'_le {M : ℝ} {b : Jet} (S : Siz M Q U b) (θ : ℝ) :
    |∫ s in -π..π, (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s)| ≤ Q * (84 * cK * M * Zk p) := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have gk := gK_pos
  have T := H.tri0 S
  have hM := T.M0
  have h3 := pow_le_Zk hp H.hQ H.hp
  have cw := cont_w hp
  have hpi : -π ≤ π := by linarith [pi_pos]
  have e1 : ∫ s in -π..π, (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s) =
      ∫ s in -π..π, (2 + 2 * cos s) ^ p * b.S θ (θ + π + s) := by
    have e2 : ∀ s, (2 + 2 * cos s) ^ p * b.S θ (θ + π + s) =
        (2 + 2 * cos s) ^ p * (b.f1 (θ + π + s) + b.f1 θ * cos s) - b.f0 θ * ((2 + 2 * cos s) ^ p * sin s) := fun s => by
      have e : θ + π + s - θ = s + π := by ring
      simp only [Jet.S, e, cos_add_pi, sin_add_pi]; ring
    simp only [e2]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, int_w_sin hp,
      mul_zero, sub_zero]
  rw [e1]
  refine (abs_int_mono (b := fun s => 42 * M * Q * (gK * 4 ^ p) * lor Q (s - 0)) hpi
    (by fun_prop) (by fun_prop) fun s hs => ?_).trans ?_
  · have h1 := T.toNearQ.weight (a := p) (by linarith) (by linarith [T.hp]) (by linarith [T.hp]) θ (abs_le.mpr hs)
    rw [R_one] at h1
    have h2 := b.abs_S_siz (θ := θ) (s := s) H.hQ
    have h2' := T.siz_le θ s
    have h6 := rpow_nonneg (two_add_two_cos_nonneg s) p
    have h7 := one_le_six (abs_nonneg (Q * s)) (n := 2) (by norm_num)
    have h9 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
    rw [abs_mul, abs_of_nonneg h6, sub_zero]
    calc _ ≤ (2 + 2 * cos s) ^ p * (Q * (1 + |Q * s|) * (42 * M * (1 + |Q * s|))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = 42 * M * Q * ((2 + 2 * cos s) ^ p * (1 + |Q * s|) ^ 2) := by ring
      _ ≤ 42 * M * Q * ((2 + 2 * cos s) ^ p * (1 + |Q * s|) ^ 6) := by gcongr
      _ ≤ 42 * M * Q * (gK * 4 ^ p * lor Q s ^ 2) := by gcongr
      _ ≤ 42 * M * Q * (gK * 4 ^ p * lor Q s) := by gcongr
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul]
    have a2 := integral_lor_le hQ (-π) π 0
    have a3 : π ≤ winC := by unfold winC; nlinarith [pi_pos]
    calc _ ≤ 42 * M * Q * (gK * 4 ^ p) * (winC / Q) := by gcongr; exact a2.trans (by gcongr)
      _ = 42 * M * Q * cK * (4 ^ p / Q) := by unfold cK; ring
      _ ≤ 42 * M * Q * cK * (2 * Zk p) := by gcongr
      _ = _ := by ring

/-- The common constant of the shell estimates. -/
noncomputable def _root_.FixedWidths.cS : ℝ := 757344 * cK + 24
omit H in
lemma _root_.FixedWidths.cS_pos : 0 < cS := by have := cK_pos; unfold cS; positivity

lemma Q2m : Q ^ 2 / (2 * p + 2) ≤ 2 := by
  have := H.p2
  rw [div_le_iff₀ (by linarith), H.hp]; linarith

/-- Shell estimate for a difference of support functions. -/
theorem shell_U {M : ℝ} {b : Jet} (S : Siz M Q U b) (v : Jet) :
    |∫ t in (0:ℝ)..2 * π, v.f0 t * (DF p ((const 1).lin 1 w) b t - DF p (const 1) b t)| ≤
      cS * (√e * Q) * Zk p * M * B1 Q v := by
  have hQ := H.Q0
  have hp := H.p2
  have ck := cK_pos
  have hM := (H.tri0 S).M0
  have hZ := Zk_pos hp
  have hs := H.sig0
  have hB := B1_nonneg hQ v
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  have hm : 0 < 2 * p + 2 := by linarith
  have cW : Continuous fun θ => W p ((const 1).lin 1 w) θ := cont_W _ hp continuous_id
  have cD : ∀ k, Continuous fun θ => DV p k b θ := fun k => k.cont_DV b hp continuous_id
  have k3 := H.int_rho_sub v (hasDerivAt_DV_one hp b) (cont_DV_one' hp b) (by
      have := DV_per_all p (const 1) b 0; rwa [zero_add] at this) (H.DV1_le S) (H.DV1'_le S)
  set K := (const 1).lin 1 w with hK
  have e1 : ∀ t, v.f0 t * (DF p K b t - DF p (const 1) b t) =
      v.f0 t * ((W p K t - Zk p) / (2 * p + 2) * b.rho t + K.rho t * (DV p K b t - DV p (const 1) b t)) +
        (K.rho t - 1) * (v.f0 t * DV p (const 1) b t) := fun t => by
    rw [DF, DF_one]; ring
  simp only [e1]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by have := cD (const 1); fun_prop : Continuous _).intervalIntegrable _ _)]
  have k1 : |∫ t in (0:ℝ)..2 * π, v.f0 t * ((W p K t - Zk p) / (2 * p + 2) * b.rho t +
      K.rho t * (DV p K b t - DV p (const 1) b t))| ≤ 37842 * cK * (√e * Q) * M * Zk p * (20 * B1 Q v) := by
    refine (abs_int_mono (b := fun t => 37842 * cK * (√e * Q) * M * Zk p * (U.rho t * |v.f0 t|)) h2
      (by have := cD K; have := cD (const 1); fun_prop) (by fun_prop) fun t _ => ?_).trans ?_
    · have a1 := H.W_near t
      have a2 := H.DV_near S t
      have a3 := S.rM t
      have a4 := H.kU 1 (by simp) t
      have a5 := H.n1.toNear.nn t
      have a6 := H.Q2m
      have a7 := H.mass.nn t
      rw [abs_mul]
      have b1 : |(W p K t - Zk p) / (2 * p + 2) * b.rho t| ≤ 28 * cK * (√e * Q) * M * Zk p * U.rho t := by
        rw [abs_mul, abs_div, abs_of_pos hm]
        calc _ ≤ 14 * cK * (√e * Q) * Zk p / (2 * p + 2) * (Q ^ 2 * M * U.rho t) := by gcongr
          _ = 14 * cK * (√e * Q) * Zk p * M * U.rho t * (Q ^ 2 / (2 * p + 2)) := by ring
          _ ≤ 14 * cK * (√e * Q) * Zk p * M * U.rho t * 2 := by gcongr
          _ = _ := by ring
      have b2 : |K.rho t * (DV p K b t - DV p (const 1) b t)| ≤ U.rho t * (37814 * cK * (√e * Q) * M * Zk p) := by
        rw [abs_mul, abs_of_nonneg a5]; gcongr
      calc _ ≤ |v.f0 t| * (28 * cK * (√e * Q) * M * Zk p * U.rho t + U.rho t * (37814 * cK * (√e * Q) * M * Zk p)) := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add b1 b2)
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]
      have := H.int_absU v
      gcongr
  refine (abs_add_le _ _).trans ((add_le_add k1 k3).trans ?_)
  have : 0 ≤ (√e * Q) * Zk p * M * B1 Q v := by positivity
  unfold cS
  nlinarith

/-- Shell estimate for a Lipschitz function. -/
theorem shell_H {β : ℝ} {b : Jet} (hb : ∀ t, |b.f0 t| ≤ β) (hb' : ∀ t, |b.f1 t| ≤ Q * β) (v : Jet) :
    |∫ t in (0:ℝ)..2 * π, v.f0 t * (DF p ((const 1).lin 1 w) b t - DF p (const 1) b t)| ≤
      cS * (√e * Q) * Zk p * β * B1 Q v := by
  have hQ := H.Q0
  have hQ1 := H.hQ
  have hp := H.p2
  have ck := cK_pos
  have hM : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  have hZ := Zk_pos hp
  have hs := H.sig0
  have hB := B1_nonneg hQ v
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  have hm : 0 < 2 * p + 2 := by linarith
  have cW : Continuous fun θ => W p ((const 1).lin 1 w) θ := cont_W _ hp continuous_id
  have cD : ∀ k, Continuous fun θ => DV p k b θ := fun k => k.cont_DV b hp continuous_id
  have k3 := H.int_rho_sub v (hasDerivAt_DV_one hp b) (cont_DV_one' hp b) (by
      have := DV_per_all p (const 1) b 0; rwa [zero_add] at this)
      (A := 4 * β * Zk p) (fun t => by rw [DV_one hp]; exact abs_avg_w hp b.c0 hb t)
      (fun t => (abs_avg_w hp b.c1 hb' t).trans (le_of_eq (by ring)))
  have aN : ∀ θ, _ := fun θ => H.avg_near θ (g := fun α => b.f0 α - b.f0 θ * cos (α - θ))
    (g' := fun α => b.f1 α + b.f0 θ * sin (α - θ))
    (fun α => ((b.d1 α).fun_sub ((((hasDerivAt_id α).sub_const θ).cos).const_mul (b.f0 θ))).congr_deriv (by
      simp)) (by fun_prop)
    (fun t => by
      have : t + 2 * π - θ = t - θ + 2 * π := by ring
      simp only [b.per, this, cos_add_two_pi]) (β := 2 * β)
    (fun t => by
      have : |b.f0 θ * cos (t - θ)| ≤ β := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hb θ)
      linarith [abs_sub (b.f0 t) (b.f0 θ * cos (t - θ)), hb t])
    (fun t => by
      have : |b.f0 θ * sin (t - θ)| ≤ β := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hb θ)
      have := le_mul_of_one_le_left hM hQ1
      linarith [abs_add_le (b.f1 t) (b.f0 θ * sin (t - θ)), hb' t])
  set K := (const 1).lin 1 w with hK
  set J : Jet → ℝ → ℝ := fun h θ => ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * sin (α - θ)) with hJ
  set Y : Jet → ℝ → ℝ := fun h θ => ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * (b.f0 α - b.f0 θ * cos (α - θ))) with hY
  have kk : ∀ h : Jet, Continuous fun z : ℝ × ℝ => h.R z.1 z.2 ^ p := fun h => h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  have k1 : ∀ (h : Jet) θ, Continuous fun α => h.R θ α ^ p := fun h θ => h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  have cJ : ∀ h, Continuous (J h) := fun h => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by have := kk h; unfold Function.uncurry; fun_prop) _ _
  have cY : ∀ h, Continuous (Y h) := fun h => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by have := kk h; unfold Function.uncurry; fun_prop) _ _
  have hD : ∀ h θ, DV p h b θ = Y h θ - b.f1 θ * J h θ := fun h θ => by
    have := k1 h θ
    rw [hY, hJ]; beta_reduce
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun α _ => by simp only [B]; ring
  have hW : ∀ (h : Jet) θ, HasDerivAt (fun θ => W p h θ / (2 * p + 2)) (-(h.rho θ * J h θ)) θ := fun h θ =>
    ((h.hasDerivAt_W_left θ hp).div_const _).congr_deriv (by rw [hJ]; field_simp)
  have Jo : ∀ θ, J (const 1) θ = 0 := fun θ => by
    rw [hJ]; beta_reduce
    rw [shift_int (fun t => by
      have : t + 2 * π - θ = t - θ + 2 * π := by ring
      simp only [R_per, rho_per, this, sin_add_two_pi]) θ]
    have : ∀ s, (const 1).R θ (θ + π + s) ^ p * ((const 1).rho (θ + π + s) * sin (θ + π + s - θ)) =
        -((2 + 2 * cos s) ^ p * sin s) := fun s => by
      have e : θ + π + s - θ = s + π := by ring
      rw [R_one, rho_one, e, sin_add_pi]; ring
    simp only [this]
    rw [intervalIntegral.integral_neg, int_w_sin hp, neg_zero]
  have Yo : ∀ θ, Y (const 1) θ = DV p (const 1) b θ := fun θ => by rw [hD, Jo, mul_zero, sub_zero]
  have cYK := cY K
  have cJK := cJ K
  have key := integral_deriv_per (G := fun t => W p K t / (2 * p + 2) * (v.f0 t * b.f1 t))
    (G' := fun t => -(K.rho t * J K t) * (v.f0 t * b.f1 t) + W p K t / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t))
    (fun t => (hW K t).fun_mul ((v.d1 t).fun_mul (b.d2 t))) (by fun_prop) (by
      have a := W_per_all p K 0; have c := v.per 0; have d := b.per1 0
      rw [zero_add] at a c d; simp only [a, c, d])
  have key1 := integral_deriv_per (G := fun t => Zk p / (2 * p + 2) * (v.f0 t * b.f1 t))
    (G' := fun t => Zk p / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t))
    (fun t => ((v.d1 t).fun_mul (b.d2 t)).const_mul _) (by fun_prop) (by
      have c := v.per 0; have d := b.per1 0
      rw [zero_add] at c d; simp only [c, d])
  have c1 := cD K
  have c2 := cD (const 1)
  have c3 := cY (const 1)
  have cd1 : Continuous fun t => DF p K b t := cont_DF hp K b continuous_id
  have cd2 : Continuous fun t => DF p (const 1) b t := cont_DF hp (const 1) b continuous_id
  have e0 : ∀ x : ℝ, x = x - (∫ t in (0:ℝ)..2 * π, (-(K.rho t * J K t) * (v.f0 t * b.f1 t) +
      W p K t / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t))) +
      ∫ t in (0:ℝ)..2 * π, Zk p / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t) := fun x => by
    rw [key, key1, sub_zero, add_zero]
  rw [e0 (∫ t in (0:ℝ)..2 * π, v.f0 t * _), ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have e1 : ∀ t, v.f0 t * (DF p K b t - DF p (const 1) b t) - (-(K.rho t * J K t) * (v.f0 t * b.f1 t) +
      W p K t / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t)) + Zk p / (2 * p + 2) * (v.f1 t * b.f1 t + v.f0 t * b.f2 t) =
      ((W p K t - Zk p) / (2 * p + 2) * (v.f0 t * b.f0 t - v.f1 t * b.f1 t) +
        v.f0 t * (K.rho t * (Y K t - Y (const 1) t))) + (K.rho t - 1) * (v.f0 t * DV p (const 1) b t) := fun t => by
    rw [DF, DF_one, hD K, Yo]; simp only [rho]; ring
  simp only [e1]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have j1 : |∫ t in (0:ℝ)..2 * π, (W p K t - Zk p) / (2 * p + 2) * (v.f0 t * b.f0 t - v.f1 t * b.f1 t)| ≤
      28 * cK * (√e * Q) * Zk p * β * B1 Q v := by
    refine (abs_int_mono (b := fun t => 14 * cK * (√e * Q) * Zk p / (2 * p + 2) * (β * |v.f0 t| + Q * β * |v.f1 t|)) h2
      (by fun_prop) (by fun_prop) fun t _ => ?_).trans ?_
    · have a1 := H.W_near t
      rw [abs_mul, abs_div, abs_of_pos hm]
      gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, mul_comm β, mul_comm (Q * β)]
      have := hb t; have := hb' t
      gcongr
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have i0 : 0 ≤ ∫ t in (0:ℝ)..2 * π, |v.f0 t| := intervalIntegral.integral_nonneg h2 fun t _ => abs_nonneg _
      have a6 := H.Q2m
      calc _ ≤ 14 * cK * (√e * Q) * Zk p / (2 * p + 2) * (Q ^ 2 * β * (∫ t in (0:ℝ)..2 * π, |v.f0 t|) +
            Q * β * ∫ t in (0:ℝ)..2 * π, |v.f1 t|) := by
              gcongr; exact le_mul_of_one_le_left hM (one_le_pow₀ hQ1)
        _ = 14 * cK * (√e * Q) * Zk p * β * B1 Q v * (Q ^ 2 / (2 * p + 2)) := by unfold B1; field_simp
        _ ≤ 14 * cK * (√e * Q) * Zk p * β * B1 Q v * 2 := by gcongr
        _ = _ := by ring
  have j2 : |∫ t in (0:ℝ)..2 * π, v.f0 t * (K.rho t * (Y K t - Y (const 1) t))| ≤
      324 * cK * (√e * Q) * β * Zk p * (20 * B1 Q v) := by
    refine (abs_int_mono (b := fun t => 324 * cK * (√e * Q) * β * Zk p * (U.rho t * |v.f0 t|)) h2
      (by fun_prop) (by fun_prop) fun t _ => ?_).trans ?_
    · have a4 := H.kU 1 (by simp) t
      have a5 := H.n1.toNear.nn t
      rw [abs_mul, abs_mul, abs_of_nonneg a5]
      calc _ ≤ |v.f0 t| * (U.rho t * (162 * cK * (√e * Q) * (2 * β) * Zk p)) := by
            gcongr
            · exact H.mass.nn t
            · exact aN t
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]
      have := H.int_absU v
      gcongr
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add j1 j2)) k3).trans ?_)
  have : 0 ≤ (√e * Q) * Zk p * β * B1 Q v := by positivity
  unfold cS
  nlinarith

end Win
end FixedWidths
