module
public import FixedWidths.BLCore

/-!
# Splitting the difference into a smoothed part and a high-frequency part
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet

lemma Jet.trig_split (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    trig (fun l => a l + b l) n x = (trig a n x).lin 1 (trig b n x) := by
  refine ext' fun t => ?_
  rw [lin_f0, trig_f0, trig_f0, trig_f0, one_mul, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (N : ℕ)

/-- The smoothed part. -/
noncomputable def sN : Jet := conv Y.f Y.cf' (trig (fun l => tm p l * (tm p l * cc N l)) (nn N) 0)
/-- The high-frequency part. -/
noncomputable def rN : Jet := conv Y.f Y.cf' (trig (fun l => (1 - tm p l * tm p l) * cc N l) (nn N) 0)

include Y in
lemma Qp : 0 < Q := by linarith [Y.hQ]
include Y in
lemma p2 : 2 ≤ p := by linarith [Y.hQ7, Y.hp]

variable {cc nn} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
include hφ in
lemma fN_split : Y.fN N = (Y.sN cc nn N).lin 1 (Y.rN cc nn N) := by
  rw [fN, sN, rN, ← conv_lin, hφ, ← trig_split]
  congr 2
  funext l; ring

lemma win {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Win p e Q (Y.U N) (Y.wx N x) where
  near y hy := Y.nearQ N hx hy
  kU y hy t := Y.kk_le N t hx hy
  mass := Y.mass N
  hp := Y.hp
  e0 := Y.e0
  w0 t := Y.wx_f0 N t hx
  w1 t := Y.wx_f1 N t hx

include Y in
lemma sig_pos : 0 < √e * Q := (Y.win 0 (x := 0) (by simp)).sig0
include Y in
lemma sig_le : √e * Q ≤ 1 := (Y.win 0 (x := 0) (by simp)).sig

include hφ in
/-- The linearised weak identity, with the two parts treated separately. -/
theorem linear (v : Jet) {Xs Xr : ℝ}
    (hs : ∀ N, ∀ x ∈ Icc (0:ℝ) 1, |∫ θ in (0:ℝ)..2 * π, (Y.sN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ Xs)
    (hr : ∀ N, ∀ x ∈ Icc (0:ℝ) 1, |∫ θ in (0:ℝ)..2 * π, (Y.rN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ Xr) :
    |∫ θ in (0:ℝ)..2 * π, Y.f θ * DF p (const 1) v θ| ≤ Xs + Xr + |Λ v.f0| := by
  have hp := Y.p2
  have step : ∀ N, |(∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (Y.H1 N) θ) - (∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (Y.H0 N) θ) -
      ∫ θ in (0:ℝ)..2 * π, (Y.fN N).f0 θ * DF p (const 1) v θ| ≤ Xs + Xr := fun N => by
    rw [H1_eq]
    refine abs_F_sub_le hp (Y.H0 N) v (Y.fN N) fun x hx => ?_
    have e1 : (Y.H0 N).lin x (Y.fN N) = (const 1).lin 1 (Y.wx N x) := (Y.kk_one N x).symm
    have c1 : Continuous fun θ => DF p ((const 1).lin 1 (Y.wx N x)) v θ := cont_DF hp _ v continuous_id
    have c2 : Continuous fun θ => DF p (const 1) v θ := cont_DF hp _ v continuous_id
    rw [e1, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have e2 : ∀ θ, (Y.fN N).f0 θ * DF p ((const 1).lin 1 (Y.wx N x)) v θ - (Y.fN N).f0 θ * DF p (const 1) v θ =
        (Y.sN cc nn N).f0 θ * (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ) +
        (Y.rN cc nn N).f0 θ * (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ) := fun θ => by
      rw [Y.fN_split N hφ, lin_f0]; ring
    simp only [e2]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact (abs_add_le _ _).trans (add_le_add (hs N x hx) (hr N x hx))
  have h1 := (Y.weak v.f0 v.c0 v.per).sub (Y.tendsto_int (cont_DF hp (const 1) v continuous_id))
  have h2 := le_of_tendsto h1.abs (Eventually.of_forall fun N => step N)
  simp only [id_eq] at h2
  have h3 := abs_le.1 h2
  have h4 := le_abs_self (Λ v.f0)
  have h5 := neg_abs_le (Λ v.f0)
  rw [abs_le]; constructor <;> linarith [h3.1, h3.2]

/-- The normalised linear functional. -/
noncomputable def Dl (v : Jet) : ℝ := (2 * p + 2) / Zk p * ∫ θ in (0:ℝ)..2 * π, Y.f θ * DF p (const 1) v θ

lemma Dl_le (v : Jet) {X A A' : ℝ} (hA : ∀ t, |v.f0 t| ≤ A) (hA' : ∀ t, |v.f1 t| ≤ A')
    (h : |∫ θ in (0:ℝ)..2 * π, Y.f θ * DF p (const 1) v θ| ≤ X * Zk p + |Λ v.f0|) :
    |Y.Dl v| ≤ (2 * p + 2) * X + E * (A + A') := by
  have hp := Y.p2
  have hZ := Zk_pos hp
  have hm : 0 < 2 * p + 2 := by linarith
  rw [Dl, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (2 * p + 2) / Zk p * (X * Zk p + Zk p / (2 * p + 2) * (E * (A + A'))) := by
        gcongr; exact h.trans (by gcongr; exact Y.bl v A A' hA hA')
    _ = _ := by field_simp

/-- The bootstrap hypotheses. -/
structure Boot (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (M B : ℝ) : Prop where
  s : ∀ N, Siz M Q (Y.U N) (Y.sN cc nn N)
  r : ∀ N, B1 Q (Y.rN cc nn N) ≤ B

variable {M B : ℝ} (Z : Y.Boot cc nn M B)
include Z
lemma Boot.M0 : 0 ≤ M := (abs_nonneg _).trans ((Z.s 0).gM 0)
lemma Boot.B0 : 0 ≤ B := (B1_nonneg Y.Qp _).trans (Z.r 0)

lemma Boot.s_tri (v : Jet) (N : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |∫ θ in (0:ℝ)..2 * π, (Y.sN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ 2 * cE * (e * Q ^ 2) * M * NY Q v * Zk p := by
  have hp := Y.p2
  have c1 : Continuous fun θ => DF p ((const 1).lin 1 (Y.wx N x)) v θ := cont_DF hp _ v continuous_id
  have c2 : Continuous fun θ => DF p (const 1) v θ := cont_DF hp _ v continuous_id
  have h := abs_DF_sub_le hp (const 1) (Y.sN cc nn N) v (Y.wx N x) fun y hy =>
    ((Y.win N hx).tri (Z.s N) hy).trilinear v (Y.wx N x) fun t => Y.wx_f0 N t hx
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine h.trans ?_
  have := pow_le_Zk hp Y.hQ Y.hp
  have := Z.M0 Y; have := cE_pos; have := Y.e0; have := Y.Qp; have := v.NY_nonneg Y.Qp
  calc _ ≤ cE * (e * Q ^ 2) * (2 * Zk p) * M * NY Q v := by gcongr
    _ = _ := by ring

lemma Boot.s_U (v : Jet) (N : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |∫ θ in (0:ℝ)..2 * π, (Y.sN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ cS * (√e * Q) * M * B1 Q v * Zk p := by
  have hp := Y.p2
  have c1 : ∀ v, Continuous fun θ => DF p ((const 1).lin 1 (Y.wx N x)) v θ := fun v => cont_DF hp _ v continuous_id
  have c2 : ∀ v, Continuous fun θ => DF p (const 1) v θ := fun v => cont_DF hp _ v continuous_id
  have c1a := c1 v; have c1b := c1 (Y.sN cc nn N); have c2a := c2 v; have c2b := c2 (Y.sN cc nn N)
  have h := (Y.win N hx).shell_U (Z.s N) v
  simp only [mul_sub] at h ⊢
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h ⊢
  rw [DF_adj hp, DF_adj hp (const 1)]
  exact h.trans (le_of_eq (by ring))

lemma Boot.r_U (v : Jet) {A : ℝ} (hv : ∀ N, Siz A Q (Y.U N) v) (N : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |∫ θ in (0:ℝ)..2 * π, (Y.rN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ cS * (√e * Q) * A * B * Zk p := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ((hv 0).gM 0)
  have := cS_pos; have := Y.sig_pos; have := Zk_pos Y.p2
  refine ((Y.win N hx).shell_U (hv N) _).trans ?_
  calc _ ≤ cS * (√e * Q) * Zk p * A * B := by gcongr; exact Z.r N
    _ = _ := by ring

lemma Boot.r_H (v : Jet) {β : ℝ} (hb : ∀ t, |v.f0 t| ≤ β) (hb' : ∀ t, |v.f1 t| ≤ Q * β) (N : ℕ) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : |∫ θ in (0:ℝ)..2 * π, (Y.rN cc nn N).f0 θ *
      (DF p ((const 1).lin 1 (Y.wx N x)) v θ - DF p (const 1) v θ)| ≤ cS * (√e * Q) * β * B * Zk p := by
  have hA : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  have := cS_pos; have := Y.sig_pos; have := Zk_pos Y.p2
  refine ((Y.win N hx).shell_H hb hb' _).trans ?_
  calc _ ≤ cS * (√e * Q) * Zk p * β * B := by gcongr; exact Z.r N
    _ = _ := by ring

include hφ
/-- High-frequency tests in the mean. -/
theorem Boot.high1 (v : Jet) {β : ℝ} (hb : ∀ t, |v.f0 t| ≤ β) (hb' : ∀ t, |v.f1 t| ≤ Q * β) :
    |Y.Dl v| ≤ (2 * p + 2) * (cS * (√e * Q) * M * B1 Q v + cS * (√e * Q) * β * B) + E * (β + Q * β) :=
  Y.Dl_le v hb hb' ((Y.linear hφ v (Z.s_U Y v) (Z.r_H Y v hb hb')).trans (le_of_eq (by ring)))

/-- High-frequency tests at a point. -/
theorem Boot.high2 (v : Jet) {β : ℝ} (hb : ∀ t, |v.f0 t| ≤ β) (hb' : ∀ t, |v.f1 t| ≤ Q * β) :
    |Y.Dl v| ≤ (2 * p + 2) * (2 * cE * (e * Q ^ 2) * M * NY Q v + cS * (√e * Q) * β * B) + E * (β + Q * β) :=
  Y.Dl_le v hb hb' ((Y.linear hφ v (Z.s_tri Y v) (Z.r_H Y v hb hb')).trans (le_of_eq (by ring)))

/-- Low-frequency tests. -/
theorem Boot.low (v : Jet) {A A0 A1 : ℝ} (hv : ∀ N, Siz A Q (Y.U N) v) (h0 : ∀ t, |v.f0 t| ≤ A0) (h1 : ∀ t, |v.f1 t| ≤ A1) :
    |Y.Dl v| ≤ (2 * p + 2) * (2 * cE * (e * Q ^ 2) * M * NY Q v + cS * (√e * Q) * A * B) + E * (A0 + A1) :=
  Y.Dl_le v h0 h1 ((Y.linear hφ v (Z.s_tri Y v) (Z.r_U Y v hv)).trans (le_of_eq (by ring)))
omit Z hφ

/-- The functional on a trigonometric polynomial. -/
lemma Dl_trig (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : Y.Dl (trig a n y) =
    ∑ l ∈ range n, Phi (2 * p + 3) l * a l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  have hf := Y.cf'
  have hZ := Zk_pos Y.p2
  have hm : 0 < 2 * p + 2 := by linarith [Y.p2]
  have e : ∀ t, Y.f t * DF p (const 1) (trig a n y) t = Zk p / (2 * p + 2) *
      ∑ l ∈ range n, Phi (2 * p + 3) l * a l * (Y.f t * cos (l * (t - y))) := fun t => by
    rw [DF_trig Y.p2, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  rw [Dl]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]
  rw [← mul_assoc, show (2 * p + 2) / Zk p * (Zk p / (2 * p + 2)) = 1 by
    rw [div_mul_div_comm, mul_comm, div_self (by positivity)], one_mul]

/-- Convolutions of the difference with a trigonometric polynomial. -/
lemma conv_trig (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : (conv Y.f Y.cf' (trig a n 0)).f0 y =
    ∑ l ∈ range n, a l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  have hf := Y.cf'
  show ∫ t in (0:ℝ)..2 * π, Y.f t * (trig a n 0).f0 (y - t) = _
  have e : ∀ t, Y.f t * (trig a n 0).f0 (y - t) = ∑ l ∈ range n, a l * (Y.f t * cos (l * (t - y))) := fun t => by
    rw [trig_f0, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [show (l:ℝ) * (y - t - 0) = -(l * (t - y)) by ring, cos_neg]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]
end BPair
end FixedWidths
