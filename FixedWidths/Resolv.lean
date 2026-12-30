module
public import FixedWidths.BLShell

/-!
# A smoothing multiplier

`TR p u g w` says that `u = (1 - m⁻¹ ∂²)⁻¹ g` and `w = T g`, `m = 2p + 2`, where `T` has the multiplier
`1 + Φ_l / (m + l²)`.  The operator `T` is bounded in `L^∞` and `L¹` and gains two derivatives.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

section ode
variable {w g : ℝ → ℝ} {c : ℝ} (hw : ∀ t, HasDerivAt w (g t - c * w t) t) (pw : ∀ t, w (t + 2 * π) = w t)
include hw pw

lemma ode_sup (hc : c ≠ 0) {A : ℝ} (hA : ∀ t, |g t| ≤ A) (t : ℝ) : |w t| ≤ A / |c| := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hper : Function.Periodic (fun t => |w t|) (2 * π) := fun t => by simp only [pw]
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 two_pi_pos.le) cw.abs.continuousOn
  have hm : ∀ t, |w t| ≤ |w x| := fun t => by
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ two_pi_pos t
    have h1 : |w t| = |w y| := he
    rw [h1]; exact hx (Ico_subset_Icc_self hy)
  refine (hm t).trans ?_
  have h0 : g x - c * w x = 0 := by
    rcases le_total 0 (w x) with h | h
    · refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun y => ?_) (hw x)
      have := hm y; rw [abs_of_nonneg h] at this; exact (le_abs_self _).trans this
    · refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun y => ?_) (hw x)
      have := hm y; rw [abs_of_nonpos h] at this
      show w x ≤ w y
      linarith [neg_abs_le (w y)]
  have h1 : c * w x = g x := by linarith
  rw [le_div_iff₀ (abs_pos.2 hc), mul_comm, ← abs_mul, h1]; exact hA x

lemma ode_L1 (hc : c ≠ 0) (cg : Continuous g) :
    ∫ t in (0:ℝ)..2 * π, |w t| ≤ (∫ t in (0:ℝ)..2 * π, |g t|) / |c| := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have h2 : (0:ℝ) ≤ 2 * π := two_pi_pos.le
  rw [le_div_iff₀ (abs_pos.2 hc)]
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / (|c| * (2 * π)) with hε
  have ha := abs_pos.2 hc
  have ε0 : 0 < ε := by positivity
  have sp : ∀ t, 0 < w t ^ 2 + ε ^ 2 := fun t => by positivity
  have sq : ∀ t, 0 < √(w t ^ 2 + ε ^ 2) := fun t => sqrt_pos.2 (sp t)
  have key := integral_deriv_per (G := fun t => √(w t ^ 2 + ε ^ 2))
    (G' := fun t => w t * (g t - c * w t) / √(w t ^ 2 + ε ^ 2)) (fun t => by
      refine ((((hw t).fun_pow 2).add_const (ε ^ 2)).sqrt (sp t).ne').congr_deriv ?_
      have := (sq t).ne'
      field_simp; push_cast; ring)
    (by
      have : ∀ t, √(w t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sq t).ne'
      fun_prop (disch := assumption)) (by have := pw 0; rw [zero_add] at this; simp only [this])
  have cq : Continuous fun t => w t ^ 2 / √(w t ^ 2 + ε ^ 2) := by
    have : ∀ t, √(w t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sq t).ne'
    fun_prop (disch := assumption)
  have cq' : Continuous fun t => w t * g t / √(w t ^ 2 + ε ^ 2) := by
    have : ∀ t, √(w t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sq t).ne'
    fun_prop (disch := assumption)
  have k2 : c * ∫ t in (0:ℝ)..2 * π, w t ^ 2 / √(w t ^ 2 + ε ^ 2) =
      ∫ t in (0:ℝ)..2 * π, w t * g t / √(w t ^ 2 + ε ^ 2) := by
    have : ∀ t, w t * (g t - c * w t) / √(w t ^ 2 + ε ^ 2) =
        w t * g t / √(w t ^ 2 + ε ^ 2) - c * (w t ^ 2 / √(w t ^ 2 + ε ^ 2)) := fun t => by ring
    simp only [this] at key
    rw [intervalIntegral.integral_sub (cq'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at key
    linarith
  have wle : ∀ t, |w t| ≤ √(w t ^ 2 + ε ^ 2) := fun t => abs_le_sqrt (by nlinarith)
  have k3 : |∫ t in (0:ℝ)..2 * π, w t * g t / √(w t ^ 2 + ε ^ 2)| ≤ ∫ t in (0:ℝ)..2 * π, |g t| :=
    abs_int_mono h2 cq' cg.abs fun t _ => by
      rw [abs_div, abs_of_pos (sq t), div_le_iff₀ (sq t), abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (wle t) (abs_nonneg _)
  have k4 : ∫ t in (0:ℝ)..2 * π, (|w t| - ε) ≤ ∫ t in (0:ℝ)..2 * π, w t ^ 2 / √(w t ^ 2 + ε ^ 2) := by
    refine intervalIntegral.integral_mono_on h2 ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (cq.intervalIntegrable _ _) fun t _ => ?_
    rw [le_div_iff₀ (sq t)]
    have h1 : √(w t ^ 2 + ε ^ 2) ≤ |w t| + ε := by
      refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq (by positivity : 0 ≤ |w t| + ε))
      nlinarith [sq_abs (w t), abs_nonneg (w t)]
    have h3 := sq_abs (w t)
    rcases le_total ε |w t| with h | h
    · nlinarith
    · nlinarith [sq t]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at k4
  rw [← k2, abs_mul] at k3
  have k5 := le_abs_self (∫ t in (0:ℝ)..2 * π, w t ^ 2 / √(w t ^ 2 + ε ^ 2))
  have k6 : 2 * π * ε * |c| = η := by rw [hε]; field_simp
  nlinarith

end ode

section res
variable {a : ℝ} (ha : 0 < a) {u : Jet} {g : ℝ → ℝ} (h : ∀ t, u.f2 t = a ^ 2 * (u.f0 t - g t))
include ha h

lemma res_ode1 (t : ℝ) : HasDerivAt (fun t => u.f1 t - a * u.f0 t) (-(a ^ 2 * g t) - a * (u.f1 t - a * u.f0 t)) t :=
  ((u.d2 t).fun_sub ((u.d1 t).const_mul a)).congr_deriv (by rw [h]; ring)
omit ha h in
lemma res_ode2 (t : ℝ) : HasDerivAt u.f0 ((u.f1 t - a * u.f0 t) - (-a) * u.f0 t) t :=
  (u.d1 t).congr_deriv (by ring)

lemma res_sup {A : ℝ} (hA : ∀ t, |g t| ≤ A) (t : ℝ) :
    |u.f0 t| ≤ A ∧ |u.f1 t| ≤ 2 * a * A ∧ |u.f2 t| ≤ 2 * a ^ 2 * A := by
  have h1 : ∀ t, |u.f1 t - a * u.f0 t| ≤ a * A := fun t =>
    (ode_sup (res_ode1 ha h) (fun t => by rw [u.per, u.per1]) ha.ne' (A := a ^ 2 * A) (fun t => by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity)]; gcongr; exact hA t) t).trans
      (le_of_eq (by rw [abs_of_pos ha]; field_simp))
  have h2 : |u.f0 t| ≤ A := (ode_sup (res_ode2 (a := a)) u.per (neg_ne_zero.2 ha.ne') h1 t).trans
      (le_of_eq (by rw [abs_neg, abs_of_pos ha]; field_simp))
  refine ⟨h2, ?_, ?_⟩
  · have h3 : |a * u.f0 t| ≤ a * A := by rw [abs_mul, abs_of_pos ha]; gcongr
    have := abs_add_le (u.f1 t - a * u.f0 t) (a * u.f0 t)
    rw [sub_add_cancel] at this
    linarith [h1 t]
  · rw [h, abs_mul, abs_of_pos (by positivity)]
    have := abs_sub (u.f0 t) (g t)
    nlinarith [hA t, sq_nonneg a]

lemma res_L1 (cg : Continuous g) : (∫ t in (0:ℝ)..2 * π, |u.f0 t|) ≤ ∫ t in (0:ℝ)..2 * π, |g t| ∧
    (∫ t in (0:ℝ)..2 * π, |u.f1 t|) ≤ 2 * a * ∫ t in (0:ℝ)..2 * π, |g t| ∧
    (∫ t in (0:ℝ)..2 * π, |u.f2 t|) ≤ 2 * a ^ 2 * ∫ t in (0:ℝ)..2 * π, |g t| := by
  have h0 : (0:ℝ) ≤ 2 * π := two_pi_pos.le
  have h1 := ode_L1 (res_ode1 ha h) (fun t => by rw [u.per, u.per1]) ha.ne' (by fun_prop)
  have h2 := ode_L1 (res_ode2 (u := u) (a := a)) u.per (neg_ne_zero.2 ha.ne') (by fun_prop)
  have e1 : ∀ t, |-(a ^ 2 * g t)| = a ^ 2 * |g t| := fun t => by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
  simp only [e1, intervalIntegral.integral_const_mul] at h1
  rw [abs_of_pos ha] at h1
  rw [abs_neg, abs_of_pos ha] at h2
  have e2 : a ^ 2 * (∫ t in (0:ℝ)..2 * π, |g t|) / a = a * ∫ t in (0:ℝ)..2 * π, |g t| := by field_simp
  rw [e2] at h1
  have h3 : (∫ t in (0:ℝ)..2 * π, |u.f0 t|) ≤ ∫ t in (0:ℝ)..2 * π, |g t| := h2.trans (by
    rw [div_le_iff₀ ha]; linarith)
  refine ⟨h3, ?_, ?_⟩
  · have : (∫ t in (0:ℝ)..2 * π, |u.f1 t|) ≤ ∫ t in (0:ℝ)..2 * π, (|u.f1 t - a * u.f0 t| + a * |u.f0 t|) := by
      refine intervalIntegral.integral_mono_on h0 ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
      have := abs_add_le (u.f1 t - a * u.f0 t) (a * u.f0 t)
      rwa [sub_add_cancel, abs_mul, abs_of_pos ha] at this
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at this
    nlinarith
  · have : (∫ t in (0:ℝ)..2 * π, |u.f2 t|) ≤ ∫ t in (0:ℝ)..2 * π, (a ^ 2 * |u.f0 t| + a ^ 2 * |g t|) := by
      refine intervalIntegral.integral_mono_on h0 ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
      rw [h, abs_mul, abs_of_pos (by positivity), ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg a)
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at this
    nlinarith [sq_nonneg a]
end res

/-- The average against the kernel of the disc. -/
noncomputable def wavg (p : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ s in -π..π, (2 + 2 * cos s) ^ p * (f (θ + π + s) + f θ * cos s)

section avg
variable {p : ℝ} (hp : 2 ≤ p) {f f' : ℝ → ℝ}
include hp

lemma hasDerivAt_wavg (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') (θ : ℝ) :
    HasDerivAt (wavg p f) (wavg p f' θ) θ := by
  have cw := cont_w hp
  have cf0 : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  refine hasDerivAt_param (F := fun θ s => (2 + 2 * cos s) ^ p * (f (θ + π + s) + f θ * cos s))
    (F' := fun θ s => (2 + 2 * cos s) ^ p * (f' (θ + π + s) + f' θ * cos s))
    (fun θ => by fun_prop) (fun θ s => ?_) ?_ (-π) π θ
  · refine ((((hf (θ + π + s)).comp_add_const (θ + π) s).comp_add_const θ π).fun_add
      ((hf θ).mul_const (cos s))).const_mul _
  · unfold Function.uncurry
    have := cw.comp (continuous_snd (X := ℝ) (Y := ℝ))
    fun_prop

lemma cont_wavg (cf : Continuous f) : Continuous (wavg p f) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  unfold Function.uncurry
  have := (cont_w hp).comp (continuous_snd (X := ℝ) (Y := ℝ))
  fun_prop

lemma wavg_L1 (cf : Continuous f) (pf : Function.Periodic f (2 * π)) :
    ∫ t in (0:ℝ)..2 * π, |wavg p f t| ≤ 4 * Zk p * ∫ t in (0:ℝ)..2 * π, |f t| := by
  have cw := cont_w hp
  have h0 : (0:ℝ) ≤ 2 * π := two_pi_pos.le
  have hpi : -π ≤ π := by linarith [pi_pos]
  have wn : ∀ s, 0 ≤ (2 + 2 * cos s) ^ p := fun s => rpow_nonneg (two_add_two_cos_nonneg s) _
  have cc : Continuous (Function.uncurry fun θ s => (2 + 2 * cos s) ^ p * (|f (θ + π + s)| + |f θ|)) := by
    unfold Function.uncurry
    have := cw.comp (continuous_snd (X := ℝ) (Y := ℝ))
    fun_prop
  have h1 : ∫ t in (0:ℝ)..2 * π, |wavg p f t| ≤
      ∫ θ in (0:ℝ)..2 * π, ∫ s in -π..π, (2 + 2 * cos s) ^ p * (|f (θ + π + s)| + |f θ|) := by
    refine intervalIntegral.integral_mono_on h0 ((cont_wavg hp cf).abs.intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cc _ _).intervalIntegrable _ _) fun θ _ => ?_
    refine abs_int_mono hpi (by fun_prop) (by fun_prop) fun s _ => ?_
    rw [abs_mul, abs_of_nonneg (wn s)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (wn s)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)
  rw [swap_cont cc hpi] at h1
  have h2 : ∀ s, ∫ θ in (0:ℝ)..2 * π, (2 + 2 * cos s) ^ p * (|f (θ + π + s)| + |f θ|) =
      (2 + 2 * cos s) ^ p * (2 * ∫ t in (0:ℝ)..2 * π, |f t|) := fun s => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have pf' : Function.Periodic (fun t => |f t|) (2 * π) := fun t => by simp only [pf t]
    have : ∫ θ in (0:ℝ)..2 * π, |f (θ + π + s)| = ∫ t in (0:ℝ)..2 * π, |f t| := by
      simp only [add_assoc]
      rw [intervalIntegral.integral_comp_add_right (fun t => |f t|) (π + s)]
      have := pf'.intervalIntegral_add_eq 0 (0 + (π + s))
      rw [zero_add] at this
      rw [this]; congr 1; ring
    rw [this]; ring
  simp only [h2] at h1
  rw [intervalIntegral.integral_mul_const] at h1
  have h3 := int_w_le hp
  have h4 : 0 ≤ ∫ t in (0:ℝ)..2 * π, |f t| := intervalIntegral.integral_nonneg h0 fun _ _ => abs_nonneg _
  nlinarith
end avg

/-- `u` is the resolvent of `g` and `w` the smoothing of `g`. -/
structure TR (p : ℝ) (u g w : Jet) : Prop where
  res : ∀ t, u.f2 t = (2 * p + 2) * (u.f0 t - g.f0 t)
  out : ∀ t, w.f0 t = (2 * p + 3) / (2 * p + 2) * u.f0 t + 1 / Zk p * wavg p u.f0 t

namespace TR
variable {p : ℝ} {u g w : Jet} (h : TR p u g w) (hp : 2 ≤ p)
include h hp

lemma res' (t : ℝ) : u.f2 t = √(2 * p + 2) ^ 2 * (u.f0 t - g.f0 t) := by
  rw [sq_sqrt (by linarith)]; exact h.res t

lemma out1 (t : ℝ) : w.f1 t = (2 * p + 3) / (2 * p + 2) * u.f1 t + 1 / Zk p * wavg p u.f1 t :=
  (w.d1 t).unique ((((u.d1 t).const_mul _).fun_add ((hasDerivAt_wavg hp u.d1 u.c1 t).const_mul _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h.out))
lemma out2 (t : ℝ) : w.f2 t = (2 * p + 3) / (2 * p + 2) * u.f2 t + 1 / Zk p * wavg p u.f2 t :=
  (w.d2 t).unique ((((u.d2 t).const_mul _).fun_add ((hasDerivAt_wavg hp u.d2 u.c2 t).const_mul _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (h.out1 hp)))

omit h in
lemma sup_aux {f k : ℝ → ℝ} (cf : Continuous f) (hk : ∀ t, k t = (2 * p + 3) / (2 * p + 2) * f t + 1 / Zk p * wavg p f t)
    {A : ℝ} (hA : ∀ t, |f t| ≤ A) (t : ℝ) : |k t| ≤ 6 * A := by
  have hZ := Zk_pos hp
  have h1 : (2 * p + 3) / (2 * p + 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : |1 / Zk p * wavg p f t| ≤ 4 * A := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 1 / Zk p * (4 * A * Zk p) := by gcongr; exact abs_avg_w hp cf hA t
      _ = _ := by field_simp
  have h3 : |(2 * p + 3) / (2 * p + 2) * f t| ≤ 2 * A := by
    rw [abs_mul, abs_of_pos (div_pos (by linarith) (by linarith))]
    exact mul_le_mul h1 (hA t) (abs_nonneg _) (by norm_num)
  rw [hk]; linarith [abs_add_le ((2 * p + 3) / (2 * p + 2) * f t) (1 / Zk p * wavg p f t)]

omit h in
lemma L1_aux {f k : ℝ → ℝ} (cf : Continuous f) (ck : Continuous k) (pf : Function.Periodic f (2 * π))
    (hk : ∀ t, k t = (2 * p + 3) / (2 * p + 2) * f t + 1 / Zk p * wavg p f t) :
    ∫ t in (0:ℝ)..2 * π, |k t| ≤ 6 * ∫ t in (0:ℝ)..2 * π, |f t| := by
  have hZ := Zk_pos hp
  have h0 : (0:ℝ) ≤ 2 * π := two_pi_pos.le
  have h1 : (2 * p + 3) / (2 * p + 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have ca := cont_wavg hp cf
  have h2 := wavg_L1 hp cf pf
  have h3 : ∫ t in (0:ℝ)..2 * π, |k t| ≤ ∫ t in (0:ℝ)..2 * π, (2 * |f t| + 1 / Zk p * |wavg p f t|) := by
    refine intervalIntegral.integral_mono_on h0 (ck.abs.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
    rw [hk]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Zk p), abs_of_pos (div_pos (by linarith) (by linarith))]
    gcongr
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  have h4 : 1 / Zk p * ∫ t in (0:ℝ)..2 * π, |wavg p f t| ≤ 4 * ∫ t in (0:ℝ)..2 * π, |f t| := by
    calc _ ≤ 1 / Zk p * (4 * Zk p * ∫ t in (0:ℝ)..2 * π, |f t|) := by gcongr
      _ = _ := by field_simp
  linarith

/-- Sup bounds. -/
theorem sup {A : ℝ} (hA : ∀ t, |g.f0 t| ≤ A) (t : ℝ) :
    |w.f0 t| ≤ 6 * A ∧ |w.f1 t| ≤ 12 * √(2 * p + 2) * A ∧ |w.f2 t| ≤ 12 * (2 * p + 2) * A := by
  have ha : 0 < √(2 * p + 2) := sqrt_pos.2 (by linarith)
  have hr := fun t => res_sup ha (h.res' hp) hA t
  rw [sq_sqrt (by linarith)] at hr
  refine ⟨sup_aux hp u.c0 h.out (fun t => (hr t).1) t,
    (sup_aux hp u.c1 (h.out1 hp) (fun t => (hr t).2.1) t).trans (le_of_eq (by ring)),
    (sup_aux hp u.c2 (h.out2 hp) (fun t => (hr t).2.2) t).trans (le_of_eq (by ring))⟩

/-- `L¹` bounds. -/
theorem L1 : (∫ t in (0:ℝ)..2 * π, |w.f0 t|) ≤ 6 * ∫ t in (0:ℝ)..2 * π, |g.f0 t| ∧
    (∫ t in (0:ℝ)..2 * π, |w.f1 t|) ≤ 12 * √(2 * p + 2) * ∫ t in (0:ℝ)..2 * π, |g.f0 t| ∧
    (∫ t in (0:ℝ)..2 * π, |w.f2 t|) ≤ 12 * (2 * p + 2) * ∫ t in (0:ℝ)..2 * π, |g.f0 t| := by
  have ha : 0 < √(2 * p + 2) := sqrt_pos.2 (by linarith)
  obtain ⟨r0, r1, r2⟩ := res_L1 ha (h.res' hp) g.c0
  rw [sq_sqrt (by linarith)] at r2
  have k0 := L1_aux hp u.c0 w.c0 u.per h.out
  have k1 := L1_aux hp u.c1 w.c1 u.per1 (h.out1 hp)
  have k2 := L1_aux hp u.c2 w.c2 u.per2 (h.out2 hp)
  exact ⟨by linarith, by linarith, by linarith⟩

end TR

/-- The multiplier of the smoothing. -/
noncomputable def tm (p : ℝ) (l : ℕ) : ℝ := (2 * p + 3 + tau (2 * p + 3) l) / (2 * p + 2 + (l:ℝ) ^ 2)
noncomputable def km (p : ℝ) (l : ℕ) : ℝ := (2 * p + 2) / (2 * p + 2 + (l:ℝ) ^ 2)

section mult
variable {p : ℝ} (hp : 2 ≤ p)
include hp

lemma one_sub_tm (l : ℕ) : 1 - tm p l = -(Phi (2 * p + 3) l * km p l / (2 * p + 2)) := by
  have h1 : 0 < 2 * p + 2 + (l:ℝ) ^ 2 := by positivity
  have h2 : 0 < 2 * p + 2 := by linarith
  rw [Phi_eq_tau (by linarith), tm, km]; field_simp; ring

lemma tm_of_zero {l : ℕ} (h : Phi (2 * p + 3) l = 0) : tm p l = 1 := by
  have := one_sub_tm hp l; rw [h] at this; simp at this; linarith

lemma TR_trig (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    TR p (trig (fun l => km p l * c l) n x) (trig c n x) (trig (fun l => tm p l * c l) n x) := by
  have h2 : 0 < 2 * p + 2 := by linarith
  have hZ := Zk_pos hp
  constructor
  · intro t
    have e := trig_rho (c := fun l => km p l * c l) (n := n) (x := x) (t := t)
    have e2 : (trig (fun l => km p l * c l) n x).f2 t = (trig (fun l => km p l * c l) n x).rho t -
      (trig (fun l => km p l * c l) n x).f0 t := by simp [rho]
    rw [e2, e, trig_f0, trig_f0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : 0 < 2 * p + 2 + (l:ℝ) ^ 2 := by positivity
    rw [km]; field_simp; ring
  · intro t
    have e := DV_trig hp (fun l => km p l * c l) n x t
    rw [DV_one hp] at e
    rw [wavg, e, trig_f0, trig_f0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : 0 < 2 * p + 2 + (l:ℝ) ^ 2 := by positivity
    rw [km, tm]; field_simp
end mult

section conv
variable {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℝ} (cf : Continuous f)
include hp

lemma wavg_conv (u : Jet) (θ : ℝ) : wavg p (conv f cf u).f0 θ = ∫ t in (0:ℝ)..2 * π, f t * wavg p u.f0 (θ - t) := by
  have cw := cont_w hp
  have hpi : -π ≤ π := by linarith [pi_pos]
  have e1 : ∀ s, (2 + 2 * cos s) ^ p * ((conv f cf u).f0 (θ + π + s) + (conv f cf u).f0 θ * cos s) =
      ∫ t in (0:ℝ)..2 * π, f t * ((2 + 2 * cos s) ^ p * (u.f0 (θ - t + π + s) + u.f0 (θ - t) * cos s)) := fun s => by
    rw [conv_f0, conv_f0, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    beta_reduce
    rw [show θ + π + s - t = θ - t + π + s by ring]; ring
  unfold wavg
  simp only [e1]
  rw [← swap_cont (f := fun t s => f t * ((2 + 2 * cos s) ^ p * (u.f0 (θ - t + π + s) + u.f0 (θ - t) * cos s))) ?_ hpi]
  · simp only [intervalIntegral.integral_const_mul]
  · unfold Function.uncurry
    have := cw.comp (continuous_snd (X := ℝ) (Y := ℝ))
    fun_prop

lemma _root_.FixedWidths.TR.conv {u g w : Jet} (h : TR p u g w) : TR p (conv f cf u) (conv f cf g) (conv f cf w) := by
  constructor
  · intro t
    show ∫ s in (0:ℝ)..2 * π, f s * u.f2 (t - s) = _
    rw [conv_f0, conv_f0, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; rw [h.res]; ring
  · intro t
    have ca := cont_wavg hp u.c0
    rw [wavg_conv hp, conv_f0, conv_f0, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; rw [h.out]; ring
end conv
end FixedWidths
