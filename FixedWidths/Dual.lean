module
public import FixedWidths.Resolv

/-!
# `L¹` norms by duality, and the supremum of a periodic function
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

lemma smooth_abs {a ε : ℝ} (hε : 0 < ε) : |a| - ε ≤ a * (a / √(a ^ 2 + ε ^ 2)) := by
  have h : 0 < √(a ^ 2 + ε ^ 2) := by positivity
  have h2 : √(a ^ 2 + ε ^ 2) ≤ |a| + ε := sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [sq_abs a, mul_nonneg (abs_nonneg a) hε.le]⟩
  rw [mul_div_assoc', le_div_iff₀ h]
  rcases le_or_gt |a| ε with h3 | h3
  · nlinarith [mul_self_nonneg a]
  · nlinarith [sq_abs a, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h3.le), sq_nonneg ε]

lemma smooth_sign {a ε : ℝ} (hε : 0 < ε) : |a / √(a ^ 2 + ε ^ 2)| ≤ 1 := by
  have h : 0 < √(a ^ 2 + ε ^ 2) := by positivity
  rw [abs_div, abs_of_pos h, div_le_one h]
  exact abs_le_sqrt (by nlinarith [sq_nonneg ε])

lemma int_abs_le_of {r : ℝ → ℝ} (cr : Continuous r) {X : ℝ}
    (h : ∀ ε > 0, ∫ t in (0:ℝ)..2 * π, r t * (r t / √(r t ^ 2 + ε ^ 2)) ≤ X) : ∫ t in (0:ℝ)..2 * π, |r t| ≤ X := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (2 * π) with hε
  have e0 : 0 < ε := by positivity
  have hs : ∀ t, √(r t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sqrt_pos.2 (by positivity)).ne'
  have c1 : Continuous fun t => r t * (r t / √(r t ^ 2 + ε ^ 2)) := by fun_prop (disch := assumption)
  have h1 : ∫ t in (0:ℝ)..2 * π, |r t| ≤ ∫ t in (0:ℝ)..2 * π, (r t * (r t / √(r t ^ 2 + ε ^ 2)) + ε) := by
    refine intervalIntegral.integral_mono_on two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((c1.add continuous_const).intervalIntegrable _ _) fun t _ => ?_
    linarith [smooth_abs (a := r t) e0]
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have : 2 * π * ε = δ := by rw [hε]; field_simp
  linarith [h ε e0]

/-- The `L¹` norm by duality. -/
theorem dual0 {r : ℝ → ℝ} (cr : Continuous r) (pr : Function.Periodic r (2 * π)) {X : ℝ}
    (h : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g (2 * π) → (∀ t, |g t| ≤ 1) →
      |∫ t in (0:ℝ)..2 * π, g t * r t| ≤ X) : ∫ t in (0:ℝ)..2 * π, |r t| ≤ X := by
  refine int_abs_le_of cr fun ε hε => ?_
  have hs : ∀ t, √(r t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sqrt_pos.2 (by positivity)).ne'
  have := h (fun t => r t / √(r t ^ 2 + ε ^ 2)) (by fun_prop (disch := assumption))
    (fun t => by beta_reduce; rw [pr]) fun t => smooth_sign hε
  simp only [mul_comm (_ / _)] at this
  exact (le_abs_self _).trans this

lemma hasDerivAt_smooth_sign {f : ℝ → ℝ} {f' t ε : ℝ} (hε : 0 < ε) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => f t / √(f t ^ 2 + ε ^ 2)) (f' * ε ^ 2 / (√(f t ^ 2 + ε ^ 2) * (f t ^ 2 + ε ^ 2))) t := by
  have h0 : 0 < f t ^ 2 + ε ^ 2 := by positivity
  have hs : √(f t ^ 2 + ε ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have h1 := hf.fun_div (((hf.fun_pow 2).add_const (ε ^ 2)).sqrt h0.ne') hs
  refine h1.congr_deriv ?_
  have h2 := sq_sqrt h0.le
  set s := √(f t ^ 2 + ε ^ 2)
  rw [← h2]
  field_simp
  push_cast
  have : ε ^ 2 = s ^ 2 - f t ^ 2 := by linarith
  rw [this]; ring

/-- The `L¹` norm of a derivative by duality. -/
theorem dual1 (r : Jet) {X : ℝ}
    (h : ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) → Continuous g' → Function.Periodic g (2 * π) →
      Function.Periodic g' (2 * π) → (∀ t, |g t| ≤ 1) →
      |∫ t in (0:ℝ)..2 * π, g' t * r.f0 t| ≤ X) : ∫ t in (0:ℝ)..2 * π, |r.f1 t| ≤ X := by
  refine int_abs_le_of r.c1 fun ε hε => ?_
  have h0 : ∀ t, r.f1 t ^ 2 + ε ^ 2 ≠ 0 := fun t => by positivity
  have hs : ∀ t, √(r.f1 t ^ 2 + ε ^ 2) ≠ 0 := fun t => (sqrt_pos.2 (by positivity)).ne'
  have hm : ∀ t, √(r.f1 t ^ 2 + ε ^ 2) * (r.f1 t ^ 2 + ε ^ 2) ≠ 0 := fun t => mul_ne_zero (hs t) (h0 t)
  have hd := fun t => hasDerivAt_smooth_sign hε (r.d2 t)
  have cc : Continuous fun t => r.f2 t * ε ^ 2 / (√(r.f1 t ^ 2 + ε ^ 2) * (r.f1 t ^ 2 + ε ^ 2)) := by
    fun_prop (disch := assumption)
  have cg : Continuous fun t => r.f1 t / √(r.f1 t ^ 2 + ε ^ 2) := by fun_prop (disch := assumption)
  have pp : Function.Periodic (fun t => r.f1 t / √(r.f1 t ^ 2 + ε ^ 2)) (2 * π) := fun t => by
    beta_reduce; rw [r.per1]
  have := h _ _ hd cc pp (fun t => by beta_reduce; rw [r.per1, r.per2]) fun t => smooth_sign hε
  have key := integral_deriv_per (fun t => (hd t).fun_mul (r.d1 t)) ((cc.mul r.c0).add (cg.mul r.c1)) (by
    have a := pp 0; have b := r.per 0
    rw [zero_add] at a b
    beta_reduce at a ⊢; rw [a, b])
  have c3 : Continuous fun t => r.f2 t * ε ^ 2 / (√(r.f1 t ^ 2 + ε ^ 2) * (r.f1 t ^ 2 + ε ^ 2)) * r.f0 t := cc.mul r.c0
  have c4 : Continuous fun t => r.f1 t / √(r.f1 t ^ 2 + ε ^ 2) * r.f1 t := cg.mul r.c1
  rw [intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)] at key
  simp only [mul_comm (r.f1 _) (_ / _)]
  linarith [(abs_le.1 this).1]

/-- A periodic function is bounded by its mean size and its variation. -/
theorem sup_le_L1 {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf' : Continuous f')
    (pf : Function.Periodic f (2 * π)) (t : ℝ) :
    |f t| ≤ (∫ s in (0:ℝ)..2 * π, |f s|) + ∫ s in (0:ℝ)..2 * π, |f' s| := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hp := two_pi_pos
  have key : ∀ t ∈ Icc 0 (2 * π), |f t| ≤ (∫ s in (0:ℝ)..2 * π, |f s|) + ∫ s in (0:ℝ)..2 * π, |f' s| := fun t ht => by
    set V := ∫ s in (0:ℝ)..2 * π, |f' s|
    have h1 : ∀ s ∈ Icc 0 (2 * π), |f t| ≤ |f s| + V := fun s hs => by
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun x _ => hf x) (cf'.intervalIntegrable _ _)
      have h2 : |f t - f s| ≤ V := by
        rw [← e, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f') (μ := volume)).trans ?_
        simp only [V, Real.norm_eq_abs]
        rw [intervalIntegral.integral_of_le hp.le]
        refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun x hx => (Ioc_subset_Ioc (le_min hs.1 ht.1) (max_le hs.2 ht.2)) hx)
        exact (cf'.abs.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self
      have := abs_sub_abs_le_abs_sub (f t) (f s)
      linarith
    have h3 : ∫ s in (0:ℝ)..2 * π, |f t| ≤ ∫ s in (0:ℝ)..2 * π, (|f s| + V) :=
      intervalIntegral.integral_mono_on hp.le (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) h1
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add (cf.abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero] at h3
    have h4 : 0 ≤ ∫ s in (0:ℝ)..2 * π, |f s| := intervalIntegral.integral_nonneg hp.le fun _ _ => abs_nonneg _
    have h5 : (1:ℝ) ≤ 2 * π := by linarith [pi_gt_three]
    have h6 : 2 * π * |f t| ≤ 2 * π * ((∫ s in (0:ℝ)..2 * π, |f s|) + V) := by nlinarith
    exact le_of_mul_le_mul_left h6 hp
  obtain ⟨s, hs, e⟩ := pf.exists_mem_Ico₀ hp t
  rw [e]; exact key s ⟨hs.1, hs.2.le⟩
end FixedWidths
