module

public import FixedWidths.Window

@[expose] public section

/-!
# Pointwise bounds at almost antipodal points

With `α = θ + π + s` the functions `B_u, S_u` are expressed by the width function
`G_u = u + u(· + π)` and the density `ρ_u` between `θ + π` and `α`.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

variable (u h : Jet) (θ r0 α s : ℝ)

/-- The width function. -/
noncomputable def G (t : ℝ) : ℝ := u.f0 t + u.f0 (t + π)
/-- Its derivative. -/
noncomputable def G1 (t : ℝ) : ℝ := u.f1 t + u.f1 (t + π)

@[fun_prop] lemma cont_G {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => u.G (f x) := by unfold G; fun_prop
@[fun_prop] lemma cont_G1 {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => u.G1 (f x) := by unfold G1; fun_prop

lemma hasDerivAt_G (t : ℝ) : HasDerivAt u.G (u.G1 t) t :=
  (u.d1 t).fun_add ((u.d1 (t + π)).comp_add_const t π)

lemma hasDerivAt_G1 (t : ℝ) : HasDerivAt u.G1 (u.rho t + u.rho (t + π) - u.G t) t :=
  ((u.d2 t).fun_add ((u.d2 (t + π)).comp_add_const t π)).congr_deriv (by simp only [rho, G]; ring)

lemma G_per (t : ℝ) : u.G (t + 2 * π) = u.G t := by
  rw [G, G, u.per, show t + 2 * π + π = t + π + 2 * π by ring, u.per]
lemma G1_per (t : ℝ) : u.G1 (t + 2 * π) = u.G1 t := by
  rw [G1, G1, u.per1, show t + 2 * π + π = t + π + 2 * π by ring, u.per1]
lemma G_pi (t : ℝ) : u.G (t + π) = u.G t := by
  rw [G, G, show t + π + π = t + 2 * π by ring, u.per]; ring

lemma B_pi : u.B θ (θ + π) = u.G θ := by simp [B, G]; ring
lemma S_pi : u.S θ (θ + π) = u.G1 θ := by simp [S, G1]; ring
lemma B_self : u.B θ θ = 0 := by simp [B]
lemma S_self : u.S θ θ = 0 := by simp [S]

/-- Variation of constants for `B`. -/
lemma B_from : u.B θ α = sin (α - r0) * u.S θ r0 + cos (α - r0) * u.B θ r0 +
    ∫ r in r0..α, sin (α - r) * u.rho r := by
  have d : ∀ r, HasDerivAt (fun r => α - r) (-1) r := fun r => by simpa using (hasDerivAt_id r).const_sub α
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => sin (α - r) * u.S θ r + cos (α - r) * u.B θ r)
    (f' := fun r => sin (α - r) * u.rho r) (a := r0) (b := α)
    (fun r _ => (((d r).sin.fun_mul (u.hasDerivAt_S θ r)).fun_add
      ((d r).cos.fun_mul (u.hasDerivAt_B θ r))).congr_deriv (by ring))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [this]; simp

/-- Variation of constants for `S`. -/
lemma S_from : u.S θ α = cos (α - r0) * u.S θ r0 - sin (α - r0) * u.B θ r0 +
    ∫ r in r0..α, cos (α - r) * u.rho r := by
  have d : ∀ r, HasDerivAt (fun r => α - r) (-1) r := fun r => by simpa using (hasDerivAt_id r).const_sub α
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => cos (α - r) * u.S θ r - sin (α - r) * u.B θ r)
    (f' := fun r => cos (α - r) * u.rho r) (a := r0) (b := α)
    (fun r _ => (((d r).cos.fun_mul (u.hasDerivAt_S θ r)).fun_sub
      ((d r).sin.fun_mul (u.hasDerivAt_B θ r))).congr_deriv (by ring))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [this]; simp

lemma abs_int_le {k g : ℝ → ℝ} {C a b : ℝ} (hk : Continuous k) (hg : Continuous g)
    (h : ∀ r ∈ uIcc a b, |k r| ≤ C) :
    |∫ r in a..b, k r * g r| ≤ C * |∫ r in a..b, (|g r|)| := by
  rw [← abs_of_nonneg ((abs_nonneg _).trans (h a left_mem_uIcc)), ← abs_mul,
    ← intervalIntegral.integral_const_mul]
  have h0 := intervalIntegral.norm_integral_le_abs_integral_norm (a := a) (b := b)
    (f := fun r => k r * g r) (μ := volume)
  rw [Real.norm_eq_abs] at h0
  refine h0.trans ?_
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    refine intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun r hr => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (h r (by rwa [uIcc_of_le hab])) (abs_nonneg _)
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm b a, abs_neg]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    refine intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun r hr => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (h r (by rwa [uIcc_of_ge hab])) (abs_nonneg _)

/-- The mass of `|ρ_u|` between the antipode and the point. -/
noncomputable def mas : ℝ := |∫ r in θ + π..θ + π + s, (|u.rho r|)|

lemma mas_nonneg : 0 ≤ u.mas θ s := abs_nonneg _

@[fun_prop] lemma cont_mas {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => u.mas (f x) (g x) := by
  have hc : Continuous fun r => |u.rho r| := by fun_prop
  have h1 : Continuous fun t => ∫ r in (0:ℝ)..t, |u.rho r| :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have e : ∀ a b, ∫ r in a..b, |u.rho r| = (∫ r in (0:ℝ)..b, |u.rho r|) - ∫ r in (0:ℝ)..a, |u.rho r| :=
    fun a b => (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have e2 : (fun x => u.mas (f x) (g x)) = fun x => |(∫ r in (0:ℝ)..(f x + π + g x), |u.rho r|) -
      ∫ r in (0:ℝ)..(f x + π), (|u.rho r|)| := by
    funext x; rw [mas, e]
  rw [e2]
  exact ((h1.comp (by fun_prop : Continuous fun x => f x + π + g x)).sub
    (h1.comp (by fun_prop : Continuous fun x => f x + π))).abs

/-- Bound for `B` near the antipode. -/
lemma abs_B_le : |u.B θ (θ + π + s)| ≤ |u.G θ| + |s| * |u.G1 θ| + |s| * u.mas θ s := by
  rw [u.B_from θ (θ + π) (θ + π + s), S_pi, B_pi, add_sub_cancel_left]
  have h3 := abs_int_le (k := fun r => sin (θ + π + s - r)) (g := u.rho) (a := θ + π) (b := θ + π + s)
    (C := |s|) (by fun_prop) (by fun_prop) (fun r hr => (abs_sin_le_abs).trans (by
      have := abs_sub_right_of_mem_uIcc hr
      rwa [add_sub_cancel_left] at this))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) h3)
  rw [abs_mul, abs_mul, add_comm]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg _))

/-- Bound for `S` near the antipode. -/
lemma abs_S_le : |u.S θ (θ + π + s)| ≤ |s| * |u.G θ| + |u.G1 θ| + u.mas θ s := by
  rw [u.S_from θ (θ + π) (θ + π + s), S_pi, B_pi, add_sub_cancel_left]
  have h3 := abs_int_le (k := fun r => cos (θ + π + s - r)) (g := u.rho) (a := θ + π) (b := θ + π + s)
    (C := 1) (by fun_prop) (by fun_prop) (fun r hr => abs_cos_le_one _)
  rw [one_mul] at h3
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) h3)
  rw [abs_mul, abs_mul, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

/-- A support function `e`-close to the unit circle. -/
structure Near (e : ℝ) (h : Jet) : Prop where
  lo : ∀ t, 1 - e ≤ h.f0 t
  hi : ∀ t, h.f0 t ≤ 1 + e
  nn : ∀ t, 0 ≤ h.rho t

section near
variable {h} {e : ℝ} (N : Near e h)
include N

lemma Near.lower (t s : ℝ) (hs : |s| ≤ π) : h.f0 t * cos s + h.f1 t * sin s ≤ h.f0 (t + s) := by
  have h1 := h.B_from t t (t + s)
  rw [S_self, B_self, mul_zero, mul_zero, zero_add, zero_add] at h1
  have h2 : 0 ≤ ∫ r in t..t + s, sin (t + s - r) * h.rho r := by
    rcases le_total 0 s with h0 | h0
    · refine intervalIntegral.integral_nonneg (by linarith) fun r hr => mul_nonneg ?_ (N.nn r)
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.2]) (by linarith [hr.1, (abs_le.mp hs).2])
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg (by linarith) fun r hr => ?_
      have := sin_nonpos_of_nonpos_of_neg_pi_le (x := t + s - r) (by linarith [hr.1])
        (by linarith [hr.2, (abs_le.mp hs).1])
      nlinarith [N.nn r]
  rw [← h1] at h2
  simp only [B, add_sub_cancel_left] at h2
  linarith

lemma Near.slope {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (he : e ≤ x ^ 2) (t : ℝ) : |h.f1 t| ≤ 5 * x := by
  have hc : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hs : 2 / π * x ≤ sin x := mul_le_sin hx.le (by linarith [pi_gt_three])
  have hs' : x / 2 ≤ sin x := by
    refine le_trans ?_ hs
    rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos pi_pos]
    nlinarith [pi_le_four]
  have hp : |x| ≤ π := by rw [abs_of_pos hx]; linarith [pi_gt_three]
  have a := N.lower t x hp
  have b := N.lower t (-x) (by rwa [abs_neg])
  rw [cos_neg, sin_neg] at b
  have c1 := N.hi (t + x); have c2 := N.hi (t + -x); have c3 := N.lo t
  have hc1 := cos_le_one x
  have he0 : 0 ≤ e := by linarith [N.lo t, N.hi t]
  have c4 : 1 - e - x ^ 2 / 2 ≤ h.f0 t * cos x := by
    have hc0 : 0 ≤ cos x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right c3 hc0]
  have k : ∀ y, y * sin x ≤ 5 / 2 * x ^ 2 → y ≤ 5 * x := fun y hy => by
    by_contra hn
    push Not at hn
    have := mul_le_mul hn.le hs' (by linarith) (by linarith)
    nlinarith
  exact abs_le.mpr ⟨by linarith [k (-h.f1 t) (by linarith)], k _ (by linarith)⟩

end near
end Jet
end FixedWidths
