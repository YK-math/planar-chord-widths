module
public import FixedWidths.Bounds
public import FixedWidths.Smooth

/-!
# Smoothing of support functions
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
namespace Jet

/-- The periodic convolution of a continuous function with a jet. -/
noncomputable def conv (g : ℝ → ℝ) (hg : Continuous g) (φ : Jet) : Jet where
  f0 x := ∫ t in (0:ℝ)..2 * π, g t * φ.f0 (x - t)
  f1 x := ∫ t in (0:ℝ)..2 * π, g t * φ.f1 (x - t)
  f2 x := ∫ t in (0:ℝ)..2 * π, g t * φ.f2 (x - t)
  d1 x := hasDerivAt_param (F := fun x t => g t * φ.f0 (x - t)) (F' := fun x t => g t * φ.f1 (x - t))
    (fun x => by fun_prop) (fun x s => ((φ.d1 (x - s)).comp_sub_const x s).const_mul _)
    (by unfold Function.uncurry; fun_prop) _ _ _
  d2 x := hasDerivAt_param (F := fun x t => g t * φ.f1 (x - t)) (F' := fun x t => g t * φ.f2 (x - t))
    (fun x => by fun_prop) (fun x s => ((φ.d2 (x - s)).comp_sub_const x s).const_mul _)
    (by unfold Function.uncurry; fun_prop) _ _ _
  c2 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    unfold Function.uncurry; fun_prop
  per x := by simp only [add_sub_right_comm, φ.per]

section conv
variable {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (φ ψ : Jet) (x : ℝ)

lemma conv_f0 : (conv g hg φ).f0 x = ∫ t in (0:ℝ)..2 * π, g t * φ.f0 (x - t) := rfl

lemma conv_rho : (conv g hg φ).rho x = ∫ t in (0:ℝ)..2 * π, g t * φ.rho (x - t) := by
  have h1 : Continuous fun t => g t * φ.f0 (x - t) := by fun_prop
  have h2 : Continuous fun t => g t * φ.f2 (x - t) := by fun_prop
  show (∫ t in (0:ℝ)..2 * π, g t * φ.f0 (x - t)) + (∫ t in (0:ℝ)..2 * π, g t * φ.f2 (x - t)) = _
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp only [rho, mul_add]

lemma refl_int {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) :
    ∫ t in (0:ℝ)..2 * π, F (x - t) = ∫ t in (0:ℝ)..2 * π, F t := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  have := hF.intervalIntegral_add_eq (x - 2 * π) 0
  rwa [sub_add_cancel, zero_add] at this

lemma conv_f0' (hp : Function.Periodic g (2 * π)) :
    (conv g hg φ).f0 x = ∫ s in (0:ℝ)..2 * π, g (x - s) * φ.f0 s := by
  rw [conv_f0, ← refl_int x (F := fun t => g t * φ.f0 (x - t))
    (fun t => by
      show g (t + 2 * π) * φ.f0 (x - (t + 2 * π)) = g t * φ.f0 (x - t)
      rw [hp, ← φ.per (x - (t + 2 * π))]; congr 2; ring)]
  simp only [sub_sub_cancel]

lemma conv_add : conv (fun t => g t + g' t) (hg.add hg') φ = (conv g hg φ).lin 1 (conv g' hg' φ) := by
  refine ext' fun t => ?_
  have h1 : Continuous fun s => g s * φ.f0 (t - s) := by fun_prop
  have h2 : Continuous fun s => g' s * φ.f0 (t - s) := by fun_prop
  rw [lin_f0, one_mul, conv_f0, conv_f0, conv_f0,
    ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp only [add_mul]

lemma conv_lin (y : ℝ) : conv g hg (φ.lin y ψ) = (conv g hg φ).lin y (conv g hg ψ) := by
  refine ext' fun t => ?_
  have h1 : Continuous fun s => g s * φ.f0 (t - s) := by fun_prop
  have h2 : Continuous fun s => y * (g s * ψ.f0 (t - s)) := by fun_prop
  rw [lin_f0, conv_f0, conv_f0, conv_f0, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [lin_f0]; ring

/-- A function that is superlinear on arcs has nonnegative curvature. -/
lemma rho_nonneg_of_cx (u : Jet) (h : ∀ t s, 2 * cos s * u.f0 t ≤ u.f0 (t + s) + u.f0 (t - s)) (t : ℝ) :
    0 ≤ u.rho t := by
  by_contra hneg
  push Not at hneg
  set ψ : ℝ → ℝ := fun s => u.f0 (t + s) + u.f0 (t - s) - 2 * cos s * u.f0 t with hψ
  have d1 : ∀ s, HasDerivAt ψ (u.f1 (t + s) - u.f1 (t - s) + 2 * sin s * u.f0 t) s := fun s =>
    ((((u.d1 (t + s)).comp_const_add t s).fun_add ((u.d1 (t - s)).comp_const_sub t s)).fun_sub
      (((hasDerivAt_cos s).const_mul 2).mul_const (u.f0 t))).congr_deriv (by ring)
  have d2 : ∀ s, HasDerivAt (fun s => u.f1 (t + s) - u.f1 (t - s) + 2 * sin s * u.f0 t)
      (u.f2 (t + s) + u.f2 (t - s) + 2 * cos s * u.f0 t) s := fun s =>
    ((((u.d2 (t + s)).comp_const_add t s).fun_sub ((u.d2 (t - s)).comp_const_sub t s)).fun_add
      (((hasDerivAt_sin s).const_mul 2).mul_const (u.f0 t))).congr_deriv (by ring)
  have e1 : deriv ψ = fun s => u.f1 (t + s) - u.f1 (t - s) + 2 * sin s * u.f0 t := funext fun s => (d1 s).deriv
  have e2 : deriv (deriv ψ) 0 = 2 * u.rho t := by
    rw [e1, (d2 0).deriv]; simp [rho]; ring
  have hm := isLocalMax_of_deriv_deriv_neg (f := ψ) (x₀ := 0) (by rw [e2]; linarith)
    (by rw [e1]; simp) (d1 0).continuousAt
  have h0 : ψ 0 = 0 := by simp [hψ]; ring
  have hz : ψ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hm] with s hs
    rw [h0] at hs
    exact le_antisymm hs (by simpa [hψ] using h t s)
  have : deriv (deriv ψ) 0 = 0 := by
    rw [(hz.deriv).deriv_eq]; simp
  linarith

lemma conv_rho_nonneg (hp : Function.Periodic g (2 * π))
    (hcx : ∀ t s, 2 * cos s * g t ≤ g (t + s) + g (t - s)) (h0 : ∀ s, 0 ≤ φ.f0 s) :
    0 ≤ (conv g hg φ).rho x := by
  refine rho_nonneg_of_cx _ (fun t s => ?_) x
  have h1 : Continuous fun r => g (t + s - r) * φ.f0 r := by fun_prop
  have h2 : Continuous fun r => g (t - s - r) * φ.f0 r := by fun_prop
  have h3 : Continuous fun r => 2 * cos s * (g (t - r) * φ.f0 r) := by fun_prop
  rw [conv_f0' hg φ _ hp, conv_f0' hg φ _ hp, conv_f0' hg φ _ hp, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on two_pi_pos.le (h3.intervalIntegrable _ _)
    ((h1.add h2).intervalIntegrable _ _) fun r _ => ?_
  have := mul_le_mul_of_nonneg_right (hcx (t - r) s) (h0 r)
  rw [show t + s - r = t - r + s by ring, show t - s - r = t - r - s by ring]
  linarith

lemma conv_G (hp : Function.Periodic g (2 * π)) :
    (conv g hg φ).G x = ∫ s in (0:ℝ)..2 * π, (g (x - s) + g (x - s + π)) * φ.f0 s := by
  have h1 : Continuous fun r => g (x - r) * φ.f0 r := by fun_prop
  have h2 : Continuous fun r => g (x + π - r) * φ.f0 r := by fun_prop
  rw [G, conv_f0' hg φ _ hp, conv_f0' hg φ _ hp,
    ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [show x + π - s = x - s + π by ring]; ring

end conv

/-- A positive smoothing kernel of width `ν`. -/
structure Ker (ν : ℝ) (φ : Jet) : Prop where
  pos : ∃ β > 0, ∀ s, β ≤ φ.f0 s
  mass : ∫ s in (0:ℝ)..2 * π, φ.f0 s = 1
  conc : ∫ s in (0:ℝ)..2 * π, (1 - cos s) * φ.f0 s ≤ ν ^ 2

namespace Ker
variable {ν : ℝ} {φ : Jet} (k : Ker ν φ) {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * π)) (x : ℝ)
include k

lemma nn (s : ℝ) : 0 ≤ φ.f0 s := by
  obtain ⟨β, hβ, h⟩ := k.pos; exact hβ.le.trans (h s)

lemma avg_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ s, f s ≤ C) :
    ∫ s in (0:ℝ)..2 * π, f s * φ.f0 s ≤ C := by
  have : ∫ s in (0:ℝ)..2 * π, C * φ.f0 s = C := by rw [intervalIntegral.integral_const_mul, k.mass, mul_one]
  rw [← this]
  exact intervalIntegral.integral_mono_on two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s _ => mul_le_mul_of_nonneg_right (h s) (k.nn s)

lemma le_avg {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ s, C ≤ f s) :
    C ≤ ∫ s in (0:ℝ)..2 * π, f s * φ.f0 s := by
  have := k.avg_le hf.fun_neg (C := -C) fun s => neg_le_neg (h s)
  simp only [neg_mul, intervalIntegral.integral_neg] at this
  linarith

lemma abs_avg_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ s, |f s| ≤ C) :
    |∫ s in (0:ℝ)..2 * π, f s * φ.f0 s| ≤ C :=
  abs_le.mpr ⟨k.le_avg hf fun s => (abs_le.mp (h s)).1, k.avg_le hf fun s => (abs_le.mp (h s)).2⟩

include hp in
lemma conv_near {R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (hl : ∀ a b, |g a - g b| ≤ R * ‖dir a - dir b‖) :
    |(conv g hg φ).f0 x - g x| ≤ 2 * R * ν := by
  have e : (conv g hg φ).f0 x - g x = ∫ s in (0:ℝ)..2 * π, (g (x - s) - g x) * φ.f0 s := by
    have h1 : Continuous fun s => g (x - s) * φ.f0 s := by fun_prop
    have h2 : Continuous fun s => g x * φ.f0 s := by fun_prop
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, k.mass, mul_one, conv_f0' hg φ x hp]
  have hd : ∀ s, ‖dir (x - s) - dir x‖ ≤ (1 - cos s) / ν + ν / 2 := fun s => by
    have h1 : ‖dir (x - s) - dir x‖ ^ 2 = 2 * (1 - cos s) := by
      rw [norm_sub_sq_real, norm_dir, norm_dir, inner_dir]
      simp only [dir_zero_apply, dir_one_apply]
      rw [← cos_sub]; simp; ring
    have h2 := sq_nonneg (‖dir (x - s) - dir x‖ - ν)
    rw [div_add_div _ _ hν.ne' two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : Continuous fun s => (1 - cos s) * φ.f0 s := by fun_prop
  rw [e]
  have hb : ∀ s, |(g (x - s) - g x) * φ.f0 s| ≤ R / ν * ((1 - cos s) * φ.f0 s) + R * (ν / 2) * φ.f0 s := fun s => by
    rw [abs_mul, abs_of_nonneg (k.nn s)]
    calc _ ≤ (R * ((1 - cos s) / ν + ν / 2)) * φ.f0 s :=
          mul_le_mul_of_nonneg_right ((hl _ _).trans (mul_le_mul_of_nonneg_left (hd s) hR)) (k.nn s)
      _ = _ := by ring
  have h4 : Continuous fun s => R / ν * ((1 - cos s) * φ.f0 s) := by fun_prop
  have h5 : Continuous fun s => R * (ν / 2) * φ.f0 s := by fun_prop
  have h6 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 2 * π) two_pi_pos.le
    (f := fun s => (g (x - s) - g x) * φ.f0 s)
    (g := fun s => R / ν * ((1 - cos s) * φ.f0 s) + R * (ν / 2) * φ.f0 s)
    (Eventually.of_forall fun s _ => hb s) ((h4.add h5).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_add (h4.intervalIntegrable _ _) (h5.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, k.mass, mul_one] at h6
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left k.conc (div_nonneg hR hν.le)
  have h8 : R / ν * ν ^ 2 = R * ν := by field_simp
  nlinarith [mul_nonneg hR hν.le]

include hp in
lemma conv_rho_pos {c : ℝ} (hc : 0 < c) (hgc : ∀ t, c ≤ g t)
    (hcx : ∀ t s, 2 * cos s * g t ≤ g (t + s) + g (t - s)) : 0 < (conv g hg φ).rho x := by
  obtain ⟨β, hβ, h⟩ := k.pos
  have h1 := conv_rho_nonneg hg (φ.lin (-β) (const 1)) x hp hcx (fun s => by
    simp only [lin_f0, const_f0]; linarith [h s])
  rw [conv_lin, rho_lin, conv_rho hg (const 1)] at h1
  have h2 : ∫ t in (0:ℝ)..2 * π, g t * (const 1).rho (x - t) = ∫ t in (0:ℝ)..2 * π, g t := by
    simp [rho]
  have h3 : c * (2 * π) ≤ ∫ t in (0:ℝ)..2 * π, g t := by
    have := intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le (f := fun _ => c)
      (continuous_const.intervalIntegrable (0:ℝ) (2 * π)) (hg.intervalIntegrable (0:ℝ) (2 * π)) fun t _ => hgc t
    simpa [mul_comm] using this
  rw [h2] at h1
  have : 0 < β * (c * (2 * π)) := by positivity
  nlinarith

end Ker
end Jet
end FixedWidths
