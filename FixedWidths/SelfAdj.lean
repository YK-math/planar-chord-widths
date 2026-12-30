module

public import FixedWidths.FirstVar

@[expose] public section

/-!
# Self-adjointness of the first variation and symmetry of the trilinear form
-/

open Real MeasureTheory Set

namespace FixedWidths

lemma swap_cont {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hcd]
  refine intervalIntegral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d)))).mono_set
    (prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)

namespace Jet

variable {p : ℝ} (hp : 2 ≤ p) (h u v w a b : Jet) (x θ α : ℝ)
include hp

/-- `DF_h` is self-adjoint. -/
theorem DF_adj : ∫ θ in (0:ℝ)..2 * π, a.f0 θ * DF p h b θ = ∫ θ in (0:ℝ)..2 * π, b.f0 θ * DF p h a θ := by
  have kk : Continuous fun z : ℝ × ℝ => h.R z.1 z.2 ^ p := h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  have k1 : ∀ θ, Continuous fun α => h.R θ α ^ p := fun θ => h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  have cW : Continuous fun θ => W p h θ := h.cont_W hp continuous_id
  have cD : ∀ u, Continuous fun θ => DV p h u θ := fun u => h.cont_DV u hp continuous_id
  set J : ℝ → ℝ := fun θ => ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * sin (α - θ)) with hJ
  set C : ℝ → ℝ := fun θ => ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * cos (α - θ)) with hC
  set E : Jet → ℝ → ℝ := fun u θ => ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * u.f0 α) with hE
  have cJ : Continuous J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by unfold Function.uncurry; fun_prop) _ _
  have cE : ∀ u, Continuous (E u) := fun u =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  have hD : ∀ u θ, DV p h u θ = E u θ - u.f0 θ * C θ - u.f1 θ * J θ := fun u θ => by
    have := k1 θ
    rw [hE, hC, hJ]; beta_reduce
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun α _ => by simp only [B]; ring
  have hW : ∀ θ, HasDerivAt (fun θ => W p h θ / (2 * p + 2)) (-(h.rho θ * J θ)) θ := fun θ =>
    ((h.hasDerivAt_W_left θ hp).div_const _).congr_deriv (by
      have : 2 * p + 2 ≠ 0 := by linarith
      rw [hJ]; field_simp)
  have key := integral_deriv_per (G := fun θ => W p h θ / (2 * p + 2) * (a.f0 θ * b.f1 θ - b.f0 θ * a.f1 θ))
    (G' := fun θ => -(h.rho θ * J θ) * (a.f0 θ * b.f1 θ - b.f0 θ * a.f1 θ) +
      W p h θ / (2 * p + 2) * ((a.f1 θ * b.f1 θ + a.f0 θ * b.f2 θ) - (b.f1 θ * a.f1 θ + b.f0 θ * a.f2 θ)))
    (fun θ => (hW θ).fun_mul (((a.d1 θ).fun_mul (b.d2 θ)).fun_sub ((b.d1 θ).fun_mul (a.d2 θ))))
    (by fun_prop) (by
      have e : W p h (2 * π) = W p h 0 := by
        have := fun α => h.R_per' 0 α; have := fun α => h.B_per' 0 α
        simp_all [W]
      have a0 := a.per 0; have a1 := a.per1 0; have b0 := b.per 0; have b1 := b.per1 0
      rw [zero_add] at a0 a1 b0 b1
      rw [e, a0, a1, b0, b1])
  have sw : ∫ θ in (0:ℝ)..2 * π, h.rho θ * a.f0 θ * E b θ = ∫ θ in (0:ℝ)..2 * π, h.rho θ * b.f0 θ * E a θ := by
    simp only [hE, ← intervalIntegral.integral_const_mul]
    rw [swap_cont (by unfold Function.uncurry; fun_prop) (by positivity)]
    refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun α _ => ?_
    beta_reduce; rw [h.R_symm]; ring
  rw [← sub_eq_zero] at sw ⊢
  rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at sw
  unfold DF
  rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) sw key).trans (add_zero 0))
  beta_reduce
  rw [← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce; rw [hD, hD]; simp only [rho]; ring

lemma hasDerivAt_F : HasDerivAt (fun x => F p (h.lin x w) θ) (DF p (h.lin x w) w θ) x := by
  refine (((h.hasDerivAt_W w x θ hp).div_const (2 * p + 2)).fun_mul (h.hasDerivAt_rho_lin w x θ)).congr_deriv ?_
  have : 2 * p + 2 ≠ 0 := by linarith
  unfold DF; field_simp; ring

lemma hasDerivAt_DF : HasDerivAt (fun x => DF p (h.lin x w) u θ) (D2F p (h.lin x w) u w θ) x := by
  refine (((h.hasDerivAt_W w x θ hp).div_const (2 * p + 2)).mul_const (u.rho θ)).fun_add
    ((h.hasDerivAt_rho_lin w x θ).fun_mul (h.hasDerivAt_DV u w x θ hp)) |>.congr_deriv ?_
  have : 2 * p + 2 ≠ 0 := by linarith
  unfold D2F; field_simp

lemma cont_F_lin {X : Type*} [TopologicalSpace X] {f y : X → ℝ} (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => F p (h.lin (y z) w) (f z) := by
  have := h.cont_W_lin w hp hy hf
  unfold F; simp only [rho_lin]; fun_prop

lemma cont_DF_lin {X : Type*} [TopologicalSpace X] {f y : X → ℝ} (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => DF p (h.lin (y z) w) u (f z) := by
  have := h.cont_W_lin w hp hy hf
  have := h.cont_DV_lin u w hp hy hf
  unfold DF; simp only [rho_lin]; fun_prop

lemma cont_D2F_lin {X : Type*} [TopologicalSpace X] {f y : X → ℝ} (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => D2F p (h.lin (y z) w) u v (f z) := by
  have := h.cont_DV_lin v w hp hy hf
  have := h.cont_DV_lin u w hp hy hf
  have := h.cont_D2V_lin u v w hp hy hf
  unfold D2F; simp only [rho_lin]; fun_prop

lemma cont_F {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun z => F p h (f z) := by
  simpa only [lin_zero] using cont_F_lin hp h h (y := fun _ => 0) continuous_const hf
lemma cont_DF {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun z => DF p h u (f z) := by
  simpa only [lin_zero] using cont_DF_lin hp h u h (y := fun _ => 0) continuous_const hf
lemma cont_D2F {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun z => D2F p h u v (f z) := by
  simpa only [lin_zero] using cont_D2F_lin hp h u v h (y := fun _ => 0) continuous_const hf

lemma hasDerivAt_int_DF : HasDerivAt (fun x => ∫ θ in (0:ℝ)..2 * π, a.f0 θ * DF p (h.lin x w) u θ)
    (∫ θ in (0:ℝ)..2 * π, a.f0 θ * D2F p (h.lin x w) u w θ) x :=
  hasDerivAt_param (F := fun x θ => a.f0 θ * DF p (h.lin x w) u θ)
    (F' := fun x θ => a.f0 θ * D2F p (h.lin x w) u w θ)
    (fun x => by have := cont_DF hp (h.lin x w) u continuous_id; simp only [id] at this; fun_prop)
    (fun x θ => (hasDerivAt_DF hp h u w x θ).const_mul _)
    (by
      have := cont_D2F_lin hp h u w w (X := ℝ × ℝ) (y := fun z => z.1) (f := fun z => z.2) (by fun_prop) (by fun_prop)
      unfold Function.uncurry; fun_prop) _ _ _

/-- The trilinear form of the second variation is totally symmetric. -/
theorem D2F_adj : ∫ θ in (0:ℝ)..2 * π, a.f0 θ * D2F p h u w θ = ∫ θ in (0:ℝ)..2 * π, u.f0 θ * D2F p h a w θ := by
  have h1 := hasDerivAt_int_DF hp h u w a 0
  have h2 := hasDerivAt_int_DF hp h a w u 0
  simp only [lin_zero] at h1 h2
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_))
  exact DF_adj hp _ _ _

theorem D2F_rot : ∫ θ in (0:ℝ)..2 * π, a.f0 θ * D2F p h u w θ = ∫ θ in (0:ℝ)..2 * π, w.f0 θ * D2F p h a u θ := by
  rw [D2F_adj hp h a u w]
  exact intervalIntegral.integral_congr fun θ _ => by beta_reduce; rw [h.D2F_symm u w θ hp]

/-- Change of `∫ v DF_k[f]` along a segment, with the direction `w` undifferentiated. -/
theorem abs_DF_sub_le {C : ℝ} (hC : ∀ x ∈ Icc (0:ℝ) 1,
      |∫ θ in (0:ℝ)..2 * π, w.f0 θ * D2F p (h.lin x w) u v θ| ≤ C) :
    |(∫ θ in (0:ℝ)..2 * π, u.f0 θ * DF p (h.lin 1 w) v θ) -
      ∫ θ in (0:ℝ)..2 * π, u.f0 θ * DF p h v θ| ≤ C := by
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun x => ∫ θ in (0:ℝ)..2 * π, u.f0 θ * DF p (h.lin x w) v θ) (C := C)
    (fun x _ => (hasDerivAt_int_DF hp h v w u x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, D2F_rot hp]; exact hC x hx)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [lin_zero] using this

/-- Change of `∫ v F` along a segment. -/
theorem abs_F_sub_le {C D : ℝ} (hC : ∀ x ∈ Icc (0:ℝ) 1,
      |(∫ θ in (0:ℝ)..2 * π, w.f0 θ * DF p (h.lin x w) v θ) - D| ≤ C) :
    |(∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (h.lin 1 w) θ) -
      (∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p h θ) - D| ≤ C := by
  have hd : ∀ x, HasDerivAt (fun x => (∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (h.lin x w) θ) - x * D)
      ((∫ θ in (0:ℝ)..2 * π, v.f0 θ * DF p (h.lin x w) w θ) - 1 * D) x := fun x =>
    (hasDerivAt_param (F := fun x θ => v.f0 θ * F p (h.lin x w) θ)
      (F' := fun x θ => v.f0 θ * DF p (h.lin x w) w θ)
      (fun x => by have := cont_F hp (h.lin x w) continuous_id; simp only [id] at this; fun_prop)
      (fun x θ => (hasDerivAt_F hp h w x θ).const_mul _)
      (by
        have := cont_DF_lin hp h w w (X := ℝ × ℝ) (y := fun z => z.1) (f := fun z => z.2) (by fun_prop) (by fun_prop)
        unfold Function.uncurry; fun_prop) _ _ _).fun_sub ((hasDerivAt_id x).mul_const D)
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := C)
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, one_mul, DF_adj hp]; exact hC x hx)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [lin_zero, one_mul, zero_mul, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at this
  rwa [sub_right_comm] at this

end Jet
end FixedWidths
