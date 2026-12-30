module

public import FixedWidths.SelfAdj

@[expose] public section

/-!
# Window estimates for curvature measures

`Mass Q U` says that the nonnegative density `ρ_U` has a potential `U` with `0 ≤ U ≤ 4` and
`|U'| ≤ 10 / Q`. Then `ρ_U` gives mass `O(1/Q)` to every window of length `1/Q`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The Lorentzian weight at the scale `1/Q`. -/
noncomputable def lor (Q s : ℝ) : ℝ := (1 + (Q * s) ^ 2)⁻¹

lemma lor_pos (Q s : ℝ) : 0 < lor Q s := by unfold lor; positivity
lemma lor_le_one (Q s : ℝ) : lor Q s ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (Q * s)])
lemma lor_neg (Q s : ℝ) : lor Q (-s) = lor Q s := by simp [lor]
@[fun_prop] lemma cont_lor {X : Type*} [TopologicalSpace X] {f : X → ℝ} (Q : ℝ) (hf : Continuous f) :
    Continuous fun x => lor Q (f x) := by
  unfold lor
  exact Continuous.inv₀ (by fun_prop) fun x => by positivity

/-- The derivative of the weight. -/
noncomputable def lor' (Q s : ℝ) : ℝ := -(2 * Q ^ 2 * s) * lor Q s ^ 2

@[fun_prop] lemma cont_lor' {X : Type*} [TopologicalSpace X] {f : X → ℝ} (Q : ℝ) (hf : Continuous f) :
    Continuous fun x => lor' Q (f x) := by unfold lor'; fun_prop

lemma hasDerivAt_lor (Q s : ℝ) : HasDerivAt (lor Q) (lor' Q s) s := by
  have h : HasDerivAt (fun s => 1 + (Q * s) ^ 2) (2 * Q ^ 2 * s) s :=
    ((((hasDerivAt_id s).const_mul Q).fun_pow 2).const_add 1).congr_deriv (by push_cast; simp; ring)
  exact (h.fun_inv (by positivity)).congr_deriv (by
    have : (1 + (Q * s) ^ 2) ≠ 0 := by positivity
    unfold lor' lor; field_simp)

lemma abs_lor'_le {Q : ℝ} (hQ : 0 < Q) (s : ℝ) : |lor' Q s| ≤ Q * lor Q s := by
  have h1 := lor_pos Q s
  have h2 : lor Q s * (1 + (Q * s) ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  unfold lor'
  rw [abs_mul, abs_neg, abs_of_pos (pow_pos h1 2), abs_mul, abs_of_pos (by positivity : 0 < 2 * Q ^ 2)]
  have h3 : 2 * (Q * |s|) ≤ 1 + (Q * s) ^ 2 := by
    nlinarith [sq_nonneg (Q * |s| - 1), sq_abs s, mul_pow Q |s| 2, mul_pow Q s 2]
  calc 2 * Q ^ 2 * |s| * lor Q s ^ 2 = Q * lor Q s * (lor Q s * (2 * (Q * |s|))) := by ring
    _ ≤ Q * lor Q s * (lor Q s * (1 + (Q * s) ^ 2)) := by gcongr
    _ = _ := by rw [h2, mul_one]

lemma integral_lor_le {Q : ℝ} (hQ : 0 < Q) (a b r : ℝ) :
    ∫ s in a..b, lor Q (s - r) ≤ π / Q := by
  rw [intervalIntegral.integral_comp_sub_right (fun s => lor Q s)]
  simp only [lor]
  rw [intervalIntegral.integral_comp_mul_left (fun x => (1 + x ^ 2)⁻¹) hQ.ne',
    integral_inv_one_add_sq, smul_eq_mul, inv_mul_eq_div]
  gcongr
  linarith [(arctan_lt_pi_div_two (Q * (b - r))), (neg_pi_div_two_lt_arctan (Q * (a - r)))]

/-- The product inequality used to split a double window. -/
lemma lor_sq_le {Q s r : ℝ} (h1 : |r| ≤ |s|) (h2 : |s - r| ≤ |s|) :
    lor Q s ^ 2 ≤ lor Q r * lor Q (s - r) := by
  have a : ∀ t, |t| ≤ |s| → lor Q s ≤ lor Q t := fun t ht => by
    unfold lor
    refine inv_anti₀ (by positivity) ?_
    rw [mul_pow, mul_pow]
    have := sq_le_sq.mpr ht
    gcongr
  rw [sq]
  exact mul_le_mul (a r h1) (a _ h2) (lor_pos _ _).le (lor_pos _ _).le

namespace Jet

/-- A density with bounded potential of small slope. -/
structure Mass (Q : ℝ) (U : Jet) : Prop where
  Q1 : 1 ≤ Q
  nn : ∀ t, 0 ≤ U.rho t
  f0_nn : ∀ t, 0 ≤ U.f0 t
  f0_le : ∀ t, U.f0 t ≤ 4
  f1_le : ∀ t, |U.f1 t| ≤ 20 / Q

variable {Q : ℝ} {U : Jet} (H : Mass Q U)
include H

lemma Mass.Q0 : 0 < Q := by linarith [H.Q1]

/-- Weighted mass on an interval. -/
lemma Mass.weight_le {g g' : ℝ → ℝ} {a b G G' : ℝ} (hab : a ≤ b) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (h0 : ∀ t, 0 ≤ g t) (hG : ∀ t, g t ≤ G) (hI : ∫ t in a..b, |g' t| ≤ G') :
    ∫ t in a..b, g t * U.rho t ≤ 4 * (∫ t in a..b, g t) + 20 / Q * (2 * G + G') := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hQ := H.Q0
  have e : ∫ t in a..b, g t * U.rho t = (∫ t in a..b, g t * U.f0 t) +
      ((g b * U.f1 b - g a * U.f1 a) - ∫ t in a..b, g' t * U.f1 t) := by
    rw [← intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hg t) (fun t _ => U.d2 t)
      (hc.intervalIntegrable _ _) (U.c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by simp only [rho]; ring
  have h1 : ∫ t in a..b, g t * U.f0 t ≤ 4 * ∫ t in a..b, g t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => by nlinarith [h0 t, H.f0_le t]
  have h2 : ∀ t, |g t * U.f1 t| ≤ 20 / Q * G := fun t => by
    rw [abs_mul, abs_of_nonneg (h0 t), mul_comm]
    exact mul_le_mul (H.f1_le t) (hG t) (h0 t) (by positivity)
  have h3 : |∫ t in a..b, g' t * U.f1 t| ≤ 20 / Q * G' := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hI (by positivity))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (H.f1_le t) (abs_nonneg _)
  rw [e]
  linarith [(abs_le.mp (h2 b)).2, (abs_le.mp (h2 a)).1, (abs_le.mp h3).1]

/-- The absolute window constant. -/
noncomputable def winC : ℝ := 24 * π + 40
omit H in
lemma winC_pos : 0 < winC := by unfold winC; positivity

lemma Mass.win {a r c d : ℝ} (hcd : c ≤ d) : ∫ s in c..d, lor Q (s - r) * U.rho (a + s) ≤ winC / Q := by
  have hQ := H.Q0
  have hd : ∀ t, HasDerivAt (fun t => lor Q (t - (a + r))) (lor' Q (t - (a + r))) t := fun t =>
    (hasDerivAt_lor Q (t - (a + r))).comp_sub_const t (a + r)
  have key := H.weight_le (a := a + c) (b := a + d) (G := 1) (G' := π) (by linarith) hd (by fun_prop)
    (fun t => (lor_pos _ _).le) (fun t => lor_le_one _ _) (by
      refine (intervalIntegral.integral_mono_on (by linarith) ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t => Q * lor Q (t - (a + r))).intervalIntegrable _ _)
        fun t _ => abs_lor'_le hQ _).trans ?_
      rw [intervalIntegral.integral_const_mul]
      calc _ ≤ Q * (π / Q) := by gcongr; exact integral_lor_le hQ _ _ _
        _ = π := by field_simp)
  have e : ∫ s in c..d, lor Q (s - r) * U.rho (a + s) =
      ∫ t in a + c..a + d, lor Q (t - (a + r)) * U.rho t := by
    rw [← intervalIntegral.integral_comp_add_left (fun t => lor Q (t - (a + r)) * U.rho t)]
    simp only [add_sub_add_left_eq_sub]
  rw [e]
  refine key.trans ?_
  have := integral_lor_le hQ (a + c) (a + d) (a + r)
  calc _ ≤ 4 * (π / Q) + 20 / Q * (2 * 1 + π) := by gcongr
    _ = _ := by unfold winC; ring

lemma Mass.win_neg {a : ℝ} : ∫ s in -π..π, lor Q s * U.rho (a - s) ≤ winC / Q := by
  have h := H.win (a := a) (r := 0) (c := -π) (d := π) (by linarith [pi_pos])
  have e := intervalIntegral.integral_comp_neg (a := -π) (b := π) (fun s => lor Q (s - 0) * U.rho (a + s))
  rw [neg_neg] at e
  rw [← e] at h
  simpa [lor_neg, sub_eq_add_neg] using h

/-- The plain mass of an interval. -/
lemma Mass.mass_le {a b : ℝ} (hab : a ≤ b) : ∫ t in a..b, U.rho t ≤ 4 * (b - a) + 40 / Q := by
  have := H.weight_le (g := fun _ => 1) (g' := fun _ => 0) (G := 1) (G' := 0) hab
    (fun t => hasDerivAt_const t 1) (by fun_prop) (by simp) (by simp) (by simp)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
  refine this.trans (by apply le_of_eq; ring)

/-- `∫ ρ |u|` is controlled by the `L¹` norms of `u` and `u' / Q`. -/
lemma Mass.weight_abs {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hc : Continuous u')
    (hp : u (2 * π) = u 0) :
    ∫ t in (0:ℝ)..2 * π, U.rho t * |u t| ≤
      20 * ((∫ t in (0:ℝ)..2 * π, |u t|) + (∫ t in (0:ℝ)..2 * π, |u' t|) / Q) := by
  have hQ := H.Q0
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  set I0 := ∫ t in (0:ℝ)..2 * π, |u t| with hI0
  set I1 := ∫ t in (0:ℝ)..2 * π, |u' t| with hI1
  have i0 : 0 ≤ I0 := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
  have i1 : 0 ≤ I1 := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
  suffices key : ∀ ε > 0, ∫ t in (0:ℝ)..2 * π, U.rho t * |u t| ≤ 4 * (I0 + ε * (2 * π)) + 20 / Q * I1 by
    have : ∫ t in (0:ℝ)..2 * π, U.rho t * |u t| ≤ 4 * I0 + 20 / Q * I1 := by
      refine le_of_forall_pos_le_add fun ε hε => (key (ε / (8 * π)) (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    refine this.trans ?_
    rw [mul_add, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  intro ε hε
  set g : ℝ → ℝ := fun t => √(u t ^ 2 + ε ^ 2) with hg
  have gp : ∀ t, 0 < g t := fun t => sqrt_pos.mpr (by positivity)
  have cg : Continuous g := by rw [hg]; fun_prop
  have dg : ∀ t, HasDerivAt g (u t * u' t / g t) t := fun t => by
    refine ((((hu t).fun_pow 2).add_const (ε ^ 2)).sqrt (by positivity)).congr_deriv ?_
    have := (gp t).ne'
    simp only [hg] at this ⊢; field_simp; push_cast; ring
  have ug : ∀ t, |u t| ≤ g t := fun t => abs_le_sqrt (by nlinarith [sq_nonneg ε])
  have gu : ∀ t, g t ≤ |u t| + ε := fun t => by
    refine (sqrt_le_sqrt (y := (|u t| + ε) ^ 2) ?_).trans_eq (sqrt_sq (by positivity))
    have := mul_nonneg (abs_nonneg (u t)) hε.le
    nlinarith [sq_abs (u t)]
  have dc : Continuous fun t => u t * u' t / g t := (cu.mul hc).div cg fun t => (gp t).ne'
  have e : ∫ t in (0:ℝ)..2 * π, g t * U.rho t = (∫ t in (0:ℝ)..2 * π, g t * U.f0 t) +
      ((g (2 * π) * U.f1 (2 * π) - g 0 * U.f1 0) - ∫ t in (0:ℝ)..2 * π, u t * u' t / g t * U.f1 t) := by
    rw [← intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => dg t) (fun t _ => U.d2 t)
      (dc.intervalIntegrable _ _) (U.c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by simp only [rho]; ring
  have pg : g (2 * π) * U.f1 (2 * π) - g 0 * U.f1 0 = 0 := by
    have := U.per1 0; rw [zero_add] at this
    simp only [hg, hp, this, sub_self]
  have b1 : ∫ t in (0:ℝ)..2 * π, g t * U.f0 t ≤ 4 * (I0 + ε * (2 * π)) := by
    have : ∫ t in (0:ℝ)..2 * π, 4 * (|u t| + ε) = 4 * (I0 + ε * (2 * π)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      simp; ring
    rw [← this]
    refine intervalIntegral.integral_mono_on h2 ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
    nlinarith [gp t, gu t, H.f0_le t, H.f0_nn t]
  have b2 : |∫ t in (0:ℝ)..2 * π, u t * u' t / g t * U.f1 t| ≤ 20 / Q * I1 := by
    refine (intervalIntegral.abs_integral_le_integral_abs h2).trans ?_
    rw [hI1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2 ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (gp t), mul_comm]
    refine mul_le_mul (H.f1_le t) ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (gp t), mul_comm]
    exact mul_le_mul_of_nonneg_left (ug t) (abs_nonneg _)
  have b0 : ∫ t in (0:ℝ)..2 * π, U.rho t * |u t| ≤ ∫ t in (0:ℝ)..2 * π, g t * U.rho t :=
    intervalIntegral.integral_mono_on h2 ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ug t) (H.nn t)
  rw [e, pg] at b0
  linarith [(abs_le.mp b2).1]

end Jet
end FixedWidths
