module

public import FixedWidths.Gauss
public import FixedWidths.SelfAdj

@[expose] public section

/-!
# The trilinear estimate

`|∫ w D²F_k[f, v]| ≤ C sup|w| Q² (4^p / Q) M ‖v‖` where `M` bounds the width function of `f`, its
derivative over `Q` and its density over `Q²`, and `‖v‖` is the corresponding `L¹` norm.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

/-- `∫_0^{2π} g = ∫_{-π}^{π} g (θ + π + s) ds`. -/
lemma shift_int {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (θ : ℝ) :
    ∫ α in (0:ℝ)..2 * π, g α = ∫ s in -π..π, g (θ + π + s) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => g x) (θ + π)]
  have := hg.intervalIntegral_add_eq 0 (θ + π + -π)
  rw [zero_add] at this
  rw [this]; congr 1; ring

lemma shift_per {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (c : ℝ) :
    ∫ t in (0:ℝ)..2 * π, g (t + c) = ∫ t in (0:ℝ)..2 * π, g t := by
  rw [intervalIntegral.integral_comp_add_right (fun x => g x) c]
  have := hg.intervalIntegral_add_eq 0 (0 + c)
  rw [zero_add] at this
  rw [this]; congr 1; ring

variable (Q : ℝ) (v : Jet) (θ s : ℝ)

/-- Averaged density at the antipode. -/
noncomputable def avg : ℝ := ∫ r in -π..π, lor Q r * |v.rho (θ + π + r)|
/-- The pointwise size of `B_v`. -/
noncomputable def siz : ℝ := |v.G θ| + |v.G1 θ| / Q + v.mas θ s / Q
/-- The averaged size. -/
noncomputable def Pv : ℝ := |v.G θ| + |v.G1 θ| / Q + avg Q v θ / Q
/-- The scaled `L¹` norm. -/
noncomputable def NY : ℝ := (∫ t in (0:ℝ)..2 * π, |v.G t|) + (∫ t in (0:ℝ)..2 * π, |v.G1 t|) / Q +
  (∫ t in (0:ℝ)..2 * π, |v.rho t|) / Q ^ 2

@[fun_prop] lemma cont_avg {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => avg Q v (f x) := by
  unfold avg
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
    unfold Function.uncurry; fun_prop) _ _
@[fun_prop] lemma cont_siz {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => siz Q v (f x) (g x) := by unfold siz; fun_prop
@[fun_prop] lemma cont_Pv {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => Pv Q v (f x) := by unfold Pv; fun_prop

variable {Q}

lemma avg_nonneg : 0 ≤ avg Q v θ :=
  intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun r _ => mul_nonneg (lor_pos _ _).le (abs_nonneg _)
lemma siz_nonneg (hQ : 0 < Q) : 0 ≤ siz Q v θ s := by have := v.mas_nonneg θ s; unfold siz; positivity
lemma Pv_nonneg (hQ : 0 < Q) : 0 ≤ Pv Q v θ := by have := v.avg_nonneg (Q := Q) θ; unfold Pv; positivity

lemma abs_B_siz (hQ : 0 < Q) : |v.B θ (θ + π + s)| ≤ (1 + |Q * s|) * siz Q v θ s := by
  refine (v.abs_B_le θ s).trans ?_
  have h1 : |s| = |Q * s| / Q := by rw [abs_mul, abs_of_pos hQ]; field_simp
  have := v.mas_nonneg θ s
  rw [h1]
  set z := |Q * s|
  have hz : 0 ≤ z := abs_nonneg _
  have : (1 + z) * siz Q v θ s = |v.G θ| + z / Q * |v.G1 θ| + z / Q * v.mas θ s +
      (z * |v.G θ| + |v.G1 θ| / Q + v.mas θ s / Q) := by unfold siz; ring
  rw [this]
  have : 0 ≤ z * |v.G θ| + |v.G1 θ| / Q + v.mas θ s / Q := by positivity
  linarith

lemma abs_S_siz (hQ : 1 ≤ Q) : |v.S θ (θ + π + s)| ≤ Q * (1 + |Q * s|) * siz Q v θ s := by
  refine (v.abs_S_le θ s).trans ?_
  have hQ0 : 0 < Q := by linarith
  have h1 : |s| ≤ Q * |Q * s| := by
    rw [abs_mul, abs_of_pos hQ0]; nlinarith [abs_nonneg s, mul_le_mul hQ hQ zero_le_one hQ0.le]
  have h2 := v.mas_nonneg θ s
  set z := |Q * s|
  have hz : 0 ≤ z := abs_nonneg _
  have h3 : Q * (1 + z) * siz Q v θ s = Q * z * |v.G θ| + |v.G1 θ| + v.mas θ s +
      (Q * |v.G θ| + z * |v.G1 θ| + z * v.mas θ s) := by unfold siz; field_simp; ring
  have h4 : 0 ≤ Q * |v.G θ| + z * |v.G1 θ| + z * v.mas θ s := by positivity
  have h5 : |s| * |v.G θ| ≤ Q * z * |v.G θ| := by gcongr
  rw [h3]; linarith

lemma lor_mas_le {s : ℝ} (hs : |s| ≤ π) :
    lor Q s ^ 2 * v.mas θ s ≤ ∫ r in -π..π, lor Q r * lor Q (s - r) * |v.rho (θ + π + r)| := by
  have h0 : v.mas θ s = |∫ r in (0:ℝ)..s, (|v.rho (θ + π + r)|)| := by
    rw [mas, intervalIntegral.integral_comp_add_left (fun x => |v.rho x|) (θ + π), add_zero]
  have key : ∀ a b, a ≤ b → -π ≤ a → b ≤ π → (∀ r ∈ Icc a b, |r| ≤ |s| ∧ |s - r| ≤ |s|) →
      lor Q s ^ 2 * ∫ r in a..b, |v.rho (θ + π + r)| ≤
        ∫ r in -π..π, lor Q r * lor Q (s - r) * |v.rho (θ + π + r)| := by
    intro a b hab ha hb h
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_on hab ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r => lor Q r * lor Q (s - r) * |v.rho (θ + π + r)|).intervalIntegrable _ _)
      fun r hr => mul_le_mul_of_nonneg_right (lor_sq_le (h r hr).1 (h r hr).2) (abs_nonneg _)).trans ?_
    refine intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun r =>
      mul_nonneg (mul_nonneg (lor_pos _ _).le (lor_pos _ _).le) (abs_nonneg _))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [h0]
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _)]
    refine key 0 s h (by linarith) h2 fun r hr => ?_
    rw [abs_of_nonneg h, abs_of_nonneg hr.1, abs_of_nonneg (by linarith [hr.2])]
    exact ⟨hr.2, by linarith [hr.1]⟩
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg h fun _ _ => abs_nonneg _)]
    refine key s 0 h h1 (by linarith) fun r hr => ?_
    rw [abs_of_nonpos h, abs_of_nonpos hr.2, abs_of_nonpos (by linarith [hr.1])]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

variable {U : Jet} (H : Mass Q U)
include H

/-- The core window estimate. -/
lemma Mass.core : ∫ s in -π..π, lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s ≤ winC / Q * Pv Q v θ := by
  have hQ := H.Q0
  have hpi : -π ≤ π := by linarith [pi_pos]
  have w0 := H.win (a := θ + π) (r := 0) hpi
  simp only [sub_zero] at w0
  set A := |v.G θ| + |v.G1 θ| / Q with hA
  have A0 : 0 ≤ A := by positivity
  have h1 : ∫ s in -π..π, lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s ≤
      ∫ s in -π..π, (A * (lor Q s * U.rho (θ + π + s)) +
        1 / Q * ∫ r in -π..π, lor Q r * |v.rho (θ + π + r)| * (lor Q (s - r) * U.rho (θ + π + s))) := by
    refine intervalIntegral.integral_mono_on hpi ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (Continuous.add (by fun_prop) (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
          unfold Function.uncurry; fun_prop) _ _))) _ _) fun s hs => ?_
    have h2 := v.lor_mas_le (Q := Q) θ (s := s) (abs_le.mpr hs)
    have h3 : ∫ r in -π..π, lor Q r * |v.rho (θ + π + r)| * (lor Q (s - r) * U.rho (θ + π + s)) =
        (∫ r in -π..π, lor Q r * lor Q (s - r) * |v.rho (θ + π + r)|) * U.rho (θ + π + s) := by
      rw [← intervalIntegral.integral_mul_const]; congr 1; ext r; ring
    rw [h3]
    have h4 : lor Q s ^ 2 ≤ lor Q s := by nlinarith [lor_pos Q s, lor_le_one Q s]
    have hu := H.nn (θ + π + s)
    calc lor Q s ^ 2 * U.rho (θ + π + s) * siz Q v θ s
        = A * (lor Q s ^ 2 * U.rho (θ + π + s)) + 1 / Q * ((lor Q s ^ 2 * v.mas θ s) * U.rho (θ + π + s)) := by
          rw [hA, siz]; ring
      _ ≤ _ := by gcongr
  refine h1.trans ?_
  have hc2 : Continuous fun s => 1 / Q * ∫ r in -π..π, lor Q r * |v.rho (θ + π + r)| *
      (lor Q (s - r) * U.rho (θ + π + s)) := continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
          unfold Function.uncurry; fun_prop) _ _)
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    swap_cont (by unfold Function.uncurry; fun_prop) hpi]
  have h5 : ∫ r in -π..π, ∫ s in -π..π, lor Q r * |v.rho (θ + π + r)| * (lor Q (s - r) * U.rho (θ + π + s)) ≤
      ∫ r in -π..π, winC / Q * (lor Q r * |v.rho (θ + π + r)|) := by
    refine intervalIntegral.integral_mono_on hpi (Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
          unfold Function.uncurry; fun_prop) _ _) _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun r _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (winC / Q)]
    exact mul_le_mul_of_nonneg_left (H.win hpi) (mul_nonneg (lor_pos _ _).le (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h5
  have e6 : winC / Q * Pv Q v θ = A * (winC / Q) + 1 / Q * (winC / Q * avg Q v θ) := by
    rw [hA, Pv]; ring
  rw [e6]
  unfold avg
  gcongr

/-- The averaged size integrates against the density to the scaled norm. -/
lemma Mass.int_Pv : ∫ t in (0:ℝ)..2 * π, U.rho t * Pv Q v t ≤ (40 + winC) * NY Q v := by
  have hQ := H.Q0
  have h2 : (0:ℝ) ≤ 2 * π := by positivity
  have hpi : -π ≤ π := by linarith [pi_pos]
  have a0 := H.weight_abs v.hasDerivAt_G (by fun_prop) (by simpa using v.G_per 0)
  have a1 := H.weight_abs v.hasDerivAt_G1 (by fun_prop) (by simpa using v.G1_per 0)
  set g0 := ∫ t in (0:ℝ)..2 * π, |v.G t| with hg0
  set g1 := ∫ t in (0:ℝ)..2 * π, |v.G1 t| with hg1
  set r1 := ∫ t in (0:ℝ)..2 * π, |v.rho t| with hr1
  have g0n : 0 ≤ g0 := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
  have g1n : 0 ≤ g1 := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
  have r1n : 0 ≤ r1 := intervalIntegral.integral_nonneg h2 fun _ _ => abs_nonneg _
  have rs : ∀ c, ∫ t in (0:ℝ)..2 * π, |v.rho (t + c)| = r1 := fun c => by
    have hp : Function.Periodic (fun t => |v.rho t|) (2 * π) := fun t => by simp only [v.rho_per]
    exact shift_per hp c
  have a2 : ∫ t in (0:ℝ)..2 * π, |v.rho t + v.rho (t + π) - v.G t| ≤ g0 + 2 * r1 := by
    have : ∫ t in (0:ℝ)..2 * π, |v.rho t + v.rho (t + π) - v.G t| ≤
        ∫ t in (0:ℝ)..2 * π, (|v.rho t| + |v.rho (t + π)| + |v.G t|) := by
      refine intervalIntegral.integral_mono_on h2 ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
      exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), rs π] at this
    linarith
  have a3 : ∫ t in (0:ℝ)..2 * π, U.rho t * avg Q v t ≤ winC / Q * r1 := by
    have e1 : ∫ t in (0:ℝ)..2 * π, U.rho t * avg Q v t =
        ∫ t in (0:ℝ)..2 * π, ∫ r in -π..π, U.rho t * (lor Q r * |v.rho (t + π + r)|) := by
      simp only [avg, intervalIntegral.integral_const_mul]
    rw [e1, swap_cont (by unfold Function.uncurry; fun_prop) hpi]
    have e2 : ∀ r, ∫ t in (0:ℝ)..2 * π, U.rho t * (lor Q r * |v.rho (t + π + r)|) =
        ∫ t in (0:ℝ)..2 * π, |v.rho t| * (lor Q r * U.rho (t - π - r)) := fun r => by
      have hp : Function.Periodic (fun t => |v.rho t| * (lor Q r * U.rho (t - π - r))) (2 * π) := fun t => by
        simp only [v.rho_per]
        rw [show t + 2 * π - π - r = t - π - r + 2 * π by ring, U.rho_per]
      rw [← shift_per hp (π + r)]
      congr 1; ext t
      rw [show t + (π + r) - π - r = t by ring, ← add_assoc]; ring
    simp only [e2]
    rw [swap_cont (by unfold Function.uncurry; fun_prop) h2, hr1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2 (Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
          unfold Function.uncurry; fun_prop) _ _) _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (winC / Q)]
    exact mul_le_mul_of_nonneg_left H.win_neg (abs_nonneg _)
  have e : ∫ t in (0:ℝ)..2 * π, U.rho t * Pv Q v t = (∫ t in (0:ℝ)..2 * π, U.rho t * |v.G t|) +
      (∫ t in (0:ℝ)..2 * π, U.rho t * |v.G1 t|) / Q + (∫ t in (0:ℝ)..2 * π, U.rho t * avg Q v t) / Q := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1; ext t; unfold Pv; ring
  have b1 : 1 / Q ≤ 1 := (div_le_one hQ).mpr H.Q1
  have b2 : (1 / Q) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) b1
  have wn := winC_pos
  have hY : NY Q v = g0 + 1 / Q * g1 + (1 / Q) ^ 2 * r1 := by rw [NY, ← hg0, ← hg1, ← hr1]; ring
  rw [e, hY]
  have c1 : (∫ t in (0:ℝ)..2 * π, U.rho t * |v.G1 t|) / Q ≤ 1 / Q * (20 * (g1 + 1 / Q * (g0 + 2 * r1))) := by
    rw [div_eq_mul_one_div, mul_comm]
    gcongr
    refine a1.trans ?_
    rw [div_eq_mul_one_div, mul_comm _ (1 / Q)]
    gcongr
  have c2 : (∫ t in (0:ℝ)..2 * π, U.rho t * avg Q v t) / Q ≤ 1 / Q * (winC * (1 / Q) * r1) := by
    rw [div_eq_mul_one_div, mul_comm]
    gcongr
    exact a3.trans (le_of_eq (by ring))
  have c0 : ∫ t in (0:ℝ)..2 * π, U.rho t * |v.G t| ≤ 20 * (g0 + 1 / Q * g1) := a0.trans (le_of_eq (by ring))
  set x := 1 / Q
  have x0 : 0 ≤ x := by positivity
  nlinarith [mul_le_mul_of_nonneg_right b2 g0n, mul_nonneg wn.le g0n, mul_nonneg wn.le (mul_nonneg x0 g1n)]

end Jet
end FixedWidths
