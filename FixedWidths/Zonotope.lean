module
public import FixedWidths.NoiseContract

/-!
# The zonotope of a finite measure

A finite measure `m` on the circle has the support function `t ↦ ∫ |sin (t - u)| dm(u)`, whose radius of
curvature is `2 (m + m(· + π))`. It dominates the error functional pointwise in the curvature.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

variable (m : Measure ℝ) [IsFiniteMeasure m]

noncomputable def zon (m : Measure ℝ) (t : ℝ) : ℝ := ∫ u, |sin (t - u)| ∂m

lemma integrable_zon (t : ℝ) : Integrable (fun u => |sin (t - u)|) m :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun u => by
    rw [norm_eq_abs, abs_abs]; exact abs_sin_le_one _)

lemma continuous_zon : Continuous (zon m) :=
  continuous_of_dominated (bound := fun _ => 1) (fun t => by fun_prop)
    (fun t => Eventually.of_forall fun u => by rw [norm_eq_abs, abs_abs]; exact abs_sin_le_one _)
    (integrable_const _) (Eventually.of_forall fun u => by fun_prop)

lemma zon_nonneg (t : ℝ) : 0 ≤ zon m t := integral_nonneg fun u => abs_nonneg _

lemma zon_le (t : ℝ) : zon m t ≤ m.real univ := by
  calc zon m t ≤ ∫ _, (1:ℝ) ∂m := integral_mono (integrable_zon m t) (integrable_const _) fun u => abs_sin_le_one _
    _ = _ := by simp

lemma zon_per : Function.Periodic (zon m) (2 * π) := fun t => by
  unfold zon; congr 1; funext u
  rw [show t + 2 * π - u = t - u + 2 * π by ring, sin_add_two_pi]

lemma zon_cx (t s : ℝ) : 2 * cos s * zon m t ≤ zon m (t + s) + zon m (t - s) := by
  unfold zon
  rw [← integral_add (integrable_zon m _) (integrable_zon m _), ← integral_const_mul]
  refine integral_mono ((integrable_zon m _).const_mul _) ((integrable_zon m _).add (integrable_zon m _)) fun u => ?_
  have h : sin (t + s - u) + sin (t - s - u) = 2 * cos s * sin (t - u) := by
    rw [show t + s - u = t - u + s by ring, show t - s - u = t - u - s by ring, sin_add (t - u), sin_sub (t - u) s]; ring
  calc 2 * cos s * |sin (t - u)| ≤ |2 * cos s * sin (t - u)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ _ := by rw [← h]; exact abs_add_le _ _

lemma abs_sin_sub_le (a b u : ℝ) : |(|sin (a - u)| - |sin (b - u)|)| ≤ ‖dir a - dir b‖ := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  have h : ‖dir a - dir b‖ ^ 2 = (cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [dir]
  rw [h, sin_sub, sin_sub]
  nlinarith [sq_nonneg ((cos a - cos b) * cos u + (sin a - sin b) * sin u), sin_sq_add_cos_sq u]

lemma zon_lip (a b : ℝ) : |zon m a - zon m b| ≤ m.real univ * ‖dir a - dir b‖ := by
  unfold zon
  rw [← integral_sub (integrable_zon m _) (integrable_zon m _), mul_comm]
  rw [← norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (μ := m) (Eventually.of_forall fun u => (norm_eq_abs _).trans_le (abs_sin_sub_le a b u))

lemma integral_abs_sin_rho (ψ : Jet) (u : ℝ) :
    ∫ t in (0:ℝ)..2 * π, |sin (t - u)| * ψ.rho t = 2 * (ψ.f0 u + ψ.f0 (u + π)) := by
  have hper : Function.Periodic (fun t => |sin (t - u)| * ψ.rho t) (2 * π) := fun t => by
    show |sin (t + 2 * π - u)| * ψ.rho (t + 2 * π) = _
    rw [ψ.rho_per, show t + 2 * π - u = t - u + 2 * π by ring, sin_add_two_pi]
  have e1 := hper.intervalIntegral_add_eq u 0
  rw [zero_add] at e1
  have cr := ψ.cont_rho
  have c : Continuous fun t => |sin (t - u)| * ψ.rho t := by fun_prop
  have c' : Continuous fun t => sin (t - u) * ψ.rho t := by fun_prop
  have hd : ∀ t, HasDerivAt (fun t => sin (t - u) * ψ.f1 t - cos (t - u) * ψ.f0 t) (sin (t - u) * ψ.rho t) t := fun t => by
    refine ((((hasDerivAt_sin (t - u)).comp_sub_const t u).fun_mul (ψ.d2 t)).fun_sub
      (((hasDerivAt_cos (t - u)).comp_sub_const t u).fun_mul (ψ.d1 t))).congr_deriv ?_
    rw [rho]; ring
  have i : ∀ a b, ∫ t in a..b, sin (t - u) * ψ.rho t =
      (sin (b - u) * ψ.f1 b - cos (b - u) * ψ.f0 b) - (sin (a - u) * ψ.f1 a - cos (a - u) * ψ.f0 a) := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (c'.intervalIntegrable _ _)
  have p1 : ∫ t in u..u + π, |sin (t - u)| * ψ.rho t = ∫ t in u..u + π, sin (t - u) * ψ.rho t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at ht
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))]
  have p2 : ∫ t in (u + π)..u + 2 * π, |sin (t - u)| * ψ.rho t = -∫ t in (u + π)..u + 2 * π, sin (t - u) * ψ.rho t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at ht
    have : sin (t - u) ≤ 0 := by
      rw [show t - u = t - u - 2 * π + 2 * π by ring, sin_add_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
    rw [abs_of_nonpos this]; ring
  rw [← e1, ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable u (u + π)) (c.intervalIntegrable _ _),
    p1, p2, i, i, ψ.per]
  simp only [add_sub_cancel_left, sub_self, sin_pi, cos_pi, sin_zero, cos_zero, sin_two_pi, cos_two_pi]
  ring

/-- The mass of a nonnegative test function is dominated by the curvature of the zonotope. -/
lemma integral_le_zon (ψ : Jet) (h0 : ∀ t, 0 ≤ ψ.f0 t) :
    2 * ∫ u, ψ.f0 u ∂m ≤ ∫ t in (0:ℝ)..2 * π, zon m t * ψ.rho t := by
  have cr := ψ.cont_rho
  have c0 : Continuous ψ.f0 := by fun_prop
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, |ψ.f0 t| ≤ B := by
    obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0:ℝ) (2 * π)) ⟨0, le_rfl, two_pi_pos.le⟩ (c0.abs.continuousOn)
    refine ⟨|ψ.f0 x|, fun t => ?_⟩
    have hp : Function.Periodic ψ.f0 (2 * π) := ψ.per
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ two_pi_pos t
    rw [hyt]; exact hx ⟨hy.1, hy.2.le⟩
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) (2 * π)) (cr.continuousOn (f := ψ.rho))
  have int0 : ∀ c, Integrable (fun u => ψ.f0 (u + c)) m := fun c =>
    (integrable_const B).mono' (by fun_prop) (Eventually.of_forall fun u => hB _)
  have sw : ∫ t in (0:ℝ)..2 * π, zon m t * ψ.rho t = ∫ u, (∫ t in (0:ℝ)..2 * π, |sin (t - u)| * ψ.rho t) ∂m := by
    simp only [intervalIntegral.integral_of_le two_pi_pos.le]
    rw [integral_integral_swap (μ := m) (ν := volume.restrict (Ioc (0:ℝ) (2 * π))) (f := fun u t => |sin (t - u)| * ψ.rho t)]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [zon]; rw [integral_mul_const]
    · have hf : Continuous (Function.uncurry fun u t : ℝ => |sin (t - u)| * ψ.rho t) := by
        unfold Function.uncurry; fun_prop
      refine (integrable_const B').mono' hf.aestronglyMeasurable ?_
      have : ∀ᵐ z ∂m.prod (volume.restrict (Ioc (0:ℝ) (2 * π))), z.2 ∈ Ioc (0:ℝ) (2 * π) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [this] with z hz
      show ‖|sin (z.2 - z.1)| * ψ.rho z.2‖ ≤ B'
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hB' z.2 ⟨hz.1.le, hz.2⟩)
      rw [norm_eq_abs, abs_abs]; exact abs_sin_le_one _
  rw [sw]
  have e9 : ∀ u, ∫ t in (0:ℝ)..2 * π, |sin (t - u)| * ψ.rho t = 2 * (ψ.f0 u + ψ.f0 (u + π)) := integral_abs_sin_rho ψ
  simp only [e9]
  rw [integral_const_mul]
  have i0 : Integrable (fun u => ψ.f0 u) m := by simpa using int0 0
  refine mul_le_mul_of_nonneg_left (integral_mono i0 (i0.add (int0 π)) fun u => ?_) two_pos.le
  show ψ.f0 u ≤ ψ.f0 u + ψ.f0 (u + π)
  linarith [h0 (u + π)]

/-- The data `X` of `NPair` made from a finite measure. -/
theorem exists_zonotope {c Q E : ℝ} (hc : 0 < c) (hQ : 1 ≤ Q) (hE : 0 < E) (h : m.real univ ≤ c * E) :
    ∃ (X : ℝ → ℝ) (Xc : Continuous X), Function.Periodic X (2 * π) ∧ (∀ t, 0 ≤ X t) ∧ (∀ t, X t ≤ 1 / 2) ∧
      (∀ a b, |X a - X b| ≤ 1 / Q * ‖dir a - dir b‖) ∧
      (∀ t s, 2 * cos s * X t ≤ X (t + s) + X (t - s)) ∧
      ∀ (φ : Jet), (∀ t, 0 ≤ φ.f0 t) → ∀ y, ∫ u, (φ.refl y).f0 u ∂m ≤ c * (Q * E) * (conv X Xc φ).rho y := by
  have Q0 : 0 < Q := by linarith
  set d := (2 * (Q * E) * c)⁻¹ with hd
  have d0 : 0 < d := by positivity
  have hdm : d * m.real univ ≤ 1 / (2 * Q) := by
    calc _ ≤ d * (c * E) := by gcongr
      _ = _ := by rw [hd]; field_simp
  have hQ2 : 1 / (2 * Q) ≤ 1 / 2 := by gcongr; linarith
  have hQ3 : 1 / (2 * Q) ≤ 1 / Q := by gcongr; linarith
  refine ⟨fun t => d * zon m t, (continuous_zon m).const_mul d, fun t => ?_, fun t => ?_, fun t => ?_, fun a b => ?_,
    fun t s => ?_, fun φ hφ y => ?_⟩
  · show d * zon m (t + 2 * π) = _; rw [zon_per]
  · exact mul_nonneg d0.le (zon_nonneg m t)
  · exact (mul_le_mul_of_nonneg_left (zon_le m t) d0.le).trans (hdm.trans hQ2)
  · rw [← mul_sub, abs_mul, abs_of_pos d0]
    calc _ ≤ d * (m.real univ * ‖dir a - dir b‖) := mul_le_mul_of_nonneg_left (zon_lip m a b) d0.le
      _ = d * m.real univ * ‖dir a - dir b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdm.trans hQ3) (norm_nonneg _)
  · have := mul_le_mul_of_nonneg_left (zon_cx m t s) d0.le
    linarith
  · have h1 := integral_le_zon m (φ.refl y) fun t => hφ _
    have e2 : (conv (fun t => d * zon m t) ((continuous_zon m).const_mul d) φ).rho y =
        ∫ t in (0:ℝ)..2 * π, d * zon m t * (φ.refl y).rho t := conv_rho _ _ _
    simp only [mul_assoc d] at e2
    rw [e2, intervalIntegral.integral_const_mul]
    have : c * (Q * E) * (d * ∫ t in (0:ℝ)..2 * π, zon m t * (φ.refl y).rho t) =
        (∫ t in (0:ℝ)..2 * π, zon m t * (φ.refl y).rho t) / 2 := by rw [hd]; field_simp
    rw [this]; linarith

end FixedWidths
