module

public import FixedWidths.AmpT
public import FixedWidths.AmpLam

@[expose] public section

/-!
# The residual of the amplified pair

The linearised operator at the disc inverts `LamJ` up to the projection to the frequencies `1`
and `j`. The remaining part of the equation is a contraction for the size `SB`.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

namespace Jet
variable {j p : ℝ}

lemma SJ.mb {D : ℝ} {v : Jet} (h : SJ j D v) (hj : 1 ≤ j) : MB j (2 * D) v := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (h.b0 0)
  refine ⟨fun t => (abs_add_le _ _).trans (by linarith [h.b0 t, h.b0 (t + π)]),
    fun t => (abs_add_le _ _).trans (by linarith [h.b1 t, h.b1 (t + π)]),
    fun t => (abs_add_le _ _).trans ((add_le_add (h.b0 t) (h.b2 t)).trans ?_)⟩
  have : D ≤ j ^ 2 * D := le_mul_of_one_le_left hD (by nlinarith)
  linarith

lemma cosJ_SJ {n : ℤ} {C : ℝ} (hj : 0 < j) (hC : 1 ≤ C) (h : |(n:ℝ)| ≤ C * j) (a : ℝ) : SJ j (C ^ 2) (cosJ n a) := by
  have h2 : (n:ℝ) ^ 2 ≤ C ^ 2 * j ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
  refine ⟨fun t => (abs_cos_le_one _).trans (by nlinarith), fun t => ?_, fun t => ?_⟩
  · simp only [cosJ, abs_neg, abs_mul]
    calc _ ≤ C * j * 1 := mul_le_mul h (abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = j * (C * 1) := by ring
      _ ≤ j * (C * C) := by gcongr
      _ = _ := by ring
  · simp only [cosJ, abs_neg, abs_mul, abs_pow, sq_abs]
    calc _ ≤ C ^ 2 * j ^ 2 * 1 := mul_le_mul h2 (abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

section
variable (H : Reg j p)
include H

lemma NN_lin (v w z : Jet) (x θ : ℝ) : NN j p v (w.lin x z) θ = NN j p v w θ + x * NN j p v z θ := by
  have c := fun w => (cont_gI_ptJ H v w θ).intervalIntegrable (μ := volume) (-π) π
  have e : ∀ s, gI j p s (ptJ j v θ s) (ptJ j (w.lin x z) θ s) =
      gI j p s (ptJ j v θ s) (ptJ j w θ s) + x * gI j p s (ptJ j v θ s) (ptJ j z θ s) := fun s => by
    simp only [ptJ_lin, gI, map_add, map_smul, smul_eq_mul, add_apply, smul_apply]; ring
  simp only [NN, e]
  rw [intervalIntegral.integral_add (c w) ((c z).const_mul x), intervalIntegral.integral_const_mul]
  ring

omit H in
lemma NN_const_zero (v : Jet) (θ : ℝ) : NN j p v (const 0) θ = 0 := by
  have : ∀ s, ptJ j (const 0) θ s = 0 := fun s => by ext <;> simp [ptJ]
  simp [NN, this, gI]

end
end Jet

namespace Amp
variable {p : ℝ} {j : ℕ} (H : Amp (2 * p + 3) j) (R : Reg j p)

include H in
lemma LamJ_zero : H.LamJ 0 = const 0 := ext' fun t => by simp [LamJ]

include H in
lemma LamJ_cosY (n : ℤ) (a : ℝ) : H.LamJ (cosY n a) = (const 0).lin (mu (2 * p + 3) j n.natAbs) (cosJ n a) := by
  refine ext' fun t => ?_
  simp only [LamJ, RM_cosY H.ex_mu, lin_f0, const_f0, zero_add]
  change _ * cos (2 * n * (t / 2) + a) = _ * cos (n * t + a)
  congr 2; ring

include H R in
/-- The linearised operator inverts `LamJ`. -/
theorem NN_LamJ (g : YS) (θ : ℝ) :
    NN j p (const 0) (H.LamJ g) θ = g ((θ / 2 : ℝ) : Circ) - Pr j g ((θ / 2 : ℝ) : Circ) := by
  obtain ⟨B, hB, hB'⟩ := H.LamJ_crude
  have h0 : ∀ g, NN j p (const 0) (H.LamJ (0 + g)) θ = NN j p (const 0) (H.LamJ g) θ := fun g => by rw [zero_add]
  let L : YS →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g => NN j p (const 0) (H.LamJ g) θ
      map_add' := fun f g => by
        have := H.lin_LamJ f g 1
        rw [one_smul] at this
        rw [this, NN_lin R, one_mul]
      map_smul' := fun c g => by
        have := H.lin_LamJ 0 g c
        rw [zero_add] at this
        rw [this, NN_lin R, H.LamJ_zero, NN_const_zero, zero_add]; rfl } (nnC * (2 * B))
    (fun g => by
      have hs : SJ (j:ℝ) 1 (const 0) := ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
      refine (NN_le R hs (((hB' g).mb R.j1).bb R.j0) θ).trans_eq (by ring))
  let ev : YS →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ((θ / 2 : ℝ) : Circ)
  have : L = ev.comp (ContinuousLinearMap.id ℝ YS - Pr j) := ext_cosY fun n a => by
    change NN j p (const 0) (H.LamJ (cosY n a)) θ = cosY n a ((θ / 2 : ℝ) : Circ) - Pr j (cosY n a) ((θ / 2 : ℝ) : Circ)
    rw [H.LamJ_cosY, NN_lin R, NN_const_zero, zero_add, NN_zero_cosJ R, Pr_cosY]
    change _ = cos (2 * n * (θ / 2) + a) - _ * cos (2 * n * (θ / 2) + a)
    rw [show 2 * (n:ℝ) * (θ / 2) + a = n * θ + a by ring]
    unfold mu
    have hj := R.j0.ne'
    split_ifs with h
    · simp
    · have := abs_pos.1 (H.phi_ne h)
      field_simp; ring
  exact congrArg (fun f : YS →L[ℝ] ℝ => f g) this

include R in
lemma TY_aux (v w : Jet) (e : ℝ) : Continuous fun x => Tq p j e v w (2 * x) := by
  have := cont_Tq v w e R; fun_prop

/-- The difference quotient as a function on the circle. -/
noncomputable def TY (v w : Jet) (e : ℝ) : YS := ofPer (fun x => Tq p j e v w (2 * x)) (TY_aux R v w e)
  fun x => by beta_reduce; rw [mul_add, Tq_per]

lemma TY_half (v w : Jet) (e θ : ℝ) : TY R v w e ((θ / 2 : ℝ) : Circ) = Tq p j e v w θ := by
  change Tq p j e v w (2 * (θ / 2)) = _
  congr 1; ring

lemma ys_norm_le {g : YS} {C : ℝ} (hC : 0 ≤ C) (h : ∀ θ : ℝ, |g ((θ / 2 : ℝ) : Circ)| ≤ C) : ‖g‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC).2 fun x => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  have := h (2 * x)
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at this

/-- The direction `cos j θ + Λ g`. -/
noncomputable def wJ (g : YS) : Jet := (cosJ j 0).lin 1 (H.LamJ g)

/-- The nonlinear remainder. -/
noncomputable def EE (v : Jet) (e : ℝ) (g : YS) : YS := TY R v (H.wJ g) e - (g - Pr j g)

/-- The constant of the remainder. -/
noncomputable def eeK : ℝ := nnC + 2 * π * adC

lemma eeK_pos : 0 < eeK := by
  have := nnC_pos; have := cE_pos; have := pi_pos; unfold eeK adC; positivity

include R in
/-- Size of a function which is compared to the linearised operator. -/
lemma sb_of {v w z : Jet} {e D a : ℝ} (he : e ≠ 0) (hc : Cl j e D v (const 0) w z) (hz : MB j a z) {g : YS}
    (hg : ∀ θ : ℝ, g ((θ / 2 : ℝ) : Circ) = Tq p j e v (w.lin 1 z) θ - Tq p j e v w θ - NN j p (const 0) z θ) :
    SB j (eeK * D * a) g := by
  have h1 := nnC_pos
  have h2 : 0 < adC := by have := cE_pos; unfold adC; positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans ((hc.d1 0 (left_mem_Icc.2 zero_le_one)).b0 0)
  have ha := hz.a0
  have hj := R.j0
  refine ⟨ys_norm_le (by have := eeK_pos; positivity) fun θ => ?_, fun n hn b => ?_⟩
  · rw [hg]
    refine (Tq_sup θ R he hc hz).trans ?_
    unfold eeK
    have : 0 ≤ 2 * π * adC * D * a := by positivity
    linarith
  · have := Tq_odd R he hc hz hn b
    rw [CF_apply]
    simp only [hg]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    have h3 : 0 ≤ nnC * D * a * (n:ℝ) ^ 2 := by positivity
    have h4 : 0 ≤ adC * D * a * (2 * π) := by positivity
    unfold eeK
    rw [show (j:ℝ) ^ 2 * (adC * D * a * (2 * π * ((n:ℝ) ^ 2 - 1) / (j:ℝ) ^ 2)) =
      adC * D * a * (2 * π) * ((n:ℝ) ^ 2 - 1) by field_simp]
    nlinarith

end Amp
end FixedWidths
