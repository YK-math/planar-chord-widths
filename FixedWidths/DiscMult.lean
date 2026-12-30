module
public import FixedWidths.Trig
public import FixedWidths.OddMult
public import FixedWidths.SelfAdj
public import FixedWidths.Third
public import FixedWidths.Trilin
public import FixedWidths.Modes

/-!
# The linearisation at the disc on trigonometric polynomials
-/
@[expose] public section
open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

variable {p : ℝ} (hp : 2 ≤ p)

lemma R_one (θ s : ℝ) : (const 1).R θ (θ + π + s) = 2 + 2 * cos s := by
  have e : θ + π + s - θ = s + π := by ring
  simp only [R, B, S, const_f0, const_f1, e, cos_add_pi, sin_add_pi]
  linear_combination sin_sq_add_cos_sq s

lemma rho_one (t : ℝ) : (const 1).rho t = 1 := by simp [rho]

lemma B_one (θ s : ℝ) : (const 1).B θ (θ + π + s) = 1 + cos s := by
  have e : θ + π + s - θ = s + π := by ring
  simp only [B, const_f0, const_f1, e, cos_add_pi]; ring

lemma W_one (θ : ℝ) : W p (const 1) θ = Zk p := by
  unfold W Zk
  rw [shift_int (fun t => by simp only [R_per, rho_per, B_per]) θ]
  simp only [R_one, rho_one, B_one, one_mul]

include hp

/-- The angular weight. -/
lemma cont_w : Continuous fun s => (2 + 2 * cos s) ^ p := continuous_base p (by linarith)

lemma DV_one (u : Jet) (θ : ℝ) : DV p (const 1) u θ =
    ∫ s in -π..π, (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) := by
  have cw := cont_w hp
  unfold DV
  rw [shift_int (fun t => by simp only [R_per, rho_per, B_per]) θ]
  simp only [R_one, rho_one, one_mul]
  have e : ∀ s, (2 + 2 * cos s) ^ p * u.B θ (θ + π + s) =
      (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) + u.f1 θ * ((2 + 2 * cos s) ^ p * sin s) := fun s => by
    have e : θ + π + s - θ = s + π := by ring
    simp only [B, e, cos_add_pi, sin_add_pi]; ring
  simp only [e]
  have c1 : Continuous fun s => (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) := by fun_prop
  have c2 : Continuous fun s => u.f1 θ * ((2 + 2 * cos s) ^ p * sin s) := by fun_prop
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have := Lk_odd (r := p) (by linarith) ⟨sin, continuous_sin⟩ sin_neg
  rw [Lk_apply] at this
  change ∫ s in -π..π, (2 + 2 * cos s) ^ p * sin s = 0 at this
  rw [this, mul_zero, add_zero]

lemma Zk_pos : 0 < Zk p := lt_of_lt_of_le (by positivity) (Zk_ge (j := p) (by linarith) (by nlinarith) (by linarith))

/-- The value of one mode. -/
lemma mode_int (l : ℕ) (a : ℝ) : ∫ s in -π..π, (2 + 2 * cos s) ^ p * (cos (l * (a + π + s)) + cos (l * a) * cos s) =
    Zk p / (2 * p + 2) * (tau (2 * p + 3) l * cos (l * a)) := by
  have cw := cont_w hp
  have hp0 : 0 ≤ p := by linarith
  have hZ := (Zk_pos hp).ne'
  have hd : 2 * p + 2 ≠ 0 := by linarith
  let g : C(ℝ, ℝ) := ⟨fun s => sin (l * s), by fun_prop⟩
  have h1 := Lk_cn_natCast (r := p) (by linarith) hZ l
  have h2 := Lk_cn_natCast (r := p) (by linarith) hZ 1
  have h3 := Lk_odd (r := p) hp0 g fun s => by simp [g]
  have e : ∀ s, (2 + 2 * cos s) ^ p * (cos (l * (a + π + s)) + cos (l * a) * cos s) =
      (2 + 2 * cos s) ^ p * (((-1) ^ l * cos (l * a)) • cn l + cos (l * a) • cn (1:ℕ) + (-((-1) ^ l * sin (l * a))) • g : C(ℝ, ℝ)) s := fun s => by
    simp only [add_apply, smul_apply, smul_eq_mul, cn_apply, g, ContinuousMap.coe_mk]
    rw [show (l:ℝ) * (a + π + s) = (l * a + l * s) + l * π by ring, cos_add_nat_mul_pi, cos_add]
    push_cast; ring_nf
  simp only [e]
  rw [← Lk_apply hp0, map_add, map_add, map_smul, map_smul, map_smul, h3, smul_zero, add_zero]
  have s1 : ((-1:ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  have e1 : Lk hp0 (cn l) = (-1) ^ l * T (2 * p + 3) l * Zk p / (2 * p + 2) := by
    rw [eq_div_iff hd]; linarith
  have e2 : Lk hp0 (cn (1:ℕ)) = -T (2 * p + 3) 1 * Zk p / (2 * p + 2) := by
    rw [eq_div_iff hd]; linarith
  rw [e1, e2, smul_eq_mul, smul_eq_mul, tau]
  linear_combination (cos (l * a) * T (2 * p + 3) l * Zk p / (2 * p + 2)) * s1

lemma DV_trig (c : ℕ → ℝ) (n : ℕ) (x θ : ℝ) : DV p (const 1) (trig c n x) θ =
    Zk p / (2 * p + 2) * ∑ l ∈ Finset.range n, tau (2 * p + 3) l * c l * cos (l * (θ - x)) := by
  have cw := cont_w hp
  rw [DV_one hp]
  have e : ∀ s, (2 + 2 * cos s) ^ p * ((trig c n x).f0 (θ + π + s) + (trig c n x).f0 θ * cos s) =
      ∑ l ∈ Finset.range n, c l * ((2 + 2 * cos s) ^ p * (cos (l * (θ - x + π + s)) + cos (l * (θ - x)) * cos s)) := fun s => by
    rw [trig_f0, trig_f0, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show θ + π + s - x = θ - x + π + s by ring]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, mode_int hp]; ring

omit hp in
lemma DF_one (u : Jet) (θ : ℝ) : DF p (const 1) u θ = Zk p / (2 * p + 2) * u.rho θ + DV p (const 1) u θ := by
  rw [DF, W_one, rho_one, one_mul]

lemma DF_trig (c : ℕ → ℝ) (n : ℕ) (x θ : ℝ) : DF p (const 1) (trig c n x) θ =
    Zk p / (2 * p + 2) * ∑ l ∈ Finset.range n, Phi (2 * p + 3) l * c l * cos (l * (θ - x)) := by
  rw [DF_one, DV_trig hp, trig_rho, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Phi_eq_tau (by linarith)]; ring

/-- The total mass of the weight. -/
lemma int_w : ∫ s in -π..π, (2 + 2 * cos s) ^ p = Zk p / (2 * p + 2) * T (2 * p + 3) 0 := by
  have h1 := Lk_cn_natCast (r := p) (by linarith) (Zk_pos hp).ne' 0
  rw [Lk_apply] at h1
  simp only [cn_apply, Nat.cast_zero, Int.cast_zero, zero_mul, cos_zero, mul_one, pow_zero, one_mul] at h1
  have hd : 2 * p + 2 ≠ 0 := by linarith
  rw [div_mul_eq_mul_div, eq_div_iff hd]; linarith

/-- `L¹` bound for `DV` at the disc on nonnegative functions of mass one. -/
lemma int_DV_le (u : Jet) (h0 : ∀ t, 0 ≤ u.f0 t) (h1 : ∫ t in (0:ℝ)..2 * π, u.f0 t = 1) :
    ∫ θ in (0:ℝ)..2 * π, |DV p (const 1) u θ| ≤ 2 * (Zk p / (2 * p + 2) * T (2 * p + 3) 0) := by
  have cw := cont_w hp
  have hpi : -π ≤ π := by linarith [pi_pos]
  have wn : ∀ s, 0 ≤ (2 + 2 * cos s) ^ p := fun s => rpow_nonneg (two_add_two_cos_nonneg s) _
  have cc : Continuous (Function.uncurry fun θ s => (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ)) := by
    unfold Function.uncurry
    have := cw.comp (continuous_snd (X := ℝ) (Y := ℝ))
    simp only [Function.comp_def] at this
    fun_prop
  calc _ ≤ ∫ θ in (0:ℝ)..2 * π, ∫ s in -π..π, (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ) := by
        refine intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le
          ((cont_DV (const 1) u hp continuous_id).abs.intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cc _ _).intervalIntegrable _ _) fun θ _ => ?_
        rw [DV_one hp]
        refine abs_int_mono hpi (by fun_prop) (by fun_prop) fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (wn s)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (wn s)
        rw [abs_of_nonneg (h0 _), abs_mul, abs_of_nonneg (h0 θ)]
        have := mul_le_of_le_one_right (h0 θ) (abs_cos_le_one s)
        linarith
    _ = ∫ s in -π..π, 2 * (2 + 2 * cos s) ^ p := by
        rw [swap_cont cc hpi]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have c1 : Continuous fun θ => u.f0 (θ + π + s) := by fun_prop
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (c1.intervalIntegrable _ _) (u.c0.intervalIntegrable _ _), h1]
        have : ∫ θ in (0:ℝ)..2 * π, u.f0 (θ + π + s) = ∫ θ in (0:ℝ)..2 * π, u.f0 θ := by
          simp only [add_assoc]; exact shift_per (g := u.f0) u.per (π + s)
        rw [this, h1]; ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, int_w hp]

omit hp in
/-- The size of `Zk`. -/
lemma pow_le_Zk {Q : ℝ} (hp : 2 ≤ p) (hQ : 1 ≤ Q) (h : Q ^ 2 = 2 * p + 3) : 4 ^ p / Q ≤ 2 * Zk p := by
  have := Zk_ge (j := Q) (r := p) hQ (by linarith) (by linarith)
  calc _ = 2 * (4 ^ p / (2 * Q)) := by field_simp
    _ ≤ _ := by linarith

end Jet
end FixedWidths
