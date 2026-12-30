module

public import FixedWidths.Operators
public import FixedWidths.Third

@[expose] public section

/-!
# The linearised curvature-potential operator with a wider weight

For `2π`-periodic jets the integrand `gI` depends on its second argument only through the radius
of curvature at the base point and the support distance of the pair. Measuring that argument by
these two quantities alone gives operator bounds in which low odd harmonics are small.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The absolute constant of the Gaussian majorant with the fifth power weight. -/
noncomputable def ampG : ℝ := 240 * exp (23 / 2 + (23 / 2) ^ 2 * π ^ 2)

lemma ampG_pos : 0 < ampG := by unfold ampG; positivity

lemma major_rpow_le_five {j s r : ℝ} (hj : 1 ≤ j) (hs : |s| ≤ π) (h1 : j ^ 2 / 2 ≤ r) (h2 : r ≤ j ^ 2) :
    major j s ^ r * (1 + j * |s|) ^ 5 ≤ 4 ^ r * ampG * (1 + (j * s) ^ 2)⁻¹ := by
  have hj0 : 0 < j := by linarith
  have hr : 0 ≤ r := by nlinarith
  set z := j * |s| with hz
  have hz0 : 0 ≤ z := by positivity
  have hzs : (j * s) ^ 2 = z ^ 2 := by rw [hz, mul_pow, mul_pow, sq_abs]
  have hs2 : s ^ 2 = z ^ 2 / j ^ 2 := by rw [hz, mul_pow, sq_abs]; field_simp
  have hM := two_le_major hj0 hs
  set y : ℝ := -(s ^ 2 / (2 * π ^ 2)) + 19 / 2 * (1 + z) / j ^ 2 with hy
  have e1 : major j s = 4 * (1 + y) := by unfold major; rw [hy, ← hz]; field_simp; ring
  have h1y : 0 ≤ 1 + y := by linarith
  have a1 : major j s ^ r ≤ 4 ^ r * exp (r * y) := by
    rw [e1, mul_rpow (by norm_num) h1y]
    gcongr
    calc _ ≤ (exp y) ^ r := rpow_le_rpow h1y (by linarith [add_one_le_exp y]) hr
      _ = _ := by rw [← exp_mul]; ring_nf
  have a2 : r * y ≤ -(z ^ 2 / (4 * π ^ 2)) + 19 / 2 * (1 + z) := by
    have b1 : j ^ 2 / 2 * (s ^ 2 / (2 * π ^ 2)) ≤ r * (s ^ 2 / (2 * π ^ 2)) := by gcongr
    have b2 : r * (19 / 2 * (1 + z) / j ^ 2) ≤ j ^ 2 * (19 / 2 * (1 + z) / j ^ 2) := by gcongr
    have b3 : j ^ 2 / 2 * (s ^ 2 / (2 * π ^ 2)) = z ^ 2 / (4 * π ^ 2) := by
      rw [hs2]; field_simp; ring
    have b4 : j ^ 2 * (19 / 2 * (1 + z) / j ^ 2) = 19 / 2 * (1 + z) := by field_simp
    rw [hy, mul_add, mul_neg]; linarith
  have a3 : (1 + z) ^ 5 ≤ 120 * exp (1 + z) := by
    have := pow_div_factorial_le_exp (1 + z) (by linarith) 5
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this; linarith
  have a4 : 1 + z ^ 2 ≤ 2 * exp (1 + z) := by
    have := pow_div_factorial_le_exp (1 + z) (by linarith) 2
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this; nlinarith
  have a5 : -(z ^ 2 / (4 * π ^ 2)) + 19 / 2 * (1 + z) + (1 + z) + (1 + z) ≤
      23 / 2 + (23 / 2) ^ 2 * π ^ 2 := by
    have : 0 ≤ (z / (2 * π) - 23 / 2 * π) ^ 2 := sq_nonneg _
    have e : (z / (2 * π) - 23 / 2 * π) ^ 2 =
        z ^ 2 / (4 * π ^ 2) - 23 / 2 * z + (23 / 2) ^ 2 * π ^ 2 := by field_simp; ring
    rw [e] at this; linarith
  rw [hzs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc major j s ^ r * (1 + z) ^ 5 * (1 + z ^ 2)
      ≤ 4 ^ r * exp (r * y) * (120 * exp (1 + z)) * (2 * exp (1 + z)) := by gcongr
    _ = 4 ^ r * (240 * exp (r * y + (1 + z) + (1 + z))) := by
        rw [exp_add (r * y + (1 + z)), exp_add (r * y)]; ring
    _ ≤ 4 ^ r * ampG := by
        unfold ampG
        have : r * y + (1 + z) + (1 + z) ≤ 23 / 2 + (23 / 2) ^ 2 * π ^ 2 := by linarith
        gcongr

/-- `normalized_le` with the fifth power weight. -/
theorem normalized_le_five {j r C : ℝ} (H : Reg j r) {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ s, |s| ≤ π → |f s| ≤ C * (major j s ^ r * (1 + j * |s|) ^ 5)) :
    |(Zk r)⁻¹ * ∫ s in -π..π, f s| ≤ 2 * π * ampG * C := by
  have hj := H.j1; have h1 := H.lo; have h2 := H.hi
  have hj0 : 0 < j := by linarith
  have hZ := Zk_ge hj h2 (by linarith [H.r2])
  have h4 : (0:ℝ) < 4 ^ r := by positivity
  have hZ0 : 0 < Zk r := lt_of_lt_of_le (by positivity) hZ
  have hG := ampG_pos
  have hb : |∫ s in -π..π, f s| ≤ C * (4 ^ r * ampG) * (π / j) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ s in -π..π, f s‖ ≤ ∫ s in -π..π, C * (4 ^ r * ampG) * (1 + (j * s) ^ 2)⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos]) ?_ ?_
          · refine Filter.Eventually.of_forall fun s hs => ?_
            have hs' : |s| ≤ π := abs_le.mpr ⟨hs.1.le, hs.2⟩
            refine (hf s hs').trans ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (major_rpow_le_five hj hs' h1 h2) hC
          · refine Continuous.intervalIntegrable ?_ _ _
            exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun s => by positivity)
      _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_lorentz_le hj0) (by positivity)
  rw [abs_mul, abs_inv, abs_of_pos hZ0, inv_mul_le_iff₀ hZ0]
  calc _ ≤ _ := hb
    _ = 4 ^ r / (2 * j) * (2 * π * ampG * C) := by field_simp
    _ ≤ _ := by gcongr

/-- The pair with the same radius of curvature and support distance and no other data. -/
noncomputable def red (j s : ℝ) (w : Jet2) : Jet2 := ((0, 0, rhoT j w), (j ^ 2 * beta j s w, 0, 0))

section red
variable {j : ℝ} (hj : 0 < j) (r s : ℝ) (p w : Jet2)
lemma rhoT_red : rhoT j (red j s w) = rhoT j w := by
  rw [rhoT_apply j (red j s w)]; simp only [red]; ring
include hj
lemma beta_red : beta j s (red j s w) = beta j s w := by
  rw [beta_apply j s (red j s w)]; simp only [red]; field_simp; ring
lemma gI_red : gI j r s p (red j s w) = gI j r s p w := by simp only [gI, rhoT_red, beta_red hj]
lemma dgI_red : dgI j r s p (red j s w) = dgI j r s p w := by simp only [dgI, rhoT_red, beta_red hj]

lemma norm_red_le {a : ℝ} (h1 : |rhoT j w| ≤ a) (h2 : |j ^ 2 * beta j s w| ≤ a) :
    ‖red j s w‖ ≤ a := by
  have ha := (abs_nonneg _).trans h1
  simp only [red, Prod.norm_def, Real.norm_eq_abs, abs_zero]
  exact max_le (max_le ha (max_le ha h1)) (max_le h2 (max_le ha ha))
end red

namespace Jet

/-- The pair of scaled jets at `θ` and `θ + π + s`. -/
noncomputable def ptJ (j : ℝ) (v : Jet) (θ s : ℝ) : Jet2 :=
  ((v.f0 θ, v.f1 θ / j, v.f2 θ / j ^ 2), (v.f0 (θ + π + s), v.f1 (θ + π + s) / j, v.f2 (θ + π + s) / j ^ 2))

variable {j p : ℝ} (v w v' w' : Jet) (θ s x : ℝ)

lemma continuous_ptJ (j : ℝ) : Continuous fun z : ℝ × ℝ => ptJ j v z.1 z.2 := by
  unfold ptJ; fun_prop

lemma ptJ_lin (j : ℝ) : ptJ j (v.lin x w) θ s = ptJ j v θ s + x • ptJ j w θ s := by
  ext <;> simp [ptJ] <;> ring

section rel
variable (hj : 0 < j)
include hj
lemma rhoT_ptJ : rhoT j (ptJ j w θ s) = w.rho θ / j ^ 2 := by
  simp only [rhoT_apply, ptJ, rho]; ring
lemma rhoA_ptJ : rhoA j (ptJ j w θ s) = w.rho (θ + π + s) / j ^ 2 := by
  simp only [rhoA_apply, ptJ, rho]; ring
lemma beta_ptJ : beta j s (ptJ j w θ s) = w.B θ (θ + π + s) / j ^ 2 := by
  simp only [beta_apply, ptJ, B, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
  field_simp; ring
lemma beta'_ptJ : beta' j s (ptJ j w θ s) = w.S θ (θ + π + s) / j ^ 2 := by
  simp only [beta'_apply, ptJ, S, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
  field_simp; ring
end rel

/-- The perturbation `1 + v / j²` of the disc. -/
noncomputable def pert (j : ℝ) (v : Jet) : Jet := (const 1).lin (1 / j ^ 2) v

/-- The normalised linearised operator. -/
noncomputable def NN (j p : ℝ) (v w : Jet) (θ : ℝ) : ℝ :=
  (Zk p)⁻¹ * ∫ s in -π..π, gI j p s (ptJ j v θ s) (ptJ j w θ s)

/-- Its derivative at the disc. -/
noncomputable def dNN (j p : ℝ) (v w : Jet) (θ : ℝ) : ℝ :=
  (Zk p)⁻¹ * ∫ s in -π..π, dgI j p s (ptJ j v θ s) (ptJ j w θ s)

/-- The operator `NN` is the normalised first variation of the chord density. -/
theorem DF_eq_NN (hj : 0 < j) (hp : 2 ≤ p) (hZ : Zk p ≠ 0) :
    DF p (pert j v) w θ = j ^ 2 * Zk p / (2 * p + 2) * NN j p v w θ := by
  have c1 := (pert j v).cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun α => α) (by linarith)
    (by fun_prop) (by fun_prop)
  have hp2 : (2 * p + 2) ≠ 0 := by linarith
  have e : DF p (pert j v) w θ = ∫ α in (0:ℝ)..2 * π, (pert j v).R θ α ^ p * (pert j v).rho α *
      ((pert j v).B θ α * w.rho θ + (2 * p + 2) * (pert j v).rho θ * w.B θ α) / (2 * p + 2) := by
    rw [DF, W, DV, div_mul_eq_mul_div, mul_div_assoc, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun α _ => ?_
    beta_reduce; field_simp
  rw [e, shift_int (g := fun α => (pert j v).R θ α ^ p * (pert j v).rho α *
      ((pert j v).B θ α * w.rho θ + (2 * p + 2) * (pert j v).rho θ * w.B θ α) / (2 * p + 2))
    (fun α => by simp only [R_per, rho_per, B_per]) θ, NN]
  rw [show ∀ I, j ^ 2 * Zk p / (2 * p + 2) * ((Zk p)⁻¹ * I) = j ^ 2 / (2 * p + 2) * I from
    fun I => by field_simp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  have r1 : (pert j v).R θ (θ + π + s) = nI j s (ptJ j v θ s) := by
    simp only [R, nI, bI, bI', beta_ptJ v θ s hj, beta'_ptJ v θ s hj, pert, B_lin, S_lin]
    simp only [B, S, const_f0, const_f1, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
    ring
  have r2 : ∀ t, (pert j v).rho t = 1 + v.rho t / j ^ 2 := fun t => by
    rw [pert, rho_lin]; simp [rho]; ring
  have r3 : (pert j v).B θ (θ + π + s) = (1 + cos s) + v.B θ (θ + π + s) / j ^ 2 := by
    rw [pert, B_lin]
    simp only [B, const_f0, const_f1, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
    ring
  rw [r1, r2, r2, r3, gI, rhoA_ptJ v θ s hj]
  simp only [add_apply, smul_apply, smul_eq_mul, rhoT_ptJ _ θ s hj, beta_ptJ _ θ s hj]
  field_simp
  ring

/-- Scaled bounds of a jet. -/
structure SJ (j D : ℝ) (v : Jet) : Prop where
  b0 : ∀ t, |v.f0 t| ≤ D
  b1 : ∀ t, |v.f1 t| ≤ j * D
  b2 : ∀ t, |v.f2 t| ≤ j ^ 2 * D

lemma SJ.norm_ptJ {D : ℝ} {v : Jet} (h : SJ j D v) (hj : 0 < j) (θ s : ℝ) : ‖ptJ j v θ s‖ ≤ D := by
  have a1 : ∀ t, |v.f1 t / j| ≤ D := fun t => by
    rw [abs_div, abs_of_pos hj, div_le_iff₀ hj]; linarith [h.b1 t]
  have a2 : ∀ t, |v.f2 t / j ^ 2| ≤ D := fun t => by
    rw [abs_div, abs_of_pos (pow_pos hj 2), div_le_iff₀ (pow_pos hj 2)]; linarith [h.b2 t]
  simp only [ptJ, Prod.norm_def, Real.norm_eq_abs]
  simp [h.b0, a1, a2]

/-- The bounds of the second argument: radius of curvature and support distance. -/
structure BB (j a : ℝ) (w : Jet) : Prop where
  rho : ∀ t, |w.rho t| ≤ j ^ 2 * a
  B : ∀ θ s, |s| ≤ π → |w.B θ (θ + π + s)| ≤ a * (1 + j * |s|) ^ 2

variable {v w v' w'}
lemma BB.a0 {a : ℝ} (h : BB j a w) : 0 ≤ a := by
  have := h.B 0 0 (by simpa using pi_pos.le); simp at this; exact (abs_nonneg _).trans this

lemma BB.norm_red {a : ℝ} (h : BB j a w) (hj : 0 < j) {s : ℝ} (hs : |s| ≤ π) (θ : ℝ) :
    ‖red j s (ptJ j w θ s)‖ ≤ a * (1 + j * |s|) ^ 2 := by
  have ha := h.a0
  have hz : 0 ≤ j * |s| := by positivity
  refine norm_red_le hj s _ ?_ ?_
  · rw [rhoT_ptJ w θ s hj, abs_div, abs_of_pos (pow_pos hj 2), div_le_iff₀ (pow_pos hj 2)]
    have := h.rho θ
    have : a * 1 ≤ a * (1 + j * |s|) ^ 2 := by gcongr; nlinarith
    nlinarith [pow_pos hj 2]
  · rw [beta_ptJ w θ s hj, mul_div_cancel₀ _ (pow_pos hj 2).ne']; exact h.B θ s hs

/-- From the even part and the radius of curvature. -/
lemma BB.of (hj : 0 < j) {a : ℝ} (ha : 0 ≤ a) (h0 : ∀ t, |w.G t| ≤ a) (h1 : ∀ t, |w.G1 t| ≤ j * a)
    (h2 : ∀ t, |w.rho t| ≤ j ^ 2 * a) : BB j a w := by
  refine ⟨h2, fun θ s hs => ?_⟩
  have h := w.abs_B_le θ s
  have m : w.mas θ s ≤ |s| * (j ^ 2 * a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ + π) (b := θ + π + s)
      (f := fun r => |w.rho r|) (C := j ^ 2 * a) (fun r _ => by rw [norm_abs_eq_norm]; exact h2 r)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at this
    unfold mas; linarith
  have hz : 0 ≤ j * |s| := by positivity
  have b1 := mul_le_mul_of_nonneg_left (h1 θ) (abs_nonneg s)
  have b2 := mul_le_mul_of_nonneg_left m (abs_nonneg s)
  nlinarith [h0 θ, mul_nonneg ha hz]

/-- The constant of the operator bounds. -/
noncomputable def nnC : ℝ := 2 * π * ampG * (2 * ptC)
lemma nnC_pos : 0 < nnC := by have := ampG_pos; have := pi_pos; unfold nnC ptC; positivity

section bounds
variable (H : Reg j p)
include H

lemma cont_gI_ptJ (v w : Jet) (θ : ℝ) : Continuous fun s => gI j p s (ptJ j v θ s) (ptJ j w θ s) :=
  continuous_gI continuous_id ((continuous_ptJ v j).comp (by fun_prop : Continuous fun s : ℝ => (θ, s)))
    ((continuous_ptJ w j).comp (by fun_prop : Continuous fun s : ℝ => (θ, s))) j H.r0.le

lemma cont_dgI_ptJ (v w : Jet) (θ : ℝ) : Continuous fun s => dgI j p s (ptJ j v θ s) (ptJ j w θ s) :=
  continuous_dgI continuous_id ((continuous_ptJ v j).comp (by fun_prop : Continuous fun s : ℝ => (θ, s)))
    ((continuous_ptJ w j).comp (by fun_prop : Continuous fun s : ℝ => (θ, s))) j (by linarith [H.r2])

/-- Lipschitz bound in the base. -/
theorem NN_sub_le {D a : ℝ} (hv : SJ j 1 v) (hv' : SJ j 1 v') (hd : SJ j D (v.lin (-1) v'))
    (hw : BB j a w) (θ : ℝ) : |NN j p v w θ - NN j p v' w θ| ≤ nnC * D * a := by
  have ha := hw.a0
  have hj := H.j0
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd.b0 0)
  have hpc : 0 < ptC := by unfold ptC; positivity
  rw [NN, NN, ← mul_sub, ← intervalIntegral.integral_sub ((cont_gI_ptJ H v w θ).intervalIntegrable _ _)
    ((cont_gI_ptJ H v' w θ).intervalIntegrable _ _)]
  refine (normalized_le_five H (C := 2 * ptC * D * a) (by positivity) fun s hs => ?_).trans_eq (by unfold nnC; ring)
  have e : ptJ j (v.lin (-1) v') θ s = ptJ j v θ s - ptJ j v' θ s := by rw [ptJ_lin]; module
  have nd := hd.norm_ptJ hj θ s
  rw [e] at nd
  have nw := hw.norm_red hj hs θ
  have t := abs_taylor_le H hs le_rfl (hv.norm_ptJ hj θ s) (hv'.norm_ptJ hj θ s) (red j s (ptJ j w θ s))
  have d := abs_dgI_le H hs (ptJ j v θ s - ptJ j v' θ s) (red j s (ptJ j w θ s))
  have d' : dgI j p s (ptJ j v θ s - ptJ j v' θ s) (red j s (ptJ j w θ s)) =
      dgI j p s (ptJ j v θ s) (red j s (ptJ j w θ s)) - dgI j p s (ptJ j v' θ s) (red j s (ptJ j w θ s)) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (ptJ j v' θ s), dgI_add_left, dgI_smul_left]; ring
  rw [d'] at d
  simp only [gI_red hj, dgI_red hj] at t d
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ p := rpow_nonneg (by linarith [two_le_major hj hs]) _
  have K : ptC * ‖ptJ j v θ s - ptJ j v' θ s‖ * ‖red j s (ptJ j w θ s)‖ * (major j s ^ p * (1 + j * |s|) ^ 3) ≤
      ptC * D * (a * (1 + j * |s|) ^ 2) * (major j s ^ p * (1 + j * |s|) ^ 3) := by gcongr
  rw [mul_one] at t
  rw [show gI j p s (ptJ j v θ s) (ptJ j w θ s) - gI j p s (ptJ j v' θ s) (ptJ j w θ s) =
    ((gI j p s (ptJ j v θ s) (ptJ j w θ s) - gI j p s 0 (ptJ j w θ s) - dgI j p s (ptJ j v θ s) (ptJ j w θ s)) -
     (gI j p s (ptJ j v' θ s) (ptJ j w θ s) - gI j p s 0 (ptJ j w θ s) - dgI j p s (ptJ j v' θ s) (ptJ j w θ s))) +
    (dgI j p s (ptJ j v θ s) (ptJ j w θ s) - dgI j p s (ptJ j v' θ s) (ptJ j w θ s)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (t.trans K) (d.trans K)).trans_eq (by ring))

/-- Taylor bound at the disc. -/
theorem NN_taylor {D a : ℝ} (hv : SJ j D v) (hD : D ≤ 1) (hw : BB j a w) (θ : ℝ) :
    |NN j p v w θ - NN j p (const 0) w θ - dNN j p v w θ| ≤ nnC * D ^ 2 * a := by
  have ha := hw.a0
  have hj := H.j0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hv.b0 0)
  have hpc : 0 < ptC := by unfold ptC; positivity
  rw [NN, NN, dNN, ← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub ((cont_gI_ptJ H v w θ).intervalIntegrable _ _)
    ((cont_gI_ptJ H _ w θ).intervalIntegrable _ _), ← intervalIntegral.integral_sub
    (((cont_gI_ptJ H v w θ).fun_sub (cont_gI_ptJ H _ w θ)).intervalIntegrable _ _) ((cont_dgI_ptJ H v w θ).intervalIntegrable _ _)]
  refine (normalized_le_five H (C := 2 * ptC * D ^ 2 * a) (by positivity) fun s hs => ?_).trans_eq (by unfold nnC; ring)
  have e : ptJ j (const 0) θ s = 0 := by simp [ptJ]
  have nd := hv.norm_ptJ hj θ s
  have nw := hw.norm_red hj hs θ
  have t := abs_taylor_le H hs hD nd (show ‖(0:Jet2)‖ ≤ D by simpa) (red j s (ptJ j w θ s))
  have d0 : dgI j p s 0 (red j s (ptJ j w θ s)) = 0 := by simp [dgI]
  rw [d0, sub_self, sub_zero, sub_zero, sub_zero] at t
  simp only [gI_red hj, dgI_red hj] at t
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ p := rpow_nonneg (by linarith [two_le_major hj hs]) _
  rw [e]
  refine t.trans ?_
  calc _ ≤ ptC * D * D * (a * (1 + j * |s|) ^ 2) * (major j s ^ p * (1 + j * |s|) ^ 3) := by gcongr
    _ = 1 * (ptC * D ^ 2 * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by ring
    _ ≤ 2 * (ptC * D ^ 2 * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by gcongr; norm_num
    _ = _ := by ring

theorem NN_le {a : ℝ} (hv : SJ j 1 v) (hw : BB j a w) (θ : ℝ) : |NN j p v w θ| ≤ nnC * a := by
  have ha := hw.a0
  have hj := H.j0
  have hpc : 0 < ptC := by unfold ptC; positivity
  refine (normalized_le_five H (C := 2 * ptC * a) (by positivity) fun s hs => ?_).trans_eq (by unfold nnC; ring)
  have nw := hw.norm_red hj hs θ
  have t := abs_gI_zero_le H hs (ptJ j v θ s) (red j s (ptJ j w θ s)) (hv.norm_ptJ hj θ s)
  rw [gI_red hj] at t
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ p := rpow_nonneg (by linarith [two_le_major hj hs]) _
  refine t.trans ?_
  calc _ ≤ ptC * (a * (1 + j * |s|) ^ 2) * (major j s ^ p * (1 + j * |s|) ^ 3) := by gcongr
    _ = 1 * (ptC * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by ring
    _ ≤ 2 * (ptC * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by gcongr; norm_num
    _ = _ := by ring

theorem dNN_le {D a : ℝ} (hv : SJ j D v) (hw : BB j a w) (θ : ℝ) : |dNN j p v w θ| ≤ nnC * D * a := by
  have ha := hw.a0
  have hj := H.j0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hv.b0 0)
  have hpc : 0 < ptC := by unfold ptC; positivity
  refine (normalized_le_five H (C := 2 * ptC * D * a) (by positivity) fun s hs => ?_).trans_eq (by unfold nnC; ring)
  have nw := hw.norm_red hj hs θ
  have nd := hv.norm_ptJ hj θ s
  have t := abs_dgI_le H hs (ptJ j v θ s) (red j s (ptJ j w θ s))
  rw [dgI_red hj] at t
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ p := rpow_nonneg (by linarith [two_le_major hj hs]) _
  refine t.trans ?_
  calc _ ≤ ptC * D * (a * (1 + j * |s|) ^ 2) * (major j s ^ p * (1 + j * |s|) ^ 3) := by gcongr
    _ = 1 * (ptC * D * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by ring
    _ ≤ 2 * (ptC * D * a * (major j s ^ p * (1 + j * |s|) ^ 5)) := by gcongr; norm_num
    _ = _ := by ring
end bounds
end Jet
end FixedWidths
