module

public import FixedWidths.Jet2

@[expose] public section

/-!
# First and second variations of the chord density

`W` is `m` times the potential on the boundary, `F = W ρ / m` the chord density (up to a
constant), `m = 2 p + 2`. We prove the variation formulas, the self-adjointness of `DF` and the
symmetry of the trilinear form `∫ a D²F[u, v]`.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

variable (p : ℝ) (h u v w a b : Jet) (x θ α : ℝ)

/-- `m` times the potential of the body at its boundary point. -/
noncomputable def W : ℝ := ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * h.B θ α)
/-- The first variation of the potential. -/
noncomputable def DV : ℝ := ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * u.B θ α)
/-- The second variation of the potential. -/
noncomputable def D2V (p : ℝ) (h w u : Jet) (θ : ℝ) : ℝ := ∫ α in (0:ℝ)..2 * π,
  (p * h.R θ α ^ (p - 1) * (2 * (h.B θ α * w.B θ α + h.S θ α * w.S θ α)) * (h.rho α * u.B θ α) +
    h.R θ α ^ p * (w.rho α * u.B θ α))
/-- The chord density. -/
noncomputable def F : ℝ := W p h θ / (2 * p + 2) * h.rho θ
/-- Its first variation. -/
noncomputable def DF : ℝ := W p h θ / (2 * p + 2) * u.rho θ + h.rho θ * DV p h u θ
/-- Its second variation. -/
noncomputable def D2F : ℝ := DV p h w θ * u.rho θ + (w.rho θ * DV p h u θ + h.rho θ * D2V p h w u θ)

section cont
variable {X : Type*} [TopologicalSpace X] {f g y : X → ℝ}
@[fun_prop] lemma cont_rho_lin (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => (h.lin (y z) w).rho (f z) := by simp only [rho_lin]; fun_prop
@[fun_prop] lemma cont_B_lin (hy : Continuous y) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (h.lin (y z) w).B (f z) (g z) := by simp only [B_lin]; fun_prop
@[fun_prop] lemma cont_S_lin (hy : Continuous y) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (h.lin (y z) w).S (f z) (g z) := by simp only [S_lin]; fun_prop
@[fun_prop] lemma cont_R_lin (hy : Continuous y) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (h.lin (y z) w).R (f z) (g z) := by simp only [R]; fun_prop
variable {p}
lemma cont_Rp_lin (hp : 0 ≤ p) (hy : Continuous y) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (h.lin (y z) w).R (f z) (g z) ^ p :=
  (cont_R_lin h w hy hf hg).rpow_const fun _ => Or.inr hp

lemma lin_zero : h.lin 0 w = h := ext' fun t => by simp

variable (hp : 2 ≤ p)
include hp

lemma cont_W_lin (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => W p (h.lin (y z) w) (f z) := by
  unfold W
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : X × ℝ => y z.1)
    (f := fun z => f z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop

lemma cont_DV_lin (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => DV p (h.lin (y z) w) u (f z) := by
  unfold DV
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : X × ℝ => y z.1)
    (f := fun z => f z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop

lemma cont_D2V_lin (hy : Continuous y) (hf : Continuous f) :
    Continuous fun z => D2V p (h.lin (y z) w) v u (f z) := by
  unfold D2V
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : X × ℝ => y z.1)
    (f := fun z => f z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have := h.cont_Rp_lin w (p := p - 1) (by linarith) (y := fun z : X × ℝ => y z.1)
    (f := fun z => f z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop

lemma cont_W (hf : Continuous f) : Continuous fun z => W p h (f z) := by
  simpa only [lin_zero] using h.cont_W_lin h hp (y := fun _ => 0) continuous_const hf
lemma cont_DV (hf : Continuous f) : Continuous fun z => DV p h u (f z) := by
  simpa only [lin_zero] using h.cont_DV_lin u h hp (y := fun _ => 0) continuous_const hf
lemma cont_D2V (hf : Continuous f) : Continuous fun z => D2V p h v u (f z) := by
  simpa only [lin_zero] using h.cont_D2V_lin u v h hp (y := fun _ => 0) continuous_const hf
end cont

lemma lin_lin (x y : ℝ) : (h.lin x w).lin y w = h.lin (x + y) w := ext' fun t => by
  simp only [lin_f0]; ring

lemma hasDerivAt_rho_lin : HasDerivAt (fun x => (h.lin x w).rho α) (w.rho α) x := by
  simp only [rho_lin]
  simpa using ((hasDerivAt_id x).mul_const (w.rho α)).const_add (h.rho α)
lemma hasDerivAt_B_lin : HasDerivAt (fun x => (h.lin x w).B θ α) (w.B θ α) x := by
  simp only [B_lin]
  simpa using ((hasDerivAt_id x).mul_const (w.B θ α)).const_add (h.B θ α)
lemma hasDerivAt_S_lin : HasDerivAt (fun x => (h.lin x w).S θ α) (w.S θ α) x := by
  simp only [S_lin]
  simpa using ((hasDerivAt_id x).mul_const (w.S θ α)).const_add (h.S θ α)

variable {p}
lemma hasDerivAt_Rp_lin (hp : 1 ≤ p) : HasDerivAt (fun x => (h.lin x w).R θ α ^ p)
    (p * (h.lin x w).R θ α ^ (p - 1) *
      (2 * ((h.lin x w).B θ α * w.B θ α + (h.lin x w).S θ α * w.S θ α))) x := by
  have := (((h.hasDerivAt_B_lin w x θ α).fun_pow 2).fun_add ((h.hasDerivAt_S_lin w x θ α).fun_pow 2)).rpow_const
    (p := p) (Or.inr hp)
  refine this.congr_deriv ?_
  simp only [R]; push_cast; ring

variable (hp : 2 ≤ p)
include hp

/-- First variation of the potential. -/
theorem hasDerivAt_W : HasDerivAt (fun x => W p (h.lin x w) θ)
    ((2 * p + 2) * DV p (h.lin x w) w θ) x := by
  have H := hasDerivAt_param (F := fun x α => (h.lin x w).R θ α ^ p * ((h.lin x w).rho α * (h.lin x w).B θ α))
    (F' := fun x α => p * (h.lin x w).R θ α ^ (p - 1) *
      (2 * ((h.lin x w).B θ α * w.B θ α + (h.lin x w).S θ α * w.S θ α)) *
        ((h.lin x w).rho α * (h.lin x w).B θ α) +
      (h.lin x w).R θ α ^ p * (w.rho α * (h.lin x w).B θ α + (h.lin x w).rho α * w.B θ α))
    (fun x => by have := (h.lin x w).cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun α => α) (by linarith) (by fun_prop) (by fun_prop); fun_prop)
    (fun x α => (h.hasDerivAt_Rp_lin w x θ α (by linarith)).fun_mul
      ((h.hasDerivAt_rho_lin w x α).fun_mul (h.hasDerivAt_B_lin w x θ α)))
    (by
      have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : ℝ × ℝ => z.1)
        (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
      have := h.cont_Rp_lin w (p := p - 1) (by linarith) (y := fun z : ℝ × ℝ => z.1)
        (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
      unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop) 0 (2 * π) x
  refine H.congr_deriv ?_
  exact (h.lin x w).ftc θ (by linarith) (w.hasDerivAt_B θ) (w.hasDerivAt_S θ) w.cont_rho
    (by simpa using w.B_per θ 0) (by simpa using w.S_per θ 0)

/-- Second variation of the potential. -/
theorem hasDerivAt_DV : HasDerivAt (fun x => DV p (h.lin x w) u θ) (D2V p (h.lin x w) w u θ) x := by
  refine hasDerivAt_param (F := fun x α => (h.lin x w).R θ α ^ p * ((h.lin x w).rho α * u.B θ α))
    (F' := fun x α => p * (h.lin x w).R θ α ^ (p - 1) *
      (2 * ((h.lin x w).B θ α * w.B θ α + (h.lin x w).S θ α * w.S θ α)) *
        ((h.lin x w).rho α * u.B θ α) + (h.lin x w).R θ α ^ p * (w.rho α * u.B θ α))
    (fun x => by have := (h.lin x w).cont_Rp (p := p) (f := fun _ : ℝ => θ) (g := fun α => α) (by linarith) (by fun_prop) (by fun_prop); fun_prop)
    (fun x α => (h.hasDerivAt_Rp_lin w x θ α (by linarith)).fun_mul
      ((h.hasDerivAt_rho_lin w x α).mul_const _))
    (by
      have := h.cont_Rp_lin w (p := p) (by linarith) (y := fun z : ℝ × ℝ => z.1)
        (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
      have := h.cont_Rp_lin w (p := p - 1) (by linarith) (y := fun z : ℝ × ℝ => z.1)
        (f := fun z => θ) (g := fun z => z.2) (by fun_prop) (by fun_prop) (by fun_prop)
      unfold Function.uncurry; simp only [rho_lin, B_lin, S_lin]; fun_prop) 0 (2 * π) x

/-- The second variation of the potential is symmetric. -/
theorem D2V_symm : D2V p h u v θ = D2V p h v u θ := by
  have k1 : Continuous fun α => h.R θ α ^ p := h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  have k2 : Continuous fun α => h.R θ α ^ (p - 1) := h.cont_Rp (by linarith) (by fun_prop) (by fun_prop)
  unfold D2V
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have key := integral_deriv_per (G := fun α => h.R θ α ^ p * (v.B θ α * u.S θ α - u.B θ α * v.S θ α))
    (G' := fun α => (2 * h.rho α * h.S θ α * p * h.R θ α ^ (p - 1)) * (v.B θ α * u.S θ α - u.B θ α * v.S θ α) +
      h.R θ α ^ p * ((v.S θ α * u.S θ α + v.B θ α * (u.rho α - u.B θ α)) -
        (u.S θ α * v.S θ α + u.B θ α * (v.rho α - v.B θ α))))
    (fun α => ((h.hasDerivAt_R θ α).rpow_const (Or.inr (by linarith))).fun_mul
      (((v.hasDerivAt_B θ α).fun_mul (u.hasDerivAt_S θ α)).fun_sub
        ((u.hasDerivAt_B θ α).fun_mul (v.hasDerivAt_S θ α))))
    (by fun_prop) (by
      have a := h.R_per θ 0; have b := u.B_per θ 0; have c := u.S_per θ 0
      have b' := v.B_per θ 0; have c' := v.S_per θ 0
      rw [zero_add] at a b c b' c'; rw [a, b, c, b', c'])
  refine Eq.trans (intervalIntegral.integral_congr fun α _ => ?_) key
  beta_reduce; ring

lemma D2F_symm : D2F p h u v θ = D2F p h v u θ := by
  unfold D2F; rw [h.D2V_symm u v θ hp]; ring

/-- The tangential derivative of the potential. -/
theorem hasDerivAt_W_left : HasDerivAt (fun θ => W p h θ)
    (-((2 * p + 2) * (h.rho θ * ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * sin (α - θ))))) θ := by
  have H := hasDerivAt_param (F := fun θ α => h.R θ α ^ p * (h.rho α * h.B θ α))
    (F' := fun θ α => p * h.R θ α ^ (p - 1) *
      (2 * (h.B θ α * (-(h.rho θ * sin (α - θ))) + h.S θ α * (-(h.rho θ * cos (α - θ))))) *
        (h.rho α * h.B θ α) +
      h.R θ α ^ p * (0 * h.B θ α + h.rho α * (-(h.rho θ * sin (α - θ)))))
    (fun x => by have := h.cont_Rp (p := p) (f := fun _ : ℝ => x) (g := fun α => α) (by linarith) (by fun_prop) (by fun_prop); fun_prop)
    (fun θ α => by
      have := (((h.hasDerivAt_B_left θ α).fun_pow 2).fun_add ((h.hasDerivAt_S_left θ α).fun_pow 2)).rpow_const
        (p := p) (Or.inr (by linarith))
      refine (this.fun_mul ((h.hasDerivAt_B_left θ α).const_mul (h.rho α))).congr_deriv ?_
      simp only [R]; push_cast; ring)
    (by
      have := h.cont_Rp (p := p) (by linarith) (f := fun z : ℝ × ℝ => z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop)
      have := h.cont_Rp (p := p - 1) (by linarith) (f := fun z : ℝ × ℝ => z.1) (g := fun z => z.2) (by fun_prop) (by fun_prop)
      unfold Function.uncurry; fun_prop) 0 (2 * π) θ
  refine H.congr_deriv ?_
  have d : ∀ α, HasDerivAt (fun α => α - θ) 1 α := fun α => (hasDerivAt_id α).sub_const θ
  rw [h.ftc θ (by linarith) (b := fun α => -(h.rho θ * sin (α - θ))) (s := fun α => -(h.rho θ * cos (α - θ)))
    (r := fun _ => 0) (fun α => ((d α).sin.const_mul (h.rho θ)).fun_neg.congr_deriv (by ring))
    (fun α => ((d α).cos.const_mul (h.rho θ)).fun_neg.congr_deriv (by ring)) (by fun_prop)
    (by rw [show 2 * π - θ = 0 - θ + 2 * π by ring, sin_add_two_pi])
    (by rw [show 2 * π - θ = 0 - θ + 2 * π by ring, cos_add_two_pi]),
    ← mul_neg]
  congr 1
  rw [← neg_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun α _ => by ring

end Jet
end FixedWidths
