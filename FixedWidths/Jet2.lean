module

public import Mathlib

@[expose] public section

/-!
# Periodic 2-jets and the exact calculus of the chord density

For a `2π`-periodic `C²` function `u` with boundary map `X_u = u e + u' e'` we use the scalar
functions `B_u(θ, α) = ⟨e_α, X_u α - X_u θ⟩`, `S_u(θ, α) = ⟨e'_α, X_u α - X_u θ⟩` and
`ρ_u = u + u''`. They satisfy `∂_α B = S`, `∂_α S = ρ - B`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- Differentiation under the integral sign for jointly continuous derivatives. -/
lemma hasDerivAt_param {F F' : ℝ → ℝ → ℝ} (hF : ∀ x, Continuous (F x))
    (hd : ∀ x s, HasDerivAt (fun x => F x s) (F' x s) x)
    (hF' : Continuous (Function.uncurry F')) (a b x0 : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, F x s) (∫ s in a..b, F' x0 s) x0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x0 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x0 one_pos)
    (Filter.Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF x0).intervalIntegrable _ _)
    (hF'.comp (by fun_prop : Continuous fun s : ℝ => (x0, s))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s hs x hx => ?_) (by simp)
    (Filter.Eventually.of_forall fun s _ x _ => hd x s)).2
  exact hC (x, s) ⟨hx, uIoc_subset_uIcc hs⟩

/-- A `2π`-periodic function with two continuous derivatives. -/
structure Jet where
  f0 : ℝ → ℝ
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  d1 : ∀ t, HasDerivAt f0 (f1 t) t
  d2 : ∀ t, HasDerivAt f1 (f2 t) t
  c2 : Continuous f2
  per : ∀ t, f0 (t + 2 * π) = f0 t

lemma deriv_per {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, f (t + 2 * π) = f t) (t : ℝ) :
    g (t + 2 * π) = g t := by
  have h := (hd (t + 2 * π)).comp_add_const t (2 * π)
  simp only [hp] at h
  exact h.unique (hd t)

namespace Jet

@[fun_prop] lemma c0 (u : Jet) : Continuous u.f0 := continuous_iff_continuousAt.mpr fun t => (u.d1 t).continuousAt
@[fun_prop] lemma c1 (u : Jet) : Continuous u.f1 := continuous_iff_continuousAt.mpr fun t => (u.d2 t).continuousAt
@[fun_prop] lemma c2' (u : Jet) : Continuous u.f2 := u.c2
lemma per1 (u : Jet) (t : ℝ) : u.f1 (t + 2 * π) = u.f1 t := deriv_per u.d1 u.per t
lemma per2 (u : Jet) (t : ℝ) : u.f2 (t + 2 * π) = u.f2 t := deriv_per u.d2 u.per1 t

/-- `u + x v`. -/
def lin (u : Jet) (x : ℝ) (v : Jet) : Jet where
  f0 t := u.f0 t + x * v.f0 t
  f1 t := u.f1 t + x * v.f1 t
  f2 t := u.f2 t + x * v.f2 t
  d1 t := (u.d1 t).add ((v.d1 t).const_mul x)
  d2 t := (u.d2 t).add ((v.d2 t).const_mul x)
  c2 := by fun_prop
  per t := by rw [u.per, v.per]

/-- Constants. -/
def const (c : ℝ) : Jet where
  f0 _ := c
  f1 _ := 0
  f2 _ := 0
  d1 t := hasDerivAt_const t c
  d2 t := hasDerivAt_const t 0
  c2 := by fun_prop
  per _ := rfl

/-- `ρ = u + u''`. -/
def rho (u : Jet) (t : ℝ) : ℝ := u.f0 t + u.f2 t
/-- `⟨e_α, X_u α - X_u θ⟩`. -/
noncomputable def B (u : Jet) (θ α : ℝ) : ℝ := u.f0 α - u.f0 θ * cos (α - θ) - u.f1 θ * sin (α - θ)
/-- `⟨e'_α, X_u α - X_u θ⟩`. -/
noncomputable def S (u : Jet) (θ α : ℝ) : ℝ := u.f1 α + u.f0 θ * sin (α - θ) - u.f1 θ * cos (α - θ)
/-- `|X_u α - X_u θ|²`. -/
noncomputable def R (u : Jet) (θ α : ℝ) : ℝ := u.B θ α ^ 2 + u.S θ α ^ 2

lemma ext' {u v : Jet} (h : ∀ t, u.f0 t = v.f0 t) : u = v := by
  have h0 : u.f0 = v.f0 := funext h
  have h1 : u.f1 = v.f1 := funext fun t => (u.d1 t).unique (h0 ▸ v.d1 t)
  have h2 : u.f2 = v.f2 := funext fun t => (u.d2 t).unique (h1 ▸ v.d2 t)
  cases u; cases v; simp_all

variable (u v w h : Jet) (x θ α : ℝ)

@[fun_prop] lemma cont_rho : Continuous u.rho := by unfold rho; fun_prop
@[fun_prop] lemma cont_rho' {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => u.rho (f x) := u.cont_rho.comp hf
@[fun_prop] lemma cont_B {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => u.B (f x) (g x) := by unfold B; fun_prop
@[fun_prop] lemma cont_S {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => u.S (f x) (g x) := by unfold S; fun_prop
@[fun_prop] lemma cont_R {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => u.R (f x) (g x) := by unfold R; fun_prop

lemma rho_per (t : ℝ) : u.rho (t + 2 * π) = u.rho t := by simp only [rho, u.per, u.per2]
lemma B_per : u.B θ (α + 2 * π) = u.B θ α := by
  simp only [B, u.per, add_sub_right_comm α, cos_add_two_pi, sin_add_two_pi]
lemma S_per : u.S θ (α + 2 * π) = u.S θ α := by
  simp only [S, u.per1, add_sub_right_comm α, cos_add_two_pi, sin_add_two_pi]
lemma R_per : u.R θ (α + 2 * π) = u.R θ α := by simp only [R, B_per, S_per]
lemma B_per' : u.B (θ + 2 * π) α = u.B θ α := by
  simp only [B, u.per, u.per1, ← sub_sub, cos_sub_two_pi, sin_sub_two_pi]
lemma S_per' : u.S (θ + 2 * π) α = u.S θ α := by
  simp only [S, u.per, u.per1, ← sub_sub, cos_sub_two_pi, sin_sub_two_pi]
lemma R_per' : u.R (θ + 2 * π) α = u.R θ α := by simp only [R, B_per', S_per']

lemma R_nonneg : 0 ≤ u.R θ α := by unfold R; positivity
lemma R_symm : u.R θ α = u.R α θ := by
  have h : cos (θ - α) = cos (α - θ) := by rw [← cos_neg]; congr 1; ring
  have h' : sin (θ - α) = -sin (α - θ) := by rw [← sin_neg]; congr 1; ring
  simp only [R, B, S, h, h']
  linear_combination (u.f0 θ ^ 2 + u.f1 θ ^ 2 - u.f0 α ^ 2 - u.f1 α ^ 2) * sin_sq_add_cos_sq (α - θ)

@[simp] lemma lin_f0 (t : ℝ) : (u.lin x v).f0 t = u.f0 t + x * v.f0 t := rfl
@[simp] lemma lin_f1 (t : ℝ) : (u.lin x v).f1 t = u.f1 t + x * v.f1 t := rfl
@[simp] lemma lin_f2 (t : ℝ) : (u.lin x v).f2 t = u.f2 t + x * v.f2 t := rfl
@[simp] lemma const_f0 (c t : ℝ) : (const c).f0 t = c := rfl
@[simp] lemma const_f1 (c t : ℝ) : (const c).f1 t = 0 := rfl
@[simp] lemma const_f2 (c t : ℝ) : (const c).f2 t = 0 := rfl
lemma rho_lin (t : ℝ) : (u.lin x v).rho t = u.rho t + x * v.rho t := by simp only [rho, lin_f0, lin_f2]; ring
lemma B_lin : (u.lin x v).B θ α = u.B θ α + x * v.B θ α := by simp only [B, lin_f0, lin_f1]; ring
lemma S_lin : (u.lin x v).S θ α = u.S θ α + x * v.S θ α := by simp only [S, lin_f0, lin_f1]; ring

lemma hasDerivAt_B : HasDerivAt (fun α => u.B θ α) (u.S θ α) α := by
  have a : HasDerivAt (fun α => α - θ) 1 α := (hasDerivAt_id α).sub_const θ
  exact (((u.d1 α).fun_sub (a.cos.const_mul (u.f0 θ))).fun_sub (a.sin.const_mul (u.f1 θ))).congr_deriv
    (by simp only [S]; ring)

lemma hasDerivAt_S : HasDerivAt (fun α => u.S θ α) (u.rho α - u.B θ α) α := by
  have a : HasDerivAt (fun α => α - θ) 1 α := (hasDerivAt_id α).sub_const θ
  exact (((u.d2 α).fun_add (a.sin.const_mul (u.f0 θ))).fun_sub (a.cos.const_mul (u.f1 θ))).congr_deriv
    (by simp only [B, rho]; ring)

lemma hasDerivAt_B_left : HasDerivAt (fun θ => u.B θ α) (-(u.rho θ * sin (α - θ))) θ := by
  have a : HasDerivAt (fun θ => α - θ) (-1) θ := by simpa using (hasDerivAt_id θ).const_sub α
  exact ((((u.d1 θ).fun_mul a.cos).const_sub (u.f0 α)).fun_sub ((u.d2 θ).fun_mul a.sin)).congr_deriv
    (by simp only [rho]; ring)

lemma hasDerivAt_S_left : HasDerivAt (fun θ => u.S θ α) (-(u.rho θ * cos (α - θ))) θ := by
  have a : HasDerivAt (fun θ => α - θ) (-1) θ := by simpa using (hasDerivAt_id θ).const_sub α
  exact ((((u.d1 θ).fun_mul a.sin).const_add (u.f1 α)).fun_sub ((u.d2 θ).fun_mul a.cos)).congr_deriv
    (by simp only [rho]; ring)

lemma hasDerivAt_R : HasDerivAt (fun α => u.R θ α) (2 * u.rho α * u.S θ α) α :=
  (((u.hasDerivAt_B θ α).fun_pow 2).fun_add ((u.hasDerivAt_S θ α).fun_pow 2)).congr_deriv
    (by push_cast; ring)

variable {p : ℝ}

lemma cont_Rp {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hp : 0 ≤ p) (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => u.R (f x) (g x) ^ p :=
  (u.cont_R hf hg).rpow_const fun _ => Or.inr hp

lemma Rp_split (hp : 1 < p) : u.R θ α ^ p = u.R θ α ^ (p - 1) * u.R θ α := by
  rcases (u.R_nonneg θ α).eq_or_lt with h | h
  · rw [← h, zero_rpow (by linarith), mul_zero]
  · rw [← rpow_add_one h.ne']; simp

/-- The integral over a period of the derivative of a periodic function vanishes. -/
lemma integral_deriv_per {G G' : ℝ → ℝ} (hd : ∀ t, HasDerivAt G (G' t) t) (hc : Continuous G')
    (hp : G (2 * π) = G 0) : ∫ t in (0:ℝ)..2 * π, G' t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _), hp, sub_self]

/-- The integration by parts behind the first variation of the potential. -/
lemma ftc (hp : 1 < p) {b s r : ℝ → ℝ} (hb : ∀ α, HasDerivAt b (s α) α)
    (hs : ∀ α, HasDerivAt s (r α - b α) α) (hr : Continuous r)
    (pb : b (2 * π) = b 0) (ps : s (2 * π) = s 0) :
    ∫ α in (0:ℝ)..2 * π, (p * h.R θ α ^ (p - 1) * (2 * (h.B θ α * b α + h.S θ α * s α)) *
        (h.rho α * h.B θ α) + h.R θ α ^ p * (r α * h.B θ α + h.rho α * b α)) =
      (2 * p + 2) * ∫ α in (0:ℝ)..2 * π, h.R θ α ^ p * (h.rho α * b α) := by
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have cs : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have c1 := fun {X : Type} [TopologicalSpace X] {f g : X → ℝ} => h.cont_Rp (X := X) (f := f) (g := g) (p := p) (by linarith)
  have c2 := fun {X : Type} [TopologicalSpace X] {f g : X → ℝ} => h.cont_Rp (X := X) (f := f) (g := g) (p := p - 1) (by linarith)
  have k1 : Continuous fun α => h.R θ α ^ p := c1 (by fun_prop) (by fun_prop)
  have k2 : Continuous fun α => h.R θ α ^ (p - 1) := c2 (by fun_prop) (by fun_prop)
  rw [← intervalIntegral.integral_const_mul, ← sub_eq_zero, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have key := integral_deriv_per (G := fun α => h.R θ α ^ p * (h.B θ α * s α - h.S θ α * b α))
    (G' := fun α => (2 * h.rho α * h.S θ α * p * h.R θ α ^ (p - 1)) * (h.B θ α * s α - h.S θ α * b α) +
      h.R θ α ^ p * ((h.S θ α * s α + h.B θ α * (r α - b α)) -
        ((h.rho α - h.B θ α) * b α + h.S θ α * s α)))
    (fun α => ((h.hasDerivAt_R θ α).rpow_const (Or.inr hp.le)).fun_mul
      (((h.hasDerivAt_B θ α).fun_mul (hs α)).fun_sub ((h.hasDerivAt_S θ α).fun_mul (hb α))))
    (by fun_prop) (by
      have a := h.R_per θ 0; have b := h.B_per θ 0; have c := h.S_per θ 0
      rw [zero_add] at a b c; rw [a, b, c, pb, ps])
  refine Eq.trans (intervalIntegral.integral_congr fun α _ => ?_) key
  beta_reduce
  rw [h.Rp_split θ α hp]; simp only [R]; ring

end Jet
end FixedWidths
