module
public import FixedWidths.TestSup

/-!
# The linearised weak identity with an error

Parallel to `EInf.lean`: two support functions close to `1` whose chord densities differ, in the
weak sense, by a functional `Λ` which is small against bounded functions and which is dominated by
the curvature of an auxiliary small support function `X`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
open Jet

lemma norm_dir_sub_le (a b : ℝ) : ‖dir a - dir b‖ ≤ |a - b| := by
  have h1 : ‖dir a - dir b‖ ^ 2 = 2 * (1 - cos (a - b)) := by
    rw [norm_sub_sq_real, norm_dir, norm_dir, inner_dir]
    simp only [dir_zero_apply, dir_one_apply]
    rw [cos_sub]; ring
  have h2 := one_sub_sq_div_two_le_cos (x := a - b)
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [h1, sq_abs]; linarith

/-- Two nearly circular support functions whose weak chord densities differ by `Λ`. -/
structure NPair (p e Q R E : ℝ) (h0 h1 X : ℝ → ℝ) (Λ : (ℝ → ℝ) → ℝ) (φ : ℕ → Jet) (ν : ℕ → ℝ) : Prop where
  g0 : Good (1 - e) (1 + e) R h0
  g1 : Good (1 - e) (1 + e) R h1
  e0 : 0 < e
  hQ : 1 ≤ Q
  hQ7 : 7 ≤ Q ^ 2
  he : e ≤ (1 / Q) ^ 2
  hp : Q ^ 2 = 2 * p + 3
  ν0 : ∀ n, 0 < ν n
  νl : Tendsto ν atTop (𝓝 0)
  k : ∀ n, Ker (ν n) (φ n)
  weak : ∀ v : ℝ → ℝ, Continuous v → Function.Periodic v (2 * π) →
    Tendsto (fun n => (∫ θ in (0:ℝ)..2 * π, v θ * F p (conv h1 g1.cont (φ n)) θ) -
      ∫ θ in (0:ℝ)..2 * π, v θ * F p (conv h0 g0.cont (φ n)) θ) atTop (𝓝 (Λ v))
  E0 : 0 ≤ E
  Xc : Continuous X
  Xp : Function.Periodic X (2 * π)
  X0 : ∀ t, 0 ≤ X t
  X1 : ∀ t, X t ≤ 1 / 2
  XL : ∀ a b, |X a - X b| ≤ 1 / Q * ‖dir a - dir b‖
  Xcx : ∀ t s, 2 * cos s * X t ≤ X (t + s) + X (t - s)
  sup : ∀ v : ℝ → ℝ, Continuous v → Function.Periodic v (2 * π) → ∀ B, (∀ t, |v t| ≤ B) →
    |Λ v| ≤ Zk p / (2 * p + 2) * (E * B)
  dom : ∀ n y, |Λ ((φ n).refl y).f0| ≤ Zk p / (2 * p + 2) * (Q * E) * (conv X Xc (φ n)).rho y

namespace NPair
variable {p e Q R E : ℝ} {h0 h1 X : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : NPair p e Q R E h0 h1 X Λ φ ν)
  (N : ℕ) (x y t θ : ℝ)

/-- The difference. -/
def f (_ : NPair p e Q R E h0 h1 X Λ φ ν) (t : ℝ) : ℝ := h1 t - h0 t
section
include Y
@[fun_prop] lemma cf {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) :
    Continuous fun x => Y.f (g x) := (Y.g1.cont.comp hg).sub (Y.g0.cont.comp hg)
lemma cf' : Continuous Y.f := Y.cf continuous_id
lemma fper : Function.Periodic Y.f (2 * π) := fun t => by unfold f; rw [Y.g1.per, Y.g0.per]
end
noncomputable def H0 : Jet := conv h0 Y.g0.cont (φ N)
noncomputable def H1 : Jet := conv h1 Y.g1.cont (φ N)
noncomputable def fN : Jet := conv Y.f Y.cf' (φ N)
noncomputable def HX : Jet := conv X Y.Xc (φ N)
noncomputable def U : Jet := (((const 1).lin 1 (Y.H0 N)).lin 1 (Y.H1 N)).lin 1 (Y.HX N)
noncomputable def hx : Jet := (Y.H0 N).lin x (Y.fN N)
noncomputable def wx : Jet := (Y.hx N x).lin (-1) (const 1)
noncomputable def kk : Jet := (const 1).lin y (Y.wx N x)

lemma H1_eq : Y.H1 N = Y.hx N 1 := by
  refine ext' fun t => ?_
  show ∫ s in (0:ℝ)..2 * π, h1 s * (φ N).f0 (t - s) =
    (∫ s in (0:ℝ)..2 * π, h0 s * (φ N).f0 (t - s)) + 1 * ∫ s in (0:ℝ)..2 * π, Y.f s * (φ N).f0 (t - s)
  have c0 := Y.g0.cont
  have h1 : Continuous fun s => h0 s * (φ N).f0 (t - s) := by fun_prop
  have h2 : Continuous fun s => Y.f s * (φ N).f0 (t - s) := by fun_prop
  rw [one_mul, ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [f]; ring

lemma hx_zero : Y.hx N 0 = Y.H0 N := lin_zero _ _
lemma kk_zero : Y.kk N x 0 = const 1 := lin_zero _ _
lemma kk_one : Y.kk N x 1 = Y.hx N x := ext' fun t => by simp [kk, wx]

lemma avg_eq {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * π)) :
    (conv g hg (φ N)).f0 t = ∫ s in (0:ℝ)..2 * π, g (t - s) * (φ N).f0 s := conv_f0' hg _ _ hp

include Y
lemma near_of {g : ℝ → ℝ} (G : Good (1 - e) (1 + e) R g) : Near e (conv g G.cont (φ N)) where
  lo t := by
    have := G.cont
    rw [conv_f0' _ _ _ G.per]; exact (Y.k N).le_avg (by fun_prop) fun s => G.lo _
  hi t := by
    have := G.cont
    rw [conv_f0' _ _ _ G.per]; exact (Y.k N).avg_le (by fun_prop) fun s => G.hi _
  nn t := conv_rho_nonneg _ _ _ G.per G.cx (Y.k N).nn

lemma n0 : Near e (Y.H0 N) := Y.near_of N Y.g0
lemma n1 : Near e (Y.H1 N) := Y.near_of N Y.g1

variable {x y} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
lemma hx_f0 : (Y.hx N x).f0 t = (1 - x) * (Y.H0 N).f0 t + x * (Y.H1 N).f0 t := by
  rw [H1_eq]; simp only [NPair.hx, lin_f0]; ring
lemma hx_rho : (Y.hx N x).rho t = (1 - x) * (Y.H0 N).rho t + x * (Y.H1 N).rho t := by
  rw [H1_eq]; simp only [NPair.hx, rho_lin]; ring
lemma U_rho : (Y.U N).rho t = 1 + (Y.H0 N).rho t + (Y.H1 N).rho t + (Y.HX N).rho t := by
  simp only [U, rho_lin]; simp [rho]
lemma X_nn : 0 ≤ (Y.HX N).rho t := conv_rho_nonneg _ _ _ Y.Xp Y.Xcx (Y.k N).nn
lemma X_lo : 0 ≤ (Y.HX N).f0 t := by
  have := Y.Xc
  rw [HX, conv_f0' _ _ _ Y.Xp]; exact (Y.k N).le_avg (by fun_prop) fun s => Y.X0 _
lemma X_hi : (Y.HX N).f0 t ≤ 1 / 2 := by
  have := Y.Xc
  rw [HX, conv_f0' _ _ _ Y.Xp]; exact (Y.k N).avg_le (by fun_prop) fun s => Y.X1 _
lemma X_slope : |(Y.HX N).f1 t| ≤ 1 / Q := by
  have hc := Y.Xc
  have hQ : 0 < Q := by linarith [Y.hQ]
  refine ((Y.HX N).d1 t).le_of_lipschitz (C := ⟨1 / Q, by positivity⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
  rw [Real.dist_eq, Real.dist_eq, HX, conv_f0' _ _ _ Y.Xp, conv_f0' _ _ _ Y.Xp, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [← sub_mul]
  refine (Y.k N).abs_avg_le (by fun_prop) fun s => (Y.XL _ _).trans ?_
  have := norm_dir_sub_le (a - s) (b - s)
  rw [show a - s - (b - s) = a - b by ring] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

include hx
lemma near_x : Near e (Y.hx N x) where
  lo t := by rw [hx_f0]; nlinarith [(Y.n0 N).lo t, (Y.n1 N).lo t, hx.1, hx.2]
  hi t := by rw [hx_f0]; nlinarith [(Y.n0 N).hi t, (Y.n1 N).hi t, hx.1, hx.2]
  nn t := by
    rw [hx_rho]
    have := mul_nonneg hx.1 ((Y.n1 N).nn t)
    have := mul_nonneg (sub_nonneg.2 hx.2) ((Y.n0 N).nn t)
    linarith

lemma rho_x_le : (Y.hx N x).rho t ≤ (Y.H0 N).rho t + (Y.H1 N).rho t := by
  rw [hx_rho]
  nlinarith [mul_nonneg hx.1 ((Y.n0 N).nn t), mul_nonneg (sub_nonneg.2 hx.2) ((Y.n1 N).nn t)]

lemma wx_f0 : |(Y.wx N x).f0 t| ≤ e := by
  have h := Y.near_x N hx
  simp only [wx, lin_f0, const_f0]
  rw [abs_le]; constructor <;> linarith [h.lo t, h.hi t]

lemma wx_f1 : |(Y.wx N x).f1 t| ≤ 5 * √e := by
  have h := Y.near_x N hx
  have h0 := Y.e0
  have hQ := Y.hQ
  have h1 : e ≤ 1 := Y.he.trans (pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact hQ))
  have := h.slope (sqrt_pos.2 h0) (sqrt_le_one.2 h1) (sq_sqrt h0.le).ge t
  simpa [wx] using this

include hy
lemma nearQ : NearQ e Q (Y.kk N x y) where
  lo t := by
    have := Y.near_x N hx
    simp only [kk, wx, lin_f0, const_f0]
    nlinarith [this.lo t, hy.1, hy.2, Y.e0]
  hi t := by
    have := Y.near_x N hx
    simp only [kk, wx, lin_f0, const_f0]
    nlinarith [this.hi t, hy.1, hy.2, Y.e0]
  nn t := by
    have := mul_nonneg hy.1 ((Y.near_x N hx).nn t)
    simp only [kk, wx, rho_lin]
    simp only [rho, const_f0, const_f2] at *
    nlinarith [hy.2]
  hQ := Y.hQ
  hQ7 := Y.hQ7
  he := Y.he

lemma kk_le : (Y.kk N x y).rho t ≤ (Y.U N).rho t := by
  have h1 := Y.rho_x_le N t hx
  have h2 := (Y.near_x N hx).nn t
  have h3 : (const 1).rho t = 1 := by simp [rho]
  have hX := Y.X_nn N t
  rw [U_rho]
  simp only [kk, wx, rho_lin, h3]
  nlinarith [mul_nonneg (sub_nonneg.2 hy.2) h2, hy.1]
omit hx hy

lemma e7 : e ≤ 1 / 7 := (Y.nearQ 0 (x := 0) (y := 0) (by simp) (by simp)).e1

lemma mass : Mass Q (Y.U N) := by
  have h0 : Near e (Y.H0 N) := Y.n0 N
  have h1 : Near e (Y.H1 N) := Y.n1 N
  have he := Y.e7
  have hQ := Y.hQ
  have hQ0 : 0 < 1 / Q := by positivity
  have hQ1 : 1 / Q ≤ 1 := by rw [div_le_one (by linarith)]; exact hQ
  refine ⟨hQ, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [U_rho]; linarith [h0.nn t, h1.nn t, Y.X_nn N t]
  · simp only [U, lin_f0, const_f0]; linarith [h0.lo t, h1.lo t, Y.X_lo N t]
  · simp only [U, lin_f0, const_f0]; linarith [h0.hi t, h1.hi t, Y.X_hi N t]
  · simp only [U, lin_f1, const_f1]
    have a := abs_le.1 (h0.slope hQ0 hQ1 Y.he t)
    have b := abs_le.1 (h1.slope hQ0 hQ1 Y.he t)
    have c := abs_le.1 (Y.X_slope N t)
    rw [div_eq_mul_one_div]
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The a priori size of the difference. -/
structure Size (Y : NPair p e Q R E h0 h1 X Λ φ ν) (M : ℝ) : Prop where
  gM : ∀ N t, |(Y.fN N).G t| ≤ M
  g1M : ∀ N t, |(Y.fN N).G1 t| ≤ Q * M
  rM : ∀ N t, |(Y.fN N).rho t| ≤ Q ^ 2 * M * (Y.U N).rho t

variable {M : ℝ} (Z : Y.Size M)
include Z

lemma Size.tri {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : Tri M p e Q (Y.U N) (Y.kk N x y) (Y.fN N) :=
  ⟨Y.nearQ N hx hy, Y.mass N, Y.hp, fun t => Y.kk_le N t hx hy, Z.gM N, Z.g1M N, Z.rM N⟩

lemma Size.step (v : Jet) :
    |(∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (Y.H1 N) θ) - (∫ θ in (0:ℝ)..2 * π, v.f0 θ * F p (Y.H0 N) θ) -
      ∫ θ in (0:ℝ)..2 * π, (Y.fN N).f0 θ * DF p (const 1) v θ| ≤ cE * (e * Q ^ 2) * (4 ^ p / Q) * M * NY Q v := by
  have hp : 2 ≤ p := (Z.tri Y N (x := 0) (y := 0) (by simp) (by simp)).p2
  rw [H1_eq]
  refine abs_F_sub_le hp (Y.H0 N) v (Y.fN N) fun x hx => ?_
  have e1 : (Y.H0 N).lin x (Y.fN N) = (const 1).lin 1 (Y.wx N x) := (Y.kk_one N x).symm
  rw [e1]
  exact abs_DF_sub_le hp (const 1) (Y.fN N) v (Y.wx N x) fun y hy =>
    (Z.tri Y N hx hy).trilinear v (Y.wx N x) fun t => Y.wx_f0 N t hx

omit Z in
lemma tendsto_int {g : ℝ → ℝ} (hg : Continuous g) : Tendsto (fun N => ∫ θ in (0:ℝ)..2 * π, (Y.fN N).f0 θ * g θ) atTop
    (𝓝 (∫ θ in (0:ℝ)..2 * π, Y.f θ * g θ)) := by
  have hR := Y.g0.R0
  have hf := Y.cf'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ N, ‖(∫ θ in (0:ℝ)..2 * π, (Y.fN N).f0 θ * g θ) - ∫ θ in (0:ℝ)..2 * π, Y.f θ * g θ‖ ≤
      2 * (R + R) * ν N * ∫ θ in (0:ℝ)..2 * π, |g θ| := fun N => by
    have c1 : Continuous fun θ => (Y.fN N).f0 θ * g θ := by fun_prop
    have c2 : Continuous fun θ => Y.f θ * g θ := by fun_prop
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul, Real.norm_eq_abs]
    refine abs_int_mono two_pi_pos.le (by fun_prop) (by fun_prop) fun s _ => ?_
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ((Y.k N).conv_near hf Y.fper s (Y.ν0 N) (by linarith) fun a b => ?_) (abs_nonneg _)
    have h1 := abs_le.1 (Y.g1.lip a b)
    have h2 := abs_le.1 (Y.g0.lip a b)
    unfold f
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (Y.νl.const_mul (2 * (R + R))).mul_const (∫ θ in (0:ℝ)..2 * π, |g θ|)

/-- The linearised weak identity. -/
theorem Size.linear (v : Jet) : |∫ θ in (0:ℝ)..2 * π, Y.f θ * DF p (const 1) v θ| ≤
    cE * (e * Q ^ 2) * (4 ^ p / Q) * M * NY Q v + |Λ v.f0| := by
  have hp : 2 ≤ p := (Z.tri Y 0 (x := 0) (y := 0) (by simp) (by simp)).p2
  have h1 := (Y.weak v.f0 v.c0 v.per).sub (Y.tendsto_int (cont_DF hp (const 1) v continuous_id))
  have h2 := le_of_tendsto h1.abs (Eventually.of_forall fun N => Z.step Y N v)
  simp only [id_eq] at h2
  have h3 := abs_le.1 h2
  have h4 := le_abs_self (Λ v.f0)
  have h5 := neg_abs_le (Λ v.f0)
  rw [abs_le]; constructor <;> linarith [h3.1, h3.2]

end NPair
end FixedWidths
