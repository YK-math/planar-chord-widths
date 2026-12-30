module
public import FixedWidths.Bridge
public import FixedWidths.Smoothing

/-!
# Weak convergence of the chord densities of the smoothed bodies
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

namespace FixedWidths

/-- Continuous support functions bounded below. -/
structure Good (c C R : ℝ) (g : ℝ → ℝ) : Prop where
  cpos : 0 < c
  cont : Continuous g
  per : Function.Periodic g (2 * π)
  lo : ∀ t, c ≤ g t
  hi : ∀ t, g t ≤ C
  R0 : 0 ≤ R
  lip : ∀ a b, |g a - g b| ≤ R * ‖dir a - dir b‖
  cx : ∀ t s, 2 * cos s * g t ≤ g (t + s) + g (t - s)

lemma supp_cx {K : Set Plane} (hK : IsBody K) (t s : ℝ) :
    2 * cos s * supp K t ≤ supp K (t + s) + supp K (t - s) := by
  obtain ⟨x, hx, e⟩ := hK.exists_eq t
  have h1 := hK.inner_le (t + s) hx
  have h2 := hK.inner_le (t - s) hx
  rw [← e]
  have : 2 * cos s * ⟪dir t, x⟫ = ⟪dir (t + s), x⟫ + ⟪dir (t - s), x⟫ := by
    simp only [inner_dir, cos_add, cos_sub, sin_add, sin_sub]; ring
  linarith

lemma supp_per (K : Set Plane) : Function.Periodic (supp K) (2 * π) := fun t => by
  unfold supp; rw [dir_periodic t]

lemma exists_norm_dir (x : Plane) : ∃ θ, x = ‖x‖ • dir θ := by
  rcases eq_or_ne x 0 with rfl | h
  · exact ⟨0, by simp⟩
  · obtain ⟨θ, hθ⟩ := exists_dir (v := ‖x‖⁻¹ • x) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])
    exact ⟨θ, by rw [← hθ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]⟩

lemma between_wulff {g : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (lo : ∀ t, c ≤ g t) (hi : ∀ t, g t ≤ C) :
    Planar.Between c C (wulff g) where
  pos := hc
  convex := by
    intro x hx y hy a b ha hb hab θ
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx θ) ha
    have h2 := mul_le_mul_of_nonneg_left (hy θ) hb
    have : a * g θ + b * g θ = g θ := by rw [← add_mul, hab, one_mul]
    linarith
  closed := by
    have : wulff g = ⋂ θ, {x : Plane | ⟪dir θ, x⟫ ≤ g θ} := by ext x; simp [wulff]
    rw [this]
    exact isClosed_iInter fun θ => isClosed_le (by fun_prop) continuous_const
  lower := by
    intro x hx θ
    rw [mem_closedBall_zero_iff] at hx
    refine ((real_inner_le_norm _ _).trans ?_).trans (lo θ)
    rwa [norm_dir, one_mul]
  upper := by
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_norm_dir x
    rw [mem_closedBall_zero_iff]
    refine le_trans (le_of_eq ?_) ((hx θ).trans (hi θ))
    conv_rhs => rw [hθ]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_dir]; simp

lemma wulff_supp {K : Set Plane} (hK : IsBody K) : wulff (supp K) = K := by
  ext x; exact (hK.mem_iff x).symm

lemma conv_wulff {h : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (lo : ∀ t, c ≤ g t)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝 0)) (hh : ∀ n t, |h n t - g t| ≤ ν n) :
    Planar.Conv (fun n => wulff (h n)) (wulff g) := by
  intro t ht
  have h0 : 0 < c * (1 - t) := mul_pos hc (by linarith [ht.2])
  filter_upwards [hν.eventually (gt_mem_nhds h0)] with n hn
  constructor
  · rintro _ ⟨x, hx, rfl⟩ θ
    show ⟪dir θ, t • x⟫ ≤ _
    rw [inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx θ) ht.1.le
    have h2 := (abs_le.mp (hh n θ)).1
    nlinarith [lo θ, ht.2]
  · rintro _ ⟨x, hx, rfl⟩ θ
    show ⟪dir θ, t • x⟫ ≤ _
    rw [inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx θ) ht.1.le
    have h2 := (abs_le.mp (hh n θ)).2
    nlinarith [lo θ, ht.2, ht.1]

namespace Jet

lemma isSmoothSupp {h : Jet} (h0 : ∀ t, 0 < h.f0 t) (h1 : ∀ t, 0 < h.rho t) :
    IsSmoothSupp h.f0 h.f1 h.f2 where
  d1 := h.d1
  d2 := h.d2
  cont2 := h.c2
  per := h.per
  pos := h0
  curv := h1

variable {p q : ℝ}

lemma density_eq {h : Jet} (H : IsSmoothSupp h.f0 h.f1 h.f2) (hp : 2 ≤ p) (hq : q = 2 * p + 3) (θ : ℝ) :
    (h.f0 θ + h.f2 θ) * potential q (wulff h.f0) (bdry h.f0 h.f1 θ) = F p h θ := by
  rw [H.potential_eq (by linarith), F, W]
  have e : ∀ α, ‖bdry h.f0 h.f1 α - bdry h.f0 h.f1 θ‖ ^ (q - 3) *
      ((h.f0 α + h.f2 α) * ⟪dir α, bdry h.f0 h.f1 α - bdry h.f0 h.f1 θ⟫) =
      h.R θ α ^ p * (h.rho α * h.B θ α) := fun α => by
    have i1 : ⟪dir α, bdry h.f0 h.f1 α - bdry h.f0 h.f1 θ⟫ = h.B θ α := by
      rw [inner_dir]
      simp only [bdry, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dir_zero_apply, dir_one_apply,
        tan_zero_apply, tan_one_apply, smul_eq_mul, B, cos_sub, sin_sub]
      linear_combination (h.f0 α) * cos_sq_add_sin_sq α
    have i2 : ⟪tan' α, bdry h.f0 h.f1 α - bdry h.f0 h.f1 θ⟫ = h.S θ α := by
      rw [inner_tan]
      simp only [bdry, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, dir_zero_apply, dir_one_apply,
        tan_zero_apply, tan_one_apply, smul_eq_mul, S, cos_sub, sin_sub]
      linear_combination (h.f1 α) * cos_sq_add_sin_sq α
    have i3 : h.R θ α = ‖bdry h.f0 h.f1 α - bdry h.f0 h.f1 θ‖ ^ 2 := by
      rw [norm_sq_frame α, i1, i2, R]
    rw [i1, i3, ← rpow_natCast, ← rpow_mul (norm_nonneg _), rho]
    congr 2; push_cast; rw [hq]; ring
  simp only [e]
  have hper : Function.Periodic (fun α => h.R θ α ^ p * (h.rho α * h.B θ α)) (2 * π) := fun α => by
    simp only [h.R_per, h.rho_per, h.B_per]
  have := hper.intervalIntegral_add_eq θ 0
  rw [zero_add] at this
  rw [this, rho, hq]
  ring

variable {c C R : ℝ} {g : ℝ → ℝ}

/-- The limit functional of the densities. -/
theorem tendsto_F (hg : Good c C R g) (hp : 2 ≤ p) (hq : q = 2 * p + 3) {φ : ℕ → Jet} {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop (𝓝 0)) (h0 : ∀ n, 0 < ν n) (k : ∀ n, Ker (ν n) (φ n))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ u, |ψ u| ≤ M) :
    Tendsto (fun n => q * (q - 1) / π * ∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * F p (conv g hg.cont (φ n)) θ) atTop
      (𝓝 (cH q * ∫ u, ψ u ∂Planar.chordMeasure 1 q (wulff g))) := by
  set h : ℕ → Jet := fun n => conv g hg.cont (φ n) with hh
  have lo : ∀ n t, c ≤ (h n).f0 t := fun n t => by
    rw [hh]; simp only []; rw [conv_f0' hg.cont _ _ hg.per]
    exact (k n).le_avg (by have := hg.cont; fun_prop) fun s => hg.lo _
  have hi : ∀ n t, (h n).f0 t ≤ C := fun n t => by
    rw [hh]; simp only []; rw [conv_f0' hg.cont _ _ hg.per]
    exact (k n).avg_le (by have := hg.cont; fun_prop) fun s => hg.hi _
  have H : ∀ n, IsSmoothSupp (h n).f0 (h n).f1 (h n).f2 := fun n =>
    isSmoothSupp (fun t => hg.cpos.trans_le (lo n t))
      fun t => (k n).conv_rho_pos hg.cont hg.per t hg.cpos hg.lo hg.cx
  have B : ∀ n, Planar.Between c C (wulff (h n).f0) := fun n => between_wulff hg.cpos (lo n) (hi n)
  have B0 : Planar.Between c C (wulff g) := between_wulff hg.cpos hg.lo hg.hi
  have hc : Planar.Conv (fun n => wulff (h n).f0) (wulff g) :=
    conv_wulff hg.cpos hg.lo (ν := fun n => 2 * R * ν n) (by simpa using hν.const_mul (2 * R))
      fun n t => (k n).conv_near hg.cont hg.per t (h0 n) hg.R0 hg.lip
  have hw := Planar.tendsto_integral_chordMeasure B B0 hc 1 (q := q) (by linarith) hψ hM
  refine (hw.const_mul (cH q)).congr fun n => ?_
  have hW : ∀ θ, potential q (wulff (h n).f0) (bdry (h n).f0 (h n).f1 θ) = F p (h n) θ / (h n).rho θ := fun θ => by
    rw [← density_eq (H n) hp hq, rho, mul_div_cancel_left₀ _ ((H n).curv θ).ne']
  rw [integral_smooth (H n) (by linarith) (B n) hψ (by
    simp only [hW]
    have h1 : Continuous fun θ => F p (h n) θ := cont_F hp (h n) continuous_id
    exact h1.div (h n).cont_rho fun θ => ((H n).curv θ).ne')]
  simp only [density_eq (H n) hp hq]
  rfl

/-- **Weak form of equality of the chord measures.** -/
theorem tendsto_F_sub {K L : Set Plane} {c' C' R' : ℝ} (hK : IsBody K) (hL : IsBody L)
    (gK : Good c C R (supp K)) (gL : Good c' C' R' (supp L)) (hs : SameChord q K L)
    (hp : 2 ≤ p) (hq : q = 2 * p + 3) {φ : ℕ → Jet} {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop (𝓝 0)) (h0 : ∀ n, 0 < ν n) (k : ∀ n, Ker (ν n) (φ n))
    {v : ℝ → ℝ} (hv : Continuous v) (hvp : Function.Periodic v (2 * π)) :
    Tendsto (fun n => (∫ θ in (0:ℝ)..2 * π, v θ * F p (conv (supp L) gL.cont (φ n)) θ) -
      ∫ θ in (0:ℝ)..2 * π, v θ * F p (conv (supp K) gK.cont (φ n)) θ) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, ⟨M, hM⟩, e⟩ := exists_plane_ext hv hvp
  have t1 := tendsto_F gK hp hq hν h0 k hψ hM
  have t2 := tendsto_F gL hp hq hν h0 k hψ hM
  have em : Planar.chordMeasure 1 q (wulff (supp K)) = Planar.chordMeasure 1 q (wulff (supp L)) := by
    rw [wulff_supp hK, wulff_supp hL]
    have b1 := between_wulff gK.cpos gK.lo gK.hi
    have b2 := between_wulff gL.cpos gL.lo gL.hi
    rw [wulff_supp hK] at b1; rw [wulff_supp hL] at b2
    exact hs.measure_eq (by linarith) b1 b2
  rw [em] at t1
  have t3 := (t2.sub t1).const_mul (q * (q - 1) / π)⁻¹
  have hne : q * (q - 1) / π ≠ 0 := (div_pos (mul_pos (by linarith) (by linarith)) pi_pos).ne'
  rw [sub_self, mul_zero] at t3
  refine t3.congr fun n => ?_
  simp only [e]
  rw [← mul_sub, inv_mul_cancel_left₀ hne]

end Jet
end FixedWidths
