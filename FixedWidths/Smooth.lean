module

public import FixedWidths.Basic

@[expose] public section

/-!
# Bodies with a twice differentiable support function

For a `2π`-periodic `h > 0` with `h + h'' > 0` the set `wulff h` is a convex body with support
function `h`; its boundary is parametrised by the outer normal angle through `bdry`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

/-- The unit tangent at normal angle `θ`. -/
noncomputable def tan' (θ : ℝ) : Plane := !₂[-sin θ, cos θ]

lemma inner_tan (θ : ℝ) (x : Plane) : ⟪tan' θ, x⟫ = -sin θ * x 0 + cos θ * x 1 := by
  simp [tan', PiLp.inner_apply, Fin.sum_univ_two]; ring

@[simp] lemma dir_zero_apply (θ : ℝ) : dir θ 0 = cos θ := by simp [dir]
@[simp] lemma dir_one_apply (θ : ℝ) : dir θ 1 = sin θ := by simp [dir]
@[simp] lemma tan_zero_apply (θ : ℝ) : tan' θ 0 = -sin θ := by simp [tan']
@[simp] lemma tan_one_apply (θ : ℝ) : tan' θ 1 = cos θ := by simp [tan']

lemma norm_tan (θ : ℝ) : ‖tan' θ‖ = 1 := by
  simp [tan', EuclideanSpace.norm_eq, Fin.sum_univ_two]

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma norm_sq_frame (θ : ℝ) (x : Plane) : ‖x‖ ^ 2 = ⟪dir θ, x⟫ ^ 2 + ⟪tan' θ, x⟫ ^ 2 := by
  rw [norm_sq_plane, inner_dir, inner_tan]
  linear_combination (-(x 0 ^ 2 + x 1 ^ 2)) * sin_sq_add_cos_sq θ

lemma eq_of_frame (θ : ℝ) {x y : Plane} (h1 : ⟪dir θ, x⟫ = ⟪dir θ, y⟫)
    (h2 : ⟪tan' θ, x⟫ = ⟪tan' θ, y⟫) : x = y := by
  have h := norm_sq_frame θ (x - y)
  rw [inner_sub_right, inner_sub_right, h1, h2, sub_self, sub_self] at h
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

lemma hasDerivAt_plane {f : ℝ → Plane} {f' : Plane} {θ : ℝ}
    (h0 : HasDerivAt (fun t => f t 0) (f' 0) θ) (h1 : HasDerivAt (fun t => f t 1) (f' 1) θ) :
    HasDerivAt f f' θ := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · exact h0.hasFDerivAt.congr_fderiv (by ext; simp)
  · exact h1.hasFDerivAt.congr_fderiv (by ext; simp)

lemma hasDerivAt_dir (θ : ℝ) : HasDerivAt dir (tan' θ) θ := by
  apply hasDerivAt_plane
  · simpa using hasDerivAt_cos θ
  · simpa using hasDerivAt_sin θ

lemma hasDerivAt_tan (θ : ℝ) : HasDerivAt tan' (-dir θ) θ := by
  apply hasDerivAt_plane
  · simpa using (hasDerivAt_sin θ).fun_neg
  · simpa using hasDerivAt_cos θ

lemma continuous_tan : Continuous tan' :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_tan θ).continuousAt

/-- A `2π`-periodic function with two derivatives, positive together with `h + h''`. -/
structure IsSmoothSupp (h h1 h2 : ℝ → ℝ) : Prop where
  d1 : ∀ θ, HasDerivAt h (h1 θ) θ
  d2 : ∀ θ, HasDerivAt h1 (h2 θ) θ
  cont2 : Continuous h2
  per : Function.Periodic h (2 * π)
  pos : ∀ θ, 0 < h θ
  curv : ∀ θ, 0 < h θ + h2 θ

/-- The boundary point with outer normal angle `θ`. -/
noncomputable def bdry (h h1 : ℝ → ℝ) (θ : ℝ) : Plane := h θ • dir θ + h1 θ • tan' θ

/-- The set with support function `h`. -/
def wulff (h : ℝ → ℝ) : Set Plane := {x | ∀ θ, ⟪dir θ, x⟫ ≤ h θ}

lemma dir_add_two_pi (θ : ℝ) : dir (θ + 2 * π) = dir θ := dir_periodic θ

namespace IsSmoothSupp

variable {h h1 h2 : ℝ → ℝ} (H : IsSmoothSupp h h1 h2)

include H

lemma cont0 : Continuous h := continuous_iff_continuousAt.mpr fun θ => (H.d1 θ).continuousAt

lemma cont1 : Continuous h1 := continuous_iff_continuousAt.mpr fun θ => (H.d2 θ).continuousAt

lemma per1 : Function.Periodic h1 (2 * π) := fun θ => by
  have e : (fun x => h (x + 2 * π)) = h := funext H.per
  have := (H.d1 (θ + 2 * π)).comp_add_const θ (2 * π)
  rw [e] at this
  exact this.unique (H.d1 θ)

lemma per2 : Function.Periodic h2 (2 * π) := fun θ => by
  have e : (fun x => h1 (x + 2 * π)) = h1 := funext H.per1
  have := (H.d2 (θ + 2 * π)).comp_add_const θ (2 * π)
  rw [e] at this
  exact this.unique (H.d2 θ)

lemma bdry_periodic : Function.Periodic (bdry h h1) (2 * π) := fun θ => by
  have : tan' (θ + 2 * π) = tan' θ := by apply plane_ext <;> simp
  simp only [bdry, H.per θ, H.per1 θ, dir_add_two_pi, this]

lemma hasDerivAt_bdry (θ : ℝ) :
    HasDerivAt (bdry h h1) ((h θ + h2 θ) • tan' θ) θ := by
  have := ((H.d1 θ).smul (hasDerivAt_dir θ)).add ((H.d2 θ).smul (hasDerivAt_tan θ))
  refine this.congr_deriv ?_
  module

lemma continuous_bdry : Continuous (bdry h h1) :=
  continuous_iff_continuousAt.mpr fun θ => (H.hasDerivAt_bdry θ).continuousAt

omit H in
lemma inner_dir_bdry (φ θ : ℝ) :
    ⟪dir φ, bdry h h1 θ⟫ = h θ * cos (φ - θ) + h1 θ * sin (φ - θ) := by
  rw [inner_dir, cos_sub, sin_sub]; simp [bdry]; ring

omit H in
lemma inner_dir_bdry_self (θ : ℝ) : ⟪dir θ, bdry h h1 θ⟫ = h θ := by
  rw [inner_dir_bdry]; simp

omit H in
lemma inner_tan_bdry_self (θ : ℝ) : ⟪tan' θ, bdry h h1 θ⟫ = h1 θ := by
  rw [inner_tan]; simp [bdry]
  linear_combination h1 θ * sin_sq_add_cos_sq θ

lemma hasDerivAt_inner_bdry (φ θ : ℝ) :
    HasDerivAt (fun θ => ⟪dir φ, bdry h h1 θ⟫) ((h θ + h2 θ) * sin (φ - θ)) θ := by
  have := (hasDerivAt_const θ (dir φ)).inner ℝ (H.hasDerivAt_bdry θ)
  refine this.congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_smul_right, inner_dir, sin_sub, tan_zero_apply,
    tan_one_apply]
  ring

/-- The support value is attained strictly at the point with the same normal angle. -/
lemma inner_bdry_lt {φ θ : ℝ} (h0 : φ - π ≤ θ) (h1' : θ ≤ φ + π) (hne : θ ≠ φ) :
    ⟪dir φ, bdry h h1 θ⟫ < h φ := by
  have hc : Continuous fun θ => ⟪dir φ, bdry h h1 θ⟫ := continuous_const.inner H.continuous_bdry
  rw [← inner_dir_bdry_self (h := h) (h1 := h1) φ]
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := strictMonoOn_of_deriv_pos (convex_Icc (φ - π) φ) hc.continuousOn (fun x hx => by
      rw [interior_Icc] at hx
      rw [(H.hasDerivAt_inner_bdry φ x).deriv]
      exact mul_pos (H.curv x) (sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1])))
    exact this ⟨h0, hl.le⟩ ⟨by linarith [pi_pos], le_rfl⟩ hl
  · have := strictAntiOn_of_deriv_neg (convex_Icc φ (φ + π)) hc.continuousOn (fun x hx => by
      rw [interior_Icc] at hx
      rw [(H.hasDerivAt_inner_bdry φ x).deriv]
      exact mul_neg_of_pos_of_neg (H.curv x)
        (sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.1]) (by linarith [hx.2])))
    exact this ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hl.le, h1'⟩ hl

lemma inner_bdry_le (φ θ : ℝ) : ⟪dir φ, bdry h h1 θ⟫ ≤ h φ := by
  obtain ⟨θ', hθ', e⟩ := H.bdry_periodic.exists_mem_Ico two_pi_pos θ (φ - π)
  rw [e]
  by_cases hne : θ' = φ
  · rw [hne, inner_dir_bdry_self]
  · exact (H.inner_bdry_lt hθ'.1 (by linarith [hθ'.2]) hne).le

lemma bdry_mem (θ : ℝ) : bdry h h1 θ ∈ wulff h := fun φ => H.inner_bdry_le φ θ

lemma exists_lower : ∃ c > 0, ∀ θ, c ≤ h θ := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le)
    H.cont0.continuousOn (s := Icc 0 (2 * π))
  refine ⟨h x, H.pos x, fun θ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := H.per.exists_mem_Ico₀ two_pi_pos θ
  rw [e]; exact hx ⟨hθ'.1, hθ'.2.le⟩

lemma isBody_wulff : IsBody (wulff h) where
  compact := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : wulff h = ⋂ θ, {x | ⟪dir θ, x⟫ ≤ h θ} := by ext; simp [wulff]
      rw [this]
      exact isClosed_iInter fun θ => isClosed_le (by fun_prop) continuous_const
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨√((max (h 0) (h π)) ^ 2 + (max (h (π / 2)) (h (3 * π / 2))) ^ 2), fun x hx => ?_⟩
      apply le_sqrt_of_sq_le
      rw [norm_sq_plane]
      have a1 := hx 0; have a2 := hx π; have a3 := hx (π / 2); have a4 := hx (3 * π / 2)
      have e1 : cos (3 * π / 2) = 0 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi]; simp
      have e2 : sin (3 * π / 2) = -1 := by
        rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi]; simp
      simp [inner_dir, e1, e2] at a1 a2 a3 a4
      refine add_le_add (sq_le_sq.mpr ?_) (sq_le_sq.mpr ?_)
      · exact (abs_le.mpr ⟨by linarith [le_max_right (h 0) (h π)],
          by linarith [le_max_left (h 0) (h π)]⟩).trans (le_abs_self _)
      · exact (abs_le.mpr ⟨by linarith [le_max_right (h (π / 2)) (h (3 * π / 2))],
          by linarith [le_max_left (h (π / 2)) (h (3 * π / 2))]⟩).trans (le_abs_self _)
  convex := by
    intro x hx y hy a b ha hb hab θ
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc _ ≤ a * h θ + b * h θ := by gcongr; exacts [hx θ, hy θ]
      _ = h θ := by rw [← add_mul, hab, one_mul]
  interior := by
    obtain ⟨c, hc, hle⟩ := H.exists_lower
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 c, fun x (hx : x ∈ Metric.ball 0 c) θ => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hc⟩⟩
    have := real_inner_le_norm (dir θ) x
    rw [norm_dir, one_mul] at this
    rw [mem_ball_zero_iff] at hx
    linarith [hle θ]

lemma supp_wulff (θ : ℝ) : supp (wulff h) θ = h θ :=
  le_antisymm (H.isBody_wulff.supp_le fun x hx => hx θ)
    ((inner_dir_bdry_self (h := h) (h1 := h1) θ).symm.le.trans
      (H.isBody_wulff.inner_le θ (H.bdry_mem θ)))

/-- A point of the body with outer normal angle `θ` is `bdry θ`. -/
lemma eq_bdry {x : Plane} (hx : x ∈ wulff h) {θ : ℝ} (hθ : ⟪dir θ, x⟫ = h θ) :
    x = bdry h h1 θ := by
  refine eq_of_frame θ (by rw [hθ, inner_dir_bdry_self]) ?_
  rw [inner_tan_bdry_self]
  have hd : HasDerivAt (fun φ => h φ - ⟪dir φ, x⟫) (h1 θ - ⟪tan' θ, x⟫) θ := by
    have := (hasDerivAt_dir θ).inner ℝ (hasDerivAt_const θ x)
    refine ((H.d1 θ).sub this).congr_deriv ?_
    simp
  have hmin : IsLocalMin (fun φ => h φ - ⟪dir φ, x⟫) θ :=
    Filter.Eventually.of_forall fun φ => by
      change h θ - ⟪dir θ, x⟫ ≤ h φ - ⟪dir φ, x⟫
      rw [hθ, sub_self]; linarith [hx φ]
  linarith [hmin.hasDerivAt_eq_zero hd]

/-- Every boundary point is `bdry α` for some `α`. -/
lemma exists_bdry_of_mem_frontier {x : Plane} (hx : x ∈ wulff h) (hx' : x ∉ interior (wulff h)) :
    ∃ α, x = bdry h h1 α := by
  have hc : Continuous fun φ => h φ - ⟪dir φ, x⟫ :=
    H.cont0.sub (continuous_dir.inner continuous_const)
  obtain ⟨α, -, hα⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le)
    hc.continuousOn (s := Icc 0 (2 * π))
  have hmin : ∀ θ, h α - ⟪dir α, x⟫ ≤ h θ - ⟪dir θ, x⟫ := fun θ => by
    have hp : Function.Periodic (fun φ => h φ - ⟪dir φ, x⟫) (2 * π) := fun φ => by
      simp only [H.per φ, dir_add_two_pi]
    obtain ⟨θ', hθ', e⟩ := hp.exists_mem_Ico₀ two_pi_pos θ
    refine le_of_le_of_eq (hα (a := θ') ?_) e.symm
    exact ⟨hθ'.1, hθ'.2.le⟩
  refine ⟨α, H.eq_bdry hx ?_⟩
  by_contra hne
  have hpos : 0 < h α - ⟪dir α, x⟫ := by
    have := lt_of_le_of_ne (hx α) hne; linarith
  refine hx' (mem_interior.mpr ⟨Metric.ball x (h α - ⟪dir α, x⟫), fun y hy θ => ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hpos⟩)
  have h3 := real_inner_le_norm (dir θ) (y - x)
  rw [norm_dir, one_mul, inner_sub_right] at h3
  rw [Metric.mem_ball, dist_eq_norm] at hy
  linarith [hmin θ]

lemma normalPreimage_eq (η : Set Plane) :
    normalPreimage (wulff h) η = bdry h h1 '' (Ico 0 (2 * π) ∩ dir ⁻¹' η) := by
  ext x
  constructor
  · rintro ⟨hx, v, hv, hv1, hmax⟩
    obtain ⟨θ, rfl⟩ := exists_dir hv1
    obtain ⟨θ', hθ', e⟩ := dir_periodic.exists_mem_Ico₀ two_pi_pos θ
    rw [e] at hv hmax
    refine ⟨θ', ⟨hθ', hv⟩, (H.eq_bdry hx (le_antisymm (hx θ') ?_)).symm⟩
    rw [← inner_dir_bdry_self (h := h) (h1 := h1) θ']
    exact hmax _ (H.bdry_mem θ')
  · rintro ⟨θ, ⟨-, hθ⟩, rfl⟩
    exact ⟨H.bdry_mem θ, dir θ, hθ, norm_dir θ, fun y hy => by
      rw [inner_dir_bdry_self]; exact hy θ⟩

lemma injOn_bdry (a : ℝ) : InjOn (bdry h h1) (Ico a (a + 2 * π)) := by
  intro x hx y hy hxy
  by_contra hne
  wlog hl : x < y generalizing x y
  · exact this hy hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hl) (Ne.symm hne))
  rcases le_or_gt (y - x) π with h3 | h3
  · have := H.inner_bdry_lt (φ := x) (θ := y) (by linarith [pi_pos]) (by linarith) hl.ne'
    rw [← hxy, inner_dir_bdry_self] at this; exact lt_irrefl _ this
  · have := H.inner_bdry_lt (φ := x) (θ := y - 2 * π) (by linarith) (by
      linarith [hx.1, hy.2, pi_pos]) (by linarith [hx.1, hy.2, pi_pos])
    rw [← H.bdry_periodic (y - 2 * π), sub_add_cancel, ← hxy, inner_dir_bdry_self] at this
    exact lt_irrefl _ this

end IsSmoothSupp

end FixedWidths
