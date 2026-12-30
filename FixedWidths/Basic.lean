module

public import FixedWidths.Defs

@[expose] public section

/-!
# Planar convex bodies, widths and the chord measure

The support function, the width, the centring by the first harmonic, and the unnormalised
chord measure of a planar convex body.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  simp [dir, EuclideanSpace.norm_eq, Fin.sum_univ_two]

lemma inner_dir (θ : ℝ) (x : Plane) : ⟪dir θ, x⟫ = cos θ * x 0 + sin θ * x 1 := by
  simp [dir, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma continuous_dir : Continuous dir := by
  unfold dir
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

lemma exists_dir {v : Plane} (hv : ‖v‖ = 1) : ∃ θ, v = dir θ := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    simp [hv, Fin.sum_univ_two] at this
    linarith
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [z]; nlinarith
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · simp [dir, Complex.cos_arg hz0, hz, z]
  · simp [dir, Complex.sin_arg, hz, z]

lemma dir_add_pi (θ : ℝ) : dir (θ + π) = -dir θ := by
  ext i; fin_cases i <;> simp [dir, cos_add_pi, sin_add_pi]

lemma dir_periodic : Function.Periodic dir (2 * π) := fun θ => by
  ext i; fin_cases i <;> simp [dir]

variable {K L : Set Plane}

namespace IsBody

lemma nonempty (hK : IsBody K) : K.Nonempty := hK.interior.mono interior_subset

lemma bddAbove (hK : IsBody K) (θ : ℝ) : BddAbove ((fun x => ⟪dir θ, x⟫) '' K) :=
  (hK.compact.image (by fun_prop)).bddAbove

lemma inner_le (hK : IsBody K) (θ : ℝ) {x : Plane} (hx : x ∈ K) : ⟪dir θ, x⟫ ≤ supp K θ :=
  le_csSup (hK.bddAbove θ) ⟨x, hx, rfl⟩

lemma supp_le (hK : IsBody K) {θ M : ℝ} (h : ∀ x ∈ K, ⟪dir θ, x⟫ ≤ M) : supp K θ ≤ M :=
  csSup_le (hK.nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma exists_eq (hK : IsBody K) (θ : ℝ) : ∃ x ∈ K, ⟪dir θ, x⟫ = supp K θ :=
  (hK.compact.image (by fun_prop)).sSup_mem (hK.nonempty.image _)

/-- A body is the intersection of its supporting half-planes. -/
lemma mem_iff (hK : IsBody K) (x : Plane) : x ∈ K ↔ ∀ θ, ⟪dir θ, x⟫ ≤ supp K θ := by
  refine ⟨fun hx θ => hK.inner_le θ hx, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hK.convex
    hK.compact.isClosed hx
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hf : ∀ y, f y = ⟪v, y⟫ := fun y =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := y) (y := f)).symm
  have hv : v ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := hK.nonempty
    have a := h1 y hy
    rw [hf] at a h2
    simp [h0] at a h2
    linarith
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨θ, hθ⟩ := exists_dir (v := ‖v‖⁻¹ • v) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  obtain ⟨y, hy, hys⟩ := hK.exists_eq θ
  have a := h1 y hy
  have b := h θ
  rw [← hys, ← hθ, inner_smul_left, inner_smul_left] at b
  have : ⟪v, x⟫ ≤ ⟪v, y⟫ := le_of_mul_le_mul_left (by simpa using b) (inv_pos.mpr hn)
  rw [hf] at a h2
  linarith

/-- The support function determines the body. -/
lemma eq_of_supp (hK : IsBody K) (hL : IsBody L) (h : ∀ θ, supp K θ = supp L θ) : K = L := by
  ext x; rw [hK.mem_iff, hL.mem_iff]; simp [h]

lemma supp_sub_le (hK : IsBody K) : ∃ R : ℝ, ∀ θ φ, supp K θ ≤ supp K φ + R * ‖dir θ - dir φ‖ := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  refine ⟨R, fun θ φ => hK.supp_le fun x hx => ?_⟩
  have h1 : ⟪dir θ, x⟫ = ⟪dir φ, x⟫ + ⟪dir θ - dir φ, x⟫ := by rw [inner_sub_left]; ring
  have h2 := real_inner_le_norm (dir θ - dir φ) x
  have h3 := hK.inner_le φ hx
  have h4 := mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg (dir θ - dir φ))
  rw [h1]; linarith

lemma continuous_supp (hK : IsBody K) : Continuous (supp K) := by
  obtain ⟨R, hR⟩ := hK.supp_sub_le
  refine continuous_iff_continuousAt.mpr fun φ => ?_
  have ht : Filter.Tendsto (fun θ => R * ‖dir θ - dir φ‖) (nhds φ) (nhds 0) := by
    have : Continuous fun θ => R * ‖dir θ - dir φ‖ :=
      continuous_const.mul (continuous_dir.sub continuous_const).norm
    simpa using this.tendsto φ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun θ => ?_) ht)
  rw [Real.norm_eq_abs, abs_le]
  have a := hR θ φ
  have b := hR φ θ
  rw [norm_sub_rev] at b
  constructor <;> linarith

lemma translate (hK : IsBody K) (a : Plane) : IsBody ((a + ·) '' K) where
  compact := hK.compact.image (by fun_prop)
  convex := hK.convex.translate a
  interior := by
    have := (Homeomorph.addLeft a).image_interior K
    simp only [Homeomorph.coe_addLeft] at this
    rw [← this]; exact hK.interior.image _

lemma supp_translate (hK : IsBody K) (a : Plane) (θ : ℝ) :
    supp ((a + ·) '' K) θ = ⟪dir θ, a⟫ + supp K θ := by
  apply le_antisymm
  · refine (hK.translate a).supp_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hK.inner_le θ hx
    simp only [inner_add_right]; linarith
  · obtain ⟨x, hx, h⟩ := hK.exists_eq θ
    have := (hK.translate a).inner_le θ (mem_image_of_mem _ hx)
    simp only [inner_add_right] at this
    linarith

/-- Widths do not change under translations. -/
lemma width_translate (hK : IsBody K) (a : Plane) (θ : ℝ) :
    width ((a + ·) '' K) θ = width K θ := by
  simp only [width, hK.supp_translate, dir_add_pi, inner_neg_left]; ring

lemma width_pos (hK : IsBody K) (θ : ℝ) : 0 < width K θ := by
  obtain ⟨x, hx⟩ := hK.interior
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hm : x + (ε / 2) • dir θ ∈ K := interior_subset (hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_dir,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith))
  have h1 := hK.inner_le θ hm
  have h2 := hK.inner_le (θ + π) (interior_subset hx)
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_dir] at h1
  rw [dir_add_pi, inner_neg_left] at h2
  unfold width; linarith

end IsBody

lemma integral_dir_cos (a : Plane) :
    ∫ θ in (0:ℝ)..2 * π, ⟪dir θ, a⟫ * cos θ = π * a 0 := by
  have h : ∀ θ, ⟪dir θ, a⟫ * cos θ = a 0 * cos θ ^ 2 + a 1 * (sin θ * cos θ) := fun θ => by
    rw [inner_dir]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_mul_cos₁]
  simp; ring

lemma integral_dir_sin (a : Plane) :
    ∫ θ in (0:ℝ)..2 * π, ⟪dir θ, a⟫ * sin θ = π * a 1 := by
  have h : ∀ θ, ⟪dir θ, a⟫ * sin θ = a 0 * (sin θ * cos θ) + a 1 * sin θ ^ 2 := fun θ => by
    rw [inner_dir]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq, integral_sin_mul_cos₁]
  simp; ring

lemma continuous_inner_dir (a : Plane) : Continuous fun θ => ⟪dir θ, a⟫ :=
  continuous_dir.inner continuous_const

lemma IsBody.integral_translate_cos (hK : IsBody K) (a : Plane) :
    ∫ θ in (0:ℝ)..2 * π, supp ((a + ·) '' K) θ * cos θ =
      π * a 0 + ∫ θ in (0:ℝ)..2 * π, supp K θ * cos θ := by
  have := hK.continuous_supp
  have := continuous_inner_dir a
  simp_rw [hK.supp_translate, add_mul]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_dir_cos]

lemma IsBody.integral_translate_sin (hK : IsBody K) (a : Plane) :
    ∫ θ in (0:ℝ)..2 * π, supp ((a + ·) '' K) θ * sin θ =
      π * a 1 + ∫ θ in (0:ℝ)..2 * π, supp K θ * sin θ := by
  have := hK.continuous_supp
  have := continuous_inner_dir a
  simp_rw [hK.supp_translate, add_mul]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_dir_sin]

/-- Every body has exactly one centred translate. -/
theorem existsUnique_centered (hK : IsBody K) : ∃! a : Plane, Centered ((a + ·) '' K) := by
  refine ⟨!₂[-(∫ θ in (0:ℝ)..2 * π, supp K θ * cos θ) / π,
    -(∫ θ in (0:ℝ)..2 * π, supp K θ * sin θ) / π], ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hK.integral_translate_cos]; simp; field_simp; ring
    · rw [hK.integral_translate_sin]; simp; field_simp; ring
  · rintro a ⟨h1, h2⟩
    rw [hK.integral_translate_cos] at h1
    rw [hK.integral_translate_sin] at h2
    ext i
    fin_cases i
    · simp; field_simp; linarith
    · simp; field_simp; linarith

/-- Two centred bodies which are translates of each other coincide. -/
theorem Centered.eq_of_translate (hK : IsBody K) (h1 : Centered K) {a : Plane}
    (h2 : Centered ((a + ·) '' K)) : (a + ·) '' K = K := by
  have h0 : Centered (((0:Plane) + ·) '' K) := by simpa using h1
  rw [(existsUnique_centered hK).unique h2 h0]; simp

/-- The support function of a centred body is positive: the centre is an interior point. -/
theorem Centered.supp_pos (hK : IsBody K) (hc : Centered K) (φ : ℝ) : 0 < supp K φ := by
  have hcont := hK.continuous_supp
  have hper : Function.Periodic (fun θ => supp K θ * cos (θ - φ)) (2 * π) := fun θ => by
    have : dir (θ + 2 * π) = dir θ := dir_periodic θ
    simp only [supp, this]
    rw [show θ + 2 * π - φ = θ - φ + 2 * π by ring, cos_add_two_pi]
  -- the first harmonic in direction `φ` vanishes
  have h0 : ∫ θ in (0:ℝ)..2 * π, supp K θ * cos (θ - φ) = 0 := by
    have : ∀ θ, supp K θ * cos (θ - φ) =
        cos φ * (supp K θ * cos θ) + sin φ * (supp K θ * sin θ) := fun θ => by
      rw [cos_sub]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc.1, hc.2]
    simp
  have h1 : ∫ θ in (φ - π / 2)..(φ - π / 2 + 2 * π), supp K θ * cos (θ - φ) = 0 := by
    rw [hper.intervalIntegral_add_eq (φ - π / 2) 0]; simpa using h0
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun θ => supp K θ * cos (θ - φ)) volume a b :=
    fun a b => (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (φ + π / 2)) (hI _ _)] at h1
  have e1 : ∫ θ in (φ - π / 2)..(φ + π / 2), supp K θ * cos (θ - φ) =
      ∫ t in (-(π / 2))..(π / 2), supp K (φ + t) * cos t := by
    have := intervalIntegral.integral_comp_add_left (a := -(π / 2)) (b := π / 2)
      (fun θ => supp K θ * cos (θ - φ)) φ
    simp only [add_sub_cancel_left] at this
    rw [this]; congr 1
  have e2 : ∫ θ in (φ + π / 2)..(φ - π / 2 + 2 * π), supp K θ * cos (θ - φ) =
      -∫ t in (-(π / 2))..(π / 2), supp K (φ + π - t) * cos t := by
    have := intervalIntegral.integral_comp_sub_left (a := -(π / 2)) (b := π / 2)
      (fun θ => supp K θ * cos (θ - φ)) (φ + π)
    have hs : ∀ t, cos (φ + π - t - φ) = -cos t := fun t => by
      rw [show φ + π - t - φ = π - t by ring, cos_pi_sub]
    simp only [hs, mul_neg, intervalIntegral.integral_neg] at this
    rw [this]
    congr 1 <;> ring
  rw [e1, e2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h1
  have hd : ∀ t, dir (φ + t) = dir (φ + π - t) + (2 * cos t) • dir φ := fun t => by
    ext i
    fin_cases i
    · simp [dir, cos_add, cos_sub]; ring
    · simp [dir, sin_add, sin_sub]; ring
  have key : ∀ t, 0 ≤ cos t →
      supp K (φ + t) ≤ supp K (φ + π - t) + 2 * cos t * supp K φ := fun t ht =>
    hK.supp_le fun x hx => by
      rw [hd, inner_add_left, inner_smul_left]
      have a := hK.inner_le (φ + π - t) hx
      have b := mul_le_mul_of_nonneg_left (hK.inner_le φ hx) (by linarith : 0 ≤ 2 * cos t)
      simp only [conj_trivial]
      linarith
  by_contra hneg
  push Not at hneg
  have hw : supp K φ < supp K (φ + π) := by have := hK.width_pos φ; unfold width at this; linarith
  have hlt : ∫ t in (-(π / 2))..(π / 2),
      (supp K (φ + t) * cos t - supp K (φ + π - t) * cos t) < ∫ t in (-(π / 2))..(π / 2), (0:ℝ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith [pi_pos]) (by fun_prop) (by fun_prop) (fun t ht => ?_)
      ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    · have hc0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩
      have := key t hc0
      have h3 : supp K (φ + t) - supp K (φ + π - t) ≤ 0 := by
        nlinarith [mul_nonneg hc0 (neg_nonneg.mpr hneg)]
      nlinarith
    · simp; linarith
  rw [h1] at hlt
  simp at hlt

end FixedWidths
