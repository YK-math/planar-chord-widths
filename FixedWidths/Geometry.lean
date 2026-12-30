module

public import FixedWidths.Variation
public import FixedWidths.Robust

@[expose] public section

/-!
# From jet fields to convex bodies

A small jet field `v` gives the support function `1 + (v θ).1 / j²` of a smooth origin-symmetric
body; the product of its curvature radius and its potential is `opF v` up to a constant.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

/-- The support function of a jet field. -/
noncomputable def jh (j : ℝ) (v : JS) (θ : ℝ) : ℝ := 1 + (v θ).1 / j ^ 2
/-- Its derivative. -/
noncomputable def jh1 (j : ℝ) (v : JS) (θ : ℝ) : ℝ := (v θ).2.1 / j
/-- Its second derivative. -/
noncomputable def jh2 (v : JS) (θ : ℝ) : ℝ := (v θ).2.2

section
variable {j r : ℝ} (H : Reg j r) {v w : JS} {θ : ℝ}

lemma abs_fst_le (v : JS) (x : Circ) : |(v x).1| ≤ ‖v‖ :=
  (norm_fst_le (v x)).trans (v.norm_coe_le_norm x)

lemma abs_snd_le (v : JS) (x : Circ) : |(v x).2.2| ≤ ‖v‖ :=
  ((norm_snd_le (v x).2).trans (norm_snd_le (v x))).trans (v.norm_coe_le_norm x)

lemma jh_per (v : JS) : Function.Periodic (jh j v) π := fun θ => by
  simp [jh, AddCircle.coe_add_period]

include H

lemma abs_jh_sub_one_le (v : JS) (θ : ℝ) : |jh j v θ - 1| ≤ ‖v‖ / j ^ 2 := by
  have h0 := H.j0
  have : jh j v θ - 1 = (v θ).1 / j ^ 2 := by unfold jh; ring
  rw [this, abs_div, abs_of_pos (by positivity : 0 < j ^ 2)]
  exact div_le_div_of_nonneg_right (abs_fst_le v θ) (by positivity)

lemma div_sq_le (v : JS) : ‖v‖ / j ^ 2 ≤ ‖v‖ / 4 :=
  div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by nlinarith [H.hj])

lemma isSmoothSupp (hv : IsJet j v) (h1 : ‖v‖ ≤ 1 / 4) :
    IsSmoothSupp (jh j v) (jh1 j v) (jh2 v) where
  d1 θ := by
    have := H.j0
    exact (((hv.d1 θ).div_const (j ^ 2)).const_add 1).congr_deriv (by unfold jh1; field_simp)
  d2 θ := by
    have := H.j0
    exact ((hv.d2 θ).div_const j).congr_deriv (by unfold jh2; field_simp)
  cont2 := (continuous_snd.comp (continuous_snd.comp v.continuous)).comp
    (AddCircle.continuous_mk' π)
  per θ := by rw [two_mul, ← add_assoc, jh_per, jh_per]
  pos θ := by
    have := (abs_le.mp (abs_jh_sub_one_le H v θ)).1
    linarith [div_sq_le H v]
  curv θ := by
    have := (abs_le.mp (abs_jh_sub_one_le H v θ)).1
    have := (abs_le.mp (abs_snd_le v θ)).1
    unfold jh2
    linarith [div_sq_le H v]

lemma abs_supp_wulff_sub_one (hv : IsJet j v) (h1 : ‖v‖ ≤ 1 / 4) (θ : ℝ) :
    |supp (wulff (jh j v)) θ - 1| ≤ 1 / 2 := by
  rw [(isSmoothSupp H hv h1).supp_wulff]
  linarith [abs_jh_sub_one_le H v θ, div_sq_le H v]

lemma bI_eq (θ s : ℝ) : ⟪dir (s + (θ + π)), bdry (jh j v) (jh1 j v) (s + (θ + π)) -
    bdry (jh j v) (jh1 j v) θ⟫ = bI j s (pt v θ s) := by
  have h0 := H.j0
  have e : ((s + (θ + π) : ℝ) : Circ) = (θ : Circ) + (s : Circ) := by
    rw [← add_assoc, AddCircle.coe_add_period, AddCircle.coe_add, add_comm]
  rw [inner_sub_right, IsSmoothSupp.inner_dir_bdry_self]
  simp only [bdry, inner_add_right, inner_smul_right, inner_dir, dir_zero_apply, dir_one_apply,
    tan_zero_apply, tan_one_apply]
  have c1 : cos (s + (θ + π)) * cos θ + sin (s + (θ + π)) * sin θ = -cos s := by
    rw [← cos_sub, show s + (θ + π) - θ = s + π by ring, cos_add_pi]
  have c2 : cos (s + (θ + π)) * -sin θ + sin (s + (θ + π)) * cos θ = -sin s := by
    have := sin_sub (s + (θ + π)) θ
    rw [show s + (θ + π) - θ = s + π by ring, sin_add_pi] at this
    linarith
  rw [c1, c2]
  simp only [jh, jh1, e, bI, beta_apply, pt]
  field_simp; ring

lemma bI'_eq (θ s : ℝ) : ⟪tan' (s + (θ + π)), bdry (jh j v) (jh1 j v) (s + (θ + π)) -
    bdry (jh j v) (jh1 j v) θ⟫ = bI' j s (pt v θ s) := by
  have h0 := H.j0
  have e : ((s + (θ + π) : ℝ) : Circ) = (θ : Circ) + (s : Circ) := by
    rw [← add_assoc, AddCircle.coe_add_period, AddCircle.coe_add, add_comm]
  rw [inner_sub_right, IsSmoothSupp.inner_tan_bdry_self]
  simp only [bdry, inner_add_right, inner_smul_right, inner_tan, dir_zero_apply, dir_one_apply,
    tan_zero_apply, tan_one_apply]
  have c1 : -sin (s + (θ + π)) * -sin θ + cos (s + (θ + π)) * cos θ = -cos s := by
    have := cos_sub (s + (θ + π)) θ
    rw [show s + (θ + π) - θ = s + π by ring, cos_add_pi] at this
    linarith
  have c2 : -sin (s + (θ + π)) * cos θ + cos (s + (θ + π)) * sin θ = sin s := by
    have := sin_sub (s + (θ + π)) θ
    rw [show s + (θ + π) - θ = s + π by ring, sin_add_pi] at this
    linarith
  rw [c1, c2]
  simp only [jh, jh1, e, bI', beta'_apply, pt]
  field_simp; ring

/-- The curvature-potential product of the body of a jet field. -/
theorem density_eq (hv : IsJet j v) (h1 : ‖v‖ ≤ 1 / 4) (θ : ℝ) :
    (jh j v θ + jh2 v θ) * potential (2 * r + 3) (wulff (jh j v)) (bdry (jh j v) (jh1 j v) θ) =
      1 / (2 * r + 2) * opF j r v θ := by
  have hr := H.r0
  rw [(isSmoothSupp H hv h1).potential_eq (by linarith), opF]
  have sub := intervalIntegral.integral_comp_add_right (a := -π) (b := π)
    (fun α => ‖bdry (jh j v) (jh1 j v) α - bdry (jh j v) (jh1 j v) θ‖ ^ (2 * r + 3 - 3) *
      ((jh j v α + jh2 v α) *
        ⟪dir α, bdry (jh j v) (jh1 j v) α - bdry (jh j v) (jh1 j v) θ⟫)) (θ + π)
  rw [show -π + (θ + π) = θ by ring, show π + (θ + π) = θ + 2 * π by ring] at sub
  rw [← sub, mul_left_comm, ← intervalIntegral.integral_const_mul,
    show 2 * r + 3 - 1 = 2 * r + 2 by ring]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e : ((s + (θ + π) : ℝ) : Circ) = (θ : Circ) + (s : Circ) := by
    rw [← add_assoc, AddCircle.coe_add_period, AddCircle.coe_add, add_comm]
  have n : ‖bdry (jh j v) (jh1 j v) (s + (θ + π)) - bdry (jh j v) (jh1 j v) θ‖ ^ (2 * r + 3 - 3) =
      nI j s (pt v θ s) ^ r := by
    rw [show 2 * r + 3 - 3 = ((2:ℕ):ℝ) * r by push_cast; ring, rpow_mul (norm_nonneg _),
      rpow_natCast, norm_sq_frame (s + (θ + π)), bI_eq H, bI'_eq H]
    rfl
  rw [n, bI_eq H]
  simp only [fI, rhoA_apply, rhoT_apply, pt, jh, jh2, e]
  ring

lemma centered_jh (hv : IsJet j v) (h1 : ‖v‖ ≤ 1 / 4) : Centered (wulff (jh j v)) := by
  have hS := isSmoothSupp H hv h1
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + π) = -f x) →
      ∫ θ in (0:ℝ)..2 * π, jh j v θ * f θ = 0 := fun f hf hp => by
    have hc : Continuous fun θ => jh j v θ * f θ := hS.cont0.mul hf
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
      (fun θ => jh j v θ * f θ) π
    rw [zero_add, ← two_mul] at this
    rw [← this]
    simp only [hp, jh_per v _, mul_neg, intervalIntegral.integral_neg]
    ring
  unfold Centered
  simp only [hS.supp_wulff]
  exact ⟨key cos continuous_cos cos_add_pi, key sin continuous_sin sin_add_pi⟩

lemma deviation_jh (hv : IsJet j v) (h1 : ‖v‖ ≤ 1 / 4) :
    deviation (wulff (jh j v)) ≤ 4 * ‖v‖ / j ^ 2 := by
  have hS := isSmoothSupp H hv h1
  have h0 := H.j0
  unfold deviation
  simp only [hS.supp_wulff]
  set a := ‖v‖ / j ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 2 := by linarith [div_sq_le H v]
  have hb := fun θ => abs_le.mp (abs_jh_sub_one_le H v θ)
  have s1 : ⨆ θ, jh j v θ ≤ 1 + a := ciSup_le fun θ => by linarith [(hb θ).2]
  have s2 : 1 - a ≤ ⨅ θ, jh j v θ := le_ciInf fun θ => by linarith [(hb θ).1]
  have s3 : 0 < ⨆ θ, jh j v θ := lt_of_lt_of_le (by linarith : 0 < 1 - a)
    ((by linarith [(hb 0).1] : 1 - a ≤ jh j v 0).trans
      (le_ciSup (f := jh j v) ⟨1 + a, by rintro _ ⟨θ, rfl⟩; linarith [(hb θ).2]⟩ 0))
  have s4 : 0 < ⨅ θ, jh j v θ := by linarith
  calc _ ≤ (⨆ θ, jh j v θ) / (⨅ θ, jh j v θ) - 1 := log_le_sub_one_of_pos (div_pos s3 s4)
    _ ≤ 4 * a := by
        rw [sub_le_iff_le_add, div_le_iff₀ s4]; nlinarith
    _ = _ := by rw [ha]; ring

/-- Two jet fields with the same product and the same widths give two admissible bodies with the
same chord measure and the same widths. -/
theorem pair_of_jets {k : ℕ} {θ : Fin k → ℝ} {δ : ℝ} (hv : IsJet j v) (hw : IsJet j w)
    (hv1 : ‖v‖ ≤ 1 / 4) (hw1 : ‖w‖ ≤ 1 / 4) (hvδ : 4 * ‖v‖ / j ^ 2 ≤ δ)
    (hwδ : 4 * ‖w‖ / j ^ 2 ≤ δ) (hF : ∀ x : ℝ, opF j r v x = opF j r w x)
    (hθ : ∀ i, (v (θ i)).1 = (w (θ i)).1) :
    Admissible δ (wulff (jh j v)) ∧ Admissible δ (wulff (jh j w)) ∧
      SameChord (2 * r + 3) (wulff (jh j v)) (wulff (jh j w)) ∧
      ∀ i, width (wulff (jh j v)) (θ i) = width (wulff (jh j w)) (θ i) := by
  have V := isSmoothSupp H hv hv1
  have U := isSmoothSupp H hw hw1
  refine ⟨⟨V.isBody_wulff, centered_jh H hv hv1, (deviation_jh H hv hv1).trans hvδ⟩,
    ⟨U.isBody_wulff, centered_jh H hw hw1, (deviation_jh H hw hw1).trans hwδ⟩,
    sameChord_of_density V U fun t => by
      rw [density_eq H hv hv1, density_eq H hw hw1, hF], fun i => ?_⟩
  unfold width
  rw [V.supp_wulff, V.supp_wulff, U.supp_wulff, U.supp_wulff, jh_per, jh_per]
  simp only [jh, hθ i]

/-- Two jet fields with the same product and the same widths violate the identification. -/
theorem not_determines_of_jets {k : ℕ} {θ : Fin k → ℝ} {δ : ℝ} (hv : IsJet j v) (hw : IsJet j w)
    (hv1 : ‖v‖ ≤ 1 / 4) (hw1 : ‖w‖ ≤ 1 / 4) (hvδ : 4 * ‖v‖ / j ^ 2 ≤ δ)
    (hwδ : 4 * ‖w‖ / j ^ 2 ≤ δ) (hF : ∀ x : ℝ, opF j r v x = opF j r w x)
    (hθ : ∀ i, (v (θ i)).1 = (w (θ i)).1) {x : ℝ} (hx : (v x).1 ≠ (w x).1) :
    ¬ Determines (2 * r + 3) δ θ Finset.univ := fun hD => by
  have V := isSmoothSupp H hv hv1
  have U := isSmoothSupp H hw hw1
  have h0 := H.j0
  obtain ⟨a1, a2, a3, a4⟩ := pair_of_jets H hv hw hv1 hw1 hvδ hwδ hF hθ
  have h := hD _ _ a1 a2 a3 fun i _ => a4 i
  have h2 := congrArg (fun K => supp K x) h
  simp only [V.supp_wulff, U.supp_wulff, jh] at h2
  exact hx (by field_simp at h2; linarith)

end

end FixedWidths
