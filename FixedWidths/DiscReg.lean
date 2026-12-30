module

public import FixedWidths.BLScale

@[expose] public section

/-!
# Regularity of bodies with the chord measure of the disc

A plane convex body whose chord measure is that of a disc has no edges, and its boundary point is
a continuously differentiable function of the normal angle. Its support function is of class `C²`,
and the product of the radius of curvature and the potential is constant.
-/

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace FixedWidths

lemma continuous_potential {K : Set Plane} (hK : IsBody K) {q : ℝ} (hq : 3 ≤ q) :
    Continuous (potential q K) := by
  unfold potential
  exact continuous_parametric_integral_of_continuous (f := fun x y : Plane => ‖x - y‖ ^ (q - 3))
    (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)) hK.compact

lemma potential_pos {K : Set Plane} (hK : IsBody K) {q : ℝ} (hq : 3 ≤ q) (x : Plane) :
    0 < potential q K x := by
  have c : Continuous fun y : Plane => ‖x - y‖ ^ (q - 3) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  unfold potential
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => by positivity)
    (c.continuousOn.integrableOn_compact hK.compact)]
  have h1 : 0 < volume (interior K \ {x}) := by
    rw [measure_sdiff_null (by simp)]
    exact isOpen_interior.measure_pos _ hK.interior
  refine h1.trans_le (measure_mono fun y hy => ⟨?_, interior_subset hy.1⟩)
  have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hy.2 h.symm)
  exact (rpow_pos_of_pos this _).ne'

/-- The support points of a body without edges. -/
structure SuppPt (K : Set Plane) (X : ℝ → Plane) : Prop where
  mem : ∀ θ, X θ ∈ K
  eq : ∀ θ, ⟪dir θ, X θ⟫ = supp K θ
  uniq : ∀ θ, ∀ x ∈ K, ⟪dir θ, x⟫ = supp K θ → x = X θ

namespace SuppPt
variable {K : Set Plane} {X : ℝ → Plane}

lemma normalPreimage_image (S : SuppPt K X) (hK : IsBody K) (s : Set ℝ) :
    normalPreimage K (dir '' s) = X '' s := by
  ext x; constructor
  · rintro ⟨hx, _, ⟨θ, hθ, rfl⟩, -, hm⟩
    exact ⟨θ, hθ, (S.uniq θ x hx (le_antisymm (hK.inner_le θ hx) (hK.supp_le hm))).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨S.mem θ, _, mem_image_of_mem _ hθ, norm_dir θ, fun y hy => by
      rw [S.eq]; exact hK.inner_le θ hy⟩

lemma continuous (S : SuppPt K X) (hK : IsBody K) : Continuous X := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  refine hK.compact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall S.mem)
    fun x hx hc => S.uniq θ x hx ?_
  obtain ⟨U, hU, hx'⟩ := mapClusterPt_iff_ultrafilter.1 hc
  have h1 : Tendsto (fun t => ⟪dir t, X t⟫) U (𝓝 ⟪dir θ, x⟫) :=
    ((continuous_dir.tendsto θ).mono_left hU).inner hx'
  have h2 : Tendsto (fun t => supp K t) U (𝓝 (supp K θ)) :=
    (hK.continuous_supp.tendsto θ).mono_left hU
  have e : (fun t => ⟪dir t, X t⟫) = fun t => supp K t := funext S.eq
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

end SuppPt

/-- The chords of the boundary are tangent at an intermediate angle. -/
lemma SuppPt.chord {K : Set Plane} {X : ℝ → Plane} (S : SuppPt K X) (hK : IsBody K) {s t : ℝ}
    (hst : s ≤ t) (hπ : t < s + π) :
    ∃ τ ∈ Icc s t, X t - X s = ‖X t - X s‖ • tan' τ := by
  set d := X t - X s with hd
  have h1 : ⟪dir s, d⟫ ≤ 0 := by
    rw [hd, inner_sub_right, S.eq]; linarith [hK.inner_le s (S.mem t)]
  have h2 : 0 ≤ ⟪dir t, d⟫ := by
    rw [hd, inner_sub_right, S.eq]; linarith [hK.inner_le t (S.mem s)]
  have c : Continuous fun τ => ⟪dir τ, d⟫ := continuous_inner_dir d
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc hst c.continuousOn ⟨h1, h2⟩
  simp only at h0
  set ℓ := ⟪tan' τ, d⟫ with hℓ
  have ed : d = ℓ • tan' τ := by
    refine eq_of_frame τ ?_ ?_
    · rw [h0, inner_smul_right, inner_dir, tan_zero_apply, tan_one_apply]; ring
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_tan]; simp [hℓ]
  have key : ∀ x, ⟪dir x, d⟫ = -ℓ * sin (τ - x) := fun x => by
    rw [ed, inner_smul_right, inner_dir, tan_zero_apply, tan_one_apply, sin_sub]; ring
  have nd : ‖d‖ = |ℓ| := by rw [ed, norm_smul, norm_tan, mul_one, Real.norm_eq_abs]
  rcases le_or_gt 0 ℓ with hp | hp
  · exact ⟨τ, hτ, by rw [nd, abs_of_nonneg hp]; exact ed⟩
  · -- then both sines vanish and the chord is zero
    have a1 : sin (τ - s) ≤ 0 := by
      rw [key] at h1; nlinarith
    have a2 : 0 ≤ sin (τ - t) := by
      rw [key] at h2; nlinarith
    have b1 : τ = s := by
      by_contra hne
      have : 0 < sin (τ - s) := sin_pos_of_pos_of_lt_pi
        (by have := lt_of_le_of_ne hτ.1 (Ne.symm hne); linarith) (by linarith [hτ.2])
      linarith
    have b2 : τ = t := by
      by_contra hne
      have : 0 < sin (t - τ) := sin_pos_of_pos_of_lt_pi
        (by have := lt_of_le_of_ne hτ.2 hne; linarith) (by linarith [hτ.1])
      rw [show τ - t = -(t - τ) by ring, sin_neg] at a2
      linarith
    have : d = 0 := by rw [hd, ← b1, ← b2, sub_self]
    exact ⟨τ, hτ, by rw [this]; simp⟩

/-- The length of a short boundary arc compared with its chord. -/
lemma SuppPt.length {K : Set Plane} {X : ℝ → Plane} (S : SuppPt K X) (hK : IsBody K) {a b : ℝ}
    (hab : a ≤ b) (hc : b - a ≤ π / 3) :
    Measure.euclideanHausdorffMeasure 1 (X '' Icc a b) ≠ ⊤ ∧
      cos (b - a) * ‖X b - X a‖ ≤ (Measure.euclideanHausdorffMeasure 1).real (X '' Icc a b) ∧
      cos (b - a) * (Measure.euclideanHausdorffMeasure 1).real (X '' Icc a b) ≤ ‖X b - X a‖ := by
  have hπ := pi_pos
  set γ := cos (b - a) with hγ
  have γ0 : 0 < γ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set p : ℝ → ℝ := fun t => ⟪tan' a, X t⟫ with hp
  have ti : ∀ x y : ℝ, ⟪tan' x, tan' y⟫ = cos (y - x) := fun x y => by
    rw [inner_tan, tan_zero_apply, tan_one_apply, cos_sub]; ring
  have cp : Continuous p := continuous_const.inner (S.continuous hK)
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → γ * ‖X t - X s‖ ≤ p t - p s ∧
      p t - p s ≤ ‖X t - X s‖ := fun s hs t ht hst => by
    obtain ⟨τ, hτ, e⟩ := S.chord hK hst (by linarith [hs.1, ht.2])
    have e1 : p t - p s = ‖X t - X s‖ * cos (τ - a) := by
      rw [hp]; simp only
      rw [← inner_sub_right, e, inner_smul_right, ti, norm_smul, norm_tan, norm_norm, mul_one]
    rw [e1]
    have : γ ≤ cos (τ - a) := cos_le_cos_of_nonneg_of_le_pi (by linarith [hτ.1, hs.1])
      (by linarith) (by linarith [hτ.2, ht.2])
    exact ⟨by rw [mul_comm]; gcongr, mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _)⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have key2 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ * dist (X s) (X t) ≤ dist (p s) (p t) ∧
      dist (p s) (p t) ≤ dist (X s) (X t) := fun s hs t ht => by
    rcases le_total s t with h | h
    · obtain ⟨h1, h2⟩ := key s hs t ht h
      rw [dist_comm, dist_eq_norm, dist_comm (p s), Real.dist_eq,
        abs_of_nonneg (le_trans (by positivity) h1)]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := key t ht s hs h
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (le_trans (by positivity) h1)]
      exact ⟨h1, h2⟩
  have hP : p '' Icc a b = Icc (p a) (p b) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hab cp.continuousOn)
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (key a ha t ht ht.1).1
    have h2 := (key t ht b hb ht.2).1
    have : 0 ≤ γ * ‖X t - X a‖ := by positivity
    have : 0 ≤ γ * ‖X b - X t‖ := by positivity
    exact ⟨by linarith, by linarith⟩
  let g := Function.invFunOn p (Icc a b)
  have hg : ∀ y ∈ Icc (p a) (p b), g y ∈ Icc a b ∧ p (g y) = y := fun y hy => by
    rw [← hP] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hI : (fun y => X (g y)) '' Icc (p a) (p b) = X '' Icc a b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; exact mem_image_of_mem _ (hg y hy).1
    · rintro _ ⟨t, ht, rfl⟩
      have hy : p t ∈ Icc (p a) (p b) := hP ▸ mem_image_of_mem _ ht
      refine ⟨p t, hy, ?_⟩
      have := (key2 _ (hg _ hy).1 t ht).1
      rw [(hg _ hy).2, dist_self] at this
      exact dist_le_zero.1 (nonpos_of_mul_nonpos_right this γ0)
  have L1 := arc_image_le (X := fun y => X (g y)) (S := Icc (p a) (p b)) (C := (Real.toNNReal γ⁻¹))
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      have := (key2 _ (hg x hx).1 _ (hg y hy).1).1
      rw [(hg x hx).2, (hg y hy).2] at this
      rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ γ0]; linarith)
  have L2 := le_arc_image (X := fun y => X (g y)) (S := Icc (p a) (p b)) (C := 1)
    (fun x hx y hy => by
      have := (key2 _ (hg x hx).1 _ (hg y hy).1).2
      rw [(hg x hx).2, (hg y hy).2] at this
      simpa using this)
  rw [hI, volume_Icc] at L1
  rw [hI, volume_Icc, ENNReal.coe_one, one_mul] at L2
  have fin : Measure.euclideanHausdorffMeasure 1 (X '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) L1
  obtain ⟨k1, k2⟩ := key a ha b hb hab
  have p0 : 0 ≤ p b - p a := le_trans (by positivity) k1
  refine ⟨fin, k1.trans ?_, ?_⟩
  · have := ENNReal.toReal_mono fin L2
    rwa [ENNReal.toReal_ofReal p0] at this
  · have := ENNReal.toReal_mono (by finiteness) L1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal p0, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ γ0] at this
    rw [mul_comm]; exact this.trans k2

end FixedWidths
