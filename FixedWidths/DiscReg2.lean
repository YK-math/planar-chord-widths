module

public import FixedWidths.DiscReg

@[expose] public section

/-!
# Bodies with the chord measure of the disc are smooth
-/

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace FixedWidths

open IsSmoothSupp

local notation "𝔻" => (Metric.closedBall (0:Plane) 1)

lemma smooth_one : IsSmoothSupp (fun _ => (1:ℝ)) (fun _ => 0) (fun _ => 0) where
  d1 θ := hasDerivAt_const _ _
  d2 θ := hasDerivAt_const _ _
  cont2 := continuous_const
  per θ := rfl
  pos θ := one_pos
  curv θ := by norm_num

lemma wulff_one : wulff (fun _ => (1:ℝ)) = 𝔻 :=
  smooth_one.isBody_wulff.eq_of_supp isBody_disc fun θ => by rw [smooth_one.supp_wulff, supp_disc]

lemma bdry_one : bdry (fun _ => (1:ℝ)) (fun _ => 0) = dir := by
  ext1 θ; simp [bdry]

lemma suppPt_disc : SuppPt 𝔻 dir where
  mem θ := by simp [norm_dir]
  eq θ := by rw [supp_disc, real_inner_self_eq_norm_sq, norm_dir, one_pow]
  uniq θ x hx h := by
    have := smooth_one.eq_bdry (θ := θ) (x := x) (by rw [wulff_one]; exact hx)
      (by rw [h, supp_disc])
    rwa [bdry_one] at this

/-- The chord measure of the disc on an arc. -/
lemma chordMeasure_disc {q c₀ : ℝ} (hc : ∀ θ, potential q 𝔻 (dir θ) = c₀) {a b : ℝ} (hab : a ≤ b)
    (h : b < a + 2 * π) :
    chordMeasure q 𝔻 (dir '' Icc a b) = q * (q - 1) / π * (c₀ * (b - a)) := by
  unfold chordMeasure
  have hi := smooth_one.injOn_bdry a
  rw [bdry_one] at hi
  rw [suppPt_disc.normalPreimage_image isBody_disc, integral_arc hasDerivAt_dir continuous_tan
    (fun t => norm_ne_zero_iff.mp (by rw [norm_tan]; simp)) measurableSet_Icc
    (hi.mono (Icc_subset_Ico_right h))]
  simp only [norm_tan, one_mul, hc]
  rw [setIntegral_const, Measure.real, volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    mul_comm c₀]

section

variable {K : Set Plane} {q c₀ : ℝ} (hK : IsBody K) (hq : 3 ≤ q) (hs : SameChord q K 𝔻)
  (hc : ∀ θ, potential q 𝔻 (dir θ) = c₀)

include hK hq hs hc

lemma integral_arc_eq {a b : ℝ} (hab : a ≤ b) (h : b < a + 2 * π) :
    ∫ x in normalPreimage K (dir '' Icc a b), potential q K x
      ∂(Measure.euclideanHausdorffMeasure 1) = c₀ * (b - a) := by
  have h1 := hs (dir '' Icc a b) (isCompact_Icc.image continuous_dir).measurableSet
  rw [chordMeasure_disc hc hab h] at h1
  have : q * (q - 1) / π ≠ 0 := by
    have := pi_pos
    have : 0 < q * (q - 1) := by nlinarith
    positivity
  exact mul_left_cancel₀ this h1

/-- The body has no edges. -/
theorem exists_suppPt : ∃ X, SuppPt K X := by
  choose X hX using hK.exists_eq
  refine ⟨X, fun θ => (hX θ).1, fun θ => (hX θ).2, fun θ x hx hx' => ?_⟩
  by_contra hne
  set h := supp K θ
  set Y : ℝ → Plane := fun t => h • dir θ + t • tan' θ with hY
  have dY : ∀ t, HasDerivAt Y (tan' θ) t := fun t => by
    have := ((hasDerivAt_id' t).smul_const (tan' θ)).const_add (h • dir θ)
    rwa [one_smul] at this
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have frame : ∀ y : Plane, ⟪dir θ, y⟫ = h → y = Y ⟪tan' θ, y⟫ := fun y hy => by
    refine eq_of_frame θ ?_ ?_
    · rw [hy, hY]; exact (inner_dir_bdry_self (h := fun _ => h) (h1 := fun _ => ⟪tan' θ, y⟫) θ).symm
    · rw [hY]; exact (inner_tan_bdry_self (h := fun _ => h) (h1 := fun _ => ⟪tan' θ, y⟫) θ).symm
  have dirY : ∀ t, ⟪dir θ, Y t⟫ = h := fun t =>
    inner_dir_bdry_self (h := fun _ => h) (h1 := fun _ => t) θ
  have tanY : ∀ t, ⟪tan' θ, Y t⟫ = t := fun t =>
    inner_tan_bdry_self (h := fun _ => h) (h1 := fun _ => t) θ
  set S : Set ℝ := Y ⁻¹' K with hS
  have eF : normalPreimage K (dir '' Icc θ θ) = Y '' S := by
    ext y; constructor
    · rintro ⟨hy, _, ⟨φ, hφ, rfl⟩, -, hm⟩
      obtain rfl : φ = θ := by simpa using hφ
      have e := frame y (le_antisymm (hK.inner_le φ hy) (hK.supp_le hm))
      exact ⟨_, show Y _ ∈ K by rw [← e]; exact hy, e.symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, _, mem_image_of_mem _ (by simp), norm_dir θ, fun y hy => by
        rw [dirY]; exact hK.inner_le θ hy⟩
  have cS : IsCompact S := by
    have : S ⊆ (fun y => ⟪tan' θ, y⟫) '' K := fun t ht => ⟨Y t, ht, tanY t⟩
    exact (hK.compact.image (by fun_prop)).of_isClosed_subset
      (hK.compact.isClosed.preimage cY) this
  have key := integral_arc_eq hK hq hs hc (le_refl θ) (by linarith [pi_pos])
  rw [eF, integral_arc dY continuous_const (fun _ => norm_ne_zero_iff.mp (by rw [norm_tan]; simp))
    cS.measurableSet (fun s _ t _ e => by rw [← tanY s, ← tanY t, e])] at key
  simp only [norm_tan, one_mul, sub_self, mul_zero] at key
  have cp : Continuous fun t => potential q K (Y t) := (continuous_potential hK hq).comp cY
  have : 0 < ∫ t in S, potential q K (Y t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t => (potential_pos hK hq _).le) (cp.continuousOn.integrableOn_compact cS)]
    have sup : Function.support (fun t => potential q K (Y t)) = univ :=
      Function.support_eq_univ fun t => (potential_pos hK hq _).ne'
    rw [sup, univ_inter]
    have m1 : ⟪tan' θ, x⟫ ∈ S := by rw [hS, mem_preimage, ← frame x hx']; exact hx
    have m2 : ⟪tan' θ, X θ⟫ ∈ S := by rw [hS, mem_preimage, ← frame _ (hX θ).2]; exact (hX θ).1
    have ne : ⟪tan' θ, x⟫ ≠ ⟪tan' θ, X θ⟫ := fun e =>
      hne (by rw [frame x hx', frame _ (hX θ).2, e])
    have oc : OrdConnected S := by
      refine Convex.ordConnected ?_
      intro s hs t ht a b ha hb hab
      have : Y (a • s + b • t) = a • Y s + b • Y t := by
        rw [hY]; simp only [smul_eq_mul]
        have : h • dir θ = a • h • dir θ + b • h • dir θ := by rw [← add_smul, hab, one_smul]
        nth_rw 1 [this]; module
      rw [hS, mem_preimage, this]
      exact hK.convex hs ht ha hb hab
    refine lt_of_lt_of_le ?_ (measure_mono (oc.uIcc_subset m1 m2))
    rw [uIcc, volume_Icc, ENNReal.ofReal_pos, sub_pos]
    exact min_lt_max.2 ne
  linarith

/-- The chords of the boundary compared with the angle. -/
lemma SuppPt.quot {X : ℝ → Plane} (S : SuppPt K X) (c0 : 0 < c₀) {a b : ℝ} (hab : a ≤ b)
    (h : b - a ≤ π / 3) : ∃ σ₁ ∈ Icc a b, ∃ σ₂ ∈ Icc a b, ∃ τ ∈ Icc a b, ∃ ℓ,
      X b - X a = (b - a) • (ℓ • tan' τ) ∧ cos (b - a) * (c₀ / potential q K (X σ₂)) ≤ ℓ ∧
        ℓ ≤ c₀ / potential q K (X σ₁) / cos (b - a) := by
  have hπ := pi_pos
  have γ0 : 0 < cos (b - a) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cV : Continuous fun t => potential q K (X t) :=
    (continuous_potential hK hq).comp (S.continuous hK)
  obtain ⟨σ₁, h1, m1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) cV.continuousOn
  obtain ⟨σ₂, h2, m2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) cV.continuousOn
  obtain ⟨τ, hτ, e⟩ := S.chord hK hab (by linarith)
  obtain ⟨fin, l1, l2⟩ := S.length hK hab h
  set L := (Measure.euclideanHausdorffMeasure 1).real (X '' Icc a b) with hL
  have p1 := potential_pos hK hq (X σ₁)
  have p2 := potential_pos hK hq (X σ₂)
  have key := integral_arc_eq hK hq hs hc hab (by linarith)
  rw [S.normalPreimage_image hK] at key
  have cI : IsCompact (X '' Icc a b) := isCompact_Icc.image (S.continuous hK)
  have int : IntegrableOn (potential q K) (X '' Icc a b) (Measure.euclideanHausdorffMeasure 1) := by
    refine Measure.integrableOn_of_bounded (M := potential q K (X σ₂)) fin
      (continuous_potential hK hq).aestronglyMeasurable ?_
    refine (ae_restrict_iff' cI.measurableSet).2 (Eventually.of_forall ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos (potential_pos hK hq _)]
    exact m2 ht
  have k1 : potential q K (X σ₁) * L ≤ c₀ * (b - a) := by
    rw [← key]
    refine setIntegral_ge_of_const_le_real cI.measurableSet fin ?_ int
    rintro _ ⟨t, ht, rfl⟩; exact m1 ht
  have k2 : c₀ * (b - a) ≤ potential q K (X σ₂) * L := by
    rw [← key]
    have := setIntegral_mono_on int (integrableOn_const (C := potential q K (X σ₂)) fin)
      cI.measurableSet (by rintro _ ⟨t, ht, rfl⟩; exact m2 ht)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  refine ⟨σ₁, h1, σ₂, h2, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · have e1 : σ₁ = a := by simpa using h1
    have e2 : σ₂ = a := by simpa using h2
    exact ⟨a, ⟨le_rfl, le_rfl⟩, c₀ / potential q K (X a), by simp, by rw [e2]; simp,
      by rw [e1]; simp⟩
  · have hba : 0 < b - a := sub_pos.2 hlt
    refine ⟨τ, hτ, ‖X b - X a‖ / (b - a), ?_, ?_, ?_⟩
    · rw [smul_smul, mul_div_cancel₀ _ hba.ne']; exact e
    · rw [le_div_iff₀ hba]
      refine le_trans ?_ l2
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ γ0.le
      rw [div_mul_eq_mul_div, div_le_iff₀ p2]; linarith
    · rw [div_le_iff₀ hba, div_mul_eq_mul_div, le_div_iff₀ γ0, mul_comm]
      refine l1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ p1]; linarith

lemma SuppPt.hasDerivAt {X : ℝ → Plane} (S : SuppPt K X) (c0 : 0 < c₀) (θ : ℝ) :
    HasDerivAt X ((c₀ / potential q K (X θ)) • tan' θ) θ := by
  have hπ := pi_pos
  have cV : Continuous fun t => potential q K (X t) :=
    (continuous_potential hK hq).comp (S.continuous hK)
  have P : ∀ t, ∃ σ₁ σ₂ τ ℓ : ℝ, (|t - θ| ≤ π / 3 → σ₁ ∈ uIcc θ t ∧ σ₂ ∈ uIcc θ t ∧ τ ∈ uIcc θ t ∧
      X t - X θ = (t - θ) • (ℓ • tan' τ) ∧ cos (t - θ) * (c₀ / potential q K (X σ₂)) ≤ ℓ ∧
        ℓ ≤ c₀ / potential q K (X σ₁) / cos (t - θ)) := fun t => by
    by_cases ht : |t - θ| ≤ π / 3
    · rcases le_total θ t with h | h
      · rw [abs_of_nonneg (by linarith)] at ht
        obtain ⟨σ₁, h1, σ₂, h2, τ, h3, ℓ, e, l1, l2⟩ := S.quot hK hq hs hc c0 h ht
        rw [← uIcc_of_le h] at h1 h2 h3
        exact ⟨σ₁, σ₂, τ, ℓ, fun _ => ⟨h1, h2, h3, e, l1, l2⟩⟩
      · rw [abs_of_nonpos (by linarith)] at ht
        obtain ⟨σ₁, h1, σ₂, h2, τ, h3, ℓ, e, l1, l2⟩ := S.quot hK hq hs hc c0 h (by linarith)
        rw [← uIcc_of_ge h] at h1 h2 h3
        rw [show θ - t = -(t - θ) by ring, cos_neg] at l1 l2
        refine ⟨σ₁, σ₂, τ, ℓ, fun _ => ⟨h1, h2, h3, ?_, l1, l2⟩⟩
        rw [← neg_sub, e, ← neg_smul, neg_sub]
    · exact ⟨0, 0, 0, 0, fun h => absurd h ht⟩
  choose σ₁ σ₂ τ ℓ Q using P
  have near : ∀ᶠ t in 𝓝 θ, |t - θ| ≤ π / 3 := by
    have : Tendsto (fun t => |t - θ|) (𝓝 θ) (𝓝 0) := by
      have : Continuous fun t => |t - θ| := by fun_prop
      simpa using this.tendsto θ
    exact this.eventually_le_const (by positivity)
  have mid : ∀ s : ℝ → ℝ, (∀ t, |t - θ| ≤ π / 3 → s t ∈ uIcc θ t) → Tendsto s (𝓝 θ) (𝓝 θ) := by
    intro s hs'
    rw [tendsto_iff_dist_tendsto_zero]
    have : Tendsto (fun t => |t - θ|) (𝓝 θ) (𝓝 0) := by
      have : Continuous fun t => |t - θ| := by fun_prop
      simpa using this.tendsto θ
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ this
    filter_upwards [near] with t ht
    rw [Real.dist_eq]; exact abs_sub_left_of_mem_uIcc (hs' t ht)
  have t1 := mid σ₁ fun t h => (Q t h).1
  have t2 := mid σ₂ fun t h => (Q t h).2.1
  have t3 := mid τ fun t h => (Q t h).2.2.1
  have pV : ∀ t, potential q K (X t) ≠ 0 := fun t => (potential_pos hK hq _).ne'
  have cc : Tendsto (fun t => cos (t - θ)) (𝓝 θ) (𝓝 1) := by
    have : Continuous fun t => cos (t - θ) := by fun_prop
    simpa using this.tendsto θ
  have cr : Continuous fun t => c₀ / potential q K (X t) := continuous_const.div cV pV
  have lim : Tendsto ℓ (𝓝 θ) (𝓝 (c₀ / potential q K (X θ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t => cos (t - θ) * (c₀ / potential q K (X (σ₂ t))))
      (h := fun t => c₀ / potential q K (X (σ₁ t)) / cos (t - θ)) ?_ ?_ ?_ ?_
    · simpa using cc.mul ((cr.tendsto θ).comp t2)
    · have := ((cr.tendsto θ).comp t1).div cc one_ne_zero
      rw [div_one] at this; exact this
    · filter_upwards [near] with t h using (Q t h).2.2.2.2.1
    · filter_upwards [near] with t h using (Q t h).2.2.2.2.2
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr' ?_ ((lim.smul ((continuous_tan.tendsto θ).comp t3)).mono_left
    nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with t ht h
  have : t - θ ≠ 0 := sub_ne_zero.2 ht
  rw [slope_def_module, (Q t h).2.2.2.1, smul_smul, inv_mul_cancel₀ this, one_smul]
  rfl

/-- A body with the chord measure of the disc is smooth, and the product of its radius of curvature
and its potential is constant. -/
theorem smooth_of_disc (c0 : 0 < c₀) (pos : ∀ θ, 0 < supp K θ) :
    ∃ h1 h2, IsSmoothSupp (supp K) h1 h2 ∧
      ∀ θ, (supp K θ + h2 θ) * potential q K (bdry (supp K) h1 θ) = c₀ := by
  obtain ⟨X, S⟩ := exists_suppPt hK hq hs hc
  have dX := S.hasDerivAt hK hq hs hc c0
  have cV : Continuous fun t => potential q K (X t) :=
    (continuous_potential hK hq).comp (S.continuous hK)
  have pV : ∀ t, 0 < potential q K (X t) := fun t => potential_pos hK hq _
  set ρ : ℝ → ℝ := fun θ => c₀ / potential q K (X θ) with hρ
  have eX : bdry (supp K) (fun θ => ⟪tan' θ, X θ⟫) = X := funext fun θ =>
    eq_of_frame θ (by rw [inner_dir_bdry_self, S.eq]) (by rw [inner_tan_bdry_self])
  refine ⟨fun θ => ⟪tan' θ, X θ⟫, fun θ => ρ θ - supp K θ, ⟨fun θ => ?_, fun θ => ?_, ?_, supp_per K,
    pos, fun θ => ?_⟩, fun θ => ?_⟩
  · have h := (hasDerivAt_dir θ).inner ℝ (dX θ)
    have e : (fun t => ⟪dir t, X t⟫) = supp K := funext S.eq
    rw [e] at h
    convert h using 1
    rw [inner_smul_right, inner_dir, tan_zero_apply, tan_one_apply]; ring
  · have h := (hasDerivAt_tan θ).inner ℝ (dX θ)
    convert h using 1
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_tan, inner_neg_left, S.eq]; ring
  · exact (continuous_const.div cV fun t => (pV t).ne').sub hK.continuous_supp
  · simp only [add_sub_cancel]; exact div_pos c0 (pV θ)
  · rw [eX]; simp only [add_sub_cancel, hρ]
    exact div_mul_cancel₀ _ (pV θ).ne'

end

end FixedWidths
