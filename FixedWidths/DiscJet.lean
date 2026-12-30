module

public import FixedWidths.DiscReg2

@[expose] public section

/-!
# Nearly circular bodies with the chord measure of the disc are close to the disc in `C²`
-/

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal Pointwise

namespace FixedWidths

open IsSmoothSupp

local notation "𝔻" => (Metric.closedBall (0:Plane) 1)

lemma IsBody.subset_ball {K : Set Plane} (hK : IsBody K) {M : ℝ} (h : ∀ θ, supp K θ ≤ M) :
    K ⊆ Metric.closedBall 0 M := fun x hx => by
  obtain ⟨φ, e⟩ := exists_norm_dir x
  have h1 := (hK.inner_le φ hx).trans (h φ)
  rw [e, inner_smul_right, real_inner_self_eq_norm_sq, norm_dir] at h1
  simpa using h1

lemma IsBody.ball_subset {K : Set Plane} (hK : IsBody K) {m : ℝ} (h : ∀ θ, m ≤ supp K θ) :
    Metric.closedBall 0 m ⊆ K := fun x hx => (hK.mem_iff x).2 fun θ => by
  refine le_trans (real_inner_le_norm _ _) ?_
  rw [norm_dir, one_mul]
  exact (mem_closedBall_zero_iff.1 hx).trans (h θ)

lemma potential_mono {K L : Set Plane} (hL : IsCompact L) (h : K ⊆ L) {q : ℝ} (hq : 3 ≤ q)
    (x : Plane) : potential q K x ≤ potential q L x := by
  have c : Continuous fun y : Plane => ‖x - y‖ ^ (q - 3) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  exact setIntegral_mono_set (c.continuousOn.integrableOn_compact hL)
    (Eventually.of_forall fun y => by positivity) (Eventually.of_forall fun _ hy => h hy)

/-- The potential of a disc of radius `M`, as a jointly continuous function. -/
noncomputable def ballPot (q M : ℝ) (x : Plane) : ℝ :=
  M ^ 2 * ∫ y in 𝔻, ‖x - M • y‖ ^ max (q - 3) 1

lemma continuous_ballPot : Continuous fun p : ℝ × ℝ × Plane => ballPot p.1 p.2.1 p.2.2 := by
  unfold ballPot
  refine Continuous.mul (by fun_prop) (continuous_parametric_integral_of_continuous
    (f := fun (p : ℝ × ℝ × Plane) (y : Plane) => ‖p.2.2 - p.2.1 • y‖ ^ max (p.1 - 3) 1) ?_
    (isCompact_closedBall _ _))
  exact Continuous.rpow (by fun_prop) (by fun_prop) fun x => Or.inr (by positivity)

lemma ballPot_eq {q M : ℝ} (hq : 4 ≤ q) (hM : 0 < M) (x : Plane) :
    potential q (Metric.closedBall 0 M) x = ballPot q M x := by
  have h := Measure.setIntegral_comp_smul (μ := (volume : Measure Plane))
    (fun y => ‖x - y‖ ^ (q - 3)) 𝔻 hM.ne'
  rw [smul_unitClosedBall_of_nonneg hM.le, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
    smul_eq_mul] at h
  rw [ballPot, max_eq_left (by linarith), h, potential, mul_inv_cancel_left₀ (by positivity)]

lemma potential_scale {q M : ℝ} (hq : 4 ≤ q) (hM : 0 < M) (x : Plane) :
    potential q (Metric.closedBall 0 M) (M • x) = M ^ (q - 1) * potential q 𝔻 x := by
  rw [ballPot_eq hq hM, ballPot, max_eq_left (by linarith), potential, ← integral_const_mul,
    ← integral_const_mul]
  congr 1; ext y
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hM, mul_rpow hM.le (norm_nonneg _),
    ← mul_assoc]
  congr 1
  rw [← rpow_natCast, ← rpow_add hM]; congr 1; push_cast; ring

/-- The second derivative test. -/
lemma second_deriv_nonpos {f f1 f2 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) {x : ℝ} (hx : ∀ t, f t ≤ f x) : f1 x = 0 ∧ f2 x ≤ 0 := by
  have m : IsLocalMax f x := Eventually.of_forall hx
  have z : f1 x = 0 := m.hasDerivAt_eq_zero (h1 x)
  refine ⟨z, ?_⟩
  by_contra hp
  push Not at hp
  have e1 : deriv f = f1 := funext fun t => (h1 t).deriv
  have mm := isLocalMin_of_deriv_deriv_pos (f := f) (x₀ := x) (by rw [e1, (h2 x).deriv]; exact hp)
    (by rw [e1, z]) (h1 x).continuousAt
  have ev : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [mm] with t ht using le_antisymm (hx t) ht
  have ev2 := ev.deriv
  rw [e1] at ev2
  have := ev2.deriv_eq
  rw [(h2 x).deriv] at this
  simp at this
  linarith

/-- The potentials of discs of radius near `1` near the unit circle. -/
lemma exists_ballPot_close {q₀ : ℝ} (hq : 4 ≤ q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q M s : ℝ, |q - q₀| < η → |M - 1| < η → |s - 1| < η → ∀ θ,
      |ballPot q 1 (dir θ) / ballPot q M (s • dir θ) - 1| < ε := by
  have pos : ∀ θ, 0 < ballPot q₀ 1 (dir θ) := fun θ => by
    rw [← ballPot_eq hq one_pos]; exact potential_pos isBody_disc (by linarith) _
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ballPot p.2.1 1 (dir p.1) :=
    continuous_ballPot.comp (by have := continuous_dir; fun_prop :
      Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, (1:ℝ), dir p.1))
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ballPot p.2.1 p.2.2.1 (p.2.2.2 • dir p.1) :=
    continuous_ballPot.comp (by have := continuous_dir; fun_prop :
      Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1, p.2.2.2 • dir p.1))
  have ev : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (q₀, 1, 1), ∀ θ ∈ Icc (0:ℝ) (2 * π),
      |ballPot z.1 1 (dir θ) / ballPot z.1 z.2.1 (z.2.2 • dir θ) - 1| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have ca : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ =>
        |ballPot p.2.1 1 (dir p.1) / ballPot p.2.1 p.2.2.1 (p.2.2.2 • dir p.1) - 1|)
        (θ, q₀, 1, 1) :=
      ((c1.continuousAt.div c2.continuousAt (by simpa using (pos θ).ne')).sub
        continuousAt_const).abs
    have e := ca.eventually_lt (g := fun _ => ε) continuousAt_const (by
      simp only [one_smul]
      rw [div_self (pos θ).ne', sub_self, abs_zero]; exact hε)
    exact (Continuous.tendsto (f := fun p : (ℝ × ℝ × ℝ) × ℝ => (p.2, p.1)) (by fun_prop)
      ((q₀, 1, 1), θ)).eventually e
  obtain ⟨η, h0, h⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨η, h0, fun q M s h1 h2 h3 θ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := dir_periodic.exists_mem_Ico₀ two_pi_pos θ
  rw [e]
  refine h (y := (q, M, s)) ?_ θ' ⟨hθ'.1, hθ'.2.le⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt h1 (max_lt h2 h3)

/-- The extreme values of the support function. -/
lemma extremes {K : Set Plane} (hK : IsBody K) {q c₀ : ℝ} (hq : 4 ≤ q)
    (hc : ∀ θ, potential q 𝔻 (dir θ) = c₀) {h1 h2 : ℝ → ℝ} (H : IsSmoothSupp (supp K) h1 h2)
    (hd : ∀ θ, (supp K θ + h2 θ) * potential q K (bdry (supp K) h1 θ) = c₀) :
    ∃ m M, 0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧ (∀ θ, m ≤ supp K θ) ∧ (∀ θ, supp K θ ≤ M) ∧
      (∃ θ, supp K θ = m) ∧ (∃ θ, supp K θ = M) := by
  have cs := hK.continuous_supp
  have ex : ∀ θ, ∃ θ' ∈ Icc (0:ℝ) (2 * π), supp K θ = supp K θ' := fun θ => by
    obtain ⟨θ', hθ', e⟩ := (supp_per K).exists_mem_Ico₀ two_pi_pos θ
    exact ⟨θ', ⟨hθ'.1, hθ'.2.le⟩, e⟩
  have ne : (Icc (0:ℝ) (2 * π)).Nonempty := nonempty_Icc.2 two_pi_pos.le
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn ne cs.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMaxOn ne cs.continuousOn
  have ma : ∀ θ, supp K a ≤ supp K θ := fun θ => by
    obtain ⟨θ', h, e⟩ := ex θ; rw [e]; exact ha h
  have mb : ∀ θ, supp K θ ≤ supp K b := fun θ => by
    obtain ⟨θ', h, e⟩ := ex θ; rw [e]; exact hb h
  have c0 : 0 < c₀ := by rw [← hc 0]; exact potential_pos isBody_disc (by linarith) _
  have pow : ∀ M : ℝ, 0 < M → M * (M ^ (q - 1) * c₀) = M ^ q * c₀ := fun M hM => by
    rw [← mul_assoc]; congr 1
    nth_rw 1 [← rpow_one M]; rw [← rpow_add hM]; congr 1; ring
  refine ⟨supp K a, supp K b, H.pos a, ?_, ?_, ma, mb, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · obtain ⟨z, w⟩ := second_deriv_nonpos (f := fun t => -supp K t) (fun t => (H.d1 t).neg)
      (fun t => (H.d2 t).neg) (x := a) (fun t => neg_le_neg (ma t))
    have z' : h1 a = 0 := by simpa using z
    have w' : 0 ≤ h2 a := by simpa using w
    have e : bdry (supp K) h1 a = supp K a • dir a := by simp [bdry, z']
    have k1 := hd a
    have k2 := potential_mono hK.compact (hK.ball_subset ma) (q := q) (by linarith)
      (supp K a • dir a)
    rw [potential_scale hq (H.pos a), hc] at k2
    rw [e] at k1
    have p := H.pos a
    have k3 : supp K a * (supp K a ^ (q - 1) * c₀) ≤ c₀ := by
      rw [← k1]
      exact mul_le_mul (by linarith) (k1 ▸ k2) (by rw [k1]; positivity) (by linarith)
    rw [pow _ p] at k3
    by_contra hh
    push Not at hh
    have := one_lt_rpow hh (by linarith : 0 < q)
    nlinarith
  · obtain ⟨z, w⟩ := second_deriv_nonpos H.d1 H.d2 (x := b) mb
    have e : bdry (supp K) h1 b = supp K b • dir b := by simp [bdry, z]
    have k1 := hd b
    have p := H.pos b
    have k2 := potential_mono (isCompact_closedBall (0:Plane) (supp K b)) (hK.subset_ball mb)
      (q := q) (by linarith) (supp K b • dir b)
    rw [potential_scale hq p, hc] at k2
    rw [e] at k1
    have k3 : c₀ ≤ supp K b * (supp K b ^ (q - 1) * c₀) := by
      calc c₀ = _ := k1.symm
        _ ≤ _ := mul_le_mul (by linarith) k2 (potential_pos hK (by linarith) _).le p.le
    rw [pow _ p] at k3
    by_contra hh
    push Not at hh
    have := rpow_lt_one p.le hh (by linarith : 0 < q)
    nlinarith

/-- An admissible body with the chord measure of the disc is close to the disc in `C²`. -/
theorem exists_jet_close {q₀ : ℝ} (hq : 4 < q₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q c₀ δ : ℝ, |q - q₀| < η → δ < η → (∀ θ, potential q 𝔻 (dir θ) = c₀) →
      ∀ K, Admissible δ K → SameChord q K 𝔻 → ∃ h1 h2, IsSmoothSupp (supp K) h1 h2 ∧
        (∀ θ, (supp K θ + h2 θ) * potential q K (bdry (supp K) h1 θ) = c₀) ∧
        ∀ θ, |supp K θ - 1| ≤ ε ∧ |h1 θ| ≤ ε ∧ |h2 θ| ≤ ε := by
  obtain ⟨η₁, e1, P⟩ := exists_ballPot_close hq.le (half_pos hε)
  -- a bound for the radii
  obtain ⟨κ, k0, k1, k2, k4, k3⟩ : ∃ κ > 0, κ < η₁ ∧ κ ≤ ε / 2 ∧ κ < 1 ∧ (1 + κ) ^ 2 - (1 - κ) ^ 2 ≤ ε ^ 2 := by
    refine ⟨min (min (η₁ / 2) (1 / 2)) (min (ε / 2) (ε ^ 2 / 4)), by positivity,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_⟩
    have := (min_le_right (min (η₁ / 2) (1 / 2)) (min (ε / 2) (ε ^ 2 / 4))).trans (min_le_right _ _)
    nlinarith
  obtain ⟨η₂, e2, E⟩ : ∃ η₂ > 0, ∀ δ < η₂, exp δ < 1 + κ := by
    have := (continuous_exp.tendsto 0).eventually_lt_const (u := 1 + κ) (by rw [exp_zero]; linarith)
    obtain ⟨η₂, h0, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨η₂, h0, fun δ hδ => ?_⟩
    have h1 : exp (max δ 0) < 1 + κ := h (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]; exact max_lt hδ h0)
    exact (exp_le_exp.2 (le_max_left _ _)).trans_lt h1
  refine ⟨min (min η₁ η₂) (q₀ - 4), by have := sub_pos.2 hq; positivity,
    fun q c₀ δ h1 h2 hc K hK hs => ?_⟩
  have B := hK.body
  have a1 : |q - q₀| < η₁ := h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : δ < η₂ := h2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have q4 : 4 ≤ q := by
    have := h1.trans_le (min_le_right _ _)
    rw [abs_lt] at this; linarith
  have c0 : 0 < c₀ := by rw [← hc 0]; exact potential_pos isBody_disc (by linarith) _
  obtain ⟨h1, h2, H, hd⟩ := smooth_of_disc B (by linarith) hs hc c0
    (hK.centered.supp_pos B)
  obtain ⟨m, M, m0, m1, M1, lo, hi, ⟨a, ha⟩, ⟨b, hb⟩⟩ := extremes B q4 hc H hd
  refine ⟨h1, h2, H, hd, ?_⟩
  have ratio : M / m < 1 + κ := by
    have bA : BddAbove (range (supp K)) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hi t⟩
    have bB : BddBelow (range (supp K)) := ⟨m, by rintro _ ⟨t, rfl⟩; exact lo t⟩
    have s1 : (⨆ θ, supp K θ) = M := le_antisymm (ciSup_le hi) (hb ▸ le_ciSup bA b)
    have s2 : (⨅ θ, supp K θ) = m := le_antisymm (ha ▸ ciInf_le bB a) (le_ciInf lo)
    have := hK.deviation_le
    rw [deviation, s1, s2, log_le_iff_le_exp (by positivity)] at this
    exact this.trans_lt (E δ a2)
  rw [div_lt_iff₀ m0] at ratio
  have Mk : M < 1 + κ := by nlinarith
  have mk : 1 - κ < m := by nlinarith
  intro θ
  have hθ1 := lo θ
  have hθ2 := hi θ
  have r1 : |supp K θ - 1| ≤ κ := by rw [abs_le]; constructor <;> linarith
  set X := bdry (supp K) h1 θ with hX
  have nX : ‖X‖ ^ 2 = supp K θ ^ 2 + h1 θ ^ 2 := by
    rw [norm_sq_frame θ, hX, inner_dir_bdry_self, inner_tan_bdry_self]
  have XK : X ∈ K := by
    have := H.bdry_mem θ
    rwa [wulff_supp B] at this
  have nM : ‖X‖ ≤ M := mem_closedBall_zero_iff.1 (B.subset_ball hi XK)
  have nm : m ≤ ‖X‖ := by
    refine hθ1.trans ?_
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [nX]; nlinarith [sq_nonneg (h1 θ)]
  have r2 : |h1 θ| ≤ ε := by
    refine abs_le_of_sq_le_sq ?_ hε.le
    have : ‖X‖ ^ 2 ≤ M ^ 2 := by gcongr
    have : m ^ 2 ≤ supp K θ ^ 2 := by gcongr
    have : M ^ 2 ≤ (1 + κ) ^ 2 := by gcongr
    have : (1 - κ) ^ 2 ≤ m ^ 2 := by
      have : 0 ≤ 1 - κ := by linarith
      gcongr
    linarith
  refine ⟨r1.trans (by linarith), r2, ?_⟩
  obtain ⟨φ, eφ⟩ := exists_norm_dir X
  have pK := potential_pos B (q := q) (by linarith) X
  have v1 := potential_mono (isCompact_closedBall (0:Plane) M) (B.subset_ball hi) (q := q)
    (by linarith) X
  have v2 := potential_mono B.compact (B.ball_subset lo) (q := q) (by linarith) X
  rw [ballPot_eq q4 (by linarith)] at v1 v2
  have hc' : ballPot q 1 (dir φ) = c₀ := by rw [← ballPot_eq q4 one_pos, hc]
  have p1 := P q M ‖X‖ a1 (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) φ
  have p2 := P q m ‖X‖ a1 (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) φ
  rw [hc', ← eφ, abs_lt] at p1 p2
  have pm : 0 < ballPot q m X := by
    rw [← ballPot_eq q4 m0]
    exact potential_pos (by
      refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩⟩
      exact Metric.ball_subset_interior_closedBall (by simpa using m0)) (by linarith) _
  have e : supp K θ + h2 θ = c₀ / potential q K X := by rw [eq_div_iff pK.ne', hd]
  have u1 : c₀ / potential q K X ≤ c₀ / ballPot q m X := by gcongr
  have u2 : c₀ / ballPot q M X ≤ c₀ / potential q K X := by gcongr
  rw [abs_le] at r1 ⊢
  constructor <;> linarith

end FixedWidths
