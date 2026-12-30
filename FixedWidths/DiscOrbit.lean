module

public import FixedWidths.DiscUnique
public import FixedWidths.DiscCubic
public import FixedWidths.DiscTwo

@[expose] public section

/-!
# The bodies near the disc with the chord measure of the disc

Near a resonant exponent all noncircular bodies near the disc with its chord measure belong to one
rotation orbit. Slightly above the root there is such an orbit, and it is not visible to one
observation; at the root and slightly below there is none.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

local notation "𝔻" => Metric.closedBall (0 : Plane) 1

lemma admissible_disc {δ : ℝ} (hδ : 0 ≤ δ) : Admissible δ 𝔻 where
  body := isBody_disc
  centered := by constructor <;> simp [supp_disc]
  deviation_le := by simpa [deviation, supp_disc] using hδ

/-- The second derivative is symmetric on jet fields. -/
lemma opB_symm {j r : ℝ} (H : Reg j r) {v w : JS} (hv : IsJet j v) (hw : IsJet j w) :
    opB H v w = opB H w v := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change opB H v w (x : Circ) = opB H w v (x : Circ)
  rw [opB_apply, opB_apply, integral_dgI H x hv hw, integral_dgI H x hw hv]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3))
  (hj : j = 2 * h)

include hj in
lemma p1_c1_Lam (G : YS) : p1 h (c1 (NearRes.Lam H hh hr G)) = 0 := by
  have : (p1 h).comp (c1.comp (NearRes.Lam H hh hr)) = 0 := ext_cosY fun n a => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, NearRes.Lam_cosY H hh hr hj,
      map_smul, map_smul, c1_mode, p1_cosY, muS]
    split_ifs <;> simp
  exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this

include hj in
lemma p2_c1_Lam (G : YS) : p2 h (c1 (NearRes.Lam H hh hr G)) = 0 := by
  have : (p2 h).comp (c1.comp (NearRes.Lam H hh hr)) = 0 := ext_cosY fun n a => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, NearRes.Lam_cosY H hh hr hj,
      map_smul, map_smul, c1_mode, p2_cosY hh, muS]
    split_ifs <;> first | omega | simp
  exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this

include hh hr hj in
/-- The scalar part of the linear operator. -/
lemma p1_opN {n : ℕ} (hn : n = 2 * h) {w : JS} (jw : IsJet j w) (h2 : p2 h (c1 w) = 0) :
    p1 h (opN H 0 w) = p1 h (c1 w) * (Phi (2 * r + 3) n / j ^ 2) := by
  have b1 : opN H 0 w = p1 h (c1 w) • opN H 0 (mode j h 0) +
      (opN H 0 w - prP h (opN H 0 w)) := by
    conv_lhs => rw [NearRes.split H hh hr hj jw h2]
    rw [← opL_apply, map_add, map_smul, opL_apply, opL_apply, NearRes.opL_Lam]
  have b2 : p1 h (prP h (opN H 0 w)) = p1 h (opN H 0 w) := by
    rw [prP_eq hh, map_add, map_smul, map_smul, p1_cosY, p1_cosY]; simp
  have b3 := congrArg (p1 h) b1
  rw [map_add, map_sub, b2, sub_self, add_zero, opN_modeY, map_smul, map_smul, p1_cosY] at b3
  rw [b3]
  have : (2 * (h:ℤ)).natAbs = n := by omega
  simp [this]

end

set_option maxHeartbeats 1600000 in
/-- **The small noncircular fields form one rotation orbit.** -/
theorem jet_orbit {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ η > 0, ∀ r : ℝ, |2 * r + 3 - q₀| < η → 7 ≤ 2 * r + 3 → ∀ v v' : JS,
      IsJet (n:ℝ) v → IsJet (n:ℝ) v' → ‖v‖ ≤ η → ‖v'‖ ≤ η →
      (∀ x : ℝ, opF n r v x = opF n r 0 x) → (∀ x : ℝ, opF n r v' x = opF n r 0 x) →
      v ≠ 0 → v' ≠ 0 → ∃ α, v' = sh α v := by
  obtain ⟨h, hnh⟩ := hn.two_dvd
  have hh : 1 ≤ h := by omega
  have hj : (n:ℝ) = 2 * h := by rw [hnh]; push_cast; ring
  obtain ⟨C, z, hC, z0, z1, ε, ε0, X⟩ := near_root hn h2 hnh hh hq
  obtain ⟨z', z0', z1', D⟩ := rem_dir hnh hh (ε := 1 / 100) (by norm_num)
  have C0 : 0 < C := by linarith
  have oC := opC_pos
  set K := C + 16 * opC with hK
  have CK : C ≤ K := by linarith
  have K1 : 1 ≤ K := by linarith
  have K0 : 0 < K := by linarith
  refine ⟨min ε (min (min (z / 2) (z' / 2)) (1 / (60000 * K ^ 6))), by positivity,
    fun r r1 r2 v v' jv jv' nv nv' hF hF' v0 v0' => ?_⟩
  obtain ⟨H, hr, R, hab⟩ := X r (r1.trans_le (min_le_left _ _)) r2
  have small : ∀ {t : ℝ}, t ≤ min ε (min (min (z / 2) (z' / 2)) (1 / (60000 * K ^ 6))) →
      t ≤ z / 2 ∧ t ≤ z' / 2 ∧ 60000 * K ^ 6 * t ≤ 1 := fun {t} ht => by
    have a := ht.trans (min_le_right _ _)
    have b := a.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at b
    exact ⟨a.trans ((min_le_left _ _).trans (min_le_left _ _)),
      a.trans ((min_le_left _ _).trans (min_le_right _ _)), by linarith⟩
  have CK2 : 12 * C ^ 2 ≤ 60000 * K ^ 6 := by
    have : C ^ 2 ≤ K ^ 6 := by
      calc C ^ 2 ≤ K ^ 2 := by gcongr
        _ ≤ K ^ 6 := pow_le_pow_right₀ K1 (by norm_num)
    have : 0 ≤ K ^ 6 := by positivity
    linarith
  -- the normal forms
  have nf : ∀ v : JS, IsJet (n:ℝ) v → ‖v‖ ≤ min ε (min (min (z / 2) (z' / 2)) (1 / (60000 * K ^ 6))) →
      (∀ x : ℝ, opF n r v x = opF n r 0 x) → v ≠ 0 → ∃ α ζ e, 0 < ζ ∧ ζ ≤ z / 2 ∧ ζ ≤ z' / 2 ∧
      60000 * K ^ 6 * ζ ≤ 1 ∧ ‖e‖ ≤ 8 * C ∧
      Red.GR (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) ζ e = e ∧
      ζ * p1 h e = Phi (2 * r + 3) n / (n:ℝ) ^ 2 ∧
      sh α v = (2 * ζ) • Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e := by
    intro v jv nv hF v0
    obtain ⟨α, a1, a2⟩ := exists_rot hh v
    obtain ⟨s1, s2, s3⟩ := small ((norm_sh_le α v).trans nv)
    obtain ⟨ζ, e, e0, e1, e2, e3, e4, e5⟩ := exists_sol_of_jet H hnh hh hr R (isJet_sh jv α)
      (fun h => v0 (sh_eq_zero h)) (by linarith) (by linarith)
      (le_trans (by gcongr) s3)
      (fun x => by rw [opF_sh, hF]; exact opF_zero H _ _) a1 a2
    exact ⟨α, ζ, e, e0, e1.trans s1, e1.trans s2, le_trans (by gcongr) s3, e2, e3, e4, e5⟩
  obtain ⟨α₁, ζ₁, e₁, p0, p1', p2', p3, p4, p5, p6, p7⟩ := nf v jv nv hF v0
  obtain ⟨α₂, ζ₂, e₂, q0, q1', q2', q3, q4, q5, q6, q7⟩ := nf v' jv' nv' hF' v0'
  set φ := mode (n:ℝ) h 0 with hφ
  set L := NearRes.Lam H hh hr with hL
  have jφ : IsJet (n:ℝ) φ := isJet_mode H.j0 _ _
  have jL : ∀ G, IsJet (n:ℝ) (L G) := NearRes.isJet_Lam H hh hr hj
  have amp : ζ₁ = ζ₂ := by
    set ζ := ζ₁ + ζ₂ with hζ
    have ζ0 : 0 < ζ := by positivity
    have ζz : ζ ≤ z := by linarith
    have ζz' : ζ ≤ z' := by linarith
    have h4 : 4 * ζ ≤ 1 := by linarith
    set x₁ := Red.wR φ L ζ₁ e₁ with hx₁
    set x₂ := Red.wR φ L ζ₂ e₂ with hx₂
    have W1 : ‖x₁‖ ≤ 2 := R.norm_wR p0 (le_trans (by gcongr) p3) p4
    have W2 : ‖x₂‖ ≤ 2 := R.norm_wR q0 (le_trans (by gcongr) q3) q4
    have j1 : IsJet (n:ℝ) x₁ := jφ.add ((jL _).smul _)
    have j2 : IsJet (n:ℝ) x₂ := jφ.add ((jL _).smul _)
    set u : JS := ζ⁻¹ • (ζ₁ • x₁ + ζ₂ • x₂) with hu
    set w : JS := ζ⁻¹ • (ζ₁ • x₁ - ζ₂ • x₂) with hw
    have eu : ζ • u = ζ₁ • x₁ + ζ₂ • x₂ := smul_inv_smul₀ ζ0.ne' _
    have ew : ζ • w = ζ₁ • x₁ - ζ₂ • x₂ := smul_inv_smul₀ ζ0.ne' _
    have ju : IsJet (n:ℝ) u := ((j1.smul _).add (j2.smul _)).smul _
    have jw : IsJet (n:ℝ) w := ((j1.smul _).sub (j2.smul _)).smul _
    have nb : ‖ζ₁ • x₁‖ + ‖ζ₂ • x₂‖ ≤ ζ * 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg p0.le, Real.norm_of_nonneg q0.le, hζ, add_mul]
      gcongr
    have nu : ‖u‖ ≤ 2 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg ζ0.le, inv_mul_le_iff₀ ζ0]
      exact (norm_add_le _ _).trans nb
    have nw : ‖w‖ ≤ 2 := by
      rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg ζ0.le, inv_mul_le_iff₀ ζ0]
      exact (norm_sub_le _ _).trans nb
    have N : opN H 0 w = -(ζ • (opBL H u w + rem H ζ u w)) := by
      have key : ∀ x : ℝ, (opN H 0 w + ζ • opB H u w + ζ • rem H ζ u w) (x : Circ) = 0 := fun x => by
        have s := opF_seg H ζ0 h4 nu nw ju jw x
        have t1 : ζ • u + ζ • w = sh α₁ v := by rw [p7, eu, ew, two_mul, add_smul]; abel
        have t2 : ζ • u - ζ • w = sh α₂ v' := by rw [q7, eu, ew, two_mul, add_smul]; abel
        rw [t1, t2, opF_sh, opF_sh, hF, hF', sub_eq_zero.2 (opF_zero H _ _)] at s
        have hZ := Zk_ne H
        exact (mul_eq_zero.1 s.symm).resolve_left (by positivity)
      have : opN H 0 w + ζ • opB H u w + ζ • rem H ζ u w = 0 := by
        ext x
        induction x using QuotientAddGroup.induction_on with | H x => exact key x
      rw [opBL_apply, smul_add, eq_neg_iff_add_eq_zero, ← add_assoc]; exact this
    set c := (ζ₁ - ζ₂) / ζ with hc
    have c1x : ∀ t e, p1 h (c1 (Red.wR φ L t e)) = 1 := fun t e => by
      rw [Red.wR, map_add, map_add, map_smul, map_smul, p1_c1_Lam H hh hr hj, hφ, c1_mode, p1_cosY]
      simp
    have c2x : ∀ t e, p2 h (c1 (Red.wR φ L t e)) = 0 := fun t e => by
      rw [Red.wR, map_add, map_add, map_smul, map_smul, p2_c1_Lam H hh hr hj, hφ, c1_mode,
        p2_cosY hh]
      simp
    have pw1 : p1 h (c1 w) = c := by
      rw [hw]; simp only [map_smul, map_sub, hx₁, hx₂, c1x, smul_eq_mul, mul_one]
      rw [hc]; ring
    have pw2 : p2 h (c1 w) = 0 := by
      rw [hw]; simp only [map_smul, map_sub, hx₁, hx₂, c2x, smul_zero, sub_zero]
    have sp := NearRes.split H hh hr hj jw pw2
    have pN := p1_opN H hh hr hj hnh jw pw2
    rw [pw1] at sp pN
    have c1' : |c| ≤ 1 := by
      rw [hc, abs_div, abs_of_pos ζ0, div_le_one ζ0, abs_le]; constructor <;> linarith
    refine R.amp_eq (by rw [opBL_apply, opBL_apply, opBL_apply, opB_symm H jφ (jL _)]) hab CK p0 q0
      ζz (by linarith) p4 q4 p5 q5 p6 q6 (T := rem H ζ) (fun u w hu hw => ?_)
      (fun u u' w w' hu hu' hw hw' => ?_) (c := c) (div_mul_cancel₀ _ ζ0.ne')
      (D r H ζ c ζ0 ζz' c1') eu ew N sp pN
    · refine (norm_rem_le' H ζ0 h4 hu hw).trans ?_
      have : 16 * opC ≤ K := by linarith
      gcongr
    · refine (norm_rem_sub_le' H ζ0 h4 hu hu' hw hw').trans ?_
      have : 16 * opC ≤ K := by linarith
      calc _ ≤ opC * ζ * (16 * ((‖u - u'‖ + ‖w - w'‖) * ‖w‖ + ‖w - w'‖)) := by
            have : 0 ≤ (‖u - u'‖ + ‖w - w'‖) * ‖w‖ := by positivity
            gcongr; linarith
        _ = 16 * opC * ζ * ((‖u - u'‖ + ‖w - w'‖) * ‖w‖ + ‖w - w'‖) := by ring
        _ ≤ _ := by gcongr
  subst amp
  have ee := R.sol_unique p0 (by linarith) (le_trans (by gcongr) p3) p4 q4 p5 q5
  subst ee
  refine ⟨-α₂ + α₁, ?_⟩
  rw [← sh_sh, p7, ← q7, sh_sh, neg_add_cancel, sh_zero]

/-- **All noncircular bodies near the disc with its chord measure form one rotation orbit.** -/
theorem rotation_of_noncircular {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ η > 0, ∀ q, 7 ≤ q → |q - q₀| < η → ∀ δ < η, ∀ K K', Admissible δ K → Admissible δ K' →
      SameChord q K 𝔻 → SameChord q K' 𝔻 → K ≠ 𝔻 → K' ≠ 𝔻 →
      ∃ α, ∀ θ, supp K' θ = supp K (θ + α) := by
  obtain ⟨τ, τ0, X⟩ := jet_orbit hn h2 hq
  obtain ⟨η, η0, Y⟩ := exists_jet_of_admissible hn h2 hq τ0
  refine ⟨min τ η, by positivity, fun q q7 q1 δ hδ K K' hK hK' hS hS' h0 h0' => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  obtain ⟨v, a1, a2, a3, a4⟩ := Y r δ (q1.trans_le (min_le_right _ _)) q7
    (hδ.trans_le (min_le_right _ _)) K hK hS
  obtain ⟨v', b1, b2, b3, b4⟩ := Y r δ (q1.trans_le (min_le_right _ _)) q7
    (hδ.trans_le (min_le_right _ _)) K' hK' hS'
  have ne : ∀ {K : Set Plane} {v : JS}, Admissible δ K → (∀ θ : ℝ, jh n v θ = supp K θ) → K ≠ 𝔻 →
      v ≠ 0 := fun {K v} hK a h0 hv => by
    subst hv
    refine h0 (hK.body.eq_of_supp isBody_disc fun θ => ?_)
    rw [← a, supp_disc]; simp [jh]
  obtain ⟨α, e⟩ := X r (q1.trans_le (min_le_left _ _)) q7 v v' a1 b1 a2 b2 a4 b4 (ne hK a3 h0)
    (ne hK' b3 h0')
  refine ⟨α, fun θ => ?_⟩
  rw [← b3, ← a3, e, jh, jh, sh_coe]

/-- **The bodies with the chord measure of the disc, slightly above a root.** They are the disc and
the bodies of one rotation orbit, none of which is similar to the disc. -/
theorem classification_above {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ε > 0, ∀ q, q₀ < q → q < q₀ + ε →
      ∃ K : ℝ → Set Plane, (∀ α θ, supp (K α) θ = supp (K 0) (θ + α)) ∧
        (∀ α, ¬ Similar (K α) 𝔻) ∧ (∃ α β, K α ≠ K β) ∧
        ∀ L, (Admissible δ L ∧ SameChord q L 𝔻) ↔ (L = 𝔻 ∨ ∃ α, L = K α) := by
  obtain ⟨η, η0, X⟩ := rotation_of_noncircular hn h2 hq
  refine ⟨η / 2, by positivity, fun δ d0 hd => ?_⟩
  obtain ⟨ε, ε0, Y⟩ := exists_orbit_one_observation hn h2 hq d0
  have q7 := seven_le hn h2 hq
  refine ⟨min ε η, by positivity, fun q h1 h2 => ?_⟩
  obtain ⟨K, k1, k2, k3⟩ := Y q h1 (h2.trans_le (by gcongr; exact min_le_left _ _))
  have kn : ∀ α, K α ≠ 𝔻 := fun α e => (k1 α).2.2 (by rw [e]; exact Similar.refl _)
  refine ⟨K, k2, fun α => (k1 α).2.2, ?_, fun L => ⟨fun l => ?_, ?_⟩⟩
  · obtain ⟨α, β, h, -⟩ := k3 (fun _ => 0) continuous_const
    exact ⟨α, β, h⟩
  · by_cases h : L = 𝔻
    · exact Or.inl h
    · obtain ⟨α, e⟩ := X q (q7.trans h1.le)
        (by rw [abs_of_pos (by linarith)]; linarith [min_le_right ε η]) δ (by linarith)
        (K 0) L (k1 0).1 l.1 (k1 0).2.1 l.2 (kn 0) h
      exact Or.inr ⟨α, l.1.body.eq_of_supp (k1 α).1.body fun θ => (e θ).trans (k2 α θ).symm⟩
  · rintro (rfl | ⟨α, rfl⟩)
    · exact ⟨admissible_disc d0.le, fun _ _ => rfl⟩
    · exact ⟨(k1 α).1, (k1 α).2.1⟩

end FixedWidths
