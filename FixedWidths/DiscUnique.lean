module

public import FixedWidths.DiscSym
public import FixedWidths.DiscReduce

@[expose] public section

/-!
# The disc is alone below a root

At a resonant exponent and slightly below, the unit disc is the only body near the disc with its
chord measure.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

local notation "𝔻" => Metric.closedBall (0 : Plane) 1

/-- The reduced equation with a uniform gap between the coefficients, near a root. -/
theorem near_root {n h : ℕ} (hn : Even n) (h2 : 2 ≤ n) (hnh : n = 2 * h) (hh : 1 ≤ h) {q₀ : ℝ}
    (hq : IsResonant n q₀) : ∃ C z, 1 ≤ C ∧ 0 < z ∧ 4 * z ≤ 1 ∧ ∃ ε > 0, ∀ r : ℝ,
      |2 * r + 3 - q₀| < ε → 7 ≤ 2 * r + 3 → ∃ (H : Reg (n:ℝ) r) (hr : NearRes (2 * h) (2 * r + 3)),
        Red C z (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) (p1 h) (a3c n r) (b3c n r) ∧
          1 / 20 < b3c n r - a3c n r := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast h2
  have n0 : (0:ℝ) < n := by linarith
  have q7 := seven_le hn h2 hq
  have qu := resonant_le hn hq
  have hD : Phi q₀ (2 * n) ≠ 0 := by
    have := Phi_strictAnti (q := q₀) (by linarith) n (n := h) (by omega)
    rw [← hnh, ← two_mul, hq.2] at this
    exact this.ne
  obtain ⟨r₀, rfl⟩ : ∃ r, q₀ = 2 * r + 3 := ⟨(q₀ - 3) / 2, by ring⟩
  have H₀ := reg_of_resonant hn h2 hq
  have hk := (kappa_bounds hn h2 hq).2
  have c0 : 1 / 10 ≤ b3c n r₀ - a3c n r₀ := by
    have := coef_at_root hn h2 hq hD
    have e : 4 / (n:ℝ) ^ 6 * kappa (2 * r₀ + 3) n ≤ 4 / (n:ℝ) ^ 6 * (-(1 / 40) * ((n:ℝ) ^ 2) ^ 3) := by
      gcongr
    have e' : 4 / (n:ℝ) ^ 6 * (-(1 / 40) * ((n:ℝ) ^ 2) ^ 3) = -(1 / 10) := by
      field_simp; norm_num
    linarith
  obtain ⟨C, z, hC, z0, z1, HR⟩ := exists_red hnh hh
  have E1 : ∀ᶠ r in 𝓝 r₀, 1 / 20 < b3c n r - a3c n r :=
    (continuousOn_coef r₀ H₀.r2 hD).eventually (lt_mem_nhds (by linarith))
  have E2 : ∀ᶠ r in 𝓝 r₀, |Phi (2 * r + 3) n| < 1 / 4 := by
    have : ContinuousAt (fun r => |Phi (2 * r + 3) n|) r₀ :=
      (ContinuousAt.comp (f := fun r : ℝ => 2 * r + 3) (g := fun q => Phi q n)
        ((continuousOn_Phi _).continuousAt (Ioi_mem_nhds (by linarith))) (by fun_prop)).abs
    refine this.eventually (gt_mem_nhds ?_)
    change |Phi (2 * r₀ + 3) n| < _
    rw [hq.2]; norm_num
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (E1.and E2)
  refine ⟨C, z, hC, z0, z1, min 1 ε, by positivity, fun r hr1 hr2 => ?_⟩
  have m1 := hr1.trans_le (min_le_left 1 ε)
  have m2 := hr1.trans_le (min_le_right 1 ε)
  rw [show 2 * r + 3 - (2 * r₀ + 3) = 2 * (r - r₀) by ring, abs_mul, abs_two] at m1 m2
  obtain ⟨g1, g2⟩ := hε (y := r) (by rw [Real.dist_eq]; linarith [abs_nonneg (r - r₀)])
  have m3 := abs_lt.1 (show |r - r₀| < 1 / 2 by linarith)
  have lo : (n:ℝ) ^ 2 / 2 ≤ r := by
    rcases h2.eq_or_lt with h | h
    · rw [← h]; push_cast; linarith
    · have h4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := hn.two_dvd; omega
      have h4' : (4:ℝ) ≤ n := by exact_mod_cast h4
      have := resonant_ge hn h2 hq
      nlinarith
  have H : Reg (n:ℝ) r := ⟨n2, lo, by nlinarith⟩
  have hr : NearRes (2 * h) (2 * r + 3) := by
    rw [← hnh]
    exact ⟨hr2, by linarith, g2.le.trans (by linarith)⟩
  exact ⟨H, hr, HR r H hr, g1⟩

/-- Below the root the multiplier is not positive. -/
lemma Phi_nonpos_of_le {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ q : ℝ} (hq : IsResonant n q₀)
    (h7 : 7 ≤ q) (h1 : q₀ - 1 ≤ q) (h : q ≤ q₀) : Phi q n ≤ 0 := by
  have qn : 2 * (n:ℝ) + 1 ≤ q := by
    rcases h2.eq_or_lt with h | h
    · rw [← h]; push_cast; linarith
    · have h4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := hn.two_dvd; omega
      have h4' : (4:ℝ) ≤ n := by exact_mod_cast h4
      have := resonant_ge hn h2 hq
      nlinarith
  have := Phi_slope hn (by linarith) qn h
  rw [hq.2] at this
  linarith

/-- The amplitude of a solution determines the sign of the multiplier. -/
lemma Red.p_pos {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {C z : ℝ} {φ : V} {L : Y →L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] Y} {S : ℝ → V → V → Y} {p : Y →L[ℝ] ℝ} {a b : ℝ} (R : Red C z φ L B S p a b)
    (hab : 1 / 20 < b - a) {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 5400 * C ^ 6 * ζ ≤ 1) {e : Y}
    (he : ‖e‖ ≤ 8 * C) (hG : Red.GR φ L B S ζ e = e) : 0 < p e := by
  have hC := R.hC
  have c1 : C ^ 2 ≤ C ^ 6 := by gcongr; norm_num
  have a1 := (abs_le.1 (R.p_sol h0 hz (by nlinarith) he hG)).1
  have a2 : ζ * (1 / 20) < ζ * (b - a) := by gcongr
  have a3 : 135 * C ^ 6 * ζ ^ 2 ≤ ζ / 40 := by nlinarith
  linarith

lemma sh_eq_zero {α : ℝ} {v : JS} (h : sh α v = 0) : v = 0 := by
  ext x : 1
  have := congrArg (fun w : JS => w (x - (α : Circ))) h
  simp only [sh_apply, sub_add_cancel] at this
  exact this

/-- **No small field below the root.** -/
theorem jet_zero_of_le {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ η > 0, ∀ r : ℝ, |2 * r + 3 - q₀| < η → 7 ≤ 2 * r + 3 → 2 * r + 3 ≤ q₀ → ∀ v : JS,
      IsJet (n:ℝ) v → ‖v‖ ≤ η → (∀ x : ℝ, opF n r v x = opF n r 0 x) → v = 0 := by
  obtain ⟨h, hnh⟩ := hn.two_dvd
  have hh : 1 ≤ h := by omega
  obtain ⟨C, z, hC, z0, z1, ε, ε0, X⟩ := near_root hn h2 hnh hh hq
  have C0 : 0 < C := by linarith
  refine ⟨min (min 1 ε) (min z (1 / (5400 * C ^ 6))), by positivity, fun r r1 r2 r3 v jv nv hF => ?_⟩
  have m1 := r1.trans_le ((min_le_left _ _).trans (min_le_left 1 ε))
  obtain ⟨H, hr, R, hab⟩ := X r (r1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) r2
  obtain ⟨α, a1, a2⟩ := exists_rot hh v
  by_contra v0
  have v0' : sh α v ≠ 0 := fun h => v0 (sh_eq_zero h)
  have nv' := (norm_sh_le α v).trans nv
  have b1 : ‖sh α v‖ ≤ z := nv'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b2 : 5400 * C ^ 6 * ‖sh α v‖ ≤ 1 := by
    have := nv'.trans ((min_le_right _ _).trans (min_le_right z _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have c1 : C ^ 2 ≤ C ^ 6 := by gcongr; norm_num
  obtain ⟨ζ, e, e0, e1, e2, e3, e4, -⟩ := exists_sol_of_jet H hnh hh hr R (isJet_sh jv α) v0'
    (by linarith) b1 (by nlinarith [norm_nonneg (sh α v)])
    (fun x => by rw [opF_sh, hF]; exact opF_zero H _ _) a1 a2
  have p0 := R.p_pos hab e0 (e1.trans b1) (le_trans (by gcongr) b2) e2 e3
  have q1 := Phi_nonpos_of_le hn h2 hq r2 (by linarith [(abs_lt.1 m1).1]) r3
  have q2 : Phi (2 * r + 3) n / (n:ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg q1 (by positivity)
  have := mul_pos e0 p0
  linarith

/-- The jet fields of the bodies near the disc with the chord measure of the disc. -/
theorem exists_jet_of_admissible {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {τ : ℝ} (hτ : 0 < τ) : ∃ η > 0, ∀ r δ : ℝ, |2 * r + 3 - q₀| < η → 7 ≤ 2 * r + 3 → δ < η →
      ∀ K, Admissible δ K → SameChord (2 * r + 3) K 𝔻 → ∃ v : JS, IsJet (n:ℝ) v ∧ ‖v‖ ≤ τ ∧
        (∀ θ : ℝ, jh n v θ = supp K θ) ∧ ∀ x : ℝ, opF n r v x = opF n r 0 x := by
  obtain ⟨h, hnh⟩ := hn.two_dvd
  have hh : 1 ≤ h := by omega
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast h2
  have n0 : (0:ℝ) < n := by linarith
  have q7 := seven_le hn h2 hq
  obtain ⟨C, z, -, -, -, ε, ε0, X⟩ := near_root hn h2 hnh hh hq
  obtain ⟨κ, k0, Y⟩ := exists_symm
  set ε₁ := min τ (1 / 4) / (n:ℝ) ^ 2 with hε₁
  have e0 : 0 < ε₁ := by positivity
  have e1 : (n:ℝ) ^ 2 * ε₁ = min τ (1 / 4) := by rw [hε₁]; field_simp
  obtain ⟨η, η0, Z⟩ := exists_jet_close (q₀ := q₀) (by linarith) e0
  refine ⟨min (min 1 ε) (min η (κ / ((2 * (q₀ + 1)) * (2 * (q₀ + 1))))), by positivity,
    fun r δ r1 r2 d1 K hK hS => ?_⟩
  have m1 := r1.trans_le ((min_le_left _ _).trans (min_le_left 1 ε))
  obtain ⟨H, -⟩ := X r (r1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) r2
  obtain ⟨c₀, c0, c1, c2⟩ := density_disc H
  obtain ⟨h1, h2', S, s1, s2⟩ := Z (2 * r + 3) c₀ δ (r1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (d1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) c1 K hK hS
  set δ' := max δ (min η (κ / ((2 * (q₀ + 1)) * (2 * (q₀ + 1))))) with hδ'
  have d2 : δ' ≤ κ / ((2 * (q₀ + 1)) * (2 * (q₀ + 1))) :=
    max_le (d1.le.trans ((min_le_right _ _).trans (min_le_right _ _))) (min_le_right _ _)
  have d3 : 0 < δ' := lt_max_of_lt_right (by positivity)
  have per := Y (2 * r + 3) δ' c₀ r2 d3 (by
    rw [le_div_iff₀ (by positivity)] at d2
    have := (abs_lt.1 m1).2
    have t : 2 * (2 * r + 3) ≤ 2 * (q₀ + 1) := by linarith
    have t0 : 0 ≤ 2 * (2 * r + 3) := by linarith
    calc _ ≤ (2 * (q₀ + 1)) * (2 * (q₀ + 1)) * δ' :=
          mul_le_mul_of_nonneg_right (mul_le_mul t t t0 (t0.trans t)) d3.le
      _ ≤ κ := by linarith) K ⟨hK.body, hK.centered, hK.deviation_le.trans (le_max_left _ _)⟩ h1 h2' S s1
  obtain ⟨v, a1, a2, a3, a4⟩ := exists_jet_of_body H hK.body S per (by rw [e1]; exact min_le_right _ _) s2 s1
  refine ⟨v, a1, a2.trans (by rw [e1]; exact min_le_left _ _), a3, fun x => ?_⟩
  have hr0 := H.r0
  have := (a4 x).trans (c2 x).symm
  exact mul_left_cancel₀ (by positivity) this

/-- **The disc is alone at a root and slightly below it**: no other body near the disc has its chord measure. -/
theorem eq_disc_of_le {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ η > 0, ∀ q, 7 ≤ q → q₀ - η < q → q ≤ q₀ → ∀ δ < η, ∀ K, Admissible δ K → SameChord q K 𝔻 →
      K = 𝔻 := by
  obtain ⟨τ, τ0, X⟩ := jet_zero_of_le hn h2 hq
  obtain ⟨η, η0, Y⟩ := exists_jet_of_admissible hn h2 hq τ0
  refine ⟨min τ η, by positivity, fun q q7 q1 q2 δ hδ K hK hS => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  have a : |2 * r + 3 - q₀| < min τ η := by
    rw [abs_lt]; exact ⟨by linarith, by linarith [show 0 < min τ η by positivity]⟩
  obtain ⟨v, a1, a2, a3, a4⟩ := Y r δ (a.trans_le (min_le_right _ _)) q7
    (hδ.trans_le (min_le_right _ _)) K hK hS
  have := X r (a.trans_le (min_le_left _ _)) q7 q2 v a1 a2 a4
  subst this
  refine hK.body.eq_of_supp isBody_disc fun θ => ?_
  rw [← a3, supp_disc]; simp [jh]

end FixedWidths
