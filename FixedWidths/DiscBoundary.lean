module

public import FixedWidths.DiscOrbit

@[expose] public section

/-!
# The boundary of the class for the chord measure of the disc

The deviation of the noncircular bodies with the chord measure of the disc is determined to leading
order by the multiplier. This gives the boundary, in the exponent and the size of the class, between
the disc alone and the disc with one rotation orbit.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

local notation "𝔻" => Metric.closedBall (0 : Plane) 1

/-- The deviation of a small perturbation of the disc by one mode. -/
lemma dev_est {f : ℝ → ℝ} {n α m ρ : ℝ} (hn : n ≠ 0) (hm : 0 ≤ m) (hm1 : m ≤ 1 / 8) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hf : ∀ θ, |f θ - 1 - m * cos (n * (θ - α))| ≤ m * ρ) :
    |log ((⨆ θ, f θ) / ⨅ θ, f θ) - 2 * m| ≤ 2 * m * ρ + 6 * m ^ 2 := by
  have mρ : m * ρ ≤ m := mul_le_of_le_one_right hm hρ1
  have mρ0 : 0 ≤ m * ρ := by positivity
  set a := m + m * ρ with ha
  set b := m - m * ρ with hb
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 / 4 := by linarith
  have b0 : 0 ≤ b := by linarith
  have b1 : b ≤ 1 / 8 := by linarith
  have up : ∀ θ, f θ ≤ 1 + a := fun θ => by
    have := (abs_le.1 (hf θ)).2
    have := mul_le_mul_of_nonneg_left (cos_le_one (n * (θ - α))) hm
    linarith
  have lo : ∀ θ, 1 - a ≤ f θ := fun θ => by
    have := (abs_le.1 (hf θ)).1
    have := mul_le_mul_of_nonneg_left (neg_one_le_cos (n * (θ - α))) hm
    linarith
  have p0 : 1 + b ≤ f α := by
    have := (abs_le.1 (hf α)).1
    rw [sub_self, mul_zero, cos_zero, mul_one] at this; linarith
  have p1 : f (α + π / n) ≤ 1 - b := by
    have := (abs_le.1 (hf (α + π / n))).2
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hn, cos_pi] at this; linarith
  have M1 : (⨆ θ, f θ) ≤ 1 + a := ciSup_le up
  have M0 : 1 + b ≤ ⨆ θ, f θ := p0.trans (le_ciSup ⟨1 + a, by rintro _ ⟨θ, rfl⟩; exact up θ⟩ α)
  have I0 : 1 - a ≤ ⨅ θ, f θ := le_ciInf lo
  have I1 : (⨅ θ, f θ) ≤ 1 - b :=
    (ciInf_le ⟨1 - a, by rintro _ ⟨θ, rfl⟩; exact lo θ⟩ (α + π / n)).trans p1
  set M := ⨆ θ, f θ
  set I := ⨅ θ, f θ
  have Mp : 0 < M := by linarith
  have Ip : 0 < I := by linarith
  rw [log_div Mp.ne' Ip.ne']
  have l1 : log M ≤ a := (log_le_sub_one_of_pos Mp).trans (by linarith)
  have l2 : b - b ^ 2 ≤ log M := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + b by linarith)
    have e : b - b ^ 2 ≤ 1 - (1 + b)⁻¹ := by
      rw [show 1 - (1 + b)⁻¹ = b / (1 + b) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg b0 3]
    exact e.trans (this.trans (log_le_log (by linarith) M0))
  have l3 : log I ≤ -b := (log_le_sub_one_of_pos Ip).trans (by linarith)
  have l4 : -(a + 4 / 3 * a ^ 2) ≤ log I := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 - a by linarith)
    have e : -(a + 4 / 3 * a ^ 2) ≤ 1 - (1 - a)⁻¹ := by
      rw [show 1 - (1 - a)⁻¹ = -a / (1 - a) by
        have : 1 - a ≠ 0 := by linarith
        field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg a0 2, mul_nonneg (pow_nonneg a0 2) (show 0 ≤ 1 / 4 - a by linarith)]
    exact e.trans (this.trans (log_le_log (by linarith) I0))
  have a2 : a ^ 2 ≤ (2 * m) ^ 2 := by gcongr; linarith
  have b2 : b ^ 2 ≤ m ^ 2 := by gcongr; linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg m]

/-- From amplitudes to deviations. -/
lemma amp_to_dev {ζ x y β β₀ E A ε : ℝ} (z0 : 0 < ζ) (z1 : ζ ≤ 1) (hx : |x - ζ| ≤ A * ζ ^ 2)
    (hA : 0 ≤ A) (hy : |y - ζ ^ 2 * β| ≤ E * ζ ^ 3) (hβ : |β - β₀| ≤ ε)
    (hs : A * ζ ≤ 1 / 2) (hE : E * ζ ≤ ε) (hB : |β₀| * (3 * A) * ζ ≤ ε) :
    0 < x ∧ |y - x ^ 2 * β₀| ≤ 12 * ε * x ^ 2 := by
  have hx1 : |x - ζ| ≤ ζ / 2 := hx.trans (by nlinarith)
  obtain ⟨h1, h2⟩ := abs_le.1 hx1
  have x0 : 0 < x := by linarith
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hβ
  refine ⟨x0, ?_⟩
  have e : y - x ^ 2 * β₀ = (y - ζ ^ 2 * β) + ζ ^ 2 * (β - β₀) - β₀ * ((x - ζ) * (x + ζ)) := by ring
  have b1 : |ζ ^ 2 * (β - β₀)| ≤ ζ ^ 2 * ε := by
    rw [abs_mul, abs_of_pos (by positivity)]; gcongr
  have b2 : |β₀ * ((x - ζ) * (x + ζ))| ≤ ζ ^ 2 * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x + ζ)]
    calc _ ≤ |β₀| * (A * ζ ^ 2 * (3 * ζ)) := by gcongr; linarith
      _ = ζ ^ 2 * (|β₀| * (3 * A) * ζ) := by ring
      _ ≤ _ := by gcongr
  have b3 : E * ζ ^ 3 ≤ ζ ^ 2 * ε := by
    calc _ = ζ ^ 2 * (E * ζ) := by ring
      _ ≤ _ := by gcongr
  have b4 : ζ ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have : ζ ^ 2 * ε ≤ 4 * x ^ 2 * ε := by gcongr
  linarith

set_option maxHeartbeats 1600000 in
/-- **The deviation of the noncircular bodies with the chord measure of the disc.** To leading order
the multiplier is `-κ/4` times the square of the deviation. -/
theorem deviation_asymp {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ q, 7 ≤ q → |q - q₀| < η → ∀ δ < η, ∀ K, Admissible δ K →
      SameChord q K 𝔻 → K ≠ 𝔻 → 0 < Phi q n ∧ 0 < deviation K ∧
        |Phi q n - -kappa q₀ n / 4 * deviation K ^ 2| ≤ ε * deviation K ^ 2 := by
  obtain ⟨h, hnh⟩ := hn.two_dvd
  have hh : 1 ≤ h := by omega
  have hj : (n:ℝ) = 2 * h := by rw [hnh]; push_cast; ring
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast h2
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨C, z, hC, z0, z1, ε₁, ε10, X⟩ := near_root hn h2 hnh hh hq
  have C0 : 0 < C := by linarith
  have q7 := seven_le hn h2 hq
  have hD : Phi q₀ (2 * n) ≠ 0 := by
    have := Phi_strictAnti (q := q₀) (by linarith) n (n := h) (by omega)
    rw [← hnh, ← two_mul, hq.2] at this
    exact this.ne
  obtain ⟨r₀, rfl⟩ : ∃ r, q₀ = 2 * r + 3 := ⟨(q₀ - 3) / 2, by ring⟩
  have H₀ := reg_of_resonant hn h2 hq
  set β₀ := b3c n r₀ - a3c n r₀ with hβ₀
  have eβ : β₀ = 4 / (n:ℝ) ^ 6 * -kappa (2 * r₀ + 3) n := by
    have := coef_at_root hn h2 hq hD; rw [hβ₀]; linarith
  set ε' := 4 * ε / (3 * (n:ℝ) ^ 6) with hε'
  have e0 : 0 < ε' := by positivity
  have E1 : ∀ᶠ r in 𝓝 r₀, |b3c n r - a3c n r - β₀| < ε' := by
    have := (continuousOn_coef r₀ H₀.r2 hD).eventually (Metric.ball_mem_nhds _ e0)
    filter_upwards [this] with r hr
    exact hr
  obtain ⟨ε₂, ε20, Y⟩ := Metric.eventually_nhds_iff.1 E1
  set A := 4 * C ^ 2 * 2 + 6 with hA
  have A0 : 0 < A := by positivity
  set W := 1 + 12 * C ^ 2 + 5400 * C ^ 6 + 2 * A + 135 * C ^ 6 / ε' + |β₀| * (3 * A) / ε' with hW
  have W0 : 0 < W := by positivity
  set τ := min (z / 2) (1 / (8 * W)) with hτ
  have τ0 : 0 < τ := by positivity
  obtain ⟨η, η0, Z⟩ := exists_jet_of_admissible hn h2 hq τ0
  refine ⟨min (min ε₁ ε₂) η, by positivity, fun q q7' q1 δ hδ K hK hS h0 => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  obtain ⟨v, jv, nv, hv, hF⟩ := Z r δ (q1.trans_le (min_le_right _ _)) q7'
    (hδ.trans_le (min_le_right _ _)) K hK hS
  obtain ⟨H, hr, R, hab⟩ := X r (q1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) q7'
  have hβ := (Y (y := r) (by
    have := q1.trans_le ((min_le_left _ _).trans (min_le_right ε₁ ε₂))
    rw [show 2 * r + 3 - (2 * r₀ + 3) = 2 * (r - r₀) by ring, abs_mul, abs_two] at this
    rw [Real.dist_eq]; linarith [abs_nonneg (r - r₀)])).le
  have v0 : v ≠ 0 := fun e => by
    subst e
    refine h0 (hK.body.eq_of_supp isBody_disc fun θ => ?_)
    rw [← hv, supp_disc]; simp [jh]
  obtain ⟨α, a1, a2⟩ := exists_rot hh v
  have nv' := (norm_sh_le α v).trans nv
  have b1 : ‖sh α v‖ ≤ z / 2 := nv'.trans (min_le_left _ _)
  have b2 : 8 * W * ‖sh α v‖ ≤ 1 := by
    have := nv'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t1 : 0 ≤ C ^ 2 := by positivity
  have t2 : 0 ≤ C ^ 6 := by positivity
  have t3 : 0 ≤ 135 * C ^ 6 / ε' := by positivity
  have t4 : 0 ≤ |β₀| * (3 * A) / ε' := by positivity
  obtain ⟨ζ, e, z0', e1, e2, e3, e4, e5⟩ := exists_sol_of_jet H hnh hh hr R (isJet_sh jv α)
    (fun h => v0 (sh_eq_zero h)) (by linarith) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) b2)
    (fun x => by rw [opF_sh, hF]; exact opF_zero H _ _) a1 a2
  have ζz : ζ ≤ z := by linarith
  have ζW : 8 * W * ζ ≤ 1 := le_trans (by gcongr) b2
  have s : ∀ {t}, t ≤ 8 * W → t * ζ ≤ 1 := fun {t} ht =>
    le_trans (mul_le_mul_of_nonneg_right ht z0'.le) ζW
  have pp := R.p_pos hab z0' ζz (s (by linarith)) e2 e3
  have P0 : 0 < Phi (2 * r + 3) n := by
    have := mul_pos z0' pp
    rw [e4] at this
    exact (div_pos_iff_of_pos_right (by positivity)).1 this
  -- the support function
  have nLe : ‖NearRes.Lam H hh hr e‖ ≤ 8 * C ^ 2 := by
    calc _ ≤ C * (8 * C) := (R.hL e).trans (by gcongr)
      _ = _ := by ring
  set m := 2 * ζ / (n:ℝ) ^ 2 with hm
  have m0 : 0 < m := by positivity
  have n4 : (4:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
  have mζ : m ≤ ζ / 2 := by rw [hm, div_le_iff₀ (by positivity)]; nlinarith
  have ζ8 : 8 * ζ ≤ 1 := s (by linarith)
  have ρ1 : 8 * C ^ 2 * ζ ≤ 1 := s (by linarith)
  have hs : ∀ θ, |supp K θ - 1 - m * cos (n * (θ - α))| ≤ m * (8 * C ^ 2 * ζ) := fun θ => by
    have c : v (θ : Circ) = (2 * ζ) • (mode n h 0 ((θ - α : ℝ) : Circ) +
        ζ • NearRes.Lam H hh hr e ((θ - α : ℝ) : Circ)) := by
      have := congrArg (fun f : JS => f ((θ - α : ℝ) : Circ)) e5
      simp only [sh_coe, sub_add_cancel] at this
      exact this
    have c1 : (v (θ : Circ)).1 = 2 * ζ * (cos (n * (θ - α)) +
        ζ * (NearRes.Lam H hh hr e ((θ - α : ℝ) : Circ)).1) := by
      have t : 2 * (((h:ℕ):ℤ):ℝ) * (θ - α) + 0 = n * (θ - α) := by rw [hj]; push_cast; ring
      rw [c, mode_coe, t]; rfl
    have c2 : |(NearRes.Lam H hh hr e ((θ - α : ℝ) : Circ)).1| ≤ 8 * C ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact ((norm_fst_le _).trans (ContinuousMap.norm_coe_le_norm _ _)).trans nLe
    have c3 : supp K θ - 1 - m * cos (n * (θ - α)) =
        m * ζ * (NearRes.Lam H hh hr e ((θ - α : ℝ) : Circ)).1 := by
      rw [← hv, jh, c1, hm]; ring
    rw [c3, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ m * ζ * (8 * C ^ 2) := by gcongr
      _ = _ := by ring
  have dv := dev_est n0.ne' m0.le (by linarith) (by positivity) ρ1 hs
  change |deviation K - 2 * m| ≤ _ at dv
  have em : (n:ℝ) ^ 2 / 4 * (2 * m) = ζ := by rw [hm]; field_simp; norm_num
  have hx : |(n:ℝ) ^ 2 / 4 * deviation K - ζ| ≤ A * ζ ^ 2 := by
    have : (n:ℝ) ^ 2 / 4 * deviation K - ζ = (n:ℝ) ^ 2 / 4 * (deviation K - 2 * m) := by
      rw [mul_sub, em]
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (n:ℝ) ^ 2 / 4 * (2 * m * (8 * C ^ 2 * ζ) + 6 * m ^ 2) := by gcongr
      _ = ((n:ℝ) ^ 2 / 4 * (2 * m)) * (8 * C ^ 2 * ζ + 3 * m) := by ring
      _ = ζ * (8 * C ^ 2 * ζ + 3 * m) := by rw [em]
      _ ≤ ζ * (8 * C ^ 2 * ζ + 6 * ζ) :=
          mul_le_mul_of_nonneg_left (by linarith) z0'.le
      _ = _ := by rw [hA]; ring
  have hy : |Phi (2 * r + 3) n / (n:ℝ) ^ 2 - ζ ^ 2 * (b3c n r - a3c n r)| ≤ 135 * C ^ 6 * ζ ^ 3 := by
    have := R.p_sol z0' ζz (s (by linarith)) e2 e3
    rw [← e4, show ζ * p1 h e - ζ ^ 2 * (b3c n r - a3c n r) =
      ζ * (p1 h e - ζ * (b3c n r - a3c n r)) by ring, abs_mul, abs_of_pos z0']
    calc _ ≤ ζ * (135 * C ^ 6 * ζ ^ 2) := by gcongr
      _ = _ := by ring
  have u1 : 135 * C ^ 6 / ε' * ζ ≤ 1 := s (by linarith)
  have u2 : |β₀| * (3 * A) / ε' * ζ ≤ 1 := s (by linarith)
  have u3 : 2 * A * ζ ≤ 1 := s (by linarith)
  rw [div_mul_eq_mul_div, div_le_one e0] at u1 u2
  obtain ⟨f1, f2⟩ := amp_to_dev z0' (by linarith) hx A0.le hy hβ (by linarith) u1 u2
  have d0 : 0 < deviation K := (pos_iff_pos_of_mul_pos f1).1 (by positivity)
  refine ⟨P0, d0, ?_⟩
  have g1 : Phi (2 * r + 3) n - -kappa (2 * r₀ + 3) n / 4 * deviation K ^ 2 = (n:ℝ) ^ 2 *
      (Phi (2 * r + 3) n / (n:ℝ) ^ 2 - ((n:ℝ) ^ 2 / 4 * deviation K) ^ 2 * β₀) := by
    rw [eβ]; field_simp
  rw [g1, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (n:ℝ) ^ 2 * (12 * ε' * ((n:ℝ) ^ 2 / 4 * deviation K) ^ 2) := by gcongr
    _ = _ := by rw [hε']; field_simp; norm_num

/-- **The boundary of the class.** Near a root the class of size `δ` contains a noncircular body with
the chord measure of the disc if `0 < Φ ≤ (1 - ε) (-κ/4) δ²`, and only if
`0 < Φ ≤ (1 + ε) (-κ/4) δ²`. -/
theorem boundary {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {ε : ℝ} (hε : 0 < ε) : 0 < -kappa q₀ n / 4 ∧ ∃ η > 0, ∀ q, 7 ≤ q → |q - q₀| < η → ∀ δ, 0 < δ →
      δ < η →
      ((0 < Phi q n ∧ Phi q n ≤ (1 - ε) * (-kappa q₀ n / 4) * δ ^ 2) →
        ∃ K, Admissible δ K ∧ SameChord q K 𝔻 ∧ ¬ Similar K 𝔻) ∧
      ((∃ K, Admissible δ K ∧ SameChord q K 𝔻 ∧ K ≠ 𝔻) →
        0 < Phi q n ∧ Phi q n ≤ (1 + ε) * (-kappa q₀ n / 4) * δ ^ 2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk := (kappa_bounds hn h2 hq).2
  set κ := -kappa q₀ n / 4 with hκ
  have κ0 : 0 < κ := by
    have : 0 < 1 / 40 * ((n:ℝ) ^ 2) ^ 3 := by positivity
    rw [hκ]; linarith
  refine ⟨κ0, ?_⟩
  obtain ⟨η, η0, X⟩ := deviation_asymp hn h2 hq (ε := ε * κ) (by positivity)
  simp only [← hκ] at X
  obtain ⟨ε₁, ε10, Y⟩ := exists_noncircular hn h2 hq (δ := η / 2) (by positivity)
  refine ⟨min 1 (min η ε₁), by positivity, fun q q7 q1 δ d0 hδ => ⟨fun ⟨p0, p1⟩ => ?_, ?_⟩⟩
  · have q2 : q₀ < q := by
      by_contra hle
      have := Phi_nonpos_of_le hn h2 hq q7
        (by linarith [(abs_lt.1 (q1.trans_le (min_le_left _ _))).1]) (not_lt.1 hle)
      linarith
    have q3 := (abs_lt.1 (q1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
    obtain ⟨K, k1, k2, -, k3⟩ := Y q q2 (by linarith)
    obtain ⟨-, d1, d2⟩ := X q q7 (q1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (η / 2)
      (by linarith) K k1 k2 (fun e => k3 (by rw [e]; exact Similar.refl _))
    refine ⟨K, ⟨k1.body, k1.centered, ?_⟩, k2, k3⟩
    have d3 := (abs_le.1 d2).1
    have ε1 : 0 < 1 - ε := by
      by_contra hle
      have : (1 - ε) * κ * δ ^ 2 ≤ 0 := by
        rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (by positivity)
      linarith
    have d4 : (1 - ε) * κ * deviation K ^ 2 ≤ (1 - ε) * κ * δ ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ d1.le d0.le two_ne_zero).1 (le_of_mul_le_mul_left d4 (by positivity))
  · rintro ⟨K, k1, k2, k3⟩
    obtain ⟨p, d1, d2⟩ := X q q7 (q1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) δ
      (hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) K k1 k2 k3
    refine ⟨p, ?_⟩
    have d3 := (abs_le.1 d2).2
    calc _ ≤ (1 + ε) * κ * deviation K ^ 2 := by linarith
      _ ≤ _ := by gcongr; exact k1.deviation_le

end FixedWidths
