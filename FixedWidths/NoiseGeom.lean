module
public import FixedWidths.Zonotope
public import FixedWidths.ErrMeasure

/-!
# The noisy pair attached to two bodies

If the chord measures of two nearly circular bodies differ by at most `ε` times the total mass on every Borel set,
the scaled support functions form an `NPair` with `E = 16 π ε`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
open Jet

lemma F_conv_smul {p s : ℝ} (hs : 0 < s) (φ : Jet) (g : ℝ → ℝ) (hg : Continuous g) (hg' : Continuous fun t => s * g t) (θ : ℝ) :
    F p (conv (fun t => s * g t) hg' φ) θ = s * s ^ (2 * p) * s ^ 2 * F p (conv g hg φ) θ := by
  refine F_scale _ _ θ hs (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · show ∫ x in (0:ℝ)..2 * π, s * g x * _ = s * ∫ x in (0:ℝ)..2 * π, g x * _
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  · show ∫ x in (0:ℝ)..2 * π, s * g x * _ = s * ∫ x in (0:ℝ)..2 * π, g x * _
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  · show ∫ x in (0:ℝ)..2 * π, s * g x * _ = s * ∫ x in (0:ℝ)..2 * π, g x * _
    simp only [mul_assoc, intervalIntegral.integral_const_mul]

lemma integral_rho (u : Jet) : ∫ t in (0:ℝ)..2 * π, u.rho t = ∫ t in (0:ℝ)..2 * π, u.f0 t := by
  have h2 : Continuous u.f2 := u.c2
  have h0 : Continuous u.f0 := by fun_prop
  have h := integral_deriv_per (G := u.f1) (G' := u.f2) u.d2 h2 (by simpa using u.per1 0)
  simp only [rho]
  rw [intervalIntegral.integral_add (h0.intervalIntegrable _ _) (h2.intervalIntegrable _ _), h, add_zero]

/-- The total mass of the chord measure of a nearly circular body. -/
theorem chord_mass_le {q r e R : ℝ} {K : Set Plane} (hK : IsBody K) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e < 1) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R (supp K)) :
    r⁻¹ * r⁻¹ ^ (q - 3) * r⁻¹ ^ 2 * chordMeasure q K univ ≤ 8 * (q * (q - 1)) * (Zk ((q - 3) / 2) / (q - 1)) := by
  obtain ⟨R', cc, nn, ν, Y⟩ := exists_pair hK hK r0 e0 e1 q7 he gK gK (fun _ _ => rfl)
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  have b1 := between_wulff gK.cpos gK.lo gK.hi
  have t := tendsto_F gK hp hq Y.νl Y.ν0 Y.k (ψ := fun _ => 1) continuous_const (M := 1) (by simp)
  rw [wulff_supp hK] at b1 t
  haveI := b1.isFiniteMeasure_chordMeasure 1 (show 3 ≤ q by linarith)
  have hm : cH q * ∫ _, (1:ℝ) ∂Planar.chordMeasure 1 q K = chordMeasure q K univ := by
    rw [chord_eq b1 (by linarith) MeasurableSet.univ]; simp
  rw [hm] at t
  have hS : 0 < r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 := by positivity
  rw [show q - 3 = 2 * p by rw [hpdef]; ring]
  have hZ := Zk_pos (p := p) (by linarith)
  refine le_of_tendsto (t.const_mul (r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2)) (Eventually.of_forall fun n => ?_)
  have cF : ∀ u : Jet, Continuous fun θ => F p u θ := fun u => cont_F hp u continuous_id
  have hc : Zk p / (q - 1) = Zk p / (2 * p + 2) := by rw [hq]; ring_nf
  have c0 : 0 < Zk p / (2 * p + 2) := by positivity
  have hF : ∀ θ, F p (Y.H1 n) θ ≤ 2 * (Zk p / (2 * p + 2)) * (Y.H1 n).rho θ := fun θ => by
    have h := (abs_le.1 (Y.size_init.W_near Y n θ)).2
    have h2 : W p (Y.H1 n) θ ≤ 2 * Zk p := by
      have := mul_le_mul_of_nonneg_right hW hZ.le
      linarith
    rw [F]
    refine mul_le_mul_of_nonneg_right ?_ ((Y.n1 n).nn θ)
    rw [show 2 * (Zk p / (2 * p + 2)) = 2 * Zk p / (2 * p + 2) from (mul_div_assoc _ _ _).symm]
    exact div_le_div_of_nonneg_right h2 (by linarith)
  have i1 : ∫ θ in (0:ℝ)..2 * π, F p (Y.H1 n) θ ≤ 2 * (Zk p / (2 * p + 2)) * (4 * π) := by
    calc _ ≤ ∫ θ in (0:ℝ)..2 * π, 2 * (Zk p / (2 * p + 2)) * (Y.H1 n).rho θ :=
          intervalIntegral.integral_mono_on two_pi_pos.le ((cF _).intervalIntegrable _ _)
            ((continuous_const.mul (Y.H1 n).cont_rho).intervalIntegrable _ _) fun θ _ => hF θ
      _ = 2 * (Zk p / (2 * p + 2)) * ∫ θ in (0:ℝ)..2 * π, (Y.H1 n).f0 θ := by
          rw [intervalIntegral.integral_const_mul, integral_rho]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h0 : Continuous (Y.H1 n).f0 := by fun_prop
          calc _ ≤ ∫ θ in (0:ℝ)..2 * π, (2:ℝ) :=
                intervalIntegral.integral_mono_on two_pi_pos.le (h0.intervalIntegrable _ _)
                  (continuous_const.intervalIntegrable _ _) fun θ _ => by linarith [(Y.n1 n).hi θ]
            _ = _ := by rw [intervalIntegral.integral_const]; simp; ring
  have e2 : ∀ θ, F p (Y.H1 n) θ = r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 * F p (conv (supp K) gK.cont (trig (cc n) (nn n) 0)) θ := fun θ =>
    F_conv_smul (inv_pos.2 r0) _ _ gK.cont _ θ
  simp only [e2] at i1
  rw [intervalIntegral.integral_const_mul] at i1
  simp only [one_mul]
  have hqq : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  have := mul_le_mul_of_nonneg_left i1 hqq.le
  rw [hc]
  calc _ = q * (q - 1) / π * (r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 *
        ∫ θ in (0:ℝ)..2 * π, F p (conv (supp K) gK.cont (trig (cc n) (nn n) 0)) θ) := by ring
    _ ≤ _ := this
    _ = _ := by field_simp; ring

/-- The noisy analytic pair. -/
theorem exists_npair {q r e ε R1 R2 : ℝ} {K L : Set Plane} (hK : IsBody K) (hL : IsBody L) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e < 1) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1) (ε0 : 0 < ε)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R1 (supp K)) (gL : Good (r * (1 - e)) (r * (1 + e)) R2 (supp L))
    (hs : ∀ η, MeasurableSet η → |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K univ) :
    ∃ (R : ℝ) (X : ℝ → ℝ) (Λ : (ℝ → ℝ) → ℝ) (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (ν : ℕ → ℝ),
      NPair ((q - 3) / 2) e √q R (16 * π * ε) (fun t => r⁻¹ * supp K t) (fun t => r⁻¹ * supp L t) X Λ
        (fun n => trig (cc n) (nn n) 0) ν := by
  have hmass := chord_mass_le hK r0 e0 e1 q7 he hW gK
  set p := (q - 3) / 2 with hpdef
  have hp : 2 ≤ p := by rw [hpdef]; linarith
  have hq : q = 2 * p + 3 := by rw [hpdef]; ring
  have q3 : 3 ≤ q := by linarith
  have Q2 : √q ^ 2 = q := sq_sqrt (by linarith)
  have Q0 : 0 < √q := sqrt_pos.2 (by linarith)
  have hc : 0 < 1 - e := by linarith
  have g0 := (gK.scale r0 hc).weaken (div_le_div_of_nonneg_right (le_max_left R1 R2) r0.le)
  have g1 := (gL.scale r0 hc).weaken (div_le_div_of_nonneg_right (le_max_right R1 R2) r0.le)
  choose cc nn hnn hker using fun n : ℕ => exists_ker (ν := 1 / ((n:ℝ) + 1)) (by positivity)
  have νl : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hZ := Zk_pos (p := p) (by linarith)
  have c0 : 0 < Zk p / (2 * p + 2) := by positivity
  have hqq : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  set S := r⁻¹ * r⁻¹ ^ (2 * p) * r⁻¹ ^ 2 with hSdef
  have hS : 0 < S := by positivity
  rw [show q - 3 = 2 * p by rw [hpdef]; ring, ← hSdef, show q - 1 = 2 * p + 2 by linarith] at hmass
  have bK := between_wulff gK.cpos gK.lo gK.hi
  have bL := between_wulff gL.cpos gL.lo gL.hi
  rw [wulff_supp hK] at bK; rw [wulff_supp hL] at bL
  obtain ⟨m, fm, hm, hv⟩ := exists_err_measure bK bL q3 hs
  set a := S * (q * (q - 1) / π)⁻¹ with hadef
  have ha : 0 < a := by positivity
  have eI : ∀ (M : Set Plane) {r R : ℝ}, Planar.Between r R M → ∀ (v : ℝ → ℝ) (ψ : Plane → ℝ), (∀ θ, ψ (dir θ) = v θ) →
      ∫ u, ψ u ∂Planar.chordMeasure 1 q M = ∫ u, v (ang u) ∂Planar.chordMeasure 1 q M := fun M r R b v ψ h => by
    refine integral_congr_ae ?_
    have z' : ∀ᵐ u ∂Planar.chordMeasure 1 q M, u ∈ Metric.sphere (0:Plane) 1 := by
      rw [ae_iff]; exact chordMeasure_compl_sphere b q3
    filter_upwards [z'] with u hu
    rw [← h, dir_ang (by simpa using hu)]
  set Λ : (ℝ → ℝ) → ℝ := fun v => a * (cH q * ∫ u, v (ang u) ∂Planar.chordMeasure 1 q L -
    cH q * ∫ u, v (ang u) ∂Planar.chordMeasure 1 q K) with hΛ
  set m' : Measure ℝ := ENNReal.ofReal a • m with hm'
  haveI fm' : IsFiniteMeasure m' := Measure.smul_finite m ENNReal.ofReal_ne_top
  have mm : m'.real univ ≤ Zk p / (2 * p + 2) * (16 * π * ε) := by
    rw [hm', measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
      ← measureReal_def]
    calc _ ≤ a * (2 * (ε * chordMeasure q K univ)) := by gcongr
      _ = 2 * ε * (q * (q - 1) / π)⁻¹ * (S * chordMeasure q K univ) := by rw [hadef]; ring
      _ ≤ 2 * ε * (q * (q - 1) / π)⁻¹ * (8 * (q * (2 * p + 2)) * (Zk p / (2 * p + 2))) := by gcongr
      _ = _ := by
          have : q - 1 = 2 * p + 2 := by linarith
          rw [this]
          have h1 : q ≠ 0 := by linarith
          have h2 : 2 * p + 2 ≠ 0 := by linarith
          field_simp; ring
  have hΛm : ∀ v, Continuous v → Function.Periodic v (2 * π) → |Λ v| ≤ ∫ t, |v t| ∂m' := fun v cv pv => by
    obtain ⟨ψ, hψ, hM, e⟩ := exists_plane_ext cv pv
    have := hv v ψ hψ hM e
    rw [eI K bK v ψ e, eI L bL v ψ e, abs_sub_comm] at this
    rw [hΛ, hm', integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    simp only []
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left this ha.le
  have Q1 : 1 ≤ √q := by nlinarith
  obtain ⟨X, Xc, Xp, X0, X1, XL, Xcx, Xd⟩ := exists_zonotope m' c0 Q1 (by positivity : 0 < 16 * π * ε) mm
  refine ⟨max R1 R2 / r, X, Λ, cc, nn, fun n : ℕ => 1 / ((n:ℝ) + 1),
    { g0 := g0
      g1 := g1
      e0 := e0
      hQ := Q1
      hQ7 := by rw [Q2]; exact q7
      he := by rw [div_pow, one_pow, le_div_iff₀ (by positivity), Q2]; exact he
      hp := by rw [Q2]; exact hq
      ν0 := fun n => by positivity
      νl := νl
      k := hker
      weak := fun v hv hvp => ?_
      E0 := by positivity
      Xc := Xc
      Xp := Xp
      X0 := X0
      X1 := X1
      XL := XL
      Xcx := Xcx
      sup := fun v hv hvp B hB => ?_
      dom := fun n y => ?_ }⟩
  · obtain ⟨ψ, hψ, ⟨M, hM⟩, e⟩ := exists_plane_ext hv hvp
    have t1 := tendsto_F gK hp hq νl (fun n => by positivity) hker hψ hM
    have t2 := tendsto_F gL hp hq νl (fun n => by positivity) hker hψ hM
    rw [wulff_supp hK, eI K bK v ψ e] at t1
    rw [wulff_supp hL, eI L bL v ψ e] at t2
    refine ((t2.sub t1).const_mul a).congr fun n => ?_
    simp only [e, F_conv_smul (inv_pos.2 r0) _ _ gK.cont, F_conv_smul (inv_pos.2 r0) _ _ gL.cont]
    rw [← hSdef]
    have hh : ∀ G : ℝ → ℝ, ∫ θ in (0:ℝ)..2 * π, v θ * (S * G θ) = S * ∫ θ in (0:ℝ)..2 * π, v θ * G θ := fun G => by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    rw [hh, hh, hadef, ← mul_sub, ← mul_sub, mul_assoc S, inv_mul_cancel_left₀ hqq.ne']
  · refine (hΛm v hv hvp).trans ?_
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have := norm_integral_le_of_norm_le_const (μ := m') (f := fun t => |v t|) (C := B)
      (Eventually.of_forall fun t => by rw [norm_eq_abs, abs_abs]; exact hB t)
    rw [norm_eq_abs] at this
    refine (le_abs_self _).trans (this.trans ?_)
    calc _ ≤ B * (Zk p / (2 * p + 2) * (16 * π * ε)) := by gcongr
      _ = _ := by ring
  · set ψ := (trig (cc n) (nn n) 0).refl y with hψ
    have nn' : ∀ t, 0 ≤ (trig (cc n) (nn n) 0).f0 t := (hker n).nn
    refine (hΛm ψ.f0 (by fun_prop) ψ.per).trans ?_
    have : ∀ t, |ψ.f0 t| = ψ.f0 t := fun t => abs_of_nonneg (nn' _)
    simp only [this]
    exact Xd _ nn' y

end FixedWidths
