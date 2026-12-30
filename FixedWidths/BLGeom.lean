module
public import FixedWidths.Defs
public import FixedWidths.BLIter
public import FixedWidths.NoiseGeom

/-!
# The pair attached to two bodies with close chord measures in the bounded-Lipschitz sense
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal

namespace FixedWidths
open Jet

lemma norm_dir_sub (a b : ℝ) : ‖dir a - dir b‖ = 2 * |sin ((a - b) / 2)| := by
  have h : ‖dir a - dir b‖ ^ 2 = (2 * |sin ((a - b) / 2)|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, sq_abs, sin_sq_eq_half_sub,
      show 2 * ((a - b) / 2) = a - b by ring, cos_sub]
    simp only [dir, PiLp.sub_apply, norm_eq_abs, sq_abs]
    simp
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- A periodic function with derivative at most `B'` is Lipschitz with respect to the chordal distance. -/
lemma jet_chord_lip (v : Jet) {B' : ℝ} (h : ∀ t, |v.f1 t| ≤ B') (a b : ℝ) :
    |v.f0 a - v.f0 b| ≤ π / 2 * B' * ‖dir a - dir b‖ := by
  have B0 : 0 ≤ B' := (abs_nonneg _).trans (h 0)
  set n := round ((a - b) / (2 * π)) with hn
  set d := a - b - n * (2 * π) with hd
  have pp := pi_pos
  have h1 : |d| ≤ π := by
    have := abs_sub_round ((a - b) / (2 * π))
    rw [← hn] at this
    have e : d = ((a - b) / (2 * π) - n) * (2 * π) := by rw [hd]; field_simp
    rw [e, abs_mul, abs_of_pos two_pi_pos]
    nlinarith
  have e1 : v.f0 a = v.f0 (b + d) := by
    rw [show b + d = a - n * (2 * π) by rw [hd]; ring]
    exact (Function.Periodic.sub_int_mul_eq v.per n).symm
  have e2 : ‖dir a - dir b‖ = 2 * |sin (d / 2)| := by
    have : dir a = dir (b + d) := by
      rw [show b + d = a - n * (2 * π) by rw [hd]; ring]
      simp only [dir, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
    rw [this, norm_dir_sub]; congr 3; ring
  have m : |v.f0 (b + d) - v.f0 b| ≤ B' * |b + d - b| := by
    simpa only [norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := v.f0) (f' := v.f1) (C := B')
      (fun x _ => (v.d1 x).hasDerivWithinAt) (fun x _ => by simpa using h x) (mem_univ b) (mem_univ (b + d))
  have s := mul_abs_le_abs_sin (x := d / 2) (by rw [abs_div, abs_two]; linarith)
  rw [e1, e2]
  refine m.trans ?_
  rw [add_sub_cancel_left]
  rw [abs_div, abs_two] at s
  have s' : |d| ≤ π * |sin (d / 2)| := by
    have := mul_le_mul_of_nonneg_left s pp.le
    rwa [show π * (2 / π * (|d| / 2)) = |d| by field_simp] at this
  calc _ ≤ B' * (π * |sin (d / 2)|) := by gcongr
    _ = _ := by ring

lemma ang_dir_f0 (v : ℝ → ℝ) (hv : Function.Periodic v (2 * π)) (θ : ℝ) : v (ang (dir θ)) = v θ := by
  have h : dir (ang (dir θ)) = dir θ := dir_ang (by
    have := norm_dir_sub θ (θ + π)
    have e : dir θ - dir (θ + π) = (2:ℝ) • dir θ := by
      ext i; fin_cases i <;> simp [dir, cos_add_pi, sin_add_pi] <;> ring
    rw [e, norm_smul, show (θ - (θ + π)) / 2 = -(π / 2) by ring, sin_neg, sin_pi_div_two] at this
    simpa using this)
  have hc : cos (ang (dir θ)) = cos θ := by simpa [dir] using congrFun (congrArg (WithLp.ofLp) h) 0
  have hs : sin (ang (dir θ)) = sin θ := by simpa [dir] using congrFun (congrArg (WithLp.ofLp) h) 1
  have : (ang (dir θ) : Real.Angle) = θ := Real.Angle.cos_sin_inj hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
  rw [show ang (dir θ) = θ + k * (2 * π) by linarith]
  exact hv.int_mul k θ

/-- Extension to a bounded Lipschitz function on the plane. -/
lemma jet_extend (v : Jet) {B B' : ℝ} (h0 : ∀ t, |v.f0 t| ≤ B) (h : ∀ t, |v.f1 t| ≤ B') :
    ∃ (ψ : Plane → ℝ), (∀ u, |ψ u| ≤ B) ∧ LipschitzWith (π / 2 * B').toNNReal ψ ∧ ∀ θ, ψ (dir θ) = v.f0 θ := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h0 0)
  have B0' : 0 ≤ B' := (abs_nonneg _).trans (h 0)
  have L : LipschitzOnWith (π / 2 * B').toNNReal (fun u => v.f0 (ang u)) (Metric.sphere (0:Plane) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (by have := pi_pos; positivity), Real.dist_eq, dist_eq_norm]
    have := jet_chord_lip v h (ang x) (ang y)
    rwa [dir_ang (by simpa using hx), dir_ang (by simpa using hy)] at this
  obtain ⟨g, hg, hgv⟩ := L.extend_real
  refine ⟨fun u => max (-B) (min B (g u)), fun u => ?_, (hg.const_min B).const_max (-B), fun θ => ?_⟩
  · rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hd : ‖dir θ‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [dir]
    have e : g (dir θ) = v.f0 θ := by
      rw [← hgv (show dir θ ∈ Metric.sphere (0:Plane) 1 by simpa using hd)]
      exact ang_dir_f0 v.f0 v.per θ
    have := abs_le.1 (h0 θ)
    simp only [e]
    rw [min_eq_right this.2, max_eq_right this.1]

/-- The chord measure of a body between two balls is a Borel measure. -/
lemma isChordMeas_of_between {q r R : ℝ} {K : Set Plane} (B : Planar.Between r R K) (hq : 3 ≤ q) :
    IsChordMeas q K (ENNReal.ofReal (cH q) • Planar.chordMeasure 1 q K) where
  finite := by
    haveI := B.isFiniteMeasure_chordMeasure 1 hq
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  real_eq η hη := by
    rw [chord_eq B hq hη, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (cH_pos hq).le, ← measureReal_def]

lemma IsChordMeas.unique {q : ℝ} {K : Set Plane} {μ ν : Measure Plane} (h : IsChordMeas q K μ) (h' : IsChordMeas q K ν) :
    μ = ν := by
  haveI := h.finite; haveI := h'.finite
  refine Measure.ext fun s hs => ?_
  have := (h.real_eq s hs).trans (h'.real_eq s hs).symm
  rw [measureReal_def, measureReal_def] at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- The analytic pair. -/
theorem exists_bpair {q r e ε R1 R2 : ℝ} {K L : Set Plane} {μ ν' : Measure Plane} (hK : IsBody K) (hL : IsBody L) (r0 : 0 < r) (e0 : 0 < e)
    (e1 : e < 1) (q7 : 7 ≤ q) (he : e * q ≤ 1) (hW : 14 * Pair.cK * (√e * √q) ≤ 1) (ε0 : 0 ≤ ε)
    (gK : Good (r * (1 - e)) (r * (1 + e)) R1 (supp K)) (gL : Good (r * (1 - e)) (r * (1 + e)) R2 (supp L))
    (hμ : IsChordMeas q K μ) (hν : IsChordMeas q L ν') (hs : BLClose μ ν' (ε * chordMeasure q K univ)) :
    ∃ (R : ℝ) (Λ : (ℝ → ℝ) → ℝ) (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (ν : ℕ → ℝ),
      BPair ((q - 3) / 2) e √q R (16 * π * ε) (fun t => r⁻¹ * supp K t) (fun t => r⁻¹ * supp L t) Λ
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
  have Q1 : 1 ≤ √q := by nlinarith
  refine ⟨max R1 R2 / r, Λ, cc, nn, fun n : ℕ => 1 / ((n:ℝ) + 1),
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
      bl := fun v B B' hB hB' => ?_ }⟩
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
  · obtain ⟨ψ, h1, h2, h3⟩ := jet_extend v hB hB'
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have B0' : 0 ≤ B' := (abs_nonneg _).trans (hB' 0)
    have h := hs ψ B _ h1 h2
    rw [hμ.unique (isChordMeas_of_between bK q3), hν.unique (isChordMeas_of_between bL q3), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (cH_pos q3).le, smul_eq_mul, smul_eq_mul,
      Real.coe_toNNReal _ (by have := pi_pos; positivity), eI K bK _ ψ h3, eI L bL _ ψ h3, abs_sub_comm] at h
    rw [hΛ]
    simp only []
    rw [abs_mul, abs_of_pos ha]
    have hp4 : B + π / 2 * B' ≤ 2 * (B + B') := by nlinarith [pi_lt_d2]
    have m0 : 0 ≤ S * chordMeasure q K univ := by
      rw [← (hμ.real_eq univ MeasurableSet.univ)]; positivity
    calc _ ≤ a * (ε * chordMeasure q K univ * (B + π / 2 * B')) := by gcongr
      _ = ε * (q * (q - 1) / π)⁻¹ * (B + π / 2 * B') * (S * chordMeasure q K univ) := by rw [hadef]; ring
      _ ≤ ε * (q * (q - 1) / π)⁻¹ * (2 * (B + B')) * (8 * (q * (2 * p + 2)) * (Zk p / (2 * p + 2))) := by gcongr
      _ = _ := by
          have : q - 1 = 2 * p + 2 := by linarith
          rw [this]
          have h1 : q ≠ 0 := by linarith
          have h2 : 2 * p + 2 ≠ 0 := by linarith
          field_simp; ring

end FixedWidths
