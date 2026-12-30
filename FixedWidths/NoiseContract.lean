module
public import FixedWidths.NoiseDom
public import FixedWidths.PairOf

/-!
# The contraction with errors in the widths and in the chord measure
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet
open Pair (cI cI_pos cK cK_pos kap)

namespace NPair
variable {p e Q R E : ℝ} {h0 h1 X : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : NPair p e Q R E h0 h1 X Λ φ ν)
  {M : ℝ} (Z : Y.Size M) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)

lemma fN_f0 (N : ℕ) (t : ℝ) : (Y.fN N).f0 t = (Y.H1 N).f0 t - (Y.H0 N).f0 t := by
  rw [H1_eq]; simp only [NPair.hx, lin_f0]; ring
lemma fN_f1 (N : ℕ) (t : ℝ) : (Y.fN N).f1 t = (Y.H1 N).f1 t - (Y.H0 N).f1 t := by
  rw [H1_eq]; simp only [NPair.hx, lin_f1]; ring

/-- The starting size. -/
lemma size_init : Y.Size 40 where
  gM N t := by
    have he := Y.e7
    have a := (Y.n0 N).lo t; have a' := (Y.n0 N).hi t
    have b := (Y.n0 N).lo (t + π); have b' := (Y.n0 N).hi (t + π)
    have c := (Y.n1 N).lo t; have c' := (Y.n1 N).hi t
    have d := (Y.n1 N).lo (t + π); have d' := (Y.n1 N).hi (t + π)
    rw [G, fN_f0, fN_f0, abs_le]; constructor <;> linarith
  g1M N t := by
    have hQ := Y.hQ
    have h1 : 0 < 1 / Q := by positivity
    have h2 : 1 / Q ≤ 1 := by rw [div_le_one (by linarith)]; exact hQ
    have a := abs_le.1 ((Y.n0 N).slope h1 h2 Y.he t)
    have b := abs_le.1 ((Y.n0 N).slope h1 h2 Y.he (t + π))
    have c := abs_le.1 ((Y.n1 N).slope h1 h2 Y.he t)
    have d := abs_le.1 ((Y.n1 N).slope h1 h2 Y.he (t + π))
    rw [G1, fN_f1, fN_f1, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
  rM N t := by
    have hQ := Y.hQ7
    have a := (Y.n0 N).nn t; have b := (Y.n1 N).nn t; have c := Y.X_nn N t
    rw [Y.fN_rho, Y.U_rho]
    have : |(Y.H1 N).rho t - (Y.H0 N).rho t| ≤ 1 + (Y.H0 N).rho t + (Y.H1 N).rho t + (Y.HX N).rho t := by
      rw [abs_le]; constructor <;> linarith
    nlinarith

lemma G_of_Gf {C : ℝ} (h : ∀ y, |Y.Gf y| ≤ C) (N : ℕ) (t : ℝ) : |(Y.fN N).G t| ≤ C := by
  have hf := Y.cf'
  show |(conv Y.f Y.cf' (φ N)).G t| ≤ C
  rw [conv_G _ _ _ Y.fper]
  exact (Y.k N).abs_avg_le (by fun_prop) fun s => h (t - s)

include Z hφ in
/-- The improved slope bound. -/
theorem Size.G1_small (hE : cV * E ≤ M / 4000) (hE1 : E ≤ M / 4000) {g : ℝ} (hg : ∀ N t, |(Y.fN N).G t| ≤ g * M) (N : ℕ) (t : ℝ) :
    |(Y.fN N).G1 t| ≤ (3 * g + 88 * kap e Q (g + 2 / 4000)) * (Q * M) := by
  have hQ := Y.Qp
  have hQ1 := Y.hQ
  have hM := Z.M0
  have hd : 0 < 1 / Q := by positivity
  set u := Y.fN N with hu
  have gM : 0 ≤ g * M := (abs_nonneg _).trans (hg 0 0)
  set K := kap e Q (g + 2 / 4000) * (Q ^ 2 * M) with hK
  have hr : ∀ s, |u.rho s| ≤ K * (Y.U N).rho s := Z.rho_small Y hφ hE hE1 hg N
  have hK0 : 0 ≤ K := by
    have h1 : 1 ≤ (Y.U N).rho 0 := by rw [Y.U_rho]; linarith [(Y.n0 N).nn 0, (Y.n1 N).nn 0, Y.X_nn N 0]
    have := (abs_nonneg _).trans (hr 0)
    exact nonneg_of_mul_nonneg_left this (by linarith)
  obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope u.G u.G1 (show t < t + 1 / Q by linarith)
    (by fun_prop) fun x _ => u.hasDerivAt_G x
  have b1 : |u.G1 ξ| ≤ 2 * (g * M) * Q := by
    rw [e1, add_sub_cancel_left, abs_div, abs_of_pos hd, div_div_eq_mul_div, div_one]
    refine mul_le_mul_of_nonneg_right ?_ hQ.le
    have a := abs_le.1 (hg N (t + 1 / Q)); have b := abs_le.1 (hg N t)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hm := Y.mass N
  have c1 : Continuous fun s => u.rho s + u.rho (s + π) - u.G s := by fun_prop
  have e2 : ∫ s in t..ξ, (u.rho s + u.rho (s + π) - u.G s) = u.G1 ξ - u.G1 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => u.hasDerivAt_G1 s) (c1.intervalIntegrable _ _)
  have hl : ξ - t ≤ 1 / Q := by linarith [hξ.2]
  have b2 : |u.G1 ξ - u.G1 t| ≤ K * (88 / Q) + g * M * (1 / Q) := by
    rw [← e2]
    refine (abs_int_mono (b := fun s => K * (Y.U N).rho s + K * (Y.U N).rho (s + π) + g * M) hξ.1.le c1
      (by fun_prop) fun s _ => ?_).trans ?_
    · refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hr s) (hr _))) (hg N s))
    · rw [int_add3 (by fun_prop) (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_comp_add_right (fun s => (Y.U N).rho s)]
      have m1 := hm.mass_le (a := t) (b := ξ) hξ.1.le
      have m2 := hm.mass_le (a := t + π) (b := ξ + π) (by linarith [hξ.1])
      have m3 : 4 * (ξ - t) + 40 / Q ≤ 44 / Q := by
        have : 44 / Q = 4 * (1 / Q) + 40 / Q := by ring
        linarith
      have m4 : 4 * (ξ + π - (t + π)) + 40 / Q ≤ 44 / Q := by linarith
      have k1 := mul_le_mul_of_nonneg_left (m1.trans m3) hK0
      have k2 := mul_le_mul_of_nonneg_left (m2.trans m4) hK0
      have k3 := mul_le_mul_of_nonneg_right hl gM
      have : K * (88 / Q) = K * (44 / Q) + K * (44 / Q) := by ring
      linarith
  have b3 : K * (88 / Q) = 88 * kap e Q (g + 2 / 4000) * (Q * M) := by rw [hK]; field_simp
  have b4 : g * M * (1 / Q) ≤ g * M * Q := by
    refine mul_le_mul_of_nonneg_left ?_ gM
    rw [div_le_iff₀ hQ]; nlinarith
  have := abs_le.1 b1; have := abs_le.1 b2
  rw [b3] at *
  rw [abs_le]; constructor <;> nlinarith

variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j (Q ^ 2))
variable {x0 x1 w : ℝ}
  (z0 : |Y.Gf x0| ≤ w) (z1 : |Y.Gf x1| ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
  (h : (j:ℝ) ^ 3 * e ≤ ε * |sin (j * (x1 - x0))|) (c1 : 2 * cI * ε ≤ 1 / 1000)
  (c2 : 37828 * cK * (√e * Q) ≤ 1 / 1000) (c3 : 2 * cE * cO * (e * Q ^ 3) ≤ 1 / 1000)

include Z hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- One step of the contraction, valid while the size dominates the error. -/
theorem Size.half_err (hE : cV * E ≤ M / 4000) (hE1 : E ≤ M / 4000)
    (hM' : 1000 * (3 * (w + 3 * cN * E) / |sin (j * (x1 - x0))|) ≤ M) : Y.Size (M / 2) := by
  have hM := Z.M0
  have hQ := Y.Qp
  have hg : ∀ N t, |(Y.fN N).G t| ≤ (2 * cI * ε + 1 / 1000) * M :=
    Y.G_of_Gf fun y => (Z.even_small_err Y hφ hj hj2 hr z0 z1 hε h y).trans (by linarith)
  have hk : kap e Q (2 * cI * ε + 1 / 1000 + 2 / 4000) ≤ 5 / 1000 := by unfold kap; linarith
  refine ⟨fun N t => (hg N t).trans ?_, fun N t => (Z.G1_small Y hφ hE hE1 hg N t).trans ?_,
    fun N t => (Z.rho_small Y hφ hE hE1 hg N t).trans ?_⟩
  · nlinarith
  · have : 0 ≤ Q * M := by positivity
    nlinarith
  · have h1 : 0 ≤ (Y.U N).rho t := (Y.mass N).nn t
    have h2 : 0 ≤ Q ^ 2 * M := by positivity
    refine mul_le_mul_of_nonneg_right ?_ h1
    nlinarith

/-- The constant in front of the error of the chord measure. -/
noncomputable def cT : ℝ := 3 * cN + 2 * (cV + 1)

include hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- The size of the difference is at most a constant multiple of the scaled width error. -/
theorem size_err (hw : 0 < w) : Y.Size (3000 * (w + cT * E) / |sin (j * (x1 - x0))|) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hs0 : 0 < |sin (j * (x1 - x0))| := by
    have : 0 < (j:ℝ) ^ 3 * e := by have := Y.e0; positivity
    refine lt_of_le_of_ne (abs_nonneg _) fun hh => ?_
    rw [← hh, mul_zero] at h; linarith
  set A := 3000 * (w + cT * E) / |sin (j * (x1 - x0))| with hA
  have hcn := cN_pos
  have hcv := cV_nonneg
  have hE0 := Y.E0
  have hT : 0 ≤ cT := by unfold cT; positivity
  have hA' : 1000 * (3 * (w + 3 * cN * E) / |sin (j * (x1 - x0))|) ≤ A := by
    have : 1000 * (3 * (w + 3 * cN * E) / |sin (j * (x1 - x0))|) = 3000 * (w + 3 * cN * E) / |sin (j * (x1 - x0))| := by ring
    rw [this, hA]; unfold cT; gcongr; linarith
  have A0 : 0 < A := by positivity
  have hA1 : 4000 * ((cV + 1) * E) ≤ A := by
    rw [hA, le_div_iff₀ hs0]
    refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans ?_
    have h1 := mul_nonneg hcn.le hE0; have h2 := mul_nonneg hcv hE0
    unfold cT; linarith
  have e1 : cV * E ≤ A / 4000 := by linarith
  have e2 : E ≤ A / 4000 := by have := mul_nonneg hcv hE0; linarith
  have hs : ∀ n : ℕ, Y.Size (max (40 / 2 ^ n) A) := fun n => by
    induction n with
    | zero => exact Y.size_init.mono Y (by simp)
    | succ n ih =>
      refine (ih.half_err Y hφ hj hj2 hr z0 z1 hε h c1 c2 c3 (e1.trans (by gcongr; exact le_max_right _ _))
        (e2.trans (by gcongr; exact le_max_right _ _)) (hA'.trans (le_max_right _ _))).mono Y ?_
      rw [div_le_iff₀ two_pos, max_le_iff]
      constructor
      · have := le_max_left (40 / 2 ^ (n + 1)) A
        have e1 : (40:ℝ) / 2 ^ n = 40 / 2 ^ (n + 1) * 2 := by rw [pow_succ]; field_simp
        rw [e1]; linarith
      · have := le_max_right (40 / 2 ^ (n + 1)) A
        linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (40 / A) one_lt_two
  have h1 : 40 / 2 ^ n ≤ A := by
    rw [div_lt_iff₀ A0] at hn
    rw [div_le_iff₀ (by positivity)]; linarith
  simpa [max_eq_right h1] using hs n

/-- The even part inherits the size. -/
lemma Size.Gf_le (Z : Y.Size M) (y : ℝ) : |Y.Gf y| ≤ M :=
  le_of_tendsto ((Y.tendsto_fN y).add (Y.tendsto_fN (y + π))).abs (Eventually.of_forall fun N => Z.gM N y)

/-- Up to a first harmonic, the difference is at most `Q ^ 2` times the size. -/
lemma Size.near_harmonic (Z : Y.Size M) (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (2 * π)) :
    |(Y.fN N).f0 t - ((Y.fN N).f0 0 * cos t + (Y.fN N).f1 0 * sin t)| ≤ 66 * (Q ^ 2 * M) := by
  have hQ := Y.Qp
  have hM := Z.M0
  have h1 := (Y.fN N).B_from 0 0 t
  rw [S_self, B_self] at h1
  simp only [mul_zero, zero_add, zero_mul] at h1
  have e1 : (Y.fN N).f0 t - ((Y.fN N).f0 0 * cos t + (Y.fN N).f1 0 * sin t) = (Y.fN N).B 0 t := by
    simp only [B, sub_zero]; ring
  rw [e1, h1]
  refine (abs_int_mono (b := fun s => Q ^ 2 * M * (Y.U N).rho s) ht.1 (by fun_prop) (by fun_prop) fun s _ => ?_).trans ?_
  · have := Z.rM N s
    rw [abs_mul]
    nlinarith [abs_nonneg ((Y.fN N).rho s), abs_sin_le_one (t - s), abs_nonneg (sin (t - s))]
  · rw [intervalIntegral.integral_const_mul]
    have := (Y.mass N).mass_le ht.1
    have h40 : 40 / Q ≤ 40 := div_le_self (by norm_num) Y.hQ
    have : 4 * (t - 0) + 40 / Q ≤ 66 := by have := ht.2; have := pi_lt_d2; linarith
    have h0 : 0 ≤ Q ^ 2 * M := by positivity
    nlinarith

/-- The full difference is controlled by the size once both functions are centred. -/
theorem Size.abs_f_le (Z : Y.Size M) (hc : ∫ θ in (0:ℝ)..2 * π, Y.f θ * cos θ = 0)
    (hs : ∫ θ in (0:ℝ)..2 * π, Y.f θ * sin θ = 0) (t : ℝ) : |Y.f t| ≤ 660 * (Q ^ 2 * M) := by
  have h : ∀ t ∈ Icc 0 (2 * π), |Y.f t - (Y.f 0 * cos t + Y.f (π / 2) * sin t)| ≤ 132 * (Q ^ 2 * M) := fun t ht => by
    refine le_of_tendsto (((Y.tendsto_fN t).sub (((Y.tendsto_fN 0).mul_const _).add
      ((Y.tendsto_fN (π / 2)).mul_const _))).abs) (Eventually.of_forall fun N => ?_)
    have h1 := abs_le.1 (Z.near_harmonic Y N t ht)
    have h2 := Z.near_harmonic Y N (π / 2) ⟨by positivity, by linarith [pi_pos]⟩
    rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, zero_add] at h2
    have h3 : |((Y.fN N).f0 (π / 2) - (Y.fN N).f1 0) * sin t| ≤ 66 * (Q ^ 2 * M) := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans h2
    have h3 := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  exact (abs_le_of_near_harmonic Y.cf' Y.fper hc hs h t).trans (by linarith)

end NPair
end FixedWidths
