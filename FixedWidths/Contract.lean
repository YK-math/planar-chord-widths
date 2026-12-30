module
public import FixedWidths.Dominate

/-!
# The contraction and the rigidity of the weak identity
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

namespace Jet

/-- A 2-jet without curvature is a first harmonic. -/
lemma eq_of_rho_zero (u : Jet) (h : ∀ t, u.rho t = 0) (t : ℝ) : u.f0 t = u.f0 0 * cos t + u.f1 0 * sin t := by
  have h1 := u.B_from 0 0 t
  rw [S_self, B_self] at h1
  simp only [h, mul_zero, intervalIntegral.integral_zero, add_zero, B, sub_zero] at h1
  linarith

end Jet

namespace Pair
variable {p e Q R : ℝ} {h0 h1 : ℝ → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ} (Y : Pair p e Q R h0 h1 φ ν)
  {M : ℝ} (Z : Y.Size M) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)

lemma fN_f0 (N : ℕ) (t : ℝ) : (Y.fN N).f0 t = (Y.H1 N).f0 t - (Y.H0 N).f0 t := by
  rw [H1_eq]; simp only [Pair.hx, lin_f0]; ring
lemma fN_f1 (N : ℕ) (t : ℝ) : (Y.fN N).f1 t = (Y.H1 N).f1 t - (Y.H0 N).f1 t := by
  rw [H1_eq]; simp only [Pair.hx, lin_f1]; ring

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
    have a := (Y.n0 N).nn t; have b := (Y.n1 N).nn t
    rw [Y.fN_rho, Y.U_rho]
    have : |(Y.H1 N).rho t - (Y.H0 N).rho t| ≤ 1 + (Y.H0 N).rho t + (Y.H1 N).rho t := by
      rw [abs_le]; constructor <;> linarith
    nlinarith

lemma G_of_Gf {C : ℝ} (h : ∀ y, |Y.Gf y| ≤ C) (N : ℕ) (t : ℝ) : |(Y.fN N).G t| ≤ C := by
  have hf := Y.cf'
  show |(conv Y.f Y.cf' (φ N)).G t| ≤ C
  rw [conv_G _ _ _ Y.fper]
  exact (Y.k N).abs_avg_le (by fun_prop) fun s => h (t - s)

include Z hφ in
/-- The improved slope bound. -/
theorem Size.G1_small {g : ℝ} (hg : ∀ N t, |(Y.fN N).G t| ≤ g * M) (N : ℕ) (t : ℝ) :
    |(Y.fN N).G1 t| ≤ (3 * g + 88 * kap e Q g) * (Q * M) := by
  have hQ := Y.Qp
  have hQ1 := Y.hQ
  have hM := Z.M0
  have hd : 0 < 1 / Q := by positivity
  set u := Y.fN N with hu
  have gM : 0 ≤ g * M := (abs_nonneg _).trans (hg 0 0)
  set K := kap e Q g * (Q ^ 2 * M) with hK
  have hr : ∀ s, |u.rho s| ≤ K * (Y.U N).rho s := Z.rho_small Y hφ hg N
  have hK0 : 0 ≤ K := by
    have h1 : 1 ≤ (Y.U N).rho 0 := by rw [Y.U_rho]; linarith [(Y.n0 N).nn 0, (Y.n1 N).nn 0]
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
  have b3 : K * (88 / Q) = 88 * kap e Q g * (Q * M) := by rw [hK]; field_simp
  have b4 : g * M * (1 / Q) ≤ g * M * Q := by
    refine mul_le_mul_of_nonneg_left ?_ gM
    rw [div_le_iff₀ hQ]; nlinarith
  have := abs_le.1 b1; have := abs_le.1 b2
  rw [b3] at *
  rw [abs_le]; constructor <;> nlinarith

variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j (Q ^ 2)) {x0 x1 : ℝ}
  (z0 : Y.Gf x0 = 0) (z1 : Y.Gf x1 = 0) {ε : ℝ} (hε : 0 ≤ ε)
  (h : (j:ℝ) ^ 3 * e ≤ ε * |sin (j * (x1 - x0))|) (c1 : 2 * cI * ε ≤ 1 / 1000)
  (c2 : 37828 * cK * (√e * Q) ≤ 1 / 1000) (c3 : 2 * cE * cO * (e * Q ^ 3) ≤ 1 / 1000)

include Z hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- One step of the contraction. -/
theorem Size.half : Y.Size (M / 2) := by
  have hM := Z.M0
  have hQ := Y.Qp
  have hg := Y.G_of_Gf (Z.even_small Y hφ hj hj2 hr z0 z1 hε h)
  have hk : kap e Q (2 * cI * ε) ≤ 3 / 1000 := by unfold kap; linarith
  refine ⟨fun N t => (hg N t).trans ?_, fun N t => (Z.G1_small Y hφ hg N t).trans ?_,
    fun N t => (Z.rho_small Y hφ hg N t).trans ?_⟩
  · nlinarith
  · have : 0 ≤ Q * M := by positivity
    nlinarith
  · have h1 : 0 ≤ (Y.U N).rho t := (Y.mass N).nn t
    have h2 : 0 ≤ Q ^ 2 * M := by positivity
    refine mul_le_mul_of_nonneg_right ?_ h1
    nlinarith

include hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- **Rigidity.** The difference is a first harmonic. -/
theorem rigid (t : ℝ) : Y.f t = Y.f 0 * cos t + Y.f (π / 2) * sin t := by
  have hs : ∀ n : ℕ, Y.Size (40 / 2 ^ n) := fun n => by
    induction n with
    | zero => simpa using Y.size_init
    | succ n ih =>
      have := ih.half Y hφ hj hj2 hr z0 z1 hε h c1 c2 c3
      rwa [div_div, ← pow_succ] at this
  have hl : Tendsto (fun n : ℕ => (40:ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 40
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; rfl
  have hrho : ∀ N s, (Y.fN N).rho s = 0 := fun N s => by
    have h2 : Tendsto (fun n : ℕ => Q ^ 2 * (40 / 2 ^ n) * (Y.U N).rho s) atTop (𝓝 0) := by
      simpa using (hl.const_mul (Q ^ 2)).mul_const ((Y.U N).rho s)
    exact abs_nonpos_iff.1 (ge_of_tendsto' h2 fun n => (hs n).rM N s)
  have key : ∀ N, (Y.fN N).f0 t = (Y.fN N).f0 0 * cos t + (Y.fN N).f0 (π / 2) * sin t := fun N => by
    have a := (Y.fN N).eq_of_rho_zero (hrho N) t
    have b := (Y.fN N).eq_of_rho_zero (hrho N) (π / 2)
    rw [cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one] at b
    rw [b]; exact a
  refine tendsto_nhds_unique (Y.tendsto_fN t) ?_
  simp only [key]
  exact ((Y.tendsto_fN 0).mul_const _).add ((Y.tendsto_fN (π / 2)).mul_const _)

end Pair
end FixedWidths
