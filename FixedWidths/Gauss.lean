module

public import FixedWidths.Bounds

@[expose] public section

/-!
# Gaussian decay of the kernel

For a support function `h` with `|h - 1| ≤ Q⁻²` the kernel `|X α - X θ|^{2a}`, `a ≈ Q² / 2`, decays
like a Gaussian of width `1 / Q` around the antipode.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

variable {h : Jet} {e Q : ℝ}

/-- `h` is `e`-close to the circle with `e ≤ Q⁻²` and `Q² ≥ 7`. -/
structure NearQ (e Q : ℝ) (h : Jet) : Prop extends Near e h where
  hQ : 1 ≤ Q
  hQ7 : 7 ≤ Q ^ 2
  he : e ≤ (1 / Q) ^ 2

section
variable (N : NearQ e Q h)
include N

lemma NearQ.Q0 : 0 < Q := by linarith [N.hQ]
lemma NearQ.e0 : 0 ≤ e := by linarith [N.lo 0, N.hi 0]
lemma NearQ.e1 : e ≤ 1 / 7 := by
  refine N.he.trans ?_
  rw [one_div, inv_pow, one_div]
  exact inv_anti₀ (by norm_num) N.hQ7

lemma NearQ.f1_le (t : ℝ) : |h.f1 t| ≤ 5 * (1 / Q) :=
  N.slope (by have := N.Q0; positivity) ((div_le_one N.Q0).mpr N.hQ) N.he t

lemma NearQ.R_le (θ s : ℝ) :
    h.R θ (θ + π + s) ≤ 4 * (1 + (230 * (1 / Q) ^ 2 - sin (s / 2) ^ 2 / 2)) := by
  set x := 1 / Q with hx
  have hx0 : 0 < x := by have := N.Q0; positivity
  have e0 := N.e0; have e1 := N.e1; have he := N.he
  set a := h.f0 (θ + π + s) with ha
  set a' := h.f1 (θ + π + s) with ha'
  set b := h.f0 θ with hb
  set b' := h.f1 θ with hb'
  set σ := sin (s / 2) with hσ
  have hc : cos s = 1 - 2 * σ ^ 2 := by
    rw [hσ, sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero)]; ring
  have hn : sin s = 2 * σ * cos (s / 2) := by
    rw [hσ, ← sin_two_mul, mul_div_cancel₀ _ (two_ne_zero)]
  have hσ1 : σ ^ 2 ≤ 1 := sin_sq_le_one _
  have E : h.R θ (θ + π + s) = (a - b) ^ 2 + 4 * (1 - σ ^ 2) * (a * b) +
      (a' ^ 2 + b' ^ 2 + 2 * a' * b' * cos s) + 2 * sin s * (a * b' - a' * b) := by
    have h1 : cos (θ + π + s - θ) = - cos s := by rw [show θ + π + s - θ = s + π by ring, cos_add_pi]
    have h2 : sin (θ + π + s - θ) = - sin s := by rw [show θ + π + s - θ = s + π by ring, sin_add_pi]
    simp only [R, B, S, h1, h2]
    rw [← ha, ← ha', ← hb, ← hb']
    have h3 := sin_sq_add_cos_sq s
    linear_combination (b ^ 2 + b' ^ 2) * h3 + 2 * a * b * hc
  have la : 1 - e ≤ a := N.lo _
  have ua : a ≤ 1 + e := N.hi _
  have lb : 1 - e ≤ b := N.lo _
  have ub : b ≤ 1 + e := N.hi _
  have ka := N.f1_le (θ + π + s)
  have kb := N.f1_le θ
  rw [← ha', ← hx] at ka
  rw [← hb', ← hx] at kb
  have t1 : (a - b) ^ 2 ≤ 4 * e ^ 2 := by
    have : |a - b| ≤ 2 * e := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * e) ^ 2 := by gcongr
      _ = _ := by ring
  have t2 : 4 * (1 - σ ^ 2) * (a * b) ≤ 4 * (1 - σ ^ 2) + 12 * e := by
    have : a * b ≤ 1 + 3 * e := by
      calc a * b ≤ (1 + e) * (1 + e) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 4 * (1 - σ ^ 2)), mul_nonneg e0 (sq_nonneg σ)]
  have sa : a' ^ 2 ≤ 25 * x ^ 2 := by
    calc a' ^ 2 = |a'| ^ 2 := (sq_abs _).symm
      _ ≤ (5 * x) ^ 2 := by gcongr
      _ = _ := by ring
  have sb : b' ^ 2 ≤ 25 * x ^ 2 := by
    calc b' ^ 2 = |b'| ^ 2 := (sq_abs _).symm
      _ ≤ (5 * x) ^ 2 := by gcongr
      _ = _ := by ring
  have t3 : a' ^ 2 + b' ^ 2 + 2 * a' * b' * cos s ≤ 100 * x ^ 2 := by
    have := abs_cos_le_one s
    have h4 : 2 * a' * b' * cos s ≤ a' ^ 2 + b' ^ 2 := by
      calc 2 * a' * b' * cos s ≤ |2 * a' * b' * cos s| := le_abs_self _
        _ = 2 * (|a'| * |b'|) * |cos s| := by rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
        _ ≤ 2 * (|a'| * |b'|) * 1 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (|a'| - |b'|), sq_abs a', sq_abs b']
    linarith
  have t4 : 2 * sin s * (a * b' - a' * b) ≤ 2 * σ ^ 2 + 800 * x ^ 2 := by
    have h5 : |a * b' - a' * b| ≤ 20 * x := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a), abs_of_nonneg (by linarith : 0 ≤ b)]
      nlinarith [abs_nonneg a', abs_nonneg b']
    have h6 : |sin s| ≤ 2 * |σ| := by
      rw [hn, abs_mul, abs_mul, abs_two]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    calc 2 * sin s * (a * b' - a' * b) ≤ |2 * sin s * (a * b' - a' * b)| := le_abs_self _
      _ = 2 * |sin s| * |a * b' - a' * b| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (2 * |σ|) * (20 * x) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (|σ| - 20 * x), sq_abs σ]
  rw [E]
  nlinarith

/-- The Gaussian bound. -/
lemma NearQ.Rpow_le {a : ℝ} (a0 : 0 ≤ a) (a1 : (Q ^ 2 - 7) / 2 ≤ a) (a2 : a ≤ Q ^ 2 / 2) (θ : ℝ) {s : ℝ}
    (hs : |s| ≤ π) : h.R θ (θ + π + s) ^ a ≤ 4 ^ a * (exp 117 * exp (-(Q * s) ^ 2 / 40)) := by
  have hQ := N.Q0
  set y := 230 * (1 / Q) ^ 2 - sin (s / 2) ^ 2 / 2 with hy
  have h1 : h.R θ (θ + π + s) ≤ 4 * exp y :=
    (N.R_le θ s).trans (by have := add_one_le_exp y; linarith)
  have h2 : (s / π) ^ 2 ≤ sin (s / 2) ^ 2 := by
    have := mul_abs_le_abs_sin (x := s / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at this
    rw [← sq_abs (sin _), ← sq_abs (s / π), abs_div, abs_of_pos pi_pos]
    have e3 : |s| / π = 2 / π * (|s| / 2) := by ring
    rw [e3]; gcongr
  calc h.R θ (θ + π + s) ^ a ≤ (4 * exp y) ^ a := rpow_le_rpow (h.R_nonneg _ _) h1 a0
    _ = 4 ^ a * exp (y * a) := by rw [mul_rpow (by norm_num) (exp_pos _).le, exp_mul]
    _ ≤ 4 ^ a * exp (117 + -(Q * s) ^ 2 / 40) := by
        gcongr
        have h3 : 230 * (1 / Q) ^ 2 * a ≤ 115 := by
          have : (1 / Q) ^ 2 * Q ^ 2 = 1 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg (1 / Q))]
        have h4 : (Q * s) ^ 2 / 40 - 7 / 4 ≤ sin (s / 2) ^ 2 / 2 * a := by
          have h5 : (Q ^ 2 - 7) / 2 * ((s / π) ^ 2 / 2) ≤ a * (sin (s / 2) ^ 2 / 2) := by
            have := N.hQ7
            gcongr
          have h6 : (s / π) ^ 2 ≤ 1 := by
            rw [div_pow, div_le_one (by positivity), ← sq_abs s]; gcongr
          have h7 : (Q * s) ^ 2 / 10 ≤ Q ^ 2 * (s / π) ^ 2 := by
            rw [div_pow, mul_pow, mul_div_assoc]
            have : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
            gcongr
          linarith
        rw [hy]; linarith
    _ = _ := by rw [exp_add]

end

/-- The constant in the kernel bound. -/
noncomputable def gK : ℝ := exp 117 * (8 * (exp 1 * (40 ^ 5 * 120)))
lemma gK_pos : 0 < gK := by unfold gK; positivity

lemma poly_gauss (z : ℝ) : (1 + |z|) ^ 6 * exp (-z ^ 2 / 40) ≤
    8 * (exp 1 * (40 ^ 5 * 120)) * ((1 + z ^ 2)⁻¹) ^ 2 := by
  set t := 1 + z ^ 2 with ht
  have t0 : 0 < t := by positivity
  have h1 : (1 + |z|) ^ 2 ≤ 2 * t := by nlinarith [sq_nonneg (1 - |z|), sq_abs z]
  have h2 : (1 + |z|) ^ 6 ≤ 8 * t ^ 3 := by
    calc (1 + |z|) ^ 6 = ((1 + |z|) ^ 2) ^ 3 := by ring
      _ ≤ (2 * t) ^ 3 := by gcongr
      _ = _ := by ring
  have h3 := pow_div_factorial_le_exp (t / 40) (by positivity) 5
  have h4 : t ^ 5 ≤ 40 ^ 5 * 120 * exp (t / 40) := by
    have : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num), div_pow, div_le_iff₀ (by positivity)] at h3
    linarith
  have h5 : exp (t / 40) * exp (-z ^ 2 / 40) ≤ exp 1 := by
    rw [← exp_add]; gcongr; rw [ht]; linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + |z|) ^ 6 * exp (-z ^ 2 / 40) * t ^ 2 ≤ 8 * t ^ 3 * exp (-z ^ 2 / 40) * t ^ 2 := by gcongr
    _ = 8 * t ^ 5 * exp (-z ^ 2 / 40) := by ring
    _ ≤ 8 * (40 ^ 5 * 120 * exp (t / 40)) * exp (-z ^ 2 / 40) := by gcongr
    _ = 8 * (40 ^ 5 * 120) * (exp (t / 40) * exp (-z ^ 2 / 40)) := by ring
    _ ≤ 8 * (40 ^ 5 * 120) * exp 1 := by gcongr
    _ = _ := by ring

/-- Polynomial weights are absorbed by the kernel. -/
lemma NearQ.weight (N : NearQ e Q h) {a : ℝ} (a0 : 0 ≤ a) (a1 : (Q ^ 2 - 7) / 2 ≤ a) (a2 : a ≤ Q ^ 2 / 2)
    (θ : ℝ) {s : ℝ} (hs : |s| ≤ π) :
    h.R θ (θ + π + s) ^ a * (1 + |Q * s|) ^ 6 ≤ gK * 4 ^ a * lor Q s ^ 2 := by
  have h1 := N.Rpow_le a0 a1 a2 θ hs
  have h2 := poly_gauss (Q * s)
  calc h.R θ (θ + π + s) ^ a * (1 + |Q * s|) ^ 6
      ≤ 4 ^ a * (exp 117 * exp (-(Q * s) ^ 2 / 40)) * (1 + |Q * s|) ^ 6 := by gcongr
    _ = 4 ^ a * exp 117 * ((1 + |Q * s|) ^ 6 * exp (-(Q * s) ^ 2 / 40)) := by ring
    _ ≤ 4 ^ a * exp 117 * (8 * (exp 1 * (40 ^ 5 * 120)) * ((1 + (Q * s) ^ 2)⁻¹) ^ 2) := by gcongr
    _ = _ := by unfold gK lor; ring

end Jet
end FixedWidths
