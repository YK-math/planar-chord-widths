module

public import FixedWidths.CubicAlg
public import FixedWidths.Modes

@[expose] public section

/-!
# The integral of the third order term

The coefficient of `cos (j x)` of the integrated third order term, in closed form.
-/

open Real MeasureTheory Set

namespace FixedWidths

section rel
variable {p : ℝ}

/-- `cos² s cos (n s)`. -/
noncomputable def c2n (n : ℤ) : C(ℝ, ℝ) := ⟨fun s => cos s ^ 2 * cos (n * s), by fun_prop⟩
/-- `cos s sin s sin (n s)`. -/
noncomputable def csn (n : ℤ) : C(ℝ, ℝ) := ⟨fun s => cos s * sin s * sin (n * s), by fun_prop⟩

@[simp] lemma c2n_apply (n : ℤ) (s : ℝ) : c2n n s = cos s ^ 2 * cos (n * s) := rfl
@[simp] lemma csn_apply (n : ℤ) (s : ℝ) : csn n s = cos s * sin s * sin (n * s) := rfl

lemma base_split' (hp : 1 ≤ p) (s : ℝ) :
    (2 + 2 * cos s) ^ p = (2 + 2 * cos s) ^ (p - 1) * (2 + 2 * cos s) := by
  rcases (two_add_two_cos_nonneg s).eq_or_lt with h | h
  · rw [← h, zero_rpow (by linarith), mul_zero]
  · rw [← rpow_add_one h.ne']; simp

/-- Integration by parts for a function with the factor `1 + cos s`. -/
lemma Lk_ibp' (hp : 1 ≤ p) (f f' g : C(ℝ, ℝ)) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, sin s * f s = (1 + cos s) * g s) :
    Lk (r := p) (by linarith) f' = p * Lk (r := p) (by linarith) g := by
  have hc := (continuous_base (p - 1) (by linarith))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (u := fun s => (2 + 2 * cos s) ^ p) (v := f)
    (u' := fun s => p * (2 + 2 * cos s) ^ (p - 1) * (-(2 * sin s))) (v' := f')
    (fun s _ => hasDerivAt_base hp s) (fun s _ => hf s)
    ((by fun_prop : Continuous fun s =>
      p * (2 + 2 * cos s) ^ (p - 1) * (-(2 * sin s))).intervalIntegrable _ _)
    (f'.continuous.intervalIntegrable _ _)
  have z : (0:ℝ) ^ p = 0 := zero_rpow (by linarith)
  simp only [cos_pi, cos_neg, mul_one, mul_neg, add_neg_cancel, z, zero_mul, sub_zero,
    zero_sub] at h
  rw [Lk_apply, h, ← intervalIntegral.integral_neg, Lk_apply,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  beta_reduce
  rw [base_split' hp s]
  linear_combination (2 * p * (2 + 2 * cos s) ^ (p - 1)) * hg s

lemma hasDerivAt_sinn (n : ℤ) (s : ℝ) : HasDerivAt (fun s => sin (n * s)) (cos (n * s) * n) s :=
  ((hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).congr_deriv (by simp)
lemma hasDerivAt_cosn (n : ℤ) (s : ℝ) : HasDerivAt (fun s => cos (n * s)) (-sin (n * s) * n) s :=
  ((hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).congr_deriv (by simp)

lemma rel_A' (hp : 1 ≤ p) (n : ℤ) : (p + 1) * Lk (r := p) (by linarith) (ssn n) =
    n * (Lk (r := p) (by linarith) (cn n) + Lk (r := p) (by linarith) (ccn n)) := by
  have h := Lk_ibp' hp (f := ⟨fun s => (1 + cos s) * sin (n * s), by fun_prop⟩)
    (-ssn n + (n:ℝ) • (cn n + ccn n)) (ssn n)
    (fun s => (((hasDerivAt_cos s).const_add 1).mul (hasDerivAt_sinn n s)).congr_deriv
      (by simp; ring)) (fun s => by simp; ring)
  simp only [map_add, map_smul, map_neg, smul_eq_mul] at h
  linarith

lemma rel_B' (hp : 1 ≤ p) (n : ℤ) : (p + 1) * Lk (r := p) (by linarith) (ccn n) =
    p * Lk (r := p) (by linarith) (cn n) + n * Lk (r := p) (by linarith) (ssn n) := by
  have h := Lk_ibp' hp (f := ⟨fun s => sin s * cos (n * s), by fun_prop⟩)
    (ccn n - (n:ℝ) • ssn n) (cn n - ccn n)
    (fun s => ((hasDerivAt_sin s).mul (hasDerivAt_cosn n s)).congr_deriv
      (by simp; ring)) (fun s => by
        simp only [ContinuousMap.coe_mk, ContinuousMap.sub_apply, cn_apply, ccn_apply]
        linear_combination cos (n * s) * sin_sq_add_cos_sq s)
  simp only [map_sub, map_smul, smul_eq_mul] at h
  linarith

lemma rel_C (hp : 1 ≤ p) (n : ℤ) : (p + 2) * Lk (r := p) (by linarith) (csn n) +
    Lk (r := p) (by linarith) (ssn n) =
    n * (Lk (r := p) (by linarith) (ccn n) + Lk (r := p) (by linarith) (c2n n)) := by
  have h := Lk_ibp' hp (f := ⟨fun s => (1 + cos s) * (cos s * sin (n * s)), by fun_prop⟩)
    ((-2:ℝ) • csn n - ssn n + (n:ℝ) • (ccn n + c2n n)) (csn n)
    (fun s => (((hasDerivAt_cos s).const_add 1).mul
      ((hasDerivAt_cos s).mul (hasDerivAt_sinn n s))).congr_deriv
      (by simp; ring)) (fun s => by simp; ring)
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h
  linarith

lemma rel_D (hp : 1 ≤ p) (n : ℤ) : (p + 2) * Lk (r := p) (by linarith) (c2n n) =
    p * Lk (r := p) (by linarith) (ccn n) + Lk (r := p) (by linarith) (cn n) +
      n * Lk (r := p) (by linarith) (csn n) := by
  have h := Lk_ibp' hp (f := ⟨fun s => sin s * (cos s * cos (n * s)), by fun_prop⟩)
    ((2:ℝ) • c2n n - cn n - (n:ℝ) • csn n) (ccn n - c2n n)
    (fun s => ((hasDerivAt_sin s).mul
      ((hasDerivAt_cos s).mul (hasDerivAt_cosn n s))).congr_deriv
      (by
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, cn_apply, c2n_apply,
          csn_apply, smul_eq_mul, Pi.mul_apply]
        linear_combination -cos (n * s) * sin_sq_add_cos_sq s)) (fun s => by
        simp only [ContinuousMap.coe_mk, ContinuousMap.sub_apply, c2n_apply, ccn_apply]
        linear_combination cos s * cos (n * s) * sin_sq_add_cos_sq s)
  simp only [map_sub, map_smul, smul_eq_mul] at h
  linarith

lemma rel_E (hp : 1 ≤ p) (n : ℤ) : Lk (r := p + 1) (by linarith) (cn n) =
    2 * Lk (r := p) (by linarith) (cn n) + 2 * Lk (r := p) (by linarith) (ccn n) := by
  have e : (2 * Lk (r := p) (by linarith) (cn n) + 2 * Lk (r := p) (by linarith) (ccn n)) =
      Lk (r := p) (by linarith) ((2:ℝ) • cn n + (2:ℝ) • ccn n) := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [e, Lk_apply, Lk_apply]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have := base_split' (p := p + 1) (by linarith) s
  simp only [add_sub_cancel_right] at this
  simp only [this, ContinuousMap.add_apply, ContinuousMap.smul_apply, cn_apply, ccn_apply,
    smul_eq_mul]
  ring

end rel

open Cub

section
variable (j r : ℝ)

/-- The third order term. -/
noncomputable def q3 (C S k l c d : ℝ) : ℝ :=
  4 * (4 * r * (r - 1) * P1 j C S k l c d + 8 / 3 * r * (r - 1) * (r - 2) * P2 j C S k l c d +
    r * P3 j C S k l c d + 2 * r * (r - 1) * P5 j C S k l c d +
    2 * (1 - j ^ 2) * r * P4 j C S k l c d + 4 * (1 - j ^ 2) * r * (r - 1) * P6 j C S k l c d +
    2 * r * (1 - j ^ 2) * P7 j C S k l c d + 4 * r * (1 - j ^ 2) ^ 2 * P8 j C S k l c d +
    (1 - j ^ 2) ^ 2 * P9 j C S k l c d)

lemma hom_q3 (C S k l : ℝ) : Hom3 (q3 j r C S k l) := fun c d => by
  simp only [q3]
  rw [hom_P1 j C S k l c d, hom_P2 j C S k l c d, hom_P3 j C S k l c d, hom_P4 j C S k l c d,
    hom_P5 j C S k l c d, hom_P6 j C S k l c d, hom_P7 j C S k l c d, hom_P8 j C S k l c d,
    hom_P9 j C S k l c d]
  ring

lemma av_q3 (C S k l : ℝ) : av (q3 j r C S k l) =
  4 * (4 * r * (r - 1) * av (P1 j C S k l) + 8 / 3 * r * (r - 1) * (r - 2) * av (P2 j C S k l) +
    r * av (P3 j C S k l) + 2 * r * (r - 1) * av (P5 j C S k l) +
    2 * (1 - j ^ 2) * r * av (P4 j C S k l) + 4 * (1 - j ^ 2) * r * (r - 1) * av (P6 j C S k l) +
    2 * r * (1 - j ^ 2) * av (P7 j C S k l) + 4 * r * (1 - j ^ 2) ^ 2 * av (P8 j C S k l) +
    (1 - j ^ 2) ^ 2 * av (P9 j C S k l)) := by
  simp only [av, q3]; ring

/-- The coefficients of the three moments. -/
noncomputable def v0 : ℝ := (2*j^4*r^2 + 3*j^4*r - 2*j^4 - 12*j^2*r^3 - 10*j^2*r^2 + 4*j^2 + 6*r^4 +
  12*r^3 + 2*r^2 - 3*r - 2)/(4*(2*r - 1))
/-- The second coefficient. -/
noncomputable def v1 : ℝ :=
  (r + 1)*(-2*j^4*r + j^4 - 2*j^2*r^2 + j^2*r - j^2 + 2*r^3 + 2*r^2 - r)/(2*r - 1)
/-- The third coefficient. -/
noncomputable def v2 : ℝ :=
  (r + 1)*(2*j^4*r - j^4 + 4*j^2*r^2 + 2*j^2*r + 2*j^2 + 2*r^3 + 2*r^2 - 1)/(4*(2*r - 1))

end

/-- The averaged third order term as a function of `s`. -/
noncomputable def a3 (n : ℕ) (r : ℝ) : C(ℝ, ℝ) :=
  ⟨fun s => av (q3 n r (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s))), by
    simp only [av, q3, P1, P2, P3, P4, P5, P6, P7, P8, P9, Be, N2, X, Y, U]; fun_prop⟩

/-- The averaged term in the trigonometric basis. -/
lemma a3_eq (n : ℕ) (r : ℝ) : a3 n r =
    ((-3*(n:ℝ)^4*r^2 + 2*(n:ℝ)^4*r + 4*(n:ℝ)^4 + 3*(n:ℝ)^2*r^3 - 6*(n:ℝ)^2*r^2 - 13*(n:ℝ)^2*r - 8*(n:ℝ)^2 + 3*r^3 + 9*r^2 + 5*r + 4)/4 : ℝ) • cn 0 +
    ((5*(n:ℝ)^4*r + 4*(n:ℝ)^4 - 12*(n:ℝ)^2*r^2 - 25*(n:ℝ)^2*r - 8*(n:ℝ)^2 + 6*r^3 + 18*r^2 + 20*r + 4)/4 : ℝ) • ccn 0 +
    (-3*r*((n:ℝ) - 1)*((n:ℝ) + 1)*(r + 1)*(-(n:ℝ)^2 + r + 2)/4 : ℝ) • c2n 0 +
    (r*(2*(n:ℝ)^4 - 4*(n:ℝ)^2*r - 9*(n:ℝ)^2 + 2*r^2 + 6*r + 7)/2 : ℝ) • cn (n:ℤ) +
    ((4*(n:ℝ)^4*r + 3*(n:ℝ)^4 - 12*(n:ℝ)^2*r^2 - 16*(n:ℝ)^2*r - 6*(n:ℝ)^2 + 4*r^3 + 12*r^2 + 8*r + 3)/2 : ℝ) • ccn (n:ℤ) +
    ((n:ℝ)*((n:ℝ)^4*r + (n:ℝ)^4 + (n:ℝ)^2*r^3 - 6*(n:ℝ)^2*r^2 - 5*(n:ℝ)^2*r - 2*(n:ℝ)^2 + 3*r^3 + 6*r^2 + 1)/2 : ℝ) • ssn (n:ℤ) +
    ((-(n:ℝ)^2 + r + 1)*(-2*(n:ℝ)^2*r - 3*(n:ℝ)^2 + 2*r^2 + 4*r + 3)/2 : ℝ) • c2n (n:ℤ) +
    (-(n:ℝ)*(-(n:ℝ)^4*r - (n:ℝ)^4 + (n:ℝ)^2*r^3 + 5*(n:ℝ)^2*r^2 + 7*(n:ℝ)^2*r + 2*(n:ℝ)^2 - 3*r^3 - 7*r^2 - 6*r - 1)/2 : ℝ) • csn (n:ℤ) +
    (-(-3*(n:ℝ)^4*r^2 - 2*(n:ℝ)^4*r - 2*(n:ℝ)^4 + 3*(n:ℝ)^2*r^3 + 6*(n:ℝ)^2*r^2 + 3*(n:ℝ)^2*r + 4*(n:ℝ)^2 - r^3 - 3*r^2 - 3*r - 2)/4 : ℝ) • cn (2 * n : ℤ) +
    ((3*(n:ℝ)^4*r + 2*(n:ℝ)^4 - 4*(n:ℝ)^2*r^2 - 11*(n:ℝ)^2*r - 4*(n:ℝ)^2 + 2*r^3 + 6*r^2 + 8*r + 2)/4 : ℝ) • ccn (2 * n : ℤ) +
    (-(n:ℝ)*r*(-2*(n:ℝ)^4 + (n:ℝ)^2*r^2 + 5*(n:ℝ)^2*r + 9*(n:ℝ)^2 - 3*r^2 - 7*r - 7)/4 : ℝ) • ssn (2 * n : ℤ) +
    (r*(-3*(n:ℝ)^4*r + (n:ℝ)^4 + 3*(n:ℝ)^2*r^2 - 7*(n:ℝ)^2 + r^2 + 3*r + 2)/4 : ℝ) • c2n (2 * n : ℤ) +
    ((n:ℝ)*r*(2*(n:ℝ)^4 + (n:ℝ)^2*r^2 - 6*(n:ℝ)^2*r - 7*(n:ℝ)^2 + 3*r^2 + 6*r + 1)/4 : ℝ) • csn (2 * n : ℤ) := by
  ext s
  have h1 := cos_sq_add_sin_sq ((n:ℝ) * s)
  have h2 := cos_sq_add_sin_sq (s / 2)
  have e1 : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
    rw [← cos_two_mul']; congr 1; ring
  have e2 : sin s = 2 * sin (s / 2) * cos (s / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have e3 : cos (2 * (n:ℝ) * s) = cos (n * s) ^ 2 - sin (n * s) ^ 2 := by
    rw [← cos_two_mul']; congr 1; ring
  have e4 : sin (2 * (n:ℝ) * s) = 2 * cos (n * s) * sin (n * s) := by
    rw [show 2 * (n:ℝ) * s = 2 * (n * s) by ring, sin_two_mul]; ring
  simp only [a3, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.smul_apply, cn_apply,
    ccn_apply, ssn_apply, c2n_apply, csn_apply, smul_eq_mul]
  push_cast
  rw [e3, e4, zero_mul, cos_zero, e1, e2, av_q3, av_P1 _ h1 h2, av_P2 _ h1 h2, av_P3 _ h1 h2,
    av_P4 _ h1 h2, av_P5 _ h1 h2, av_P6 _ h1 h2, av_P7 _ h1 h2, av_P8 _ h1 h2, av_P9 _ h1 h2]
  ring

set_option maxRecDepth 4000 in
/-- **The third order term in closed form.** -/
theorem Lk_a3 {r : ℝ} (hr : 2 ≤ r) (n : ℕ) : Lk (r := r - 1) (by linarith) (a3 n r) =
    v0 n r * Lk (r := r) (by linarith) (cn 0) + v1 n r * Lk (r := r) (by linarith) (cn n) +
      v2 n r * Lk (r := r) (by linarith) (cn (2 * n)) := by
  have hp : 1 ≤ r - 1 := by linarith
  have h0 : 2 * r - 1 ≠ 0 := by linarith
  have A0 := rel_A' hp 0
  have B0 := rel_B' hp 0
  have C0 := rel_C hp 0
  have D0 := rel_D hp 0
  have E0 := rel_E hp 0
  have A1 := rel_A' hp (n:ℤ)
  have B1 := rel_B' hp (n:ℤ)
  have C1 := rel_C hp (n:ℤ)
  have D1 := rel_D hp (n:ℤ)
  have E1 := rel_E hp (n:ℤ)
  have A2 := rel_A' hp (2 * n : ℤ)
  have B2 := rel_B' hp (2 * n : ℤ)
  have C2 := rel_C hp (2 * n : ℤ)
  have D2 := rel_D hp (2 * n : ℤ)
  have E2 := rel_E hp (2 * n : ℤ)
  simp only [sub_add_cancel] at E0 E1 E2
  rw [E0, E1, E2, a3_eq]
  simp only [map_add, map_smul, smul_eq_mul]
  push_cast at A0 B0 C0 D0 A1 B1 C1 D1 A2 B2 C2 D2
  have w0 : v0 n r * (4 * (2 * r - 1)) = _ := div_mul_cancel₀ _ (mul_ne_zero four_ne_zero h0)
  have w1 : v1 n r * (2 * r - 1) = _ := div_mul_cancel₀ _ h0
  have w2 : v2 n r * (4 * (2 * r - 1)) = _ := div_mul_cancel₀ _ (mul_ne_zero four_ne_zero h0)
  generalize v0 n r = x0 at *
  generalize v1 n r = x1 at *
  generalize v2 n r = x2 at *
  refine mul_left_cancel₀ (mul_ne_zero four_ne_zero h0) ?_
  linear_combination (exp := 1) (-3*r*(-2*(n:ℝ)^4*r + (n:ℝ)^4 + 2*(n:ℝ)^2*r^2 + 3*(n:ℝ)^2*r - 2*(n:ℝ)^2 - 2*r^2 - 3*r - 1)) * B0 +
    (-3*r*((n:ℝ) - 1)*((n:ℝ) + 1)*(2*r - 1)*(-(n:ℝ)^2 + r + 2)) * D0 +
    (2*(n:ℝ)*(2*(n:ℝ)^2*r^3 - 11*(n:ℝ)^2*r^2 - 3*(n:ℝ)^2*r + 4*(n:ℝ)^2 + 6*r^3 + 7*r^2 - 9*r - 4)) * A1 +
    (2*(-2*(n:ℝ)^4*r^2 - (n:ℝ)^4*r + (n:ℝ)^4 - 6*(n:ℝ)^2*r^2 - (n:ℝ)^2*r + 2*(n:ℝ)^2 + 4*r^3 + 6*r^2 - 4*r - 3)) * B1 +
    (-2*(n:ℝ)*(2*r - 1)*((n:ℝ)^2*r^2 + 4*(n:ℝ)^2*r + 4*(n:ℝ)^2 - 3*r^2 - 6*r - 4)) * C1 +
    (2*(2*r - 1)*(-(n:ℝ)^4*r - (n:ℝ)^4 - (n:ℝ)^2*r - 2*(n:ℝ)^2 + 2*r^2 + 4*r + 3)) * D1 +
    (-(n:ℝ)*r*(2*(n:ℝ)^2*r^2 - (n:ℝ)^2*r - 6*r^2 - 9*r - 6)) * A2 +
    (r*(-2*(n:ℝ)^4*r + (n:ℝ)^4 + 6*(n:ℝ)^2*r^2 + 5*(n:ℝ)^2*r - 4*(n:ℝ)^2 + 2*r^2 + 3*r + 1)) * B2 +
    ((n:ℝ)*r*(2*r - 1)*((n:ℝ)^2*r - (n:ℝ)^2 + 3*r + 5)) * C2 +
    (r*(2*r - 1)*(-(n:ℝ)^4 + 3*(n:ℝ)^2*r + 3*(n:ℝ)^2 + r + 2)) * D2 +
    (-(2 * Lk (r := r - 1) (by linarith) (cn 0) + 2 * Lk (r := r - 1) (by linarith) (ccn 0))) * w0 +
    (-4 * (2 * Lk (r := r - 1) (by linarith) (cn n) + 2 * Lk (r := r - 1) (by linarith) (ccn n))) * w1 +
    (-(2 * Lk (r := r - 1) (by linarith) (cn (2 * n)) + 2 * Lk (r := r - 1) (by linarith) (ccn (2 * n)))) * w2

end FixedWidths
