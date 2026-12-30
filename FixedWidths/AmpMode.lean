module

public import FixedWidths.AmpKernel
public import FixedWidths.Modes

@[expose] public section

/-!
# The second derivative on modes of any parity

On `cos (n x + a)` with `n` of either parity the second variation at the disc is given by the same
mixed coefficient: the sign `(-1) ^ n` of the antipodal value cancels the one in the kernel
coefficient.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The sign of an integer. -/
noncomputable def sg (n : ℤ) : ℝ := (-1) ^ n

lemma sg_mul_self (n : ℤ) : sg n * sg n = 1 := by
  unfold sg; rw [← mul_zpow]; norm_num
lemma sg_add (n m : ℤ) : sg (n + m) = sg n * sg m := zpow_add₀ (by norm_num) _ _
lemma sg_neg (n : ℤ) : sg (-n) = sg n := by
  unfold sg; rw [zpow_neg, ← inv_zpow]; norm_num
lemma sg_sub (n m : ℤ) : sg (n - m) = sg n * sg m := by rw [sub_eq_add_neg, sg_add, sg_neg]
lemma sg_one : sg 1 = -1 := zpow_one _

lemma Lk_cn_int {r : ℝ} (hr : 1 < r) (hZ : Zk r ≠ 0) (n : ℤ) :
    (2 * r + 2) * (sg n * Lk (r := r) (by linarith) (cn n)) = Tz (2 * r + 3) n * Zk r := by
  have key : ∀ m : ℕ, (2 * r + 2) * (sg m * Lk (r := r) (by linarith) (cn m)) = Tz (2 * r + 3) m * Zk r := fun m => by
    have h := Lk_cn_natCast hr hZ m
    have h1 := sg_mul_self m
    have h2 : sg (m:ℤ) = (-1:ℝ) ^ m := zpow_natCast _ _
    rw [← h2] at h
    rw [Tz_natCast]
    linear_combination sg (m:ℤ) * h + T (2 * r + 3) m * Zk r * h1
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact key m
  · rw [sg_neg, cn_neg, Tz_neg]; exact key m

namespace Jet

/-- `cos (n x + a)`. -/
noncomputable def cosJ (n : ℤ) (a : ℝ) : Jet where
  f0 x := cos (n * x + a)
  f1 x := -(n * sin (n * x + a))
  f2 x := -(n ^ 2 * cos (n * x + a))
  d1 t := by
    have h : HasDerivAt (fun t : ℝ => n * t + a) n t :=
      (((hasDerivAt_id t).const_mul (n:ℝ)).add_const a).congr_deriv (by simp)
    exact ((hasDerivAt_cos _).comp t h).congr_deriv (by ring)
  d2 t := by
    have h : HasDerivAt (fun t : ℝ => n * t + a) n t :=
      (((hasDerivAt_id t).const_mul (n:ℝ)).add_const a).congr_deriv (by simp)
    exact ((((hasDerivAt_sin _).comp t h).const_mul (n:ℝ)).fun_neg).congr_deriv (by ring)
  c2 := by fun_prop
  per t := by rw [show n * (t + 2 * π) + a = n * t + a + n * (2 * π) by ring, cos_add_int_mul_two_pi]

variable (n n' : ℤ) (a b θ s : ℝ) {j r : ℝ}

lemma cosJ_rho (t : ℝ) : (cosJ n a).rho t = (1 - n ^ 2) * cos (n * t + a) := by
  simp only [rho, cosJ]; ring

lemma cos_shift : cos (n * (θ + π + s) + a) = sg n * cos (n * θ + a + n * s) := by
  rw [show n * (θ + π + s) + a = n * θ + a + n * s + n * π by ring, cos_add_int_mul_pi]; rfl
lemma sin_shift : sin (n * (θ + π + s) + a) = sg n * sin (n * θ + a + n * s) := by
  rw [show n * (θ + π + s) + a = n * θ + a + n * s + n * π by ring, sin_add_int_mul_pi]; rfl

section values
variable (H : Reg j r)
include H

lemma beta_cosJ : beta j s (ptJ j (cosJ n a) θ s) = (1 / j ^ 2) *
    (cos (n * θ + a) * (sg n * cos (n * s) + cos s) -
      sin (n * θ + a) * (sg n * sin (n * s) + n * sin s)) := by
  rw [beta_ptJ _ θ s H.j0]
  simp only [B, cosJ, cos_shift, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
  rw [cos_add]; ring

lemma beta'_cosJ : beta' j s (ptJ j (cosJ n a) θ s) = (1 / j ^ 2) *
    (cos (n * θ + a) * (-n * (sg n * sin (n * s)) - sin s) -
      sin (n * θ + a) * (n * (sg n * cos (n * s)) + n * cos s)) := by
  rw [beta'_ptJ _ θ s H.j0]
  simp only [S, cosJ, sin_shift, show θ + π + s - θ = s + π by ring, cos_add_pi, sin_add_pi]
  rw [sin_add]; ring

lemma rhoT_cosJ : rhoT j (ptJ j (cosJ n a) θ s) = (1 - n ^ 2) / j ^ 2 * cos (n * θ + a) := by
  rw [rhoT_ptJ _ θ s H.j0, cosJ_rho]; ring

/-- The symmetric form of the second derivative. -/
lemma integral_dgI_ptJ (v w : Jet) :
    ∫ s in -π..π, dgI j r s (ptJ j v θ s) (ptJ j w θ s) = (2 * r + 2) *
      ∫ s in -π..π, (2 + 2 * cos s) ^ r * (rhoT j (ptJ j w θ s) * beta j s (ptJ j v θ s) +
        rhoT j (ptJ j v θ s) * beta j s (ptJ j w θ s) +
        (r + 1) * (beta j s (ptJ j v θ s) * beta j s (ptJ j w θ s)) -
        beta' j s (ptJ j v θ s) * beta' j s (ptJ j w θ s)) := by
  have hr := r1 H
  have hj := H.j0
  have cpt : ∀ u : Jet, Continuous fun s : ℝ => ptJ j u θ s := fun u =>
    (continuous_ptJ u j).comp (by fun_prop : Continuous fun s : ℝ => (θ, s))
  have cb : ∀ u : Jet, Continuous fun s : ℝ => beta j s (ptJ j u θ s) := fun u =>
    continuous_beta continuous_id (cpt u) j
  have cb' : ∀ u : Jet, Continuous fun s : ℝ => beta' j s (ptJ j u θ s) := fun u =>
    continuous_beta' continuous_id (cpt u) j
  have cT : ∀ u : Jet, Continuous fun s : ℝ => rhoT j (ptJ j u θ s) := fun u =>
    (rhoT j).continuous.comp (cpt u)
  have c0 := continuous_base r H.r0.le
  have cd := cont_dgI_ptJ H v w θ
  let G : ℝ → ℝ := fun s => (2 + 2 * cos s) ^ r *
    (beta' j s (ptJ j v θ s) * (rhoT j (ptJ j w θ 0) * (1 + cos s) + (2 * r + 2) * beta j s (ptJ j w θ s)) +
      rhoT j (ptJ j w θ 0) * (sin s * beta j s (ptJ j v θ s)))
  have dB : ∀ (u : Jet) s, HasDerivAt (fun s => beta j s (ptJ j u θ s)) (beta' j s (ptJ j u θ s)) s := fun u s => by
    simp only [beta_ptJ u θ _ hj, beta'_ptJ u θ _ hj]
    exact (((u.hasDerivAt_B θ (θ + π + s)).comp_const_add (θ + π) s).div_const _)
  have dS : ∀ (u : Jet) s, HasDerivAt (fun s => beta' j s (ptJ j u θ s))
      (rhoA j (ptJ j u θ s) - beta j s (ptJ j u θ s)) s := fun u s => by
    simp only [beta_ptJ u θ _ hj, beta'_ptJ u θ _ hj, rhoA_ptJ u θ _ hj]
    exact (((u.hasDerivAt_S θ (θ + π + s)).comp_const_add (θ + π) s).div_const _).congr_deriv (by ring)
  have hG : ∀ s, HasDerivAt G (dgI j r s (ptJ j v θ s) (ptJ j w θ s) - (2 * r + 2) *
      ((2 + 2 * cos s) ^ r * (rhoT j (ptJ j w θ s) * beta j s (ptJ j v θ s) +
        rhoT j (ptJ j v θ s) * beta j s (ptJ j w θ s) +
        (r + 1) * (beta j s (ptJ j v θ s) * beta j s (ptJ j w θ s)) -
        beta' j s (ptJ j v θ s) * beta' j s (ptJ j w θ s)))) s := fun s => by
    have d1 := dB v s
    have d2 := dS v s
    have d3 := dB w s
    have := (hasDerivAt_base hr.le s).fun_mul ((d2.fun_mul
      ((((hasDerivAt_cos s).const_add 1).const_mul (rhoT j (ptJ j w θ 0))).fun_add
        (d3.const_mul (2 * r + 2)))).fun_add
      (((hasDerivAt_sin s).fun_mul d1).const_mul (rhoT j (ptJ j w θ 0))))
    refine this.congr_deriv ?_
    have e : rhoT j (ptJ j w θ s) = rhoT j (ptJ j w θ 0) := rfl
    unfold dgI
    rw [e, base_split hr s]
    linear_combination (-2 * r * (2 + 2 * cos s) ^ (r - 1) * rhoT j (ptJ j w θ 0) *
      beta j s (ptJ j v θ s)) * sin_sq_add_cos_sq s
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun s _ => hG s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have z : (0:ℝ) ^ r = 0 := zero_rpow (by linarith)
  have g1 : G π = 0 := by simp [G, z]
  have g2 : G (-π) = 0 := by simp [G, z]
  rw [g1, g2, sub_zero, intervalIntegral.integral_sub (cd.intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  linarith

set_option maxRecDepth 4000 in
/-- The second derivative on a pair of modes of any parity. -/
theorem dNN_mode (hZ : Zk r ≠ 0) : dNN j r (cosJ n a) (cosJ n' b) θ =
    1 / (2 * j ^ 4) * (mixed (2 * r + 3) n n' * cos ((n * θ + a) + (n' * θ + b)) +
      mixed (2 * r + 3) n (-n') * cos ((n * θ + a) - (n' * θ + b))) := by
  have hr0 := H.r0.le
  have hr := r1 H
  have hj := H.j0.ne'
  set P := n * θ + a with hP
  set R := n' * θ + b with hR
  set u := sg n with hu
  set u' := sg n' with hu'
  let od : C(ℝ, ℝ) := ⟨fun s =>
    -((1 - n' ^ 2) * cos R * sin P * (u * sin (n * s) + n * sin s)) -
    (1 - n ^ 2) * cos P * sin R * (u' * sin (n' * s) + n' * sin s) -
    (r + 1) * (cos P * sin R * ((u * cos (n * s) + cos s) * (u' * sin (n' * s) + n' * sin s)) +
      sin P * cos R * ((u' * cos (n' * s) + cos s) * (u * sin (n * s) + n * sin s))) +
    (cos P * sin R * ((-n * (u * sin (n * s)) - sin s) *
        (n' * (u' * cos (n' * s)) + n' * cos s)) +
      sin P * cos R * ((-n' * (u' * sin (n' * s)) - sin s) *
        (n * (u * cos (n * s)) + n * cos s))), by fun_prop⟩
  have hod : Lk hr0 od = 0 := Lk_odd hr0 od fun s => by
    simp only [od, ContinuousMap.coe_mk, mul_neg, sin_neg, cos_neg]; ring
  have e : ∫ s in -π..π, (2 + 2 * cos s) ^ r *
      (rhoT j (ptJ j (cosJ n' b) θ s) * beta j s (ptJ j (cosJ n a) θ s) +
        rhoT j (ptJ j (cosJ n a) θ s) * beta j s (ptJ j (cosJ n' b) θ s) +
        (r + 1) * (beta j s (ptJ j (cosJ n a) θ s) * beta j s (ptJ j (cosJ n' b) θ s)) -
        beta' j s (ptJ j (cosJ n a) θ s) * beta' j s (ptJ j (cosJ n' b) θ s)) =
      1 / j ^ 4 * Lk hr0 (((1 - (n':ℝ) ^ 2) * cos R * cos P) • (u • cn n + cn 1) +
        ((1 - (n:ℝ) ^ 2) * cos P * cos R) • (u' • cn n' + cn 1) +
        (cos P * cos R) • ((r + 1) • ((u * u' / 2 : ℝ) • (cn (n + n') + cn (n - n')) +
          u • ccn n + u' • ccn n' + ccn 1) -
          ((n * n' * (u * u') / 2 : ℝ) • (cn (n - n') - cn (n + n')) +
            (n * u : ℝ) • ssn n + (n' * u' : ℝ) • ssn n' + ssn 1)) +
        (sin P * sin R) • ((r + 1) • ((u * u' / 2 : ℝ) • (cn (n - n') - cn (n + n')) +
          (n' * u : ℝ) • ssn n + (n * u' : ℝ) • ssn n' +
            (n * n' : ℝ) • ssn 1) -
          (n * n' : ℝ) • ((u * u' / 2 : ℝ) • (cn (n + n') + cn (n - n')) +
            u • ccn n + u' • ccn n' + ccn 1)) + od) := by
    rw [Lk_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [beta_cosJ _ _ _ _ H, beta'_cosJ _ _ _ _ H, rhoT_cosJ _ _ _ _ H, od, add_apply, sub_apply, smul_apply,
      cn_apply, ccn_apply, ssn_apply, smul_eq_mul, ContinuousMap.coe_mk, Int.cast_one, one_mul,
      Int.cast_add, Int.cast_sub, ← hP, ← hR, ← hu, ← hu']
    rw [add_mul (n:ℝ) n' s, sub_mul (n:ℝ) n' s, cos_add (n * s) (n' * s), cos_sub (n * s) (n' * s)]
    field_simp
    ring
  have i1 := Lk_cn_int hr hZ n
  have i2 := Lk_cn_int hr hZ n'
  have i3 := Lk_cn_int hr hZ (n + n')
  have i4 := Lk_cn_int hr hZ (n - n')
  have i5 := Lk_cn_natCast hr hZ 1
  rw [sg_add] at i3
  rw [sg_sub] at i4
  rw [← hu] at i1 i3 i4
  rw [← hu'] at i2 i3 i4
  simp only [pow_one, Nat.cast_one] at i5
  have A1 := rel_A hr n
  have A2 := rel_A hr n'
  have A3 := rel_A hr 1
  have B1 := rel_B hr n
  have B2 := rel_B hr n'
  have B3 := rel_B hr 1
  push_cast at A3 B3
  rw [dNN, integral_dgI_ptJ _ H, e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hod, add_zero]
  rw [inv_mul_eq_div, div_eq_iff hZ, cos_add P R, cos_sub P R]
  unfold mixed
  rw [Tz_neg, show n + -n' = n - n' by ring]
  push_cast
  generalize Lk hr0 (cn n) = I1 at *
  generalize Lk hr0 (cn n') = I2 at *
  generalize Lk hr0 (cn (n + n')) = I3 at *
  generalize Lk hr0 (cn (n - n')) = I4 at *
  generalize Lk hr0 (cn 1) = I5 at *
  generalize Lk hr0 (ccn n) = X1 at *
  generalize Lk hr0 (ccn n') = X2 at *
  generalize Lk hr0 (ccn 1) = X3 at *
  generalize Lk hr0 (ssn n) = Y1 at *
  generalize Lk hr0 (ssn n') = Y2 at *
  generalize Lk hr0 (ssn 1) = Y3 at *
  generalize cos P = cP at *
  generalize cos R = cR at *
  generalize sin P = sP at *
  generalize sin R = sR at *
  linear_combination (1 / (2 * j ^ 4)) * (
    (2 * r + 2) * 2 * cP * cR * (u * B1 + u' * B2 + B3) +
    (2 * r + 2) * 2 * sP * sR * (n' * u * A1 + n * u' * A2 + n * n' * A3) +
    2 * cP * cR * ((1 - (n':ℝ) ^ 2 + r) * i1 + (1 - (n:ℝ) ^ 2 + r) * i2 +
      (1 - (n':ℝ) ^ 2 + 1 - (n:ℝ) ^ 2 + r) * i5 +
      ((r + 1) / 2 + n * n' / 2) * i3 + ((r + 1) / 2 - n * n' / 2) * i4) +
    2 * sP * sR * (n * n' * (i1 + i2 + i5) +
      (-(r + 1) / 2 - n * n' / 2) * i3 + ((r + 1) / 2 - n * n' / 2) * i4))

end values
end Jet
end FixedWidths
