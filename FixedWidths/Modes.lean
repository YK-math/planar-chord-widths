module

public import FixedWidths.Variation
public import FixedWidths.Mixed

@[expose] public section

/-!
# The operators on trigonometric modes

On cosine modes the linear operator acts through `Φ_l` and the second derivative through the
mixed coefficient.
-/

open Real MeasureTheory Set

namespace FixedWidths

section functional

variable {r : ℝ}

/-- Integration against the kernel `(2 + 2 cos s)^r`. -/
noncomputable def Lk (hr : 0 ≤ r) : C(ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ s in -π..π, (2 + 2 * cos s) ^ r * f s
  map_add' f g := by
    simp only [add_apply, mul_add]
    exact intervalIntegral.integral_add
      (((continuous_base r hr).mul f.continuous).intervalIntegrable _ _)
      (((continuous_base r hr).mul g.continuous).intervalIntegrable _ _)
  map_smul' c f := by
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ c]
    exact intervalIntegral.integral_const_mul c _

lemma Lk_apply (hr : 0 ≤ r) (f : C(ℝ, ℝ)) :
    Lk hr f = ∫ s in -π..π, (2 + 2 * cos s) ^ r * f s := rfl

lemma Lk_odd (hr : 0 ≤ r) (f : C(ℝ, ℝ)) (hf : ∀ s, f (-s) = -f s) : Lk hr f = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun s => (2 + 2 * cos s) ^ r * f s)
  simp only [neg_neg, cos_neg, hf, mul_neg, intervalIntegral.integral_neg] at h
  rw [Lk_apply]; linarith

/-- `cos (n s)`. -/
noncomputable def cn (n : ℤ) : C(ℝ, ℝ) := ⟨fun s => cos (n * s), by fun_prop⟩
/-- `cos s cos (n s)`. -/
noncomputable def ccn (n : ℤ) : C(ℝ, ℝ) := ⟨fun s => cos s * cos (n * s), by fun_prop⟩
/-- `sin s sin (n s)`. -/
noncomputable def ssn (n : ℤ) : C(ℝ, ℝ) := ⟨fun s => sin s * sin (n * s), by fun_prop⟩

@[simp] lemma cn_apply (n : ℤ) (s : ℝ) : cn n s = cos (n * s) := rfl
@[simp] lemma ccn_apply (n : ℤ) (s : ℝ) : ccn n s = cos s * cos (n * s) := rfl
@[simp] lemma ssn_apply (n : ℤ) (s : ℝ) : ssn n s = sin s * sin (n * s) := rfl

lemma hasDerivAt_base (hr : 1 ≤ r) (s : ℝ) : HasDerivAt (fun s => (2 + 2 * cos s) ^ r)
    (r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))) s := by
  have a : HasDerivAt (fun s => 2 + 2 * cos s) (-(2 * sin s)) s :=
    (((hasDerivAt_cos s).const_mul 2).const_add 2).congr_deriv (by ring)
  exact (a.rpow_const (Or.inr hr)).congr_deriv (by ring)

lemma base_split (hr : 1 < r) (s : ℝ) :
    (2 + 2 * cos s) ^ r = (2 + 2 * cos s) ^ (r - 1) * (2 + 2 * cos s) := by
  rcases (two_add_two_cos_nonneg s).eq_or_lt with h | h
  · rw [← h, zero_rpow (by linarith), mul_zero]
  · rw [← rpow_add_one h.ne']; simp

/-- Integration by parts against the kernel. -/
lemma Lk_ibp (hr : 1 < r) (f f' : C(ℝ, ℝ)) (hf : ∀ s, HasDerivAt f (f' s) s) :
    ∫ s in -π..π, (r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))) * f s =
      -Lk (r := r) (by linarith) f' := by
  have hc := (continuous_base (r - 1) (by linarith))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (u := fun s => (2 + 2 * cos s) ^ r) (v := f)
    (u' := fun s => r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))) (v' := f')
    (fun s _ => hasDerivAt_base hr.le s) (fun s _ => hf s)
    ((by fun_prop : Continuous fun s =>
      r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))).intervalIntegrable _ _)
    (f'.continuous.intervalIntegrable _ _)
  have z : (0:ℝ) ^ r = 0 := zero_rpow (by linarith)
  simp only [cos_pi, cos_neg, mul_neg, mul_one, add_neg_cancel, z, zero_mul, sub_zero,
    zero_sub] at h
  rw [Lk_apply, h, neg_neg]
  simp only [mul_neg]

/-- The function `f` times `sin`, etc., as a bundled map. -/
lemma rel_A (hr : 1 < r) (n : ℤ) : (r + 1) * Lk (r := r) (by linarith) (ssn n) =
    n * (Lk (r := r) (by linarith) (cn n) + Lk (r := r) (by linarith) (ccn n)) := by
  have hr0 : 0 ≤ r := by linarith
  let f : C(ℝ, ℝ) := ⟨fun s => (1 + cos s) * sin (n * s), by fun_prop⟩
  let f' : C(ℝ, ℝ) := ⟨fun s => -sin s * sin (n * s) + (1 + cos s) * (cos (n * s) * n),
    by fun_prop⟩
  have hf : ∀ s, HasDerivAt f (f' s) s := fun s => by
    have a : HasDerivAt (fun s => sin (n * s)) (cos (n * s) * n) s :=
      ((hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).congr_deriv (by simp)
    exact ((hasDerivAt_cos s).const_add 1).mul a
  have h := Lk_ibp hr f f' hf
  have e1 : ∫ s in -π..π, (r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))) * f s =
      Lk hr0 ((-r) • ssn n) := by
    rw [Lk_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [f, ContinuousMap.coe_mk, smul_apply, ssn_apply, smul_eq_mul]
    rw [base_split hr s]; ring
  have e2 : f' = -ssn n + (n:ℝ) • (cn n + ccn n) := by
    ext s; simp [f']; ring
  rw [e1, e2] at h
  simp only [map_add, map_smul, map_neg, smul_eq_mul] at h
  linarith

lemma rel_B (hr : 1 < r) (n : ℤ) : (r + 1) * Lk (r := r) (by linarith) (ccn n) =
    r * Lk (r := r) (by linarith) (cn n) + n * Lk (r := r) (by linarith) (ssn n) := by
  have hr0 : 0 ≤ r := by linarith
  let f : C(ℝ, ℝ) := ⟨fun s => sin s * cos (n * s), by fun_prop⟩
  let f' : C(ℝ, ℝ) := ⟨fun s => cos s * cos (n * s) + sin s * (-sin (n * s) * n), by fun_prop⟩
  have hf : ∀ s, HasDerivAt f (f' s) s := fun s => by
    have a : HasDerivAt (fun s => cos (n * s)) (-sin (n * s) * n) s :=
      ((hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).congr_deriv (by simp)
    exact (hasDerivAt_sin s).mul a
  have h := Lk_ibp hr f f' hf
  have e1 : ∫ s in -π..π, (r * (2 + 2 * cos s) ^ (r - 1) * (-(2 * sin s))) * f s =
      Lk hr0 ((-r) • cn n + r • ccn n) := by
    rw [Lk_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [f, ContinuousMap.coe_mk, add_apply, smul_apply, cn_apply, ccn_apply, smul_eq_mul]
    rw [base_split hr s]
    linear_combination (-2 * r * (2 + 2 * cos s) ^ (r - 1) * cos (n * s)) * sin_sq_add_cos_sq s
  have e2 : f' = ccn n + (-(n:ℝ)) • ssn n := by
    ext s; simp [f']; ring
  rw [e1, e2] at h
  simp only [map_add, map_smul, smul_eq_mul] at h
  linarith

lemma Zk_eq (hr : 0 ≤ r) : Zk r = Lk hr (cn 0) + Lk hr (cn 1) := by
  rw [← map_add, Lk_apply, Zk]
  simp

lemma cn_succ (n : ℤ) : cn (n + 1) = ccn n + (-1 : ℝ) • ssn n := by
  ext s
  simp only [cn_apply, add_apply, ccn_apply, smul_apply, ssn_apply, smul_eq_mul]
  push_cast
  rw [add_mul, cos_add, one_mul]; ring

lemma rel_succ (hr : 1 < r) (n : ℤ) : (r + 1 + n) * Lk (r := r) (by linarith) (cn (n + 1)) =
    (r - n) * Lk (r := r) (by linarith) (cn n) := by
  have a := rel_A hr n
  have b := rel_B hr n
  rw [cn_succ, map_add, map_smul, smul_eq_mul]
  linear_combination b - a

lemma Lk_cn_natCast (hr : 1 < r) (hZ : Zk r ≠ 0) (n : ℕ) :
    (2 * r + 2) * Lk (r := r) (by linarith) (cn n) = (-1) ^ n * T (2 * r + 3) n * Zk r := by
  have hr0 : 0 ≤ r := by linarith
  induction n with
  | zero =>
    have h1 := rel_succ hr 0
    have h2 := Zk_eq hr0
    simp only [Int.cast_zero, add_zero, sub_zero, zero_add] at h1
    have hT : T (2 * r + 3) 0 * (2 * (2 * r + 1)) = (2 * r + 2) ^ 2 := by
      have h4 : 2 * r + 1 ≠ 0 := by linarith
      simp only [T]
      rw [show 2 * r + 3 - 2 = 2 * r + 1 by ring, show 2 * r + 3 - 1 = 2 * r + 2 by ring]
      field_simp
    have h3 : (2 * r + 1) * Lk hr0 (cn 0) = (r + 1) * Zk r := by rw [h2]; linarith
    have h4 : 2 * r + 1 ≠ 0 := by linarith
    simp only [Nat.cast_zero, pow_zero, one_mul]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h4)
    linear_combination (4 * r + 4) * h3 - Zk r * hT
  | succ n ih =>
    have h1 := rel_succ hr n
    have h2 := T_succ (q := 2 * r + 3) (by linarith) n
    have h4 : r + 1 + n ≠ 0 := by positivity
    push_cast at h1 ⊢
    apply mul_left_cancel₀ h4
    rw [pow_succ]
    linear_combination (2 * r + 2) * h1 + (r - n) * ih + (-1) ^ n * Zk r / 2 * h2

lemma cn_neg (n : ℤ) : cn (-n) = cn n := by ext s; simp

lemma Lk_cn_even (hr : 1 < r) (hZ : Zk r ≠ 0) {n : ℤ} (hn : Even n) :
    (2 * r + 2) * Lk (r := r) (by linarith) (cn n) = Tz (2 * r + 3) n * Zk r := by
  have e : cn n = cn (n.natAbs : ℤ) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · rw [← cn_neg, ← neg_eq_iff_eq_neg.mpr h]
  rw [e, Lk_cn_natCast hr hZ, (Int.natAbs_even.mpr hn).neg_one_pow, one_mul, Tz]

end functional

/-- A continuous `π`-periodic function on the circle. -/
noncomputable def ofPer {E : Type*} [TopologicalSpace E] (f : ℝ → E) (hf : Continuous f)
    (hp : Function.Periodic f π) : C(Circ, E) :=
  ⟨hp.lift, continuous_coinduced_dom.mpr hf⟩

@[simp] lemma ofPer_coe {E : Type*} [TopologicalSpace E] (f : ℝ → E) (hf : Continuous f)
    (hp : Function.Periodic f π) (x : ℝ) : ofPer f hf hp (x : Circ) = f x := rfl

lemma cos_per (n : ℤ) (a x : ℝ) : cos (2 * n * (x + π) + a) = cos (2 * n * x + a) := by
  rw [show 2 * n * (x + π) + a = 2 * n * x + a + n * (2 * π) by ring, cos_add_int_mul_two_pi]

lemma sin_per (n : ℤ) (a x : ℝ) : sin (2 * n * (x + π) + a) = sin (2 * n * x + a) := by
  rw [show 2 * n * (x + π) + a = 2 * n * x + a + n * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- The scaled jet of `cos (2 n x + a)`. -/
noncomputable def mode (j : ℝ) (n : ℤ) (a : ℝ) : JS :=
  ofPer (fun x => (cos (2 * n * x + a), -(2 * n / j) * sin (2 * n * x + a),
    -((2 * n) ^ 2 / j ^ 2) * cos (2 * n * x + a))) (by fun_prop)
    (fun x => by simp only [cos_per, sin_per])

lemma mode_coe (j : ℝ) (n : ℤ) (a x : ℝ) : mode j n a (x : Circ) =
    (cos (2 * n * x + a), -(2 * n / j) * sin (2 * n * x + a),
      -((2 * n) ^ 2 / j ^ 2) * cos (2 * n * x + a)) := rfl

lemma isJet_mode {j : ℝ} (hj : 0 < j) (n : ℤ) (a : ℝ) : IsJet j (mode j n a) where
  d1 t := by
    simp only [mode_coe]
    have h : HasDerivAt (fun t : ℝ => 2 * n * t + a) (2 * n) t :=
      (((hasDerivAt_id t).const_mul (2 * (n:ℝ))).add_const a).congr_deriv (by simp)
    exact ((hasDerivAt_cos _).comp t h).congr_deriv (by field_simp)
  d2 t := by
    simp only [mode_coe]
    have h : HasDerivAt (fun t : ℝ => 2 * n * t + a) (2 * n) t :=
      (((hasDerivAt_id t).const_mul (2 * (n:ℝ))).add_const a).congr_deriv (by simp)
    exact (((hasDerivAt_sin _).comp t h).const_mul _).congr_deriv (by field_simp)

section values
variable {j r : ℝ} (H : Reg j r) (n n' : ℤ) (a b x s : ℝ)

include H

lemma beta_mode : beta j s (pt (mode j n a) x s) = (1 / j ^ 2) *
    (cos (2 * n * x + a) * (cos (2 * n * s) + cos s) -
      sin (2 * n * x + a) * (sin (2 * n * s) + 2 * n * sin s)) := by
  have := H.j0.ne'
  simp only [beta_apply, pt, ← AddCircle.coe_add, mode_coe]
  rw [show 2 * (n:ℝ) * (x + s) + a = (2 * n * x + a) + 2 * n * s by ring, cos_add]
  field_simp; ring

lemma beta'_mode : beta' j s (pt (mode j n a) x s) = (1 / j ^ 2) *
    (cos (2 * n * x + a) * (-(2 * n) * sin (2 * n * s) - sin s) -
      sin (2 * n * x + a) * (2 * n * cos (2 * n * s) + 2 * n * cos s)) := by
  have := H.j0.ne'
  simp only [beta'_apply, pt, ← AddCircle.coe_add, mode_coe]
  rw [show 2 * (n:ℝ) * (x + s) + a = (2 * n * x + a) + 2 * n * s by ring, sin_add]
  field_simp; ring

lemma rhoT_mode : rhoT j (pt (mode j n a) x s) =
    (1 - (2 * n) ^ 2) / j ^ 2 * cos (2 * n * x + a) := by
  have := H.j0.ne'
  simp only [rhoT_apply, pt, mode_coe]
  field_simp; ring

lemma r1 : 1 < r := by linarith [H.r2]

/-- The linear operator on a mode. -/
theorem opN_mode (hZ : Zk r ≠ 0) : opN H 0 (mode j n a) (x : Circ) =
    (Phi (2 * r + 3) (2 * n).natAbs / j ^ 2) * cos (2 * n * x + a) := by
  have hr0 := H.r0.le
  have hj := H.j0.ne'
  let od : C(ℝ, ℝ) := ⟨fun s => sin (2 * n * s) + 2 * n * sin s, by fun_prop⟩
  have hod : Lk hr0 od = 0 := Lk_odd hr0 od fun s => by
    simp only [od, ContinuousMap.coe_mk, mul_neg, sin_neg]; ring
  have e : ∫ s in -π..π, gI j r s (pt 0 x s) (pt (mode j n a) x s) =
      Lk hr0 (((1 - (2 * n) ^ 2) / j ^ 2 * cos (2 * n * x + a)) • (cn 0 + cn 1) +
        ((2 * r + 2) / j ^ 2 * cos (2 * n * x + a)) • (cn (2 * n) + cn 1) +
        (-((2 * r + 2) / j ^ 2 * sin (2 * n * x + a))) • od) := by
    rw [Lk_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [gI, pt_zero, nI_zero, map_zero, add_zero, mul_one, beta_mode H, rhoT_mode H, od,
      add_apply, smul_apply, cn_apply, smul_eq_mul, ContinuousMap.coe_mk, Int.cast_zero, zero_mul,
      cos_zero, Int.cast_one, one_mul, Int.cast_mul, Int.cast_ofNat]
    ring
  have h1 := Lk_cn_even (r1 H) hZ (even_two_mul n)
  have h2 := Lk_cn_natCast (r1 H) hZ 1
  have h3 := T_zero_sub_one (q := 2 * r + 3) (by linarith)
  have h4 := Zk_eq hr0
  rw [opN_apply, e]
  simp only [map_add, map_smul, smul_eq_mul, hod, mul_zero, add_zero, ← h4]
  simp only [pow_one, Nat.cast_one] at h2
  rw [inv_mul_eq_div, div_eq_iff hZ]
  have h5 : Phi (2 * r + 3) (2 * n).natAbs =
      2 * r + 3 - (2 * n) ^ 2 - (T (2 * r + 3) 0 - Tz (2 * r + 3) (2 * n)) := by
    unfold Phi Tz
    have : (((2 * n).natAbs : ℕ) : ℝ) ^ 2 = (2 * n) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; push_cast; ring
    rw [this]
  rw [h5]
  linear_combination (cos (2 * n * x + a) / j ^ 2) * (h1 + h2 + Zk r * h3)

/-- The symmetric form of the second derivative. -/
lemma integral_dgI {v w : JS} (hv : IsJet j v) (hw : IsJet j w) :
    ∫ s in -π..π, dgI j r s (pt v x s) (pt w x s) = (2 * r + 2) *
      ∫ s in -π..π, (2 + 2 * cos s) ^ r * (rhoT j (pt w x s) * beta j s (pt v x s) +
        rhoT j (pt v x s) * beta j s (pt w x s) +
        (r + 1) * (beta j s (pt v x s) * beta j s (pt w x s)) -
        beta' j s (pt v x s) * beta' j s (pt w x s)) := by
  have hr := r1 H
  have cpt : ∀ u : JS, Continuous fun s : ℝ => pt u x s := fun u =>
    (continuous_pt u).comp (Continuous.prodMk_right (x : Circ))
  have cb : ∀ u : JS, Continuous fun s : ℝ => beta j s (pt u x s) := fun u =>
    continuous_beta continuous_id (cpt u) j
  have cb' : ∀ u : JS, Continuous fun s : ℝ => beta' j s (pt u x s) := fun u =>
    continuous_beta' continuous_id (cpt u) j
  have cT : ∀ u : JS, Continuous fun s : ℝ => rhoT j (pt u x s) := fun u =>
    (rhoT j).continuous.comp (cpt u)
  have c0 := continuous_base r H.r0.le
  have cd : Continuous fun s : ℝ => dgI j r s (pt v x s) (pt w x s) :=
    continuous_dgI continuous_id (cpt v) (cpt w) j hr.le
  let G : ℝ → ℝ := fun s => (2 + 2 * cos s) ^ r *
    (beta' j s (pt v x s) * (rhoT j (pt w x 0) * (1 + cos s) + (2 * r + 2) * beta j s (pt w x s)) +
      rhoT j (pt w x 0) * (sin s * beta j s (pt v x s)))
  have hG : ∀ s, HasDerivAt G (dgI j r s (pt v x s) (pt w x s) - (2 * r + 2) *
      ((2 + 2 * cos s) ^ r * (rhoT j (pt w x s) * beta j s (pt v x s) +
        rhoT j (pt v x s) * beta j s (pt w x s) +
        (r + 1) * (beta j s (pt v x s) * beta j s (pt w x s)) -
        beta' j s (pt v x s) * beta' j s (pt w x s)))) s := fun s => by
    have d1 := hv.hasDerivAt_beta H.j0 x s
    have d2 := hv.hasDerivAt_beta' H.j0 x s
    have d3 := hw.hasDerivAt_beta H.j0 x s
    have := (hasDerivAt_base hr.le s).fun_mul ((d2.fun_mul
      ((((hasDerivAt_cos s).const_add 1).const_mul (rhoT j (pt w x 0))).fun_add
        (d3.const_mul (2 * r + 2)))).fun_add
      (((hasDerivAt_sin s).fun_mul d1).const_mul (rhoT j (pt w x 0))))
    refine this.congr_deriv ?_
    have e : rhoT j (pt w x s) = rhoT j (pt w x 0) := rfl
    unfold dgI
    rw [e, base_split hr s]
    linear_combination (-2 * r * (2 + 2 * cos s) ^ (r - 1) * rhoT j (pt w x 0) *
      beta j s (pt v x s)) * sin_sq_add_cos_sq s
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
/-- The second derivative on a pair of modes. -/
theorem opB_mode (hZ : Zk r ≠ 0) : opB H (mode j n a) (mode j n' b) (x : Circ) =
    1 / (2 * j ^ 4) * (mixed (2 * r + 3) (2 * n) (2 * n') *
        cos ((2 * n * x + a) + (2 * n' * x + b)) +
      mixed (2 * r + 3) (2 * n) (-(2 * n')) * cos ((2 * n * x + a) - (2 * n' * x + b))) := by
  have hr0 := H.r0.le
  have hr := r1 H
  have hj := H.j0.ne'
  set P := 2 * n * x + a with hP
  set R := 2 * n' * x + b with hR
  let od : C(ℝ, ℝ) := ⟨fun s =>
    -((1 - (2 * n') ^ 2) * cos R * sin P * (sin (2 * n * s) + 2 * n * sin s)) -
    (1 - (2 * n) ^ 2) * cos P * sin R * (sin (2 * n' * s) + 2 * n' * sin s) -
    (r + 1) * (cos P * sin R * ((cos (2 * n * s) + cos s) * (sin (2 * n' * s) + 2 * n' * sin s)) +
      sin P * cos R * ((cos (2 * n' * s) + cos s) * (sin (2 * n * s) + 2 * n * sin s))) +
    (cos P * sin R * ((-(2 * n) * sin (2 * n * s) - sin s) *
        (2 * n' * cos (2 * n' * s) + 2 * n' * cos s)) +
      sin P * cos R * ((-(2 * n') * sin (2 * n' * s) - sin s) *
        (2 * n * cos (2 * n * s) + 2 * n * cos s))), by fun_prop⟩
  have hod : Lk hr0 od = 0 := Lk_odd hr0 od fun s => by
    simp only [od, ContinuousMap.coe_mk, mul_neg, sin_neg, cos_neg]; ring
  have e : ∫ s in -π..π, (2 + 2 * cos s) ^ r *
      (rhoT j (pt (mode j n' b) x s) * beta j s (pt (mode j n a) x s) +
        rhoT j (pt (mode j n a) x s) * beta j s (pt (mode j n' b) x s) +
        (r + 1) * (beta j s (pt (mode j n a) x s) * beta j s (pt (mode j n' b) x s)) -
        beta' j s (pt (mode j n a) x s) * beta' j s (pt (mode j n' b) x s)) =
      1 / j ^ 4 * Lk hr0 (((1 - (2 * n') ^ 2) * cos R * cos P) • (cn (2 * n) + cn 1) +
        ((1 - (2 * n) ^ 2) * cos P * cos R) • (cn (2 * n') + cn 1) +
        (cos P * cos R) • ((r + 1) • ((1 / 2 : ℝ) • (cn (2 * n + 2 * n') + cn (2 * n - 2 * n')) +
          ccn (2 * n) + ccn (2 * n') + ccn 1) -
          ((2 * n * (2 * n') / 2 : ℝ) • (cn (2 * n - 2 * n') - cn (2 * n + 2 * n')) +
            (2 * n : ℝ) • ssn (2 * n) + (2 * n' : ℝ) • ssn (2 * n') + ssn 1)) +
        (sin P * sin R) • ((r + 1) • ((1 / 2 : ℝ) • (cn (2 * n - 2 * n') - cn (2 * n + 2 * n')) +
          (2 * n' : ℝ) • ssn (2 * n) + (2 * n : ℝ) • ssn (2 * n') +
            (2 * n * (2 * n') : ℝ) • ssn 1) -
          (2 * n * (2 * n') : ℝ) • ((1 / 2 : ℝ) • (cn (2 * n + 2 * n') + cn (2 * n - 2 * n')) +
            ccn (2 * n) + ccn (2 * n') + ccn 1)) + od) := by
    rw [Lk_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [beta_mode H, beta'_mode H, rhoT_mode H, od, add_apply, sub_apply, smul_apply,
      cn_apply, ccn_apply, ssn_apply, smul_eq_mul, ContinuousMap.coe_mk, Int.cast_one, one_mul,
      Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, ← hP, ← hR]
    rw [add_mul (2 * (n:ℝ)) (2 * n') s, sub_mul (2 * (n:ℝ)) (2 * n') s,
      cos_add (2 * n * s) (2 * n' * s), cos_sub (2 * n * s) (2 * n' * s)]
    field_simp
    ring
  have i1 := Lk_cn_even hr hZ (even_two_mul n)
  have i2 := Lk_cn_even hr hZ (even_two_mul n')
  have i3 := Lk_cn_even hr hZ ((even_two_mul n).add (even_two_mul n'))
  have i4 := Lk_cn_even hr hZ ((even_two_mul n).sub (even_two_mul n'))
  have i5 := Lk_cn_natCast hr hZ 1
  simp only [pow_one, Nat.cast_one] at i5
  have A1 := rel_A hr (2 * n)
  have A2 := rel_A hr (2 * n')
  have A3 := rel_A hr 1
  have B1 := rel_B hr (2 * n)
  have B2 := rel_B hr (2 * n')
  have B3 := rel_B hr 1
  push_cast at A1 A2 A3 B1 B2 B3
  rw [opB_apply, integral_dgI H x (isJet_mode H.j0 n a) (isJet_mode H.j0 n' b), e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hod, add_zero]
  rw [inv_mul_eq_div, div_eq_iff hZ, cos_add P R, cos_sub P R]
  unfold mixed
  rw [Tz_neg, show 2 * n + -(2 * n') = 2 * n - 2 * n' by ring]
  push_cast
  generalize Lk hr0 (cn (2 * n)) = I1 at *
  generalize Lk hr0 (cn (2 * n')) = I2 at *
  generalize Lk hr0 (cn (2 * n + 2 * n')) = I3 at *
  generalize Lk hr0 (cn (2 * n - 2 * n')) = I4 at *
  generalize Lk hr0 (cn 1) = I5 at *
  generalize Lk hr0 (ccn (2 * n)) = X1 at *
  generalize Lk hr0 (ccn (2 * n')) = X2 at *
  generalize Lk hr0 (ccn 1) = X3 at *
  generalize Lk hr0 (ssn (2 * n)) = Y1 at *
  generalize Lk hr0 (ssn (2 * n')) = Y2 at *
  generalize Lk hr0 (ssn 1) = Y3 at *
  generalize cos P = cP at *
  generalize cos R = cR at *
  generalize sin P = sP at *
  generalize sin R = sR at *
  linear_combination (1 / (2 * j ^ 4)) * (
    (2 * r + 2) * 2 * cP * cR * (B1 + B2 + B3) +
    (2 * r + 2) * 2 * sP * sR * (2 * n' * A1 + 2 * n * A2 + 2 * n * (2 * n') * A3) +
    2 * cP * cR * ((1 - (2 * n') ^ 2 + r) * i1 + (1 - (2 * n) ^ 2 + r) * i2 +
      (1 - (2 * n') ^ 2 + 1 - (2 * n) ^ 2 + r) * i5 +
      ((r + 1) / 2 + 2 * n * (2 * n') / 2) * i3 + ((r + 1) / 2 - 2 * n * (2 * n') / 2) * i4) +
    2 * sP * sR * (2 * n * (2 * n') * (i1 + i2 + i5) +
      (-(r + 1) / 2 - 2 * n * (2 * n') / 2) * i3 + ((r + 1) / 2 - 2 * n * (2 * n') / 2) * i4))

end values

end FixedWidths
