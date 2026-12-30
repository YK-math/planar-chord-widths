module

public import FixedWidths.CubicDens
public import FixedWidths.LowerData

@[expose] public section

/-!
# The third order coefficient of the remainder at the disc
-/

open Real MeasureTheory Set

namespace FixedWidths

open Cub

/-- The third order coefficient in closed form. -/
noncomputable def a3c (n : ℕ) (r : ℝ) : ℝ := 4 / ((n:ℝ) ^ 6 * (2 * r + 2)) *
  (v0 n r * T (2 * r + 3) 0 + v1 n r * T (2 * r + 3) n + v2 n r * T (2 * r + 3) (2 * n))

lemma qx_cont {n : ℕ} {r x : ℝ} : Continuous (fun s => qx n (q1 n r) x s) ∧
    Continuous (fun s => qx n (q2 n r) x s) ∧ Continuous (fun s => qx n (q3 n r) x s) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [qx, q1, Be, X, Y, U]; fun_prop
  · simp only [qx, q2, Be, N2, X, Y, U]; fun_prop
  · simp only [qx, q3, P1, P2, P3, P4, P5, P6, P7, P8, P9, Be, N2, X, Y, U]; fun_prop

/-- The cubic density at fixed direction data. -/
noncomputable def f3 (n : ℕ) (r c d : ℝ) : C(ℝ, ℝ) :=
  ⟨fun s => q3 n r (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) c d, by
    simp only [q3, P1, P2, P3, P4, P5, P6, P7, P8, P9, Be, N2, X, Y, U]; fun_prop⟩

lemma a3_f3 (n : ℕ) (r : ℝ) : a3 n r = (1 / 4 : ℝ) • ((2 : ℝ) • f3 n r 1 0 +
    (1 / 2 : ℝ) • (f3 n r 1 1 + f3 n r 1 (-1))) := by
  ext s
  simp only [a3, f3, av, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

lemma f3_hom (n : ℕ) (r c d : ℝ) : f3 n r c d = (c ^ 3) • f3 n r 1 0 +
    (c ^ 2 * d) • ((1 / 2 : ℝ) • (f3 n r 1 1 - f3 n r 1 (-1)) - f3 n r 0 1) +
    (c * d ^ 2) • ((1 / 2 : ℝ) • (f3 n r 1 1 + f3 n r 1 (-1)) - f3 n r 1 0) +
    (d ^ 3) • f3 n r 0 1 := by
  ext s
  have := hom_q3 (j := n) (r := r) (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) c d
  simp only [f3, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, smul_eq_mul]
  rw [this]; ring

/-- The cubic term as a function of the direction. -/
noncomputable def A3Y (n h : ℕ) {r : ℝ} (hr : 0 ≤ r - 1) : YS :=
  let a := Lk hr (f3 n r 1 0)
  let b := Lk hr ((1 / 2 : ℝ) • (f3 n r 1 1 - f3 n r 1 (-1)) - f3 n r 0 1)
  let c := Lk hr ((1 / 2 : ℝ) • (f3 n r 1 1 + f3 n r 1 (-1)) - f3 n r 1 0)
  let d := Lk hr (f3 n r 0 1)
  ((3 * a + c) / 4) • cosY h 0 + ((a - c) / 4) • cosY (3 * h : ℕ) 0 +
    ((b + 3 * d) / 4) • cosY h (-(π / 2)) + ((b - d) / 4) • cosY (3 * h : ℕ) (-(π / 2))

lemma A3Y_coe {n h : ℕ} (hn : n = 2 * h) {r : ℝ} (hr : 0 ≤ r - 1) (x : ℝ) :
    A3Y n h hr (x : Circ) = ∫ s in -π..π, (2 + 2 * cos s) ^ (r - 1) * qx n (q3 n r) x s := by
  have : ∫ s in -π..π, (2 + 2 * cos s) ^ (r - 1) * qx n (q3 n r) x s =
      Lk hr (f3 n r (cos (n * x)) (sin (n * x))) := rfl
  rw [this, f3_hom]
  simp only [map_add, map_smul, smul_eq_mul, A3Y, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    cosY_coe]
  have e1 : 2 * ((h:ℕ):ℤ) * x + 0 = n * x := by rw [hn]; push_cast; ring
  have e2 : 2 * (((3 * h : ℕ):ℤ):ℝ) * x + 0 = 3 * (n * x) := by rw [hn]; push_cast; ring
  have e3 : 2 * (((h:ℕ):ℤ):ℝ) * x + -(π / 2) = n * x - π / 2 := by rw [hn]; push_cast; ring
  have e4 : 2 * (((3 * h : ℕ):ℤ):ℝ) * x + -(π / 2) = 3 * (n * x) - π / 2 := by
    rw [hn]; push_cast; ring
  rw [e1, e2, e3, e4, cos_sub_pi_div_two, cos_sub_pi_div_two, cos_three_mul, sin_three_mul]
  have h2 := cos_sq_add_sin_sq ((n:ℝ) * x)
  generalize cos ((n:ℝ) * x) = c at *
  generalize sin ((n:ℝ) * x) = d at *
  generalize Lk hr (f3 n r 1 0) = a
  generalize Lk hr ((1 / 2 : ℝ) • (f3 n r 1 1 - f3 n r 1 (-1)) - f3 n r 0 1) = b
  generalize Lk hr ((1 / 2 : ℝ) • (f3 n r 1 1 + f3 n r 1 (-1)) - f3 n r 1 0) = c'
  generalize Lk hr (f3 n r 0 1) = d'
  linear_combination (-b * d - c' * c) * h2

lemma p1_A3Y {n h : ℕ} (hh : 1 ≤ h) {r : ℝ} (hr : 0 ≤ r - 1) :
    p1 h (A3Y n h hr) = Lk hr (a3 n r) := by
  have h3 : ¬ 3 * h = h := by omega
  simp only [A3Y, map_add, map_smul, p1_cosY, Int.natAbs_natCast, if_neg h3, if_true, cos_zero,
    cos_neg, cos_pi_div_two, a3_f3, map_sub, smul_eq_mul]
  ring

/-- Two polynomials with a common majorant of second order. -/
lemma lin_eq_zero {α β K z : ℝ} (hz : 0 < z) (h : ∀ t, 0 < t → t ≤ z → |α + β * t| ≤ K * t ^ 2) :
    α = 0 ∧ β = 0 := by
  have K0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (h z hz le_rfl)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have a0 : α = 0 := by
    by_contra hα
    have hα' : 0 < |α| := abs_pos.2 hα
    set M := |β| + K * z + 1 with hM
    have M0 : 0 < M := by positivity
    set t := min z (|α| / (2 * M)) with ht
    have t0 : 0 < t := lt_min hz (by positivity)
    have t1 : t ≤ z := min_le_left _ _
    have t2 : t * (2 * M) ≤ |α| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e : |α| ≤ |α + β * t| + |β| * t := by
      have := abs_sub (α + β * t) (β * t)
      rw [add_sub_cancel_right, abs_mul β, abs_of_pos t0] at this; exact this
    have e2 := h t t0 t1
    have : K * t ^ 2 ≤ K * z * t := by nlinarith [mul_nonneg K0 t0.le]
    nlinarith
  refine ⟨a0, ?_⟩
  subst a0
  by_contra hβ
  have hβ' : 0 < |β| := abs_pos.2 hβ
  set t := min z (|β| / (2 * (K + 1))) with ht
  have t0 : 0 < t := lt_min hz (by positivity)
  have t2 : t * (2 * (K + 1)) ≤ |β| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have e2 := h t t0 (min_le_left _ _)
  rw [zero_add, abs_mul, abs_of_pos t0] at e2
  have : |β| ≤ K * t := by
    refine le_of_mul_le_mul_right ?_ t0
    linarith [show K * t * t = K * t ^ 2 by ring]
  nlinarith

/-- Integration of a third order expansion. -/
lemma int4 {F W g0 g1 g2 g3 : ℝ → ℝ} (hF : Continuous F) (hW : Continuous W) (h0 : Continuous g0)
    (h1 : Continuous g1) (h2 : Continuous g2) (h3 : Continuous g3) {e C : ℝ}
    (h : ∀ s, |F s - W s * (g0 s + e * g1 s + e ^ 2 * g2 s + e ^ 3 * g3 s)| ≤ C) :
    |(∫ s in -π..π, F s) - ((∫ s in -π..π, W s * g0 s) + e * (∫ s in -π..π, W s * g1 s) +
      e ^ 2 * (∫ s in -π..π, W s * g2 s) + e ^ 3 * ∫ s in -π..π, W s * g3 s)| ≤ C * (2 * π) := by
  have i0 : Continuous fun s => W s * g0 s := hW.mul h0
  have i1 : Continuous fun s => e * (W s * g1 s) := (hW.mul h1).const_mul e
  have i2 : Continuous fun s => e ^ 2 * (W s * g2 s) := (hW.mul h2).const_mul (e ^ 2)
  have i3 : Continuous fun s => e ^ 3 * (W s * g3 s) := (hW.mul h3).const_mul (e ^ 3)
  have i01 : Continuous fun s => W s * g0 s + e * (W s * g1 s) := i0.add i1
  have i02 : Continuous fun s => W s * g0 s + e * (W s * g1 s) + e ^ 2 * (W s * g2 s) := i01.add i2
  have eI : (∫ s in -π..π, W s * g0 s) + e * (∫ s in -π..π, W s * g1 s) +
      e ^ 2 * (∫ s in -π..π, W s * g2 s) + e ^ 3 * ∫ s in -π..π, W s * g3 s =
      ∫ s in -π..π, W s * (g0 s + e * g1 s + e ^ 2 * g2 s + e ^ 3 * g3 s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i0.intervalIntegrable _ _) (i1.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (i01.intervalIntegrable _ _)
        (i2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (i02.intervalIntegrable _ _)
        (i3.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; ring
  rw [eI, ← intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := C)
    (f := fun s => F s - W s * (g0 s + e * g1 s + e ^ 2 * g2 s + e ^ 3 * g3 s)) fun s _ => h s
  rwa [Real.norm_eq_abs, show π - -π = 2 * π by ring, abs_of_pos (by positivity : 0 < 2 * π)] at b

set_option maxHeartbeats 800000 in
/-- **The remainder at the disc, to first order.** -/
theorem rem_cubic {n h : ℕ} (hn : n = 2 * h) (hh : 1 ≤ h) :
    ∃ D, 0 ≤ D ∧ ∃ z > 0, 4 * z ≤ 1 ∧ ∀ (r : ℝ) (H : Reg (n:ℝ) r), ∀ ζ, 0 < ζ → ζ ≤ z →
      |p1 h (rem H ζ (mode n h 0) (mode n h 0)) - ζ * a3c n r| ≤ D * ζ ^ 2 := by
  have h1 : 1 ≤ n := by omega
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have n0 : (0:ℝ) < n := by linarith
  obtain ⟨A, A0, t₀, ht₀, HT⟩ := dens_taylor ⟨h, by omega⟩ h1 ((n:ℝ) ^ 2) (by positivity)
  set K : ℝ := 32 * π * A * n with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨2 * K, by positivity, min (1 / 4) (t₀ / 2), by positivity, by
    linarith [min_le_left (1 / 4) (t₀ / 2)], fun r H => ?_⟩
  set z := min (1 / 4) (t₀ / 2) with hz
  have z0 : 0 < z := by positivity
  have z1 : z ≤ 1 / 4 := min_le_left _ _
  have z2 : z ≤ t₀ / 2 := min_le_right _ _
  have hr1 : 1 < r := r1 H
  have hr : 0 ≤ r - 1 := by linarith
  set φ : JS := mode n h 0 with hφ
  have jφ : IsJet n φ := isJet_mode n0 _ _
  have nφ : ‖φ‖ ≤ 2 := by
    refine (norm_mode_le (M := 1) _ _ le_rfl ?_).trans (by norm_num)
    rw [show 2 * ((h:ℤ):ℝ) = n by rw [hn]; push_cast; ring, div_self n0.ne', abs_one]
  have Zg : 4 ^ r / (2 * n) ≤ Zk r := Zk_ge n1 H.hi hr1.le
  have Z0 : 0 < Zk r := lt_of_lt_of_le (by positivity) Zg
  have cb := continuous_base (r - 1) hr
  -- the pointwise expansion
  have main : ∀ x : ℝ, ∀ ζ, 0 < ζ → ζ ≤ z →
      |rem H ζ φ φ (x : Circ) - ζ * (4 / ((n:ℝ) ^ 6 * Zk r) * A3Y n h hr (x : Circ))| ≤
        K * ζ ^ 2 := by
    intro x
    obtain ⟨c1, c2, c3⟩ := qx_cont (n := n) (r := r) (x := x)
    set W : ℝ → ℝ := fun s => (2 + 2 * cos s) ^ (r - 1) with hW
    set I0 := ∫ s in -π..π, W s * (8 * cos (s / 2) ^ 4) with hI0
    set I1 := ∫ s in -π..π, W s * qx n (q1 n r) x s with hI1
    set I2 := ∫ s in -π..π, W s * qx n (q2 n r) x s with hI2
    set I3 := ∫ s in -π..π, W s * qx n (q3 n r) x s with hI3
    have hI : ∀ t, |t| ≤ t₀ → |opF n r (t • φ) x - (I0 + t / (n:ℝ) ^ 2 * I1 +
        (t / (n:ℝ) ^ 2) ^ 2 * I2 + (t / (n:ℝ) ^ 2) ^ 3 * I3)| ≤ A * 4 ^ r * t ^ 4 * (2 * π) := by
      intro t ht
      have cF : Continuous fun s => fI n r s (t • pt φ x s) :=
        continuous_fI H continuous_id
          (((continuous_pt φ).comp (Continuous.prodMk_right (x : Circ))).const_smul t)
      exact int4 cF cb (by fun_prop) c1 c2 c3 fun s => HT r hr1 H.hi h hn x s t ht
    have F0 : opF n r 0 x = I0 := by
      have := hI 0 (by simpa using ht₀.le)
      simp only [zero_smul, zero_div, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, abs_nonpos_iff] at this
      linarith
    set α := opN H 0 φ (x : Circ) - I1 / ((n:ℝ) ^ 2 * Zk r) with hα
    set β := opB H φ φ (x : Circ) - 2 * I2 / ((n:ℝ) ^ 4 * Zk r) with hβ
    set γ := 4 / ((n:ℝ) ^ 6 * Zk r) * I3 with hγ
    have key : ∀ ζ, 0 < ζ → ζ ≤ z →
        |α + β * ζ + ζ * (rem H ζ φ φ (x : Circ) - ζ * γ)| ≤ K * ζ ^ 3 := by
      intro ζ h0 hζ
      have s1 := opF_seg H h0 (by linarith) nφ nφ jφ jφ x
      rw [sub_self, F0, ← add_smul, ← two_mul] at s1
      have s2 := hI (2 * ζ) (by rw [abs_of_pos (by positivity)]; linarith)
      have e : opF n r ((2 * ζ) • φ) x - (I0 + 2 * ζ / (n:ℝ) ^ 2 * I1 +
          (2 * ζ / (n:ℝ) ^ 2) ^ 2 * I2 + (2 * ζ / (n:ℝ) ^ 2) ^ 3 * I3) =
          2 * ζ * Zk r * (α + β * ζ + ζ * (rem H ζ φ φ (x : Circ) - ζ * γ)) := by
        have := eq_add_of_sub_eq s1
        rw [this, hα, hβ, hγ]
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity)] at s2
      have p : 0 < 2 * ζ * Zk r := by positivity
      refine le_of_mul_le_mul_left (s2.trans ?_) p
      have : 4 ^ r ≤ 2 * n * Zk r := by
        rw [div_le_iff₀ (by positivity)] at Zg; linarith
      calc _ = A * (2 * ζ) ^ 4 * (2 * π) * 4 ^ r := by ring
        _ ≤ A * (2 * ζ) ^ 4 * (2 * π) * (2 * n * Zk r) := by gcongr
        _ = _ := by rw [hK]; ring
    have hzero : α = 0 ∧ β = 0 := by
      refine lin_eq_zero (K := K * z + 32 * opC + |γ|) z0 fun ζ h0 hζ => ?_
      have a1 := key ζ h0 hζ
      have a2 := ((rem H ζ φ φ).norm_coe_le_norm (x : Circ)).trans
        (norm_rem_le H h0 (by linarith) nφ nφ)
      rw [Real.norm_eq_abs] at a2
      set S := rem H ζ φ φ (x : Circ)
      have a3 : |ζ * (S - ζ * γ)| ≤ ζ * (32 * opC * ζ + ζ * |γ|) := by
        rw [abs_mul, abs_of_pos h0]
        gcongr
        refine (abs_sub _ _).trans (add_le_add a2 ?_)
        rw [abs_mul, abs_of_pos h0]
      have a4 : |α + β * ζ| ≤ |α + β * ζ + ζ * (S - ζ * γ)| + |ζ * (S - ζ * γ)| := by
        have := abs_sub (α + β * ζ + ζ * (S - ζ * γ)) (ζ * (S - ζ * γ))
        rwa [add_sub_cancel_right] at this
      have a5 : K * ζ ^ 3 ≤ K * z * ζ ^ 2 := by
        calc _ = K * ζ * ζ ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    intro ζ h0 hζ
    have a1 := key ζ h0 hζ
    rw [hzero.1, hzero.2, zero_mul, add_zero, zero_add, abs_mul, abs_of_pos h0] at a1
    rw [A3Y_coe hn]
    refine le_of_mul_le_mul_left (a1.trans (le_of_eq ?_)) h0
    ring
  intro ζ h0 hζ
  have N : ‖rem H ζ φ φ - (ζ * (4 / ((n:ℝ) ^ 6 * Zk r))) • A3Y n h hr‖ ≤ K * ζ ^ 2 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    have := main x ζ h0 hζ
    rw [← mul_assoc] at this
    exact this
  have M := (abs_p1_le h _).trans (mul_le_mul_of_nonneg_left N two_pos.le)
  rw [map_sub, map_smul, p1_A3Y hh, Lk_a3 H.r2] at M
  have hZ := Zk_ne H
  have t0 := Lk_cn_even hr1 hZ (n := 0) Even.zero
  have t1 := Lk_cn_even hr1 hZ (n := n) ⟨h, by omega⟩
  have t2 := Lk_cn_even hr1 hZ (n := 2 * n) ⟨n, by omega⟩
  have q0 : 2 * r + 2 ≠ 0 := by positivity
  have u0 := eq_div_of_mul_eq q0 ((mul_comm _ _).trans t0)
  have u1 := eq_div_of_mul_eq q0 ((mul_comm _ _).trans t1)
  have u2 := eq_div_of_mul_eq q0 ((mul_comm _ _).trans t2)
  rw [u0, u1, u2] at M
  have e0 : Tz (2 * r + 3) 0 = T (2 * r + 3) 0 := by simp [Tz]
  have e2 : Tz (2 * r + 3) (2 * n) = T (2 * r + 3) (2 * n) := by
    simp only [Tz]; congr 1
  rw [Tz_natCast, e0, e2] at M
  refine le_trans (le_of_eq ?_) (M.trans (le_of_eq (by ring)))
  congr 2
  rw [a3c, smul_eq_mul]
  field_simp

end FixedWidths
