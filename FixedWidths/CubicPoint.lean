module

public import Mathlib

@[expose] public section

/-!
# A uniform third order expansion

The expansion of `(1 + y) ^ r` to third order with a bound of the error uniform in the exponent, and
the expansion of the density of a perturbed disc at one pair of directions.
-/

open Real Set

namespace FixedWidths

/-- Integration of a bound of the derivative. -/
lemma abs_le_of_deriv_le {f f' : ℝ → ℝ} {K a : ℝ} {n : ℕ} (hK : 0 ≤ K)
    (hd : ∀ y, |y| ≤ a → HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hb : ∀ y, |y| ≤ a → |f' y| ≤ K * |y| ^ n) {y : ℝ} (hy : |y| ≤ a) :
    |f y| ≤ K * |y| ^ (n + 1) := by
  have h := (convex_closedBall (0:ℝ) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := K * |y| ^ n) (x := 0) (y := y)
    (fun z hz => (hd z ((by simpa using hz : |z| ≤ |y|).trans hy)).hasDerivWithinAt)
    (fun z hz => by
      have hz' : |z| ≤ |y| := by simpa using hz
      rw [Real.norm_eq_abs]
      exact (hb z (hz'.trans hy)).trans (by gcongr))
    (by simp) (by simp)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [pow_succ, ← mul_assoc]; exact h

/-- The third order polynomial of `(1 + y) ^ r`. -/
noncomputable def tay (r y : ℝ) : ℝ :=
  1 + r * y + r * (r - 1) / 2 * y ^ 2 + r * (r - 1) * (r - 2) / 6 * y ^ 3

/-- `(1 + y) ^ r` to third order, uniformly in the exponent. -/
theorem rpow_taylor (R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ r ∈ Icc 0 R, ∀ y, |y| ≤ 1 / 2 →
    |(1 + y) ^ r - tay r y| ≤ K * |y| ^ 4 := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1/2:ℝ)) (b := 1/2)).prod
    (isCompact_Icc (a := (-4:ℝ)) (b := R))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => (1 + p.1) ^ p.2) (by
      refine ContinuousOn.rpow (by fun_prop) (by fun_prop) fun p hp => Or.inl ?_
      have := hp.1.1
      change 1 + p.1 ≠ 0
      linarith)
  have pos : ∀ y : ℝ, |y| ≤ 1 / 2 → 0 < 1 + y := fun y hy => by linarith [(abs_le.1 hy).1]
  have b0 : ∀ t ∈ Icc (-4) R, ∀ y, |y| ≤ 1 / 2 → |(1 + y) ^ t| ≤ B := fun t ht y hy =>
    hB (y, t) ⟨⟨by linarith [(abs_le.1 hy).1], (abs_le.1 hy).2⟩, ht⟩
  by_cases hR : 0 ≤ R
  swap
  · exact ⟨0, le_rfl, fun r hr => absurd (hr.1.trans hr.2) hR⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b0 0 ⟨by norm_num, hR⟩ 0 (by norm_num))
  set M := R + 4 with hM
  have M0 : 0 ≤ M := by linarith
  have tM : ∀ t ∈ Icc (-4) R, |t| ≤ M := fun t ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have dr : ∀ t y : ℝ, |y| ≤ 1 / 2 → HasDerivAt (fun y => (1 + y) ^ t) (t * (1 + y) ^ (t - 1)) y :=
    fun t y hy => (((hasDerivAt_id y).const_add 1).rpow_const (p := t)
      (Or.inl (pos y hy).ne')).congr_deriv (by simp)
  have e1 : ∀ t ∈ Icc (-3) R, ∀ y, |y| ≤ 1 / 2 → |(1 + y) ^ t - 1| ≤ M * B * |y| ^ (0 + 1) :=
    fun t ht y hy => abs_le_of_deriv_le (f' := fun y => t * (1 + y) ^ (t - 1)) (by positivity)
      (fun y hy => (dr t y hy).sub_const 1) (by simp) (fun y hy => by
        rw [abs_mul, pow_zero, mul_one]
        have := b0 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
        have := tM t ⟨by linarith [ht.1], ht.2⟩
        gcongr) hy
  have e2 : ∀ t ∈ Icc (-2) R, ∀ y, |y| ≤ 1 / 2 →
      |(1 + y) ^ t - (1 + t * y)| ≤ M * (M * B) * |y| ^ (1 + 1) :=
    fun t ht y hy => abs_le_of_deriv_le (f' := fun y => t * ((1 + y) ^ (t - 1) - 1)) (by positivity)
      (fun y hy => ((dr t y hy).sub (((hasDerivAt_id y).const_mul t).const_add 1)).congr_deriv
        (by simp; ring)) (by simp) (fun y hy => by
        rw [abs_mul, mul_assoc M]
        have := e1 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
        have := tM t ⟨by linarith [ht.1], ht.2⟩
        gcongr) hy
  have e3 : ∀ t ∈ Icc (-1) R, ∀ y, |y| ≤ 1 / 2 →
      |(1 + y) ^ t - (1 + t * y + t * (t - 1) / 2 * y ^ 2)| ≤ M * (M * (M * B)) * |y| ^ (2 + 1) :=
    fun t ht y hy => abs_le_of_deriv_le
      (f' := fun y => t * ((1 + y) ^ (t - 1) - (1 + (t - 1) * y))) (by positivity)
      (fun y hy => ((dr t y hy).sub ((((hasDerivAt_id y).const_mul t).const_add 1).add
        ((hasDerivAt_pow 2 y).const_mul (t * (t - 1) / 2)))).congr_deriv
        (by simp; ring)) (by simp) (fun y hy => by
        rw [abs_mul, mul_assoc M]
        have := e2 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
        have := tM t ⟨by linarith [ht.1], ht.2⟩
        gcongr) hy
  refine ⟨M * (M * (M * (M * B))), by positivity, fun t ht y hy => ?_⟩
  exact abs_le_of_deriv_le (f := fun y => (1 + y) ^ t - tay t y) (n := 3)
      (f' := fun y => t * ((1 + y) ^ (t - 1) - (1 + (t - 1) * y + (t - 1) * (t - 1 - 1) / 2 * y ^ 2)))
      (by positivity)
      (fun y hy => ((dr t y hy).sub (((((hasDerivAt_id y).const_mul t).const_add 1).add
        ((hasDerivAt_pow 2 y).const_mul (t * (t - 1) / 2))).add
        ((hasDerivAt_pow 3 y).const_mul (t * (t - 1) * (t - 2) / 6)))).congr_deriv
        (by simp; ring)) (by simp [tay]) (fun y hy => by
        rw [abs_mul, mul_assoc M]
        have := e3 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy
        have := tM t ⟨by linarith [ht.1], ht.2⟩
        gcongr) hy

section
variable (r a x e C S u c t : ℝ)

/-- The factor other than the power. -/
noncomputable def fB : ℝ :=
  (2 * C ^ 2 + 2 * t * (C ^ 2 * x - S * C * e)) * (1 + t * (a * u)) * (1 + t * (a * c))
/-- The increment of the squared distance. -/
noncomputable def fy : ℝ := 2 * t * x + t ^ 2 * (x ^ 2 + e ^ 2)
/-- The coefficient of `t`. -/
noncomputable def m1 : ℝ := 2 * r * x * (2 * C ^ 2) + (2 * (C ^ 2 * x - S * C * e) +
  2 * C ^ 2 * (a * (u + c)))
/-- The coefficient of `t²`. -/
noncomputable def m2 : ℝ := (r * (x ^ 2 + e ^ 2) + 2 * r * (r - 1) * x ^ 2) * (2 * C ^ 2) +
  2 * r * x * (2 * (C ^ 2 * x - S * C * e) + 2 * C ^ 2 * (a * (u + c))) +
  (2 * (C ^ 2 * x - S * C * e) * (a * (u + c)) + 2 * C ^ 2 * (a ^ 2 * (u * c)))
/-- The coefficient of `t³`. -/
noncomputable def m3 : ℝ := (2 * r * (r - 1) * x * (x ^ 2 + e ^ 2) +
    4 / 3 * r * (r - 1) * (r - 2) * x ^ 3) * (2 * C ^ 2) +
  (r * (x ^ 2 + e ^ 2) + 2 * r * (r - 1) * x ^ 2) *
    (2 * (C ^ 2 * x - S * C * e) + 2 * C ^ 2 * (a * (u + c))) +
  2 * r * x * (2 * (C ^ 2 * x - S * C * e) * (a * (u + c)) + 2 * C ^ 2 * (a ^ 2 * (u * c))) +
  2 * (C ^ 2 * x - S * C * e) * (a ^ 2 * (u * c))
/-- The polynomial of higher order. -/
noncomputable def mR : ℝ :=
  let n := x ^ 2 + e ^ 2
  let r2 := r * (r - 1) / 2
  let r3 := r * (r - 1) * (r - 2) / 6
  let c1 := 2 * (C ^ 2 * x - S * C * e) + 2 * C ^ 2 * (a * (u + c))
  let c2 := 2 * (C ^ 2 * x - S * C * e) * (a * (u + c)) + 2 * C ^ 2 * (a ^ 2 * (u * c))
  let c3 := 2 * (C ^ 2 * x - S * C * e) * (a ^ 2 * (u * c))
  let p1 := 2 * r * x
  let p2 := r * n + 4 * r2 * x ^ 2
  let p3 := 4 * r2 * x * n + 8 * r3 * x ^ 3
  (r2 * n ^ 2 + r3 * (12 * x ^ 2 * n + 6 * t * x * n ^ 2 + t ^ 2 * n ^ 3)) * fB a x e C S u c t +
    (p1 * c3 + p2 * c2 + p3 * c1) + t * (p2 * c3 + p3 * c2) + t ^ 2 * (p3 * c3)

lemma tay_mul : tay r (fy x e t) * fB a x e C S u c t =
    2 * C ^ 2 + t * m1 r a x e C S u c + t ^ 2 * m2 r a x e C S u c + t ^ 3 * m3 r a x e C S u c +
      t ^ 4 * mR r a x e C S u c t := by
  simp only [tay, fy, fB, m1, m2, m3, mR]; ring

end

/-- The expansion at one pair of directions, uniformly for bounded data. -/
theorem point_taylor (R K : ℝ) (hR : 0 ≤ R) (hK : 1 ≤ K) :
    ∃ A, 0 ≤ A ∧ ∃ t₀ > 0, ∀ r ∈ Icc 0 R, ∀ a x e C S u c t : ℝ,
    |a| ≤ K → |x| ≤ K → |e| ≤ K → |C| ≤ 1 → |S| ≤ 1 → |u| ≤ 1 → |c| ≤ 1 → |t| ≤ t₀ →
    |(1 + fy x e t) ^ r * fB a x e C S u c t - (2 * C ^ 2 + t * m1 r a x e C S u c +
      t ^ 2 * m2 r a x e C S u c + t ^ 3 * m3 r a x e C S u c)| ≤ A * t ^ 4 := by
  obtain ⟨B, B0, hB⟩ := rpow_taylor R
  let F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (mR p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2,
     fB p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2, 0)
  have hF : Continuous F := by
    simp only [F, mR, fB]; fun_prop
  set M := R + K with hM
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) M).exists_bound_of_continuousOn
    hF.continuousOn
  have K0 : 0 < K := by linarith
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp; positivity))
  refine ⟨B * (4 * K ^ 2) ^ 4 * D + D, by positivity, 1 / (8 * K ^ 2), by positivity,
    fun r hr a x e C S u c t ha hx he hC hS hu hc ht => ?_⟩
  have t1 : |t| ≤ 1 := ht.trans (by
    rw [div_le_one (by positivity)]; nlinarith)
  have ns : ∀ z : ℝ, |z| ≤ K → ‖z‖ ≤ M := fun z hz => hz.trans (by linarith)
  have hp := hD (r, a, x, e, C, S, u, c, t) (by
    rw [mem_closedBall_zero_iff]
    refine max_le ?_ (max_le (ns _ ha) (max_le (ns _ hx) (max_le (ns _ he) (max_le (ns _ (hC.trans hK))
      (max_le (ns _ (hS.trans hK)) (max_le (ns _ (hu.trans hK)) (max_le (ns _ (hc.trans hK))
        (ns _ (t1.trans hK)))))))))
    rw [Real.norm_of_nonneg hr.1]; linarith [hr.2])
  have h1 : |mR r a x e C S u c t| ≤ D := (le_max_left _ _).trans hp
  have h2 : |fB a x e C S u c t| ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hy : |fy x e t| ≤ 4 * K ^ 2 * |t| := by
    have x2 : x ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; gcongr
    have e2 : e ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; gcongr
    calc _ ≤ |2 * t * x| + |t ^ 2 * (x ^ 2 + e ^ 2)| := abs_add_le _ _
      _ = 2 * |t| * |x| + |t| * |t| * (x ^ 2 + e ^ 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + e ^ 2), abs_pow,
            abs_two]; ring
      _ ≤ 2 * |t| * K + 1 * |t| * (K ^ 2 + K ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) (by nlinarith : 0 ≤ K ^ 2 - K)]
  have hy2 : |fy x e t| ≤ 1 / 2 := hy.trans (by
    rw [le_div_iff₀ (by positivity)] at ht; linarith)
  have h3 := hB r hr _ hy2
  have e : (1 + fy x e t) ^ r * fB a x e C S u c t - (2 * C ^ 2 + t * m1 r a x e C S u c +
      t ^ 2 * m2 r a x e C S u c + t ^ 3 * m3 r a x e C S u c) =
      ((1 + fy x e t) ^ r - tay r (fy x e t)) * fB a x e C S u c t +
        t ^ 4 * mR r a x e C S u c t := by
    rw [sub_mul, tay_mul]; ring
  have t4 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  calc _ ≤ B * (4 * K ^ 2 * |t|) ^ 4 * D + t ^ 4 * D := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          have := h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 4) B0)
          exact mul_le_mul this h2 (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_pow, t4]; ring

end FixedWidths
