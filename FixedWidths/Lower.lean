module

public import FixedWidths.Construct
public import FixedWidths.Vandermonde
public import FixedWidths.Scale

@[expose] public section

/-!
# The lower half of the threshold

If the simultaneous approximation error of `k` distinct directions at a large resonant frequency
is at most a constant times `j ^ 3 δ`, two different convex bodies within `δ` of the unit disc have
the same chord measure and the same widths in all `k` directions.
-/

open Real Set

namespace FixedWidths

section
variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j r : ℝ) (h : ℕ)

/-- The phase of the resonant mode. -/
noncomputable def phB : ℝ := -(j * θ 0) - π / 2
/-- The phase of the corrections. -/
noncomputable def phK : ℝ := -(2 * (j * θ 0)) - π / 2
/-- The resonant mode `sin (j (x - θ_0))`. -/
noncomputable def lPhi : JS := mode j h (phB θ j)
/-- The corrections. -/
noncomputable def lPsi : (Fin k → ℝ × ℝ) →L[ℝ] JS :=
  comb (fun t => mode j ((2 * h + (t + 1) : ℕ) : ℤ) (phK θ j))
    (fun t => mode j ((2 * h + (t + 1) : ℕ) : ℤ) (phK θ j - π / 2))
/-- The responses. -/
noncomputable def lOm : (Fin k → ℝ × ℝ) →L[ℝ] JS :=
  comb (fun t => om j r h (t + 1) (phB θ j) (phK θ j))
    (fun t => om j r h (t + 1) (phB θ j) (phK θ j - π / 2))
/-- The two modes at the double frequency. -/
noncomputable def lC : (ℝ × ℝ) →L[ℝ] JS :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (mode j ((2 * h : ℕ) : ℤ) (phB θ j)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2))
/-- The coefficient at the resonant frequency. -/
noncomputable def betaC : ℝ :=
  mixed (2 * r + 3) (2 * (2 * h : ℕ)) (-(2 * h : ℕ)) / (2 * j ^ 4)
/-- The normalised coefficients. -/
noncomputable def lP : YS →L[ℝ] (ℝ × ℝ) := (betaC j r h)⁻¹ • (p1 h).prod (p2 h)
/-- The nearest integers. -/
noncomputable def nearInt (i : Fin k) : ℤ := round (j * ((θ i - θ 0) / π))
/-- The defects. -/
noncomputable def defect (i : Fin k) : ℝ := j * (θ i - θ 0) - nearInt θ j i * π
/-- The main part of the evaluation matrix. -/
noncomputable def lM : (Fin k → ℝ × ℝ) →L[ℝ] (Fin k → ℝ) :=
  comb (fun t i => -(cos (nearInt θ j i * π) * (respMinus (2 * r + 3) (2 * h) (t + 1) / j *
      cos (2 * ((t : ℕ) + 1 : ℕ) * θ i))))
    (fun t i => -(cos (nearInt θ j i * π) * (respMinus (2 * r + 3) (2 * h) (t + 1) / j *
      sin (2 * ((t : ℕ) + 1 : ℕ) * θ i))))
/-- The error of the evaluation matrix. -/
noncomputable def lD : (Fin k → ℝ × ℝ) →L[ℝ] (Fin k → ℝ) :=
  (ev θ).comp (lOm θ j r h) - lM θ j r h

variable {j r h}

omit [NeZero k] in
lemma abs_comp_le (u : Fin k → ℝ) {K : ℝ} (hK : 0 ≤ K) (hu : ∀ i, |u i| ≤ K) : ‖u‖ ≤ K :=
  (pi_norm_le_iff_of_nonneg hK).mpr hu

lemma abs_defect_le (h0 : 0 < j) (hj : j = ((2 * h : ℕ) : ℝ)) (i : Fin k) :
    |defect θ j i| ≤ π * resonance θ (2 * h) := by
  have h1 := le_resonance θ (2 * h) i
  rw [← hj, distInt] at h1
  have e : defect θ j i = π * (j * ((θ i - θ 0) / π) - nearInt θ j i) := by
    unfold defect; field_simp
  rw [e, abs_mul, abs_of_pos pi_pos]
  exact mul_le_mul_of_nonneg_left h1 pi_pos.le

lemma lPhi_dir (hj : j = 2 * h) (i : Fin k) :
    (lPhi θ j h (θ i : Circ)).1 = cos (nearInt θ j i * π) * sin (defect θ j i) := by
  rw [lPhi, mode_coe]
  simp only [phB]
  rw [show 2 * ((h : ℤ) : ℝ) * θ i + (-(j * θ 0) - π / 2) =
    defect θ j i + nearInt θ j i * π - π / 2 by rw [defect, hj]; push_cast; ring, cos_sub_pi_div_two,
    sin_add, sin_int_mul_pi]
  ring

lemma abs_lPhi_dir (hj : j = 2 * h) (i : Fin k) :
    |(lPhi θ j h (θ i : Circ)).1| ≤ |defect θ j i| := by
  rw [lPhi_dir θ hj, abs_mul]
  have h1 : |cos (nearInt θ j i * π)| ≤ 1 := abs_cos_le_one _
  have h2 : |sin (defect θ j i)| ≤ |defect θ j i| := abs_sin_le_abs
  calc _ ≤ 1 * |defect θ j i| := by gcongr
    _ = _ := one_mul _

lemma lPhi_max (h0 : 0 < j) (hj : j = 2 * h) :
    (lPhi θ j h (((-phB θ j) / j : ℝ) : Circ)).1 = 1 := by
  rw [lPhi, mode_coe]
  simp only
  rw [show 2 * ((h : ℤ) : ℝ) * (-phB θ j / j) + phB θ j = 0 by
    rw [show 2 * ((h : ℤ) : ℝ) = j by rw [hj]; push_cast; ring]; field_simp; ring, cos_zero]

/-- The entries of the response at a direction. -/
lemma om_dir (hj : j = 2 * h) (s : ℕ) (i : Fin k) (a : ℝ) :
    |(om j r h s (phB θ j) (phK θ j + a) (θ i : Circ)).1 -
      -(cos (nearInt θ j i * π) * (respMinus (2 * r + 3) (2 * h) s / j * cos (2 * s * θ i + a)))| ≤
      |respPlus (2 * r + 3) (2 * h) s / j| +
        |respMinus (2 * r + 3) (2 * h) s / j| * |defect θ j i| := by
  set P := respPlus (2 * r + 3) (2 * h) s / j
  set M := respMinus (2 * r + 3) (2 * h) s / j
  have e : (om j r h s (phB θ j) (phK θ j + a) (θ i : Circ)).1 =
      -(P * cos (2 * ((3 * h + s : ℕ) : ℤ) * θ i + (phK θ j + a + phB θ j)) +
        M * cos (2 * s * θ i + a + defect θ j i + nearInt θ j i * π)) := by
    change -(P * cos (2 * ((3 * h + s : ℕ) : ℤ) * θ i + (phK θ j + a + phB θ j)) +
      M * cos (2 * ((h + s : ℕ) : ℤ) * θ i + (phK θ j + a - phB θ j))) = _
    congr 4
    rw [defect, phK, phB, hj]; push_cast; ring
  rw [e, show ∀ x y z : ℝ, -(P * x + M * y) - -(z * (M * cos (2 * s * θ i + a))) =
    -(P * x) - M * (y - z * cos (2 * s * θ i + a)) by intros; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_sign_le _ _ _) (abs_nonneg _)

lemma norm_lD_le (hj : j = 2 * h) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (t : Fin k) i, |respPlus (2 * r + 3) (2 * h) (t + 1) / j| +
        |respMinus (2 * r + 3) (2 * h) (t + 1) / j| * |defect θ j i| ≤ K)
    (a : Fin k → ℝ × ℝ) : ‖lD θ j r h a‖ ≤ 2 * k * K * ‖a‖ := by
  have e : lD θ j r h a = ev θ (lOm θ j r h a) - lM θ j r h a := rfl
  rw [e, lOm, map_comb, lM, comb_sub]
  refine norm_comb_le hK0 (fun t => abs_comp_le _ hK0 fun i => ?_)
    (fun t => abs_comp_le _ hK0 fun i => ?_) a
  · have := om_dir (r := r) θ hj (t + 1) i 0
    rw [add_zero, add_zero] at this
    exact this.trans (hK t i)
  · have := om_dir (r := r) θ hj (t + 1) i (-(π / 2))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, cos_sub_pi_div_two] at this
    exact this.trans (hK t i)

/-- The right inverse of the evaluation matrix. -/
lemma exists_lR {CR c : ℝ} (hc : 0 < c)
    (hR : ∀ (φ c : ℝ) (A : Fin k → ℝ), 0 < c → (∀ r, c ≤ |A r|) →
      ∃ R : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ × ℝ), (∀ y, ‖R y‖ ≤ CR / c * ‖y‖) ∧
        ∀ y i, ∑ r : Fin k, A r * ((R y r).1 * sin (2 * ((r : ℕ) + 1 : ℕ) * (θ i + φ)) -
          (R y r).2 * cos (2 * ((r : ℕ) + 1 : ℕ) * (θ i + φ))) = y i)
    (hA : ∀ t : Fin k, c ≤ |respMinus (2 * r + 3) (2 * h) (t + 1) / j|) :
    ∃ R : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ × ℝ), (∀ y, ‖R y‖ ≤ CR / c * ‖y‖) ∧
      ∀ y, lM θ j r h (R y) = y := by
  obtain ⟨R, hR1, hR2⟩ := hR 0 c (fun t => respMinus (2 * r + 3) (2 * h) (t + 1) / j) hc hA
  -- the change of signs
  let Q : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi fun i =>
    (-cos (nearInt θ j i * π)) • ContinuousLinearMap.proj i
  let Z : (Fin k → ℝ × ℝ) →L[ℝ] (Fin k → ℝ × ℝ) := ContinuousLinearMap.pi fun t =>
    ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.proj t)
  have hQ : ∀ y, ‖Q y‖ ≤ ‖y‖ := fun y => abs_comp_le _ (norm_nonneg y) fun i => by
    change |-cos (nearInt θ j i * π) * y i| ≤ _
    rw [abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (norm_le_pi_norm y i)
  have hZ : ∀ a, ‖Z a‖ ≤ ‖a‖ := fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun t => by
      change ‖(-(a t).2, (a t).1)‖ ≤ _
      refine le_trans ?_ (norm_le_pi_norm a t)
      rw [Prod.norm_def, Prod.norm_def, norm_neg, max_comm]
  have hq : 0 ≤ CR / c := by
    by_contra hcon
    push Not at hcon
    have := (norm_nonneg _).trans (hR1 fun _ => 1)
    have h1 : 0 < ‖fun _ : Fin k => (1:ℝ)‖ := norm_pos_iff.mpr fun h0 => by
      have := congrFun h0 0; simp at this
    nlinarith
  refine ⟨Z.comp (R.comp Q), fun y => ?_, fun y => ?_⟩
  · exact (hZ _).trans ((hR1 _).trans (mul_le_mul_of_nonneg_left (hQ y) hq))
  · ext i
    have h1 := hR2 (Q y) i
    simp only [add_zero] at h1
    have h2 : Q y i = -cos (nearInt θ j i * π) * y i := rfl
    have h3 : lM θ j r h (Z (R (Q y))) i = -cos (nearInt θ j i * π) * Q y i := by
      rw [← h1, Finset.mul_sum, lM, comb_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      change -(R (Q y) t).2 * _ + (R (Q y) t).1 * _ = _
      ring
    change lM θ j r h (Z (R (Q y))) i = _
    rw [h3, h2]
    linear_combination y i * cos_int_sq (nearInt θ j i)

end

end FixedWidths
