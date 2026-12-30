module

public import Mathlib

@[expose] public section

/-!
# Second-order bounds on the unit ball

`Bd f f' M D` says that `f` has derivative `f'`, that `|f| ≤ M`, `‖f'‖ ≤ M D` on the closed unit
ball, and that `f'` is Lipschitz there with constant `M D²`. The class is stable under products
and under real powers of nonnegative functions, and controls the first-order Taylor remainder.
-/

open Real Metric

namespace FixedWidths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform second-order bounds on the closed unit ball. -/
structure Bd (f : E → ℝ) (f' : E → E →L[ℝ] ℝ) (M D : ℝ) : Prop where
  deriv : ∀ p, HasFDerivAt f (f' p) p
  val : ∀ p, ‖p‖ ≤ 1 → |f p| ≤ M
  d1 : ∀ p, ‖p‖ ≤ 1 → ‖f' p‖ ≤ M * D
  lip : ∀ p p', ‖p‖ ≤ 1 → ‖p'‖ ≤ 1 → ‖f' p - f' p'‖ ≤ M * D ^ 2 * ‖p - p'‖

namespace Bd

variable {f g : E → ℝ} {f' g' : E → E →L[ℝ] ℝ} {M M' D D' R : ℝ}

lemma nonneg (H : Bd f f' M D) : 0 ≤ M := (abs_nonneg _).trans (H.val 0 (by simp))

lemma mono (H : Bd f f' M D) (hM : M ≤ M') (h0 : 0 ≤ D) (hD : D ≤ D') : Bd f f' M' D' where
  deriv := H.deriv
  val p hp := (H.val p hp).trans hM
  d1 p hp := (H.d1 p hp).trans (by have := H.nonneg; have := H.nonneg.trans hM; gcongr)
  lip p p' hp hp' := (H.lip p p' hp hp').trans (by have := H.nonneg; have := H.nonneg.trans hM; gcongr)

/-- Mean value estimate on a ball around the origin. -/
lemma mvt {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ} (hf : ∀ p, HasFDerivAt f (f' p) p)
    (hC : ∀ p, ‖p‖ ≤ R → ‖f' p‖ ≤ C) {p p' : E} (hp : ‖p‖ ≤ R) (hp' : ‖p'‖ ≤ R) :
    |f p - f p'| ≤ C * ‖p - p'‖ :=
  (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hf x).hasFDerivWithinAt) (fun x hx => hC x (by simpa using hx))
    (by simpa using hp') (by simpa using hp)

lemma sub_le (H : Bd f f' M D) {p p' : E} (hp : ‖p‖ ≤ 1) (hp' : ‖p'‖ ≤ 1) :
    |f p - f p'| ≤ M * D * ‖p - p'‖ := mvt H.deriv H.d1 hp hp'

/-- The Lipschitz bound for the first-order Taylor remainder. -/
lemma taylor (H : Bd f f' M D) (hR : R ≤ 1) {p p' : E} (hp : ‖p‖ ≤ R) (hp' : ‖p'‖ ≤ R) :
    |(f p - f 0 - f' 0 p) - (f p' - f 0 - f' 0 p')| ≤ M * D ^ 2 * R * ‖p - p'‖ := by
  have hM := H.nonneg
  refine mvt (f := fun p => f p - f 0 - f' 0 p) (f' := fun p => f' p - f' 0) (R := R)
    (fun p => ((H.deriv p).sub_const _).sub (f' 0).hasFDerivAt) (fun p hp => ?_) hp hp'
  have := H.lip p 0 (hp.trans hR) (by simp)
  rw [sub_zero] at this
  exact this.trans (by gcongr)

lemma mul (H : Bd f f' M D) (G : Bd g g' M' D) (hD : 0 ≤ D) :
    Bd (fun p => f p * g p) (fun p => f p • g' p + g p • f' p) (M * M') (2 * D) := by
  have hM := H.nonneg
  have hM' := G.nonneg
  refine ⟨fun p => (H.deriv p).mul (G.deriv p), fun p hp => ?_, fun p hp => ?_,
    fun p p' hp hp' => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (H.val p hp) (G.val p hp) (abs_nonneg _) hM
  · calc _ ≤ |f p| * ‖g' p‖ + |g p| * ‖f' p‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]; rfl
      _ ≤ M * (M' * D) + M' * (M * D) := by
          gcongr
          exacts [H.val p hp, G.d1 p hp, G.val p hp, H.d1 p hp]
      _ = _ := by ring
  · have e : f p • g' p + g p • f' p - (f p' • g' p' + g p' • f' p') =
        (f p - f p') • g' p + f p' • (g' p - g' p') + ((g p - g p') • f' p +
          g p' • (f' p - f' p')) := by module
    rw [e]
    calc _ ≤ (|f p - f p'| * ‖g' p‖ + |f p'| * ‖g' p - g' p'‖) +
          (|g p - g p'| * ‖f' p‖ + |g p'| * ‖f' p - f' p'‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
            ((norm_add_le _ _).trans ?_)) <;> rw [norm_smul, norm_smul] <;> rfl
      _ ≤ (M * D * ‖p - p'‖ * (M' * D) + M * (M' * D ^ 2 * ‖p - p'‖)) +
          (M' * D * ‖p - p'‖ * (M * D) + M' * (M * D ^ 2 * ‖p - p'‖)) := by
          gcongr
          exacts [H.sub_le hp hp', G.d1 p hp, H.val p' hp', G.lip p p' hp hp',
            G.sub_le hp hp', H.d1 p hp, G.val p' hp', H.lip p p' hp hp']
      _ = _ := by ring

lemma affine (c : ℝ) (l : E →L[ℝ] ℝ) (hM : |c| + ‖l‖ ≤ M) (hD : 1 ≤ D) :
    Bd (fun p => c + l p) (fun _ => l) M D where
  deriv p := by simpa using l.hasFDerivAt.const_add c
  val p hp := by
    refine (abs_add_le _ _).trans (le_trans ?_ hM)
    gcongr
    exact (l.le_opNorm p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  d1 p _ := by
    have h0 : ‖l‖ ≤ M := by linarith [abs_nonneg c]
    exact h0.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h0) hD)
  lip p p' _ _ := by
    have h0 : 0 ≤ M := (add_nonneg (abs_nonneg c) (norm_nonneg l)).trans hM
    rw [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)

lemma rpow_sub_le {r A x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hxA : x ≤ A) (hy : 0 ≤ y)
    (hyA : y ≤ A) : |x ^ r - y ^ r| ≤ r * A ^ (r - 1) * |x - y| := by
  have := (convex_Icc 0 A).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun x => x ^ r) (f' := fun x => r * x ^ (r - 1)) (C := r * A ^ (r - 1))
    (fun x _ => (hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg hx.1 _))]
      have := hx.1
      have := hx.2
      gcongr) ⟨hy, hyA⟩ ⟨hx, hxA⟩
  simpa using this

/-- Real powers: the derivative bounds of `N` are measured in units of `A / r`. -/
lemma rpow {N : E → ℝ} {N' : E → E →L[ℝ] ℝ} {A r : ℝ} (hr : 2 ≤ r) (hA : 0 < A) (hD : 0 ≤ D)
    (hd : ∀ p, HasFDerivAt N (N' p) p) (h0 : ∀ p, 0 ≤ N p) (hNA : ∀ p, ‖p‖ ≤ 1 → N p ≤ A)
    (h1 : ∀ p, ‖p‖ ≤ 1 → ‖N' p‖ ≤ A / r * D)
    (h2 : ∀ p p', ‖p‖ ≤ 1 → ‖p'‖ ≤ 1 → ‖N' p - N' p'‖ ≤ A / r * D ^ 2 * ‖p - p'‖) :
    Bd (fun p => N p ^ r) (fun p => (r * N p ^ (r - 1)) • N' p) (A ^ r) (2 * D) := by
  have hr0 : 0 < r := by linarith
  have e1 : A ^ (r - 1) * A = A ^ r := by rw [← rpow_add_one hA.ne']; congr 1; ring
  have e2 : A ^ (r - 2) * A = A ^ (r - 1) := by rw [← rpow_add_one hA.ne']; congr 1; ring
  have hAr : 0 ≤ A ^ r := by positivity
  have hv : ∀ p, ‖p‖ ≤ 1 → N p ^ (r - 1) ≤ A ^ (r - 1) := fun p hp =>
    rpow_le_rpow (h0 p) (hNA p hp) (by linarith)
  refine ⟨fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p p' hp hp' => ?_⟩
  · exact (hasDerivAt_rpow_const (Or.inr (by linarith))).comp_hasFDerivAt p (hd p)
  · rw [abs_of_nonneg (rpow_nonneg (h0 p) _)]
    exact rpow_le_rpow (h0 p) (hNA p hp) hr0.le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0.le (rpow_nonneg (h0 p) _))]
    calc _ ≤ r * A ^ (r - 1) * (A / r * D) := by
          have := hv p hp
          gcongr
          exact h1 p hp
      _ = A ^ r * D := by rw [← e1]; field_simp
      _ ≤ _ := by nlinarith [mul_nonneg hAr hD]
  · have hN : |N p - N p'| ≤ A / r * D * ‖p - p'‖ := mvt hd h1 hp hp'
    have hpow : |N p ^ (r - 1) - N p' ^ (r - 1)| ≤
        (r - 1) * A ^ (r - 2) * (A / r * D * ‖p - p'‖) := by
      have := rpow_sub_le (r := r - 1) (by linarith) (h0 p) (hNA p hp) (h0 p') (hNA p' hp')
      rw [show r - 1 - 1 = r - 2 by ring] at this
      exact this.trans (mul_le_mul_of_nonneg_left hN
        (mul_nonneg (by linarith) (by positivity)))
    have e : (r * N p ^ (r - 1)) • N' p - (r * N p' ^ (r - 1)) • N' p' =
        (r * (N p ^ (r - 1) - N p' ^ (r - 1))) • N' p + (r * N p' ^ (r - 1)) • (N' p - N' p') := by
      module
    rw [e]
    calc _ ≤ r * |N p ^ (r - 1) - N p' ^ (r - 1)| * ‖N' p‖ +
          r * N p' ^ (r - 1) * ‖N' p - N' p'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr0,
            abs_of_nonneg (mul_nonneg hr0.le (rpow_nonneg (h0 p') _))]
      _ ≤ r * ((r - 1) * A ^ (r - 2) * (A / r * D * ‖p - p'‖)) * (A / r * D) +
          r * A ^ (r - 1) * (A / r * D ^ 2 * ‖p - p'‖) := by
          have : 0 ≤ r - 1 := by linarith
          have h3 := hv p' hp'
          have h4 := h1 p hp
          have h5 := h2 p p' hp hp'
          have h6 := rpow_nonneg (h0 p') (r - 1)
          refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hpow hr0.le) h4
            (norm_nonneg _) (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left h3 hr0.le) h5
            (norm_nonneg _) (by positivity))
      _ = ((r - 1) / r + 1) * (A ^ r * D ^ 2 * ‖p - p'‖) := by
          rw [← e1, ← e2]; field_simp
      _ ≤ 4 * (A ^ r * D ^ 2 * ‖p - p'‖) := by
          gcongr
          have : (r - 1) / r ≤ 1 := (div_le_one hr0).mpr (by linarith)
          linarith
      _ = _ := by ring

end Bd

end FixedWidths
