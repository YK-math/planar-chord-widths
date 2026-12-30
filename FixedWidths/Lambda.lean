module

public import FixedWidths.Inverse

@[expose] public section

/-!
# The right inverse as an operator into scaled jets

`Lam` maps a continuous function `G` to a scaled two-jet `w` with `L w = G - P G`, where `P` is the
projection to the resonant frequency, and `‖w‖ ≤ C j ‖G‖`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- The embedding of the first component. -/
noncomputable def in1 : ℝ →L[ℝ] VecJet := ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)
/-- The embedding of the second component. -/
noncomputable def in2 : ℝ →L[ℝ] VecJet :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
/-- The embedding of the third component. -/
noncomputable def in3 : ℝ →L[ℝ] VecJet :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)

@[simp] lemma in1_apply (t : ℝ) : in1 t = (t, 0, 0) := rfl
@[simp] lemma in2_apply (t : ℝ) : in2 t = (0, t, 0) := rfl
@[simp] lemma in3_apply (t : ℝ) : in3 t = (0, 0, t) := rfl

lemma norm_in1 : ‖in1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
  simp [Prod.norm_def]
lemma norm_in2 : ‖in2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
  simp [Prod.norm_def]
lemma norm_in3 : ‖in3‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
  simp [Prod.norm_def]

section jet

/-- `∫_0^x f`. -/
noncomputable def iF (x : ℝ) : YS →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0:ℝ)..x, f (t : Circ)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp (AddCircle.continuous_mk' π)).intervalIntegrable _ _)
        ((g.continuous.comp (AddCircle.continuous_mk' π)).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_const_mul c _ } |x|
    (fun f => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := ‖f‖)
        (f := fun t : ℝ => f (t : Circ)) (fun t _ => f.norm_coe_le_norm _)
      rw [sub_zero, mul_comm] at this
      exact this)

lemma iF_apply (x : ℝ) (f : YS) : iF x f = ∫ t in (0:ℝ)..x, f (t : Circ) := rfl

/-- The components of a jet field. -/
noncomputable def c1 : JS →L[ℝ] YS := postL (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
/-- The components of a jet field. -/
noncomputable def c2 : JS →L[ℝ] YS :=
  postL ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
/-- The components of a jet field. -/
noncomputable def c3 : JS →L[ℝ] YS :=
  postL ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The defect in `f(x) - f(0) = j ∫_0^x g`. -/
noncomputable def dF (j x : ℝ) (f g : JS →L[ℝ] YS) : JS →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ (x : Circ) : YS →L[ℝ] ℝ) -
    (ContinuousMap.evalCLM ℝ ((0:ℝ) : Circ) : YS →L[ℝ] ℝ)).comp f -
    j • (iF x).comp g

lemma dF_apply (j x : ℝ) (f g : JS →L[ℝ] YS) (w : JS) : dF j x f g w =
    f w (x : Circ) - f w ((0:ℝ) : Circ) - j * ∫ t in (0:ℝ)..x, g w (t : Circ) := rfl

lemma dF_eq_zero {j : ℝ} {w : JS} {f g : JS →L[ℝ] YS}
    (h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f w (t : Circ)) (j * g w (t : Circ)) t) (x : ℝ) :
    dF j x f g w = 0 := by
  have hc : Continuous fun t : ℝ => g w (t : Circ) :=
    (g w).continuous.comp (AddCircle.continuous_mk' π)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => h t)
    ((hc.const_mul j).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  rw [dF_apply, this]; ring

lemma hasDerivAt_of_dF {j : ℝ} {w : JS} {f g : JS →L[ℝ] YS}
    (h : ∀ x, dF j x f g w = 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f w (t : Circ)) (j * g w (t : Circ)) t := by
  have hc : Continuous fun t : ℝ => g w (t : Circ) :=
    (g w).continuous.comp (AddCircle.continuous_mk' π)
  have e : (fun t : ℝ => f w (t : Circ)) =
      fun x => f w ((0:ℝ) : Circ) + j * ∫ t in (0:ℝ)..x, g w (t : Circ) := by
    ext x; have := h x; rw [dF_apply] at this; linarith
  rw [e]
  exact ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul j).const_add _

lemma isJet_iff {j : ℝ} {w : JS} :
    IsJet j w ↔ (∀ x, dF j x c1 c2 w = 0) ∧ ∀ x, dF j x c2 c3 w = 0 :=
  ⟨fun h => ⟨dF_eq_zero h.d1, dF_eq_zero h.d2⟩,
    fun h => ⟨hasDerivAt_of_dF h.1, hasDerivAt_of_dF h.2⟩⟩

end jet

lemma Reg.q2 {j r : ℝ} (H : Reg j r) : 2 < 2 * r + 3 := by linarith [H.r0]

section
variable {j r : ℝ} (H : Reg j r)

/-- The linearised operator at the disc. -/
noncomputable def opL : JS →L[ℝ] YS :=
  LinearMap.mkContinuous
    { toFun := opN H 0
      map_add' := opN_add H 0
      map_smul' := fun c w => opN_smul H c 0 w } opC
    (fun w => norm_opN_le H (by simp) w)

@[simp] lemma opL_apply (w : JS) : opL H w = opN H 0 w := rfl

include H in
lemma Zk_ne : Zk r ≠ 0 := by
  have h0 := H.j0
  have := Zk_ge H.j1 H.hi (by linarith [H.r2])
  have h4 : 0 < (4:ℝ) ^ r / (2 * j) := by positivity
  linarith

lemma opL_in3 (f : YS) : opL H (postL in3 f) = f := by
  ext x
  rw [opL_apply, opN_apply]
  have e : ∫ s in -π..π, gI j r s (pt 0 x s) (pt (postL in3 f) x s) = f x * Zk r := by
    rw [Zk, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [pt_zero]
    simp only [gI, nI_zero, map_zero, add_zero, mul_one, beta_apply, rhoT_apply, pt,
      postL_apply, in3_apply, mul_zero]
    ring
  rw [e]
  field_simp [Zk_ne H]

variable {h : ℕ} (hh : 1 ≤ h) (hr : Phi (2 * r + 3) (2 * h) = 0)

/-- The first two components of the inverse. -/
noncomputable def lam0 : YS →L[ℝ] JS :=
  (postL in1).comp (mult1 H.q2 hh hr).mulR +
    (postL in2).comp (mult2 H.q2 hh hr).mulR

/-- The third component. -/
noncomputable def lam3 : YS →L[ℝ] YS :=
  ContinuousLinearMap.id ℝ YS - prP h - (opL H).comp (lam0 H hh hr)

/-- The inverse operator. -/
noncomputable def Lam : YS →L[ℝ] JS := lam0 H hh hr + (postL in3).comp (lam3 H hh hr)

lemma opL_Lam (G : YS) : opN H 0 (Lam H hh hr G) = G - prP h G := by
  rw [← opL_apply]
  change opL H (lam0 H hh hr G + postL in3 (lam3 H hh hr G)) = _
  rw [map_add, opL_in3]
  change opL H (lam0 H hh hr G) + (G - prP h G - opL H (lam0 H hh hr G)) = _
  abel

lemma lam0_cosY (hj : j = 2 * h) (n : ℤ) (a : ℝ) : lam0 H hh hr (cosY n a) =
    muS (2 * r + 3) h n • (mode j n a - postL in3 (c3 (mode j n a))) := by
  refine ContinuousMap.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  have e1 := (mult1 H.q2 hh hr).mulR_cosY n a x
    (by simp only [muS_neg, Complex.conj_ofReal])
  have e2 := (mult2 H.q2 hh hr).mulR_cosY n a x (by
    simp only [muS_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
    push_cast; ring)
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  change in1 ((mult1 H.q2 hh hr).mulR (cosY n a) (x : Circ)) +
    in2 ((mult2 H.q2 hh hr).mulR (cosY n a) (x : Circ)) =
    muS (2 * r + 3) h n • (mode j n a (x : Circ) - in3 (mode j n a (x : Circ)).2.2)
  have e3 : ∀ c t : ℝ, ((c:ℂ) * Complex.I * Complex.exp ((t:ℂ) * Complex.I)).re =
      -(c * sin t) := fun c t => by
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im]; ring
  rw [e1, e2, mode_coe, e3, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [in1_apply, in2_apply, in3_apply, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk,
    smul_eq_mul, hj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

lemma Lam_cosY (hj : j = 2 * h) (n : ℤ) (a : ℝ) :
    Lam H hh hr (cosY n a) = muS (2 * r + 3) h n • mode j n a := by
  have h0 := H.j0
  have e : opL H (mode j n a) =
      (Phi (2 * r + 3) (2 * n).natAbs / j ^ 2) • cosY n a := by
    ext x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    exact opN_mode H n a x (Zk_ne H)
  have e3 : lam3 H hh hr (cosY n a) = muS (2 * r + 3) h n • c3 (mode j n a) := by
    change cosY n a - prP h (cosY n a) - opL H (lam0 H hh hr (cosY n a)) = _
    rw [lam0_cosY H hh hr hj, map_smul, map_sub, opL_in3, e, prP_cosY, smul_sub, smul_smul]
    unfold muS
    split_ifs with hn
    · simp
    · have hP : Phi (2 * r + 3) (2 * n).natAbs ≠ 0 := fun h0' => by
        have := Phi_abs_ge (q := 2 * r + 3) (by linarith [H.r0]) hr n.natAbs
        rw [show 2 * n.natAbs = (2 * n).natAbs by simp [Int.natAbs_mul], h0', abs_zero,
          mul_zero] at this
        have h2 : (2 * ((n.natAbs : ℕ):ℝ)) ^ 2 = (2 * h) ^ 2 := by
          linarith [abs_eq_zero.mp (le_antisymm this (abs_nonneg _))]
        rw [sq_eq_sq₀ (by positivity) (by positivity)] at h2
        exact hn (by exact_mod_cast (mul_left_cancel₀ two_ne_zero h2))
      have : (2 * (h:ℝ)) ^ 2 / Phi (2 * r + 3) (2 * n).natAbs *
          (Phi (2 * r + 3) (2 * n).natAbs / j ^ 2) = 1 := by
        rw [hj] at h0 ⊢; field_simp
      rw [this]; simp
  change lam0 H hh hr (cosY n a) + postL in3 (lam3 H hh hr (cosY n a)) = _
  rw [e3, lam0_cosY H hh hr hj, map_smul, smul_sub, sub_add_cancel]

lemma isJet_Lam (hj : j = 2 * h) (G : YS) : IsJet j (Lam H hh hr G) := by
  have m : ∀ n a, IsJet j (Lam H hh hr (cosY n a)) := fun n a => by
    rw [Lam_cosY H hh hr hj]; exact (isJet_mode H.j0 n a).smul _
  rw [isJet_iff]
  constructor <;> intro x
  · have : (dF j x c1 c2).comp (Lam H hh hr) = 0 :=
      ext_cosY fun n a => (isJet_iff.mp (m n a)).1 x
    exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this
  · have : (dF j x c2 c3).comp (Lam H hh hr) = 0 :=
      ext_cosY fun n a => (isJet_iff.mp (m n a)).2 x
    exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this

/-- The constant of the inverse. -/
noncomputable def lamC : ℝ := 2 * invA + 3 + opC * (2 * invA)

lemma lamC_pos : 0 < lamC := by
  have := invA_pos; have := opC_pos; unfold lamC; positivity

theorem norm_Lam_le (hj : j = 2 * h) (G : YS) : ‖Lam H hh hr G‖ ≤ lamC * j * ‖G‖ := by
  have hA := invA_pos
  have hC := opC_pos
  have hj1 := H.j1
  have hG := norm_nonneg G
  have n0 : ‖lam0 H hh hr G‖ ≤ 2 * invA * j * ‖G‖ := by
    refine (norm_add_le _ _).trans ?_
    have a1 := (norm_postL_le norm_in1 _).trans
      ((mult1 H.q2 hh hr).norm_mulR_le G)
    have a2 := (norm_postL_le norm_in2 _).trans
      ((mult2 H.q2 hh hr).norm_mulR_le G)
    exact (add_le_add a1 a2).trans_eq (by rw [hj]; ring)
  have n3 : ‖lam3 H hh hr G‖ ≤ 3 * ‖G‖ + opC * (2 * invA * j * ‖G‖) := by
    change ‖G - prP h G - opN H 0 (lam0 H hh hr G)‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sub_le _ _).trans (by linarith [norm_prP_le h G])
    · exact (norm_opN_le H (by simp) _).trans (mul_le_mul_of_nonneg_left n0 hC.le)
  have n4 : ‖G‖ ≤ j * ‖G‖ := le_mul_of_one_le_left hG hj1
  calc _ ≤ ‖lam0 H hh hr G‖ + ‖postL in3 (lam3 H hh hr G)‖ := norm_add_le _ _
    _ ≤ 2 * invA * j * ‖G‖ + (3 * (j * ‖G‖) + opC * (2 * invA * j * ‖G‖)) := by
        refine add_le_add n0 ((norm_postL_le norm_in3 _).trans (n3.trans ?_))
        linarith
    _ = _ := by unfold lamC; ring

end

end FixedWidths
