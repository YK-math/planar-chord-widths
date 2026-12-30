module

public import FixedWidths.MixedNear
public import FixedWidths.LowerData

@[expose] public section

/-!
# The inverse off the frequency `j`, near a resonant exponent

`Lam` of `Lambda.lean`, with `NearRes (2 h) (2 r + 3)` in place of the resonance equation.
-/

open Real MeasureTheory Set

namespace FixedWidths.NearRes

lemma muS_bound {q : ℝ} (hq : 2 < q) {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) q) (n : ℤ) :
    ((1 + |2 * (n:ℝ) / (2 * h)|) * |muS q h n|) ^ 2 ≤ (2 * (h:ℝ)) ^ 2 *
      (1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by linarith
  unfold muS
  split_ifs with hn
  · simp; positivity
  have e : (2 * n).natAbs = 2 * n.natAbs := by simp [Int.natAbs_mul]
  rw [e]
  have g := hr.abs_ge hh hn
  have hN : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hN] at g
  set N := |(n:ℝ)| with hNdef
  have hN0 : 0 ≤ N := abs_nonneg _
  have hne : N ≠ h := by rw [← hN]; exact_mod_cast hn
  have hd : 0 < |N - h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have g2 : 2 * (N + h) * |N - h| ≤ |Phi q (2 * n.natAbs)| := by
    have : |(2 * N) ^ 2 - (2 * h) ^ 2| = 4 * (N + h) * |N - h| := by
      rw [show (2 * N) ^ 2 - (2 * (h:ℝ)) ^ 2 = 4 * (N + h) * (N - h) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    linarith
  have hP : 0 < |Phi q (2 * n.natAbs)| := lt_of_lt_of_le (by positivity) g2
  have b1 : (1 + |2 * (n:ℝ) / (2 * h)|) * |(2 * (h:ℝ)) ^ 2 / Phi q (2 * n.natAbs)| ≤
      2 * h / |N - h| := by
    have : |2 * (n:ℝ) / (2 * h)| = N / h := by
      rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hh0, ← hNdef]; field_simp
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (2 * (h:ℝ)) ^ 2)]
    calc _ = 4 * h * (N + h) / |Phi q (2 * n.natAbs)| := by field_simp; ring
      _ ≤ 4 * h * (N + h) / (2 * (N + h) * |N - h|) := by gcongr
      _ = _ := by field_simp; ring
  have b2 : 1 / (N - h) ^ 2 ≤ 1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2 := by
    push_cast
    rcases abs_cases (n:ℝ) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hNdef, e, ← sub_eq_add_neg]; linarith [show 0 ≤ 1 / ((n:ℝ) + h) ^ 2 by positivity]
    · rw [hNdef, e, show (-(n:ℝ) - h) ^ 2 = (n + h) ^ 2 by ring]
      linarith [show 0 ≤ 1 / ((n:ℝ) + -h) ^ 2 by positivity]
  calc _ ≤ (2 * h / |N - h|) ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
    _ = (2 * (h:ℝ)) ^ 2 * (1 / (N - h) ^ 2) := by rw [div_pow, sq_abs]; ring
    _ ≤ _ := by gcongr

section
variable {q : ℝ} (hq : 2 < q) {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) q)
include hq hh hr

lemma mult1 : IsMult (fun n => (muS q h n : ℂ)) (invA * (2 * h)) :=
  isMult_of_le hh fun n => (muS_bound hq hh hr n).trans' (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) ?_) 2
    linarith [abs_nonneg (2 * (n:ℝ) / (2 * h))])

lemma mult2 : IsMult (fun n => ((2 * (n:ℝ) / (2 * h) * muS q h n : ℝ) : ℂ) * Complex.I)
    (invA * (2 * h)) :=
  isMult_of_le hh fun n => (muS_bound hq hh hr n).trans' (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) 2
    linarith [abs_nonneg (2 * (n:ℝ) / (2 * h))])

end

section
variable {j r : ℝ} (H : Reg j r)

lemma opN_om {h s : ℕ} (hj : j = 2 * h) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hr : NearRes (2 * h) (2 * r + 3)) (b a : ℝ) :
    opN H 0 (om j r h s b a) =
      (-j⁻¹) • opB H (mode j ((2 * h + s : ℕ) : ℤ) a) (mode j h b) := by
  have h0 := H.j0
  have hP : Phi (2 * r + 3) (3 * (2 * h) + 2 * s) ≠ 0 :=
    hr.ne_zero (even_two_mul h) (by omega) ⟨3 * h + s, by ring⟩ (by omega)
  have hM : Phi (2 * r + 3) (2 * h + 2 * s) ≠ 0 :=
    hr.ne_zero (even_two_mul h) (by omega) ⟨h + s, by ring⟩ (by omega)
  have e1 : (2 * ((3 * h + s : ℕ) : ℤ)).natAbs = 3 * (2 * h) + 2 * s := by omega
  have e2 : (2 * ((h + s : ℕ) : ℤ)).natAbs = 2 * h + 2 * s := by omega
  have e3 : ((2 * h + s : ℕ) : ℤ) + (h : ℤ) = ((3 * h + s : ℕ) : ℤ) := by push_cast; ring
  have e4 : ((2 * h + s : ℕ) : ℤ) - (h : ℤ) = ((h + s : ℕ) : ℤ) := by push_cast; ring
  have e5 : 2 * ((2 * h + s : ℕ) : ℤ) = ((2 * (2 * h) + 2 * s : ℕ) : ℤ) := by push_cast; ring
  have e6 : 2 * (h : ℤ) = ((2 * h : ℕ) : ℤ) := by push_cast; ring
  have hjn : ((2 * h : ℕ) : ℝ) = j := by rw [hj]; push_cast; ring
  rw [om, opB_modeY, e3, e4, e5, e6, ← opL_apply, map_neg, map_add, map_smul, map_smul, opL_apply,
    opL_apply, opN_modeY, opN_modeY, e1, e2, respPlus, respMinus, hjn, smul_smul, smul_smul,
    neg_smul, smul_add, smul_smul, smul_smul]
  congr 3 <;> field_simp

variable {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3))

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
        refine hr.ne_zero (l := (2 * n).natAbs) (even_two_mul h) (by omega)
          (by rw [show (2 * n).natAbs = 2 * n.natAbs by omega]; exact even_two_mul _) (by omega) h0'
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

end FixedWidths.NearRes
