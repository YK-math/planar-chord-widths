module

public import FixedWidths.DiscCoef
public import FixedWidths.CubicMain

@[expose] public section

/-!
# Every small field with the product of the disc solves the reduced equation

After a rotation, a small jet field with the product of the disc is given by a solution of the
abstract reduced equation of `CubicSolve`.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

lemma prP_shY (h : ℕ) (α : ℝ) (G : YS) : prP h (shY α G) = shY α (prP h G) := by
  have : (prP h).comp (shY α) = (shY α).comp (prP h) := ext_cosY fun n a => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, shY_cosY, prP_cosY, prP_cosY]
    split_ifs
    · rw [shY_cosY]
    · rw [map_zero]
  exact congrArg (fun f : YS →L[ℝ] YS => f G) this

lemma prP_coe {h : ℕ} (hh : 1 ≤ h) (G : YS) (x : ℝ) : prP h G (x : Circ) =
    p1 h G * cos (2 * h * x) + p2 h G * sin (2 * h * x) := by
  rw [prP_eq hh]
  change p1 h G * cosY h 0 (x : Circ) + p2 h G * cosY h (-(π / 2)) (x : Circ) = _
  rw [cosY_coe, cosY_coe, add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two, Int.cast_natCast]

/-- A rotation makes the resonant coefficient a nonnegative cosine coefficient. -/
lemma exists_rot {h : ℕ} (hh : 1 ≤ h) (v : JS) :
    ∃ α : ℝ, p2 h (c1 (sh α v)) = 0 ∧ 0 ≤ p1 h (c1 (sh α v)) := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  set G := c1 v with hG
  set w : ℂ := ⟨p1 h G, p2 h G⟩ with hw
  have e1 : ‖w‖ * cos w.arg = p1 h G := Complex.norm_mul_cos_arg w
  have e2 : ‖w‖ * sin w.arg = p2 h G := Complex.norm_mul_sin_arg w
  have ec : ∀ α, c1 (sh α v) = shY α G := fun α => rfl
  have key : ∀ x : ℝ, prP h (shY (w.arg / (2 * h)) G) (x : Circ) = ‖w‖ * cos (2 * h * x) := fun x => by
    rw [prP_shY, shY_apply, ← AddCircle.coe_add, prP_coe hh, ← e1, ← e2,
      show 2 * (h:ℝ) * (x + w.arg / (2 * h)) = 2 * h * x + w.arg by field_simp, cos_add, sin_add]
    linear_combination ‖w‖ * cos (2 * h * x) * sin_sq_add_cos_sq w.arg
  refine ⟨w.arg / (2 * h), ?_, ?_⟩
  · rw [ec]
    change prP h _ ((π / (4 * h) : ℝ) : Circ) = 0
    rw [key, show 2 * (h:ℝ) * (π / (4 * h)) = π / 2 by field_simp; ring, cos_pi_div_two, mul_zero]
  · rw [ec]
    change 0 ≤ prP h _ ((0:ℝ) : Circ)
    rw [key, mul_zero, cos_zero, mul_one]; exact norm_nonneg _

section
variable {j r : ℝ} (H : Reg j r)

/-- The equation for a field with the product of the disc. -/
lemma seg_zero {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {w : JS} (hw : ‖w‖ ≤ 2) (jw : IsJet j w)
    (hF : ∀ x : ℝ, opF j r ((2 * ζ) • w) x = opF j r 0 x) :
    opN H 0 w = -(ζ • (opB H w w + rem H ζ w w)) := by
  have : opN H 0 w + ζ • opB H w w + ζ • rem H ζ w w = 0 := by
    ext x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    have a := opF_seg H h0 h1 hw hw jw jw x
    rw [sub_self, ← add_smul, ← two_mul] at a
    have b := hF x
    have c : 2 * ζ * Zk r ≠ 0 := mul_ne_zero (by positivity) (Zk_ne H)
    exact (mul_eq_zero.1 (a.symm.trans (sub_eq_zero.2 b))).resolve_left c
  rw [smul_add]
  exact eq_neg_of_add_eq_zero_left (by rw [← this]; abel)

variable {h : ℕ}

lemma NearRes.Lam_res (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h) (a : ℝ) :
    NearRes.Lam H hh hr (cosY h a) = 0 := by
  rw [NearRes.Lam_cosY H hh hr hj, muS, ite_eq_left (by simp), zero_smul]

/-- The resonant part and the rest of a field. -/
lemma NearRes.split (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h) {w : JS}
    (jw : IsJet j w) (h2 : p2 h (c1 w) = 0) :
    w = p1 h (c1 w) • mode j h 0 + NearRes.Lam H hh hr (opN H 0 w) := by
  set t := p1 h (c1 w) with ht
  have jy : IsJet j (w - t • mode j h 0) := jw.sub ((isJet_mode H.j0 _ _).smul _)
  have a := NearRes.Lam_opN H hh hr hj jy
    (by rw [map_sub, map_smul, c1_mode, map_sub, map_smul, p1_cosY]; simp [ht])
    (by rw [map_sub, map_smul, c1_mode, map_sub, map_smul, p2_cosY hh, h2]; simp)
  rw [← opL_apply, map_sub, map_smul, opL_apply, opL_apply, opN_modeY, map_sub, map_smul, map_smul,
    NearRes.Lam_res H hh hr hj, smul_zero, smul_zero, sub_zero] at a
  rw [a]; abel

end

lemma Red.norm_S_le {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C z : ℝ} {φ : V} {L : Y →L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] Y} {S : ℝ → V → V → Y} {p : Y →L[ℝ] ℝ} {a b : ℝ} (R : Red C z φ L B S p a b)
    {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 4 * ζ ≤ 1) {u : V} (hu : ‖u‖ ≤ 2) : ‖S ζ u u‖ ≤ 2 * C := by
  have C0 : 0 < C := by linarith [R.hC]
  have a1 := R.hS0 ζ h0 hz
  have a2 := R.hS ζ h0 hz u φ hu (by linarith [R.hφ])
  have a3 : ‖u - φ‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [R.hφ])
  have a4 : ‖S ζ u u‖ ≤ ‖S ζ u u - S ζ φ φ‖ + ‖S ζ φ φ‖ := by
    have := norm_add_le (S ζ u u - S ζ φ φ) (S ζ φ φ); rwa [sub_add_cancel] at this
  have a5 : 2 * C * ζ * ‖u - φ‖ ≤ 2 * C * ζ * 3 := by gcongr
  nlinarith [mul_pos C0 h0]

/-- **The reduction.** A small nonzero jet field with the product of the disc, whose resonant
coefficient is a nonnegative cosine coefficient, is given by a solution of the reduced equation. -/
theorem exists_sol_of_jet {n h : ℕ} {r C z : ℝ} (H : Reg (n:ℝ) r) (hn : n = 2 * h) (hh : 1 ≤ h)
    (hr : NearRes (2 * h) (2 * r + 3)) {a b : ℝ}
    (R : Red C z (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) (p1 h) a b)
    {v : JS} (jv : IsJet (n:ℝ) v) (v0 : v ≠ 0) (hv1 : ‖v‖ ≤ 1 / 4) (hvz : ‖v‖ ≤ z)
    (hvC : 12 * C ^ 2 * ‖v‖ ≤ 1) (hF : ∀ x : ℝ, opF n r v x = opF n r 0 x)
    (h2 : p2 h (c1 v) = 0) :
    0 ≤ p1 h (c1 v) →
    ∃ ζ e, 0 < ζ ∧ ζ ≤ ‖v‖ ∧ ‖e‖ ≤ 8 * C ∧
      Red.GR (mode n h 0) (NearRes.Lam H hh hr) (opBL H) (rem H) ζ e = e ∧
      ζ * p1 h e = Phi (2 * r + 3) n / (n:ℝ) ^ 2 ∧
      v = (2 * ζ) • Red.wR (mode n h 0) (NearRes.Lam H hh hr) ζ e := by
  intro A0'
  have hj : (n:ℝ) = 2 * h := by rw [hn]; push_cast; ring
  have hC := R.hC
  have C0 : 0 < C := by linarith
  set M := ‖v‖ with hM
  have M0 : 0 < M := norm_pos_iff.2 v0
  set A := p1 h (c1 v) with hA
  -- the resonant coefficient carries at least half of the norm
  have low : M ≤ 2 * A := by
    set w : JS := M⁻¹ • v with hw
    have nw : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg M0.le, ← hM, inv_mul_cancel₀ M0.ne']
    have ev : (2 * (M / 2)) • w = v := by
      rw [hw, smul_smul, show 2 * (M / 2) * M⁻¹ = 1 by field_simp, one_smul]
    have E := seg_zero H (ζ := M / 2) (by positivity) (by linarith) (by rw [nw]; norm_num)
      (jv.smul _) (w := w) (fun x => by rw [ev]; exact hF x)
    have S := NearRes.split H hh hr hj (w := w) (jv.smul _) (by rw [hw, map_smul, map_smul, h2, smul_zero])
    have b1 : ‖opB H w w + rem H (M / 2) w w‖ ≤ 3 * C := by
      have := R.hB w w
      rw [opBL_apply, nw] at this
      have := R.norm_S_le (ζ := M / 2) (by positivity) (by linarith) (by linarith) (u := w)
        (by rw [nw]; norm_num)
      refine (norm_add_le _ _).trans (by linarith)
    have b2 : ‖NearRes.Lam H hh hr (opN H 0 w)‖ ≤ C * (M / 2 * (3 * C)) := by
      refine (R.hL _).trans ?_
      rw [E, norm_neg, norm_smul, Real.norm_of_nonneg (half_pos M0).le]; gcongr
    have b3 : ‖p1 h (c1 w) • mode (n:ℝ) h 0‖ ≤ A / M := by
      have : p1 h (c1 w) = A / M := by
        rw [hw, map_smul, map_smul, smul_eq_mul, ← hA]; field_simp
      rw [this, norm_smul, Real.norm_of_nonneg (div_nonneg A0' M0.le)]
      exact mul_le_of_le_one_right (by positivity) R.hφ
    have b4 : 1 ≤ A / M + C * (M / 2 * (3 * C)) := by
      rw [← nw]; nth_rewrite 1 [S]; exact (norm_add_le _ _).trans (add_le_add b3 b2)
    have b5 : 1 / 2 ≤ A / M := by nlinarith
    rw [le_div_iff₀ M0] at b5; linarith
  have A0 : 0 < A := by linarith
  have up : A ≤ 2 * M := by
    have a1 := (le_abs_self _).trans (abs_p1_le h (c1 v))
    have a2 : ‖c1 v‖ ≤ M := by
      refine (ContinuousMap.norm_le _ M0.le).2 fun x => ?_
      exact (norm_fst_le (v x)).trans (v.norm_coe_le_norm x)
    linarith
  set w : JS := A⁻¹ • v with hw
  have nw : ‖w‖ ≤ 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_pos.2 A0).le, ← hM, inv_mul_le_iff₀ A0]; linarith
  have ev : (2 * (A / 2)) • w = v := by
    rw [hw, smul_smul, show 2 * (A / 2) * A⁻¹ = 1 by field_simp, one_smul]
  have z0 : 0 < A / 2 := by positivity
  have E := seg_zero H (ζ := A / 2) z0 (by linarith) nw (jv.smul _) (w := w)
    (fun x => by rw [ev]; exact hF x)
  have pw : p1 h (c1 w) = 1 := by
    rw [hw, map_smul, map_smul, smul_eq_mul, ← hA, inv_mul_cancel₀ A0.ne']
  have S := NearRes.split H hh hr hj (w := w) (jv.smul _) (by rw [hw, map_smul, map_smul, h2, smul_zero])
  rw [pw, one_smul] at S
  set e : YS := -(opB H w w + rem H (A / 2) w w) with he
  have E' : opN H 0 w = (A / 2) • e := by rw [E, he, smul_neg]
  have W : Red.wR (mode n h 0) (NearRes.Lam H hh hr) (A / 2) e = w := by
    rw [Red.wR, ← map_smul, ← E']; exact S.symm
  refine ⟨A / 2, e, z0, by linarith, ?_, ?_, ?_, by rw [W, ev]⟩
  · rw [he, norm_neg]
    have a1 := R.hB w w
    rw [opBL_apply] at a1
    have a2 := R.norm_S_le z0 (by linarith) (by linarith) nw
    have a3 : ‖w‖ * ‖w‖ ≤ 2 * 2 := by gcongr
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · rw [Red.GR, W, opBL_apply]
  · have a1 : p1 h (opN H 0 w) = Phi (2 * r + 3) n / (n:ℝ) ^ 2 := by
      have b1 : opN H 0 w = opN H 0 (mode n h 0) + (opN H 0 w - prP h (opN H 0 w)) := by
        conv_lhs => rw [S]
        rw [← opL_apply, map_add, opL_apply, opL_apply, NearRes.opL_Lam]
      have b2 : p1 h (prP h (opN H 0 w)) = p1 h (opN H 0 w) := by
        rw [prP_eq hh, map_add, map_smul, map_smul, p1_cosY, p1_cosY]; simp
      have b3 := congrArg (p1 h) b1
      rw [map_add, map_sub, b2, sub_self, add_zero, opN_modeY, map_smul, p1_cosY] at b3
      rw [b3]
      have : (2 * (h:ℤ)).natAbs = n := by omega
      simp [this]
    rw [← a1, E', map_smul, smul_eq_mul]

end FixedWidths
