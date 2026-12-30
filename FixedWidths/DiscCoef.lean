module

public import FixedWidths.LambdaNear
public import FixedWidths.Shift

@[expose] public section

/-!
# The linear part acts diagonally on every field

The Fourier coefficients of the linear part of the product are those of the field times the
multiplier. Hence the approximate inverse is a left inverse on the fields without the resonant
frequency.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths

/-- The pairing on the circle. -/
noncomputable def pairL (g : YS) : YS →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun G => ∫ t in (0:ℝ)..π, g (t : Circ) * G (t : Circ)
      map_add' := fun F G => by
        rw [← intervalIntegral.integral_add]
        · simp only [ContinuousMap.add_apply, mul_add]
        all_goals exact (((map_continuous g).comp (AddCircle.continuous_mk' π)).mul
          ((map_continuous _).comp (AddCircle.continuous_mk' π))).intervalIntegrable _ _
      map_smul' := fun c G => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring }
    (‖g‖ * π) fun G => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖ * ‖G‖)
        fun t _ => ?_).trans_eq ?_
      · rw [norm_mul]; gcongr <;> exact ContinuousMap.norm_coe_le_norm _ _
      · rw [sub_zero, abs_of_pos pi_pos]; ring

lemma pairL_apply (g G : YS) : pairL g G = ∫ t in (0:ℝ)..π, g (t : Circ) * G (t : Circ) := rfl

lemma pairL_comm (g G : YS) : pairL g G = pairL G g := by
  simp only [pairL_apply, mul_comm]

lemma int_cos_two {k : ℤ} (hk : k ≠ 0) (c : ℝ) : ∫ t in (0:ℝ)..π, cos (2 * k * t + c) = 0 := by
  have hk' : (2 * (k:ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hk)
  rw [intervalIntegral.integral_comp_mul_add (fun t => cos t) hk', integral_cos,
    show 2 * (k:ℝ) * π + c = 2 * (k:ℝ) * 0 + c + (k:ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi,
    sub_self, smul_zero]

lemma pairL_cosY {n m : ℤ} (h : n.natAbs ≠ m.natAbs) (a b : ℝ) :
    pairL (cosY n a) (cosY m b) = 0 := by
  have h1 : n + m ≠ 0 := by omega
  have h2 : n - m ≠ 0 := by omega
  have e : ∀ t : ℝ, cosY n a (t : Circ) * cosY m b (t : Circ) =
      1 / 2 * cos (2 * ((n + m : ℤ) : ℝ) * t + (a + b)) +
        1 / 2 * cos (2 * ((n - m : ℤ) : ℝ) * t + (a - b)) := fun t => by
    rw [cosY_coe, cosY_coe]
    have := cos_add (2 * n * t + a) (2 * m * t + b)
    have h' := cos_sub (2 * n * t + a) (2 * m * t + b)
    push_cast
    rw [show 2 * ((n:ℝ) + m) * t + (a + b) = 2 * n * t + a + (2 * m * t + b) by ring,
      show 2 * ((n:ℝ) - m) * t + (a - b) = 2 * n * t + a - (2 * m * t + b) by ring]
    linarith
  rw [pairL_apply]
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_two h1, int_cos_two h2]
  simp

/-- A function without Fourier coefficients vanishes. -/
lemma eq_zero_of_pairL {G : YS} (h : ∀ n a, pairL (cosY n a) G = 0) : G = 0 := by
  have e : pairL G = 0 := ext_cosY fun n a => by rw [pairL_comm, h, zero_apply]
  have e1 : ∫ t in (0:ℝ)..π, G (t : Circ) * G (t : Circ) = 0 := by
    rw [← pairL_apply, e, zero_apply]
  have cG : Continuous fun t : ℝ => G (t : Circ) :=
    (map_continuous G).comp (AddCircle.continuous_mk' π)
  have key : ∀ t ∈ Icc 0 π, G (t : Circ) * G (t : Circ) = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨t, ht, hne⟩ := hne
    have := intervalIntegral.integral_pos pi_pos (cG.mul cG).continuousOn
      (fun x _ => mul_self_nonneg _) ⟨t, ht, lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hne)⟩
    exact this.ne' e1
  have per : Function.Periodic (fun t : ℝ => G (t : Circ)) π := fun t => by
    simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  obtain ⟨y, hy, e'⟩ := per.exists_mem_Ico₀ pi_pos x
  change G (x : Circ) = 0
  rw [show G (x : Circ) = G (y : Circ) from e']
  exact mul_self_eq_zero.1 (key y (Ico_subset_Icc_self hy))

lemma pairL_prP_of_ne {h : ℕ} {n : ℤ} (hn : n.natAbs ≠ h) (a : ℝ) (G : YS) :
    pairL (cosY n a) (prP h G) = 0 := by
  have : (pairL (cosY n a)).comp (prP h) = 0 := ext_cosY fun m b => by
    rw [ContinuousLinearMap.comp_apply, prP_cosY, zero_apply]
    split_ifs with hm
    · exact pairL_cosY (by omega) a b
    · exact map_zero _
  exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this

lemma pairL_prP {h : ℕ} {n : ℤ} (hn : n.natAbs = h) (a : ℝ) (G : YS) :
    pairL (cosY n a) (prP h G) = pairL (cosY n a) G := by
  have : (pairL (cosY n a)).comp (prP h) = pairL (cosY n a) := ext_cosY fun m b => by
    rw [ContinuousLinearMap.comp_apply, prP_cosY]
    split_ifs with hm
    · rfl
    · rw [map_zero, pairL_cosY (by omega) a b]
  exact congrArg (fun f : YS →L[ℝ] ℝ => f G) this

/-- A jet field is determined by its first component. -/
lemma IsJet.ext {j : ℝ} (hj : j ≠ 0) {u w : JS} (hu : IsJet j u) (hw : IsJet j w)
    (h : ∀ t : ℝ, (u (t : Circ)).1 = (w (t : Circ)).1) : u = w := by
  have h1 : ∀ t : ℝ, (u (t : Circ)).2.1 = (w (t : Circ)).2.1 := fun t => by
    have a := hu.d1 t
    rw [funext h] at a
    exact mul_left_cancel₀ hj (a.unique (hw.d1 t))
  have h2 : ∀ t : ℝ, (u (t : Circ)).2.2 = (w (t : Circ)).2.2 := fun t => by
    have a := hu.d2 t
    rw [funext h1] at a
    exact mul_left_cancel₀ hj (a.unique (hw.d2 t))
  refine ContinuousMap.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  exact Prod.ext (h x) (Prod.ext (h1 x) (h2 x))

lemma continuous_shField (z : JS) : Continuous fun t : ℝ => sh t z :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × Circ => z (p.2 + (p.1 : Circ))
    exact (map_continuous z).comp
      (continuous_snd.add ((AddCircle.continuous_mk' π).comp continuous_fst)))

/-- The average of the rotated fields. -/
noncomputable def avJ (n : ℤ) (a : ℝ) (z : JS) : JS := ∫ t in (0:ℝ)..π, cos (2 * n * t + a) • sh t z

lemma avJ_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : JS →L[ℝ] E) (n : ℤ) (a : ℝ) (z : JS) :
    L (avJ n a z) = ∫ t in (0:ℝ)..π, cos (2 * n * t + a) • L (sh t z) := by
  have hc : Continuous fun t : ℝ => cos (2 * n * t + a) • sh t z :=
    (by fun_prop : Continuous fun t : ℝ => cos (2 * n * t + a)).smul (continuous_shField z)
  rw [avJ, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp only [map_smul]

section
variable {j r : ℝ} (H : Reg j r)
include H

lemma isJet_avJ {z : JS} (hz : IsJet j z) (n : ℤ) (a : ℝ) : IsJet j (avJ n a z) := by
  rw [isJet_iff]
  constructor <;> intro x <;> rw [avJ_clm]
  · simp only [(isJet_iff.1 (isJet_sh hz _)).1 x, smul_zero, intervalIntegral.integral_zero]
  · simp only [(isJet_iff.1 (isJet_sh hz _)).2 x, smul_zero, intervalIntegral.integral_zero]

omit H in
lemma avJ_fst (z : JS) (n : ℤ) (a x : ℝ) : (avJ n a z (x : Circ)).1 =
    pairL (cosY n a) (c1 z) * cos (2 * n * x) + pairL (cosY n (a - π / 2)) (c1 z) * sin (2 * n * x) := by
  have cz : Continuous fun t : ℝ => (z (t : Circ)).1 :=
    (continuous_fst.comp (map_continuous z)).comp (AddCircle.continuous_mk' π)
  have e := avJ_clm ((ContinuousMap.evalCLM ℝ (x : Circ)).comp c1) n a z
  change (avJ n a z (x : Circ)).1 =
    ∫ t in (0:ℝ)..π, cos (2 * n * t + a) * (sh t z (x : Circ)).1 at e
  rw [e]
  have e2 : ∀ t : ℝ, cos (2 * n * t + a) * (sh t z (x : Circ)).1 =
      (fun s : ℝ => cos (2 * n * (s - x) + a) * (z (s : Circ)).1) (t + x) := fun t => by
    simp only [sh_coe, add_sub_cancel_right, add_comm x t]
  simp only [e2]
  rw [intervalIntegral.integral_comp_add_right
    (fun s : ℝ => cos (2 * n * (s - x) + a) * (z (s : Circ)).1), zero_add, add_comm π x]
  have per : Function.Periodic (fun s : ℝ => cos (2 * n * (s - x) + a) * (z (s : Circ)).1) π :=
    fun s => by
      simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [show 2 * (n:ℝ) * (s + π - x) + a = 2 * n * (s - x) + a + n * (2 * π) by ring,
        cos_add_int_mul_two_pi]
  rw [per.intervalIntegral_add_eq x 0, zero_add, pairL_apply, pairL_apply,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [cosY_coe]
    change _ = cos (2 * n * s + a) * (z (s : Circ)).1 * _ + _ * (z (s : Circ)).1 * _
    rw [show 2 * (n:ℝ) * (s - x) + a = 2 * n * s + a - 2 * n * x by ring, cos_sub,
      show 2 * (n:ℝ) * s + (a - π / 2) = 2 * n * s + a - π / 2 by ring, cos_sub_pi_div_two]
    ring
  all_goals
    exact ((((map_continuous (cosY n _)).comp (AddCircle.continuous_mk' π)).mul cz).mul
      continuous_const).intervalIntegrable _ _

/-- **The linear part is diagonal.** -/
theorem pairL_opN {z : JS} (hz : IsJet j z) (n : ℤ) (a : ℝ) : pairL (cosY n a) (opN H 0 z) =
    Phi (2 * r + 3) (2 * n).natAbs / j ^ 2 * pairL (cosY n a) (c1 z) := by
  have e : avJ n a z = pairL (cosY n a) (c1 z) • mode j n 0 +
      pairL (cosY n (a - π / 2)) (c1 z) • mode j n (-(π / 2)) := by
    refine (isJet_avJ H hz n a).ext H.j0.ne'
      (((isJet_mode H.j0 _ _).smul _).add ((isJet_mode H.j0 _ _).smul _)) fun x => ?_
    rw [avJ_fst]
    change _ = _ * (mode j n 0 (x : Circ)).1 + _ * (mode j n (-(π / 2)) (x : Circ)).1
    rw [mode_coe, mode_coe]
    simp only [add_zero]
    rw [← sub_eq_add_neg, cos_sub_pi_div_two]
  have e1 := avJ_clm ((ContinuousMap.evalCLM ℝ ((0:ℝ) : Circ)).comp (opL H)) n a z
  have e2 : ∀ t : ℝ, ((ContinuousMap.evalCLM ℝ ((0:ℝ) : Circ)).comp (opL H)) (sh t z) =
      opN H 0 z (t : Circ) := fun t => by
    change opN H 0 (sh t z) ((0:ℝ) : Circ) = _
    have := opN_sh H t 0 z
    rw [map_zero] at this
    rw [this, shY_apply, AddCircle.coe_zero, zero_add]
  simp only [e2] at e1
  rw [pairL_apply]
  simp only [cosY_coe]
  simp only [smul_eq_mul] at e1
  rw [← e1, e]
  change opL H _ ((0:ℝ) : Circ) = _
  rw [map_add, map_smul, map_smul, opL_apply, opL_apply, opN_modeY, opN_modeY]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, cosY_coe]
  rw [mul_zero, zero_add, zero_add, cos_zero, cos_neg, cos_pi_div_two]
  ring

end

/-- **The left inverse.** A jet field without the resonant frequency is recovered from the linear part
of its product. -/
theorem NearRes.Lam_opN {j r : ℝ} (H : Reg j r) {h : ℕ} (hh : 1 ≤ h)
    (hr : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h) {y : JS} (hy : IsJet j y)
    (h1 : p1 h (c1 y) = 0) (h2 : p2 h (c1 y) = 0) : NearRes.Lam H hh hr (opN H 0 y) = y := by
  have j0 := H.j0
  set z := NearRes.Lam H hh hr (opN H 0 y) - y with hz
  have jz : IsJet j z := (NearRes.isJet_Lam H hh hr hj _).sub hy
  have ez : opN H 0 z = -prP h (opN H 0 y) := by
    rw [← opL_apply, hz, map_sub, opL_apply, opL_apply, NearRes.opL_Lam]; abel
  have pz : prP h (c1 z) = 0 := by
    have a1 : (prP h).comp (c1.comp (NearRes.Lam H hh hr)) = 0 := ext_cosY fun n a => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        NearRes.Lam_cosY H hh hr hj, map_smul, map_smul, zero_apply]
      have : c1 (mode j n a) = cosY n a := by
        ext x
        induction x using QuotientAddGroup.induction_on with | H x => ?_
        change (mode j n a (x : Circ)).1 = cosY n a (x : Circ)
        rw [mode_coe, cosY_coe]
      rw [this, prP_cosY, muS]
      split_ifs <;> simp
    have a2 : prP h (c1 (NearRes.Lam H hh hr (opN H 0 y))) = 0 :=
      congrArg (fun f : YS →L[ℝ] YS => f (opN H 0 y)) a1
    rw [hz, map_sub, map_sub, a2, prP_eq hh, h1, h2]; simp
  have c0 : c1 z = 0 := eq_zero_of_pairL fun n a => by
    by_cases hn : n.natAbs = h
    · rw [← pairL_prP hn, pz, map_zero]
    · have a1 := pairL_opN H jz n a
      rw [ez, map_neg, pairL_prP_of_ne hn, neg_zero] at a1
      have hP : Phi (2 * r + 3) (2 * n).natAbs ≠ 0 :=
        hr.ne_zero (l := (2 * n).natAbs) (even_two_mul h) (by omega)
          (by rw [show (2 * n).natAbs = 2 * n.natAbs by omega]; exact even_two_mul _) (by omega)
      exact (mul_eq_zero.1 a1.symm).resolve_left (div_ne_zero hP (by positivity))
  have : z = 0 := jz.ext j0.ne' IsJet.zero fun t => congrArg (fun f : YS => f (t : Circ)) c0
  exact sub_eq_zero.1 this

end FixedWidths
