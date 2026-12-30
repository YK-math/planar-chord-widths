module

public import FixedWidths.LowerMain

@[expose] public section

/-!
# Rotations of jet fields

All the operators of the correction system commute with rotations.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- Rotation of a jet field. -/
noncomputable def sh (α : ℝ) : JS →L[ℝ] JS :=
  LinearMap.mkContinuous
    { toFun := fun v => v.comp ⟨fun x : Circ => x + (α : Circ), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _)

/-- Rotation of a function. -/
noncomputable def shY (α : ℝ) : YS →L[ℝ] YS :=
  LinearMap.mkContinuous
    { toFun := fun v => v.comp ⟨fun x : Circ => x + (α : Circ), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _)

lemma sh_apply (α : ℝ) (v : JS) (x : Circ) : sh α v x = v (x + (α : Circ)) := rfl
lemma shY_apply (α : ℝ) (v : YS) (x : Circ) : shY α v x = v (x + (α : Circ)) := rfl

lemma sh_coe (α : ℝ) (v : JS) (x : ℝ) : sh α v (x : Circ) = v ((x + α : ℝ) : Circ) := by
  rw [sh_apply, AddCircle.coe_add]

lemma norm_sh_le (α : ℝ) (v : JS) : ‖sh α v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => v.norm_coe_le_norm _
lemma norm_shY_le (α : ℝ) (v : YS) : ‖shY α v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => v.norm_coe_le_norm _

lemma sh_sh (α β : ℝ) (v : JS) : sh α (sh β v) = sh (α + β) v := by
  ext x : 1
  rw [sh_apply, sh_apply, sh_apply, add_assoc, AddCircle.coe_add]

lemma sh_zero (v : JS) : sh 0 v = v := by
  ext x : 1; rw [sh_apply, AddCircle.coe_zero, add_zero]

lemma pt_sh (α : ℝ) (v : JS) (x : Circ) (s : ℝ) : pt (sh α v) x s = pt v (x + (α : Circ)) s := by
  simp only [pt, sh_apply]; rw [add_right_comm]

lemma isJet_sh {j : ℝ} {v : JS} (hv : IsJet j v) (α : ℝ) : IsJet j (sh α v) where
  d1 t := by simp only [sh_coe]; exact (hv.d1 (t + α)).comp_add_const t α
  d2 t := by simp only [sh_coe]; exact (hv.d2 (t + α)).comp_add_const t α

lemma sh_mode (α j : ℝ) (n : ℤ) (a : ℝ) : sh α (mode j n a) = mode j n (2 * n * α + a) := by
  ext x : 1
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  refine (sh_coe α _ x).trans ?_
  change mode j n a ((x + α : ℝ) : Circ) = mode j n (2 * n * α + a) (x : Circ)
  rw [mode_coe, mode_coe, show 2 * n * (x + α) + a = 2 * n * x + (2 * n * α + a) by ring]

lemma shY_cosY (α : ℝ) (n : ℤ) (a : ℝ) : shY α (cosY n a) = cosY n (2 * n * α + a) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change cosY n a ((x : Circ) + (α : Circ)) = cosY n _ (x : Circ)
  rw [← AddCircle.coe_add, cosY_coe, cosY_coe]
  congr 1; ring

lemma mode_add_pi (j : ℝ) (n : ℤ) (a : ℝ) : mode j n (a + π) = -mode j n a := by
  ext x : 1
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change mode j n (a + π) (x : Circ) = -mode j n a (x : Circ)
  rw [mode_coe, mode_coe, ← add_assoc, cos_add_pi, sin_add_pi]
  simp [Prod.neg_mk]

lemma mode_add_two_pi (j : ℝ) (n : ℤ) (a : ℝ) : mode j n (a + 2 * π) = mode j n a := by
  rw [two_mul, ← add_assoc, mode_add_pi, mode_add_pi, neg_neg]

lemma cosY_add_pi (n : ℤ) (a : ℝ) : cosY n (a + π) = -cosY n a := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change cosY n (a + π) (x : Circ) = -cosY n a (x : Circ)
  rw [cosY_coe, cosY_coe, ← add_assoc, cos_add_pi]

section
variable {j r : ℝ} (H : Reg j r) (α : ℝ)

lemma opN_sh (v w : JS) : opN H (sh α v) (sh α w) = shY α (opN H v w) := by
  ext x
  rw [shY_apply, opN_apply, opN_apply]
  simp only [pt_sh]

lemma opB_sh (v w : JS) : opB H (sh α v) (sh α w) = shY α (opB H v w) := by
  ext x
  rw [shY_apply, opB_apply, opB_apply]
  simp only [pt_sh]

lemma opT_sh (v w : JS) : opT H (sh α v) (sh α w) = shY α (opT H v w) := by
  have := opN_sh H α 0 w
  rw [map_zero] at this
  rw [opT, opT, opN_sh, opB_sh, this, map_sub, map_sub]

lemma rem_sh {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    rem H ζ (sh α u) (sh α w) = shY α (rem H ζ u w) := by
  rw [rem, rem, map_smul]
  congr 1
  rw [← (shY α).intervalIntegral_comp_comm (intT H h0.le h1 hu hw)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← map_smul (sh α) t, ← map_add, ← map_smul, opT_sh]

lemma rem_neg (ζ : ℝ) (u w : JS) : rem H ζ u (-w) = -rem H ζ u w := by
  rw [rem, rem, ← smul_neg]
  congr 1
  have := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun t : ℝ => opT H (ζ • (u + t • w)) w)
  rw [neg_neg] at this
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← neg_one_smul ℝ w, opT_smul, smul_smul, mul_neg_one, neg_one_smul]

lemma Lam_sh {h : ℕ} (hh : 1 ≤ h) (hr : Phi (2 * r + 3) (2 * h) = 0) (hj : j = 2 * h) (G : YS) :
    Lam H hh hr (shY α G) = sh α (Lam H hh hr G) := by
  have : (Lam H hh hr).comp (shY α) = (sh α).comp (Lam H hh hr) := by
    refine ext_cosY fun n a => ?_
    change Lam H hh hr (shY α (cosY n a)) = sh α (Lam H hh hr (cosY n a))
    rw [shY_cosY, Lam_cosY H hh hr hj, Lam_cosY H hh hr hj, map_smul, sh_mode]
  exact congrArg (fun g : YS →L[ℝ] JS => g G) this

/-- The rotation by half a period of the resonant mode changes the sign of the coefficients. -/
lemma lP_shY {h : ℕ} (hh : 1 ≤ h) (G : YS) :
    lP j r h (shY (π / (2 * h)) G) = -lP j r h G := by
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have : (lP j r h).comp (shY (π / (2 * h))) = -lP j r h := by
    refine ext_cosY fun n a => ?_
    change lP j r h (shY _ (cosY n a)) = -lP j r h (cosY n a)
    rw [shY_cosY]
    by_cases hn : n.natAbs = h
    · have e : cosY n (2 * n * (π / (2 * h)) + a) = -cosY n a := by
        rcases Int.natAbs_eq n with h1 | h1 <;> rw [h1, hn]
        · rw [← cosY_add_pi]; congr 1; push_cast; field_simp; ring
        · have : 2 * ((-(h:ℤ) : ℤ) : ℝ) * (π / (2 * h)) + a = a - π := by
            push_cast; field_simp; ring
          rw [this, ← sub_add_cancel a π, cosY_add_pi, neg_neg, sub_add_cancel]
      rw [e, map_neg]
    · rw [lP_of_prP (by rw [prP_cosY, ite_eq_right hn]), lP_of_prP (by
        rw [prP_cosY, ite_eq_right hn]), neg_zero]
  exact congrArg (fun g : YS →L[ℝ] (ℝ × ℝ) => g G) this

end

section
variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) {j : ℝ} {h : ℕ}

lemma sh_lPhi (hh : 1 ≤ h) : sh (π / (2 * h)) (lPhi θ j h) = -lPhi θ j h := by
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  rw [lPhi, sh_mode, ← mode_add_pi]
  congr 1; push_cast; field_simp; ring

lemma sh_lC (hh : 1 ≤ h) (σ : ℝ × ℝ) : sh (π / (2 * h)) (lC θ j h σ) = lC θ j h σ := by
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have e : lC θ j h σ = σ.1 • mode j ((2 * h : ℕ) : ℤ) (phB θ j) +
    σ.2 • mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2) := rfl
  have z : ∀ a : ℝ, 2 * (((2 * h : ℕ) : ℤ) : ℝ) * (π / (2 * h)) + a = a + 2 * π := fun a => by
    push_cast; field_simp; ring
  rw [e, map_add, map_smul, map_smul, sh_mode, sh_mode, z, z, mode_add_two_pi, mode_add_two_pi]

end

section
variable {j : ℝ} (α : ℝ)

lemma jh_sh (v : JS) (x : ℝ) : jh j (sh α v) x = jh j v (x + α) := by
  unfold jh; rw [sh_coe]

lemma opF_sh (r : ℝ) (v : JS) (x : ℝ) : opF j r (sh α v) x = opF j r v ((x + α : ℝ) : Circ) := by
  unfold opF; simp only [pt_sh, AddCircle.coe_add]

end

end FixedWidths
