module

public import FixedWidths.Loop

@[expose] public section

/-!
# Reflections of jet fields

All the operators of the correction system commute with the reflection `x ↦ -x`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- Reflection of a jet. -/
noncomputable def rV : VecJet →L[ℝ] VecJet :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

lemma rV_apply (p : VecJet) : rV p = (p.1, -p.2.1, p.2.2) := rfl

/-- Reflection of a function. -/
noncomputable def rfY : YS →L[ℝ] YS :=
  LinearMap.mkContinuous
    { toFun := fun v => v.comp ⟨fun x : Circ => -x, by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _)

/-- Reflection of the variable only. -/
noncomputable def rf0 : JS →L[ℝ] JS :=
  LinearMap.mkContinuous
    { toFun := fun v => v.comp ⟨fun x : Circ => -x, by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _)

/-- Reflection of a jet field. -/
noncomputable def rf : JS →L[ℝ] JS := (postL rV).comp rf0

lemma rf_apply (v : JS) (x : Circ) : rf v x = rV (v (-x)) := rfl
lemma rfY_apply (v : YS) (x : Circ) : rfY v x = v (-x) := rfl

lemma norm_rfY_le (v : YS) : ‖rfY v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => v.norm_coe_le_norm _

/-- Reflection of a pair of jets. -/
noncomputable def rP (p : Jet2) : Jet2 := (rV p.1, rV p.2)

lemma pt_rf (v : JS) (x : Circ) (s : ℝ) : pt (rf v) x (-s) = rP (pt v (-x) s) := by
  simp only [pt, rP, rf_apply, AddCircle.coe_neg, neg_add, neg_neg]

section
variable (j r s : ℝ) (p w : Jet2)

lemma beta_rP : beta j (-s) (rP p) = beta j s p := by
  simp only [beta_apply, rP, rV_apply, cos_neg, sin_neg]; ring
lemma beta'_rP : beta' j (-s) (rP p) = -beta' j s p := by
  simp only [beta'_apply, rP, rV_apply, cos_neg, sin_neg]; ring
lemma rhoA_rP : rhoA j (rP p) = rhoA j p := by simp only [rhoA_apply, rP, rV_apply]
lemma rhoT_rP : rhoT j (rP p) = rhoT j p := by simp only [rhoT_apply, rP, rV_apply]
lemma nI_rP : nI j (-s) (rP p) = nI j s p := by
  simp only [nI, bI, bI', beta_rP, beta'_rP, cos_neg, sin_neg]; ring

lemma gI_rP : gI j r (-s) (rP p) (rP w) = gI j r s p w := by
  simp only [gI, add_apply, smul_apply, nI_rP, beta_rP, rhoA_rP, rhoT_rP, cos_neg]

lemma dgI_rP : dgI j r (-s) (rP p) (rP w) = dgI j r s p w := by
  simp only [dgI, beta_rP, beta'_rP, rhoA_rP, rhoT_rP, cos_neg, sin_neg]; ring

end

lemma int_symm (f : ℝ → ℝ) : ∫ s in -π..π, f s = ∫ s in -π..π, f (-s) := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

section
variable {j r : ℝ} (H : Reg j r)

lemma opN_rf (v w : JS) : opN H (rf v) (rf w) = rfY (opN H v w) := by
  ext x
  rw [rfY_apply, opN_apply, opN_apply, int_symm]
  simp only [pt_rf, gI_rP]

lemma opB_rf (v w : JS) : opB H (rf v) (rf w) = rfY (opB H v w) := by
  ext x
  rw [rfY_apply, opB_apply, opB_apply, int_symm]
  simp only [pt_rf, dgI_rP]

lemma opT_rf (v w : JS) : opT H (rf v) (rf w) = rfY (opT H v w) := by
  have := opN_rf H 0 w
  rw [map_zero] at this
  rw [opT, opT, opN_rf, opB_rf, this, map_sub, map_sub]

lemma rem_rf {ζ : ℝ} (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS} (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    rem H ζ (rf u) (rf w) = rfY (rem H ζ u w) := by
  rw [rem, rem, map_smul]
  congr 1
  rw [← rfY.intervalIntegral_comp_comm (intT H h0.le h1 hu hw)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← map_smul rf t, ← map_add, ← map_smul, opT_rf]

lemma rfY_cosY (n : ℤ) (a : ℝ) : rfY (cosY n a) = cosY n (-a) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change cosY n a (((-x : ℝ)) : Circ) = cosY n (-a) (x : Circ)
  rw [cosY_coe, cosY_coe, ← cos_neg]; congr 1; ring

lemma rf_mode (n : ℤ) (a : ℝ) : rf (mode j n a) = mode j n (-a) := by
  refine ContinuousMap.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change rV (mode j n a (((-x : ℝ)) : Circ)) = mode j n (-a) (x : Circ)
  rw [mode_coe, mode_coe, rV_apply, show 2 * (n:ℝ) * -x + a = -(2 * n * x + -a) by ring, cos_neg,
    sin_neg]
  simp

lemma Lam_rf {h : ℕ} (hh : 1 ≤ h) (hr : Phi (2 * r + 3) (2 * h) = 0) (hj : j = 2 * h) (G : YS) :
    Lam H hh hr (rfY G) = rf (Lam H hh hr G) := by
  have : (Lam H hh hr).comp rfY = rf.comp (Lam H hh hr) := by
    refine ext_cosY fun n a => ?_
    change Lam H hh hr (rfY (cosY n a)) = rf (Lam H hh hr (cosY n a))
    rw [rfY_cosY, Lam_cosY H hh hr hj, Lam_cosY H hh hr hj, map_smul, rf_mode]
  exact congrArg (fun g : YS →L[ℝ] JS => g G) this

/-- Reflection of the coefficients. -/
def rZ (σ : ℝ × ℝ) : ℝ × ℝ := (σ.1, -σ.2)

lemma norm_rZ (σ : ℝ × ℝ) : ‖rZ σ‖ = ‖σ‖ := by simp [rZ, Prod.norm_def]
lemma rZ_neg (σ : ℝ × ℝ) : rZ (-σ) = -rZ σ := rfl

lemma p1_rfY (h : ℕ) (G : YS) : p1 h (rfY G) = p1 h G := by
  have : (p1 h).comp rfY = p1 h := by
    refine ext_cosY fun n a => ?_
    change p1 h (rfY (cosY n a)) = p1 h (cosY n a)
    rw [rfY_cosY, p1_cosY, p1_cosY, cos_neg]
  exact congrArg (fun g : YS →L[ℝ] ℝ => g G) this

lemma p2_rfY {h : ℕ} (hh : 1 ≤ h) (G : YS) : p2 h (rfY G) = -p2 h G := by
  have : (p2 h).comp rfY = -p2 h := by
    refine ext_cosY fun n a => ?_
    change p2 h (rfY (cosY n a)) = -p2 h (cosY n a)
    rw [rfY_cosY, p2_cosY hh, p2_cosY hh, sin_neg]
    split_ifs <;> simp
  exact congrArg (fun g : YS →L[ℝ] ℝ => g G) this

lemma lP_rfY {h : ℕ} (hh : 1 ≤ h) (G : YS) : lP j r h (rfY G) = rZ (lP j r h G) := by
  refine Prod.ext ?_ ?_
  · change (betaC j r h)⁻¹ * p1 h (rfY G) = (betaC j r h)⁻¹ * p1 h G
    rw [p1_rfY]
  · change (betaC j r h)⁻¹ * p2 h (rfY G) = -((betaC j r h)⁻¹ * p2 h G)
    rw [p2_rfY hh, mul_neg]

end

section
variable {k : ℕ} [NeZero k] {θ : Fin k → ℝ} {j : ℝ} {h : ℕ} (hb : phB θ j = 0)
include hb

lemma rf_lPhi : rf (lPhi θ j h) = lPhi θ j h := by rw [lPhi, rf_mode, hb, neg_zero]

lemma rf_lC (σ : ℝ × ℝ) : rf (lC θ j h σ) = lC θ j h (rZ σ) := by
  have e : ∀ σ, lC θ j h σ = σ.1 • mode j ((2 * h : ℕ) : ℤ) (phB θ j) +
    σ.2 • mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2) := fun _ => rfl
  rw [e, e, map_add, map_smul, map_smul, rf_mode, rf_mode, hb, neg_zero,
    show -(0 - π / 2) = (0 - π / 2) + π by ring, mode_add_pi]
  simp [rZ]

end

lemma rf_loopU {τ j : ℝ} {h : ℕ} (γ : ℝ) : rf (loopU τ j 0 h γ) = loopU τ j 0 h γ := by
  unfold loopU
  simp only [map_add, map_smul, rf_mode, mul_zero, neg_zero]

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ} {θ : Fin 1 → ℝ}

/-- The reflection symmetry of the system. -/
lemma FSol.reflect {C η ζ : ℝ} (hh : 1 ≤ h) (hrPhi : Phi (2 * r + 3) (2 * h) = 0) (hj : j = 2 * h)
    (hb : phB θ j = 0) (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u₀ : JS} {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (rem H ζ) (lPhi θ j h) (lP j r h)
      u₀ x) (n1 : ‖u₀ + lC θ j h x.1‖ ≤ 2)
    (n2 : ‖lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2‖ ≤ 2) (hu : rf u₀ = u₀) :
    FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (rem H ζ) (lPhi θ j h) (lP j r h)
      u₀ (rZ x.1, rfY x.2) := by
  obtain ⟨a1, a2, es, ee⟩ := hx
  have e1 : u₀ + lC θ j h (rZ x.1) = rf (u₀ + lC θ j h x.1) := by
    rw [map_add, rf_lC hb, hu]
  have e2 : (j⁻¹ • Lam H hh hrPhi) (rfY x.2) = rf ((j⁻¹ • Lam H hh hrPhi) x.2) := by
    change j⁻¹ • Lam H hh hrPhi _ = rf (j⁻¹ • Lam H hh hrPhi x.2)
    rw [Lam_rf H hh hrPhi hj, map_smul]
  have e3 : lPhi θ j h + η • rf ((j⁻¹ • Lam H hh hrPhi) x.2) =
      rf (lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2) := by
    rw [map_add, rf_lPhi hb, map_smul]
  have bs : ∀ v w : JS, opBL H (rf v) (rf w) = rfY (opBL H v w) := fun v w => opB_rf H v w
  refine ⟨by rw [norm_rZ]; exact a1, (norm_rfY_le _).trans a2, ?_, ?_⟩
  · simp only
    rw [e1, e2, e3, bs, rem_rf H h0 h1 n1 n2, ← map_smul, ← map_add, lP_rfY hh, ← rZ_neg]
    exact congrArg rZ es
  · simp only
    rw [e1, e2, e3, bs, rem_rf H h0 h1 n1 n2, ← map_add, ← map_neg]
    exact congrArg rfY ee

end

end FixedWidths
