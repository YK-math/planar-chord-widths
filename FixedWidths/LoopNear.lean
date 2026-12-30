module

public import FixedWidths.LoopFam
public import FixedWidths.LowerNear
public import FixedWidths.MixedSmall

@[expose] public section

/-!
# The symmetries of the correction system with a constant term

The constant term which appears off the resonant exponent is a multiple of the resonant mode. It is
added to the remainder; the symmetries of the system persist.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths.NearRes

section
variable {j r : ℝ} (H : Reg j r)

/-- The remainder with the constant term. -/
noncomputable def remG (ζ g : ℝ) (h : ℕ) (b : ℝ) (u w : JS) : YS := rem H ζ u w + g • cosY h b

lemma remG_turn {ζ g b : ℝ} {h : ℕ} (hh : 1 ≤ h) (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS}
    (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    remG H ζ g h b (sh (π / (2 * h)) u) (-sh (π / (2 * h)) w) =
      -shY (π / (2 * h)) (remG H ζ g h b u w) := by
  have hz : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have e : 2 * (((h:ℕ):ℤ):ℝ) * (π / (2 * h)) + b = b + π := by push_cast; field_simp; ring
  rw [remG, remG, rem_neg, rem_sh H _ h0 h1 hu hw, map_add, map_smul, shY_cosY, e, cosY_add_pi,
    smul_neg, neg_add, neg_neg]

lemma remG_rf {ζ g b : ℝ} {h : ℕ} (hb : b = 0) (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u w : JS}
    (hu : ‖u‖ ≤ 2) (hw : ‖w‖ ≤ 2) :
    remG H ζ g h b (rf u) (rf w) = rfY (remG H ζ g h b u w) := by
  rw [remG, remG, rem_rf H h0 h1 hu hw, map_add, map_smul, rfY_cosY, hb, neg_zero]

variable (α : ℝ)

lemma Lam_sh {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h) (G : YS) :
    Lam H hh hr (shY α G) = sh α (Lam H hh hr G) := by
  have : (Lam H hh hr).comp (shY α) = (sh α).comp (Lam H hh hr) := by
    refine ext_cosY fun n a => ?_
    change Lam H hh hr (shY α (cosY n a)) = sh α (Lam H hh hr (cosY n a))
    rw [shY_cosY, Lam_cosY H hh hr hj, Lam_cosY H hh hr hj, map_smul, sh_mode]
  exact congrArg (fun g : YS →L[ℝ] JS => g G) this

lemma Lam_rf {h : ℕ} (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h) (G : YS) :
    Lam H hh hr (rfY G) = rf (Lam H hh hr G) := by
  have : (Lam H hh hr).comp rfY = rf.comp (Lam H hh hr) := by
    refine ext_cosY fun n a => ?_
    change Lam H hh hr (rfY (cosY n a)) = rf (Lam H hh hr (cosY n a))
    rw [rfY_cosY, Lam_cosY H hh hr hj, Lam_cosY H hh hr hj, map_smul, rf_mode]
  exact congrArg (fun g : YS →L[ℝ] JS => g G) this

end

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ} (θ : Fin 1 → ℝ)

/-- The equation at a solution. -/
lemma equation_of_FSol {C η ζ g : ℝ} (hh : 1 ≤ h) (hrPhi : NearRes (2 * h) (2 * r + 3))
    (hη : η = j * ζ) (hβ : betaC j r h ≠ 0)
    (hg : opN H 0 (lPhi θ j h) = ζ • g • cosY h (phB θ j)) {u₀ : JS}
    (hp0 : lP j r h (opB H u₀ (lPhi θ j h)) = 0) {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h)
      (lP j r h) u₀ x) {u w : JS} (hu : u = u₀ + lC θ j h x.1)
    (hw : w = lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2) :
    opN H 0 w + ζ • opB H u w + ζ • rem H ζ u w = 0 := by
  have h0 := H.j0.ne'
  obtain ⟨-, -, es, ee⟩ := hx
  rw [← hu, ← hw] at es ee
  simp only [opBL_apply, remG] at es ee
  set l := (j⁻¹ • Lam H hh hrPhi) x.2 with hl
  have hpe : lP j r h x.2 = 0 := by
    have e4 : opB H u w = opB H u₀ (lPhi θ j h) + opB H (lC θ j h x.1) (lPhi θ j h) +
        η • opB H u l := by
      rw [hw, opB_add, opB_smul]
      conv_lhs => rw [hu, opB_add_left]
      rw [← hu]
    rw [ee, e4, map_neg, map_add, map_add, map_add, hp0, lP_lC θ H hh hβ, zero_add, add_assoc,
      ← map_add]
    conv_lhs => rw [es]
    abel
  have hP := prP_of_lP hh hβ _ hpe
  have e3 : opN H 0 l = j⁻¹ • x.2 := by
    change opN H 0 (j⁻¹ • Lam H hh hrPhi x.2) = _
    rw [opN_smul, opL_Lam, hP, sub_zero]
  have e5 : opN H 0 w = ζ • g • cosY h (phB θ j) + ζ • x.2 := by
    have e6 : η * j⁻¹ = ζ := by rw [hη]; field_simp
    rw [hw, opN_add, hg, opN_smul, e3, smul_smul η, e6]
  rw [e5]
  conv_lhs => rw [ee]
  rw [smul_neg, smul_add, smul_add]; abel

/-- The symmetry of the system. -/
lemma FSol.turn {C η ζ g : ℝ} (hh : 1 ≤ h) (hrPhi : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h)
    (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u₀ : JS} {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h) (lP j r h)
      u₀ x) (n1 : ‖u₀ + lC θ j h x.1‖ ≤ 2)
    (n2 : ‖lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2‖ ≤ 2) :
    FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h) (lP j r h)
      (sh (π / (2 * h)) u₀) (x.1, -shY (π / (2 * h)) x.2) := by
  obtain ⟨a1, a2, es, ee⟩ := hx
  have e1 : sh (π / (2 * h)) u₀ + lC θ j h x.1 = sh (π / (2 * h)) (u₀ + lC θ j h x.1) := by
    rw [map_add, sh_lC θ hh]
  have e2 : (j⁻¹ • Lam H hh hrPhi) (-shY (π / (2 * h)) x.2) =
      -sh (π / (2 * h)) ((j⁻¹ • Lam H hh hrPhi) x.2) := by
    rw [map_neg]
    change -(j⁻¹ • Lam H hh hrPhi _) = -sh _ (j⁻¹ • Lam H hh hrPhi x.2)
    rw [Lam_sh H _ hh hrPhi hj, map_smul]
  have e3 : lPhi θ j h + η • (-sh (π / (2 * h)) ((j⁻¹ • Lam H hh hrPhi) x.2)) =
      -sh (π / (2 * h)) (lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2) := by
    rw [map_add, sh_lPhi θ hh, map_smul, smul_neg]; abel
  have bn : ∀ v w : JS, opBL H v (-w) = -opBL H v w := fun v w => map_neg _ _
  have bs : ∀ v w : JS, opBL H (sh (π / (2 * h)) v) (sh (π / (2 * h)) w) =
    shY (π / (2 * h)) (opBL H v w) := fun v w => opB_sh H _ v w
  refine ⟨a1, ?_, ?_, ?_⟩
  · rw [norm_neg]; exact (norm_shY_le _ _).trans a2
  · simp only
    rw [e1, e2, e3, bn, bs, remG_turn H hh h0 h1 n1 n2, smul_neg, ← neg_add, ← map_smul,
      ← map_add, map_neg, lP_shY hh, neg_neg]
    exact es
  · simp only
    rw [e1, e2, e3, bn, bs, remG_turn H hh h0 h1 n1 n2, ← neg_add, ← map_add, neg_neg]
    conv_lhs => rw [ee]
    rw [map_neg, neg_neg]

end

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ} {θ : Fin 1 → ℝ}

/-- The reflection symmetry of the system. -/
lemma FSol.reflect {C η ζ g : ℝ} (hh : 1 ≤ h) (hrPhi : NearRes (2 * h) (2 * r + 3)) (hj : j = 2 * h)
    (hb : phB θ j = 0) (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u₀ : JS} {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h) (lP j r h)
      u₀ x) (n1 : ‖u₀ + lC θ j h x.1‖ ≤ 2)
    (n2 : ‖lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2‖ ≤ 2) (hu : rf u₀ = u₀) :
    FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h) (lP j r h)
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
    rw [e1, e2, e3, bs, remG_rf H hb h0 h1 n1 n2, ← map_smul, ← map_add, lP_rfY hh, ← rZ_neg]
    exact congrArg rZ es
  · simp only
    rw [e1, e2, e3, bs, remG_rf H hb h0 h1 n1 n2, ← map_add, ← map_neg]
    exact congrArg rfY ee

end

end FixedWidths.NearRes
