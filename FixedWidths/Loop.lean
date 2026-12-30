module

public import FixedWidths.Shift
public import FixedWidths.FarGen
public import FixedWidths.SolveFam
public import FixedWidths.Upper

@[expose] public section

/-!
# A closed loop of pairs which are not similar

For every even root and every small `δ` there is a loop of pairs `(K_γ, L_γ)` of origin-symmetric
convex bodies with the same chord measure, which are not similar and which are exchanged after half
a turn. Hence no continuous real observation separates the bodies.
-/

open Real Set Filter Topology

namespace FixedWidths

/-- The base point: a mixture of the modes at three and at five times the resonant frequency. -/
noncomputable def loopU (τ j b : ℝ) (h : ℕ) (γ : ℝ) : JS :=
  (τ * cos γ) • mode j ((3 * h : ℕ) : ℤ) ((3 : ℕ) * b) +
    (τ * sin γ) • mode j ((5 * h : ℕ) : ℤ) ((5 : ℕ) * b)

section
variable {τ j b : ℝ} {h : ℕ}

lemma continuous_loopU : Continuous (loopU τ j b h) := by unfold loopU; fun_prop

lemma loopU_add_pi (γ : ℝ) : loopU τ j b h (γ + π) = -loopU τ j b h γ := by
  unfold loopU; rw [cos_add_pi, sin_add_pi, neg_add, ← neg_smul, ← neg_smul]; congr 2 <;> ring

lemma sh_loopU (hh : 1 ≤ h) (γ : ℝ) :
    sh (π / (2 * h)) (loopU τ j b h γ) = loopU τ j b h (γ + π) := by
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have z3 : ∀ a : ℝ, 2 * (((3 * h : ℕ) : ℤ) : ℝ) * (π / (2 * h)) + a = a + 2 * π + π := fun a => by
    push_cast; field_simp; ring
  have z5 : ∀ a : ℝ, 2 * (((5 * h : ℕ) : ℤ) : ℝ) * (π / (2 * h)) + a = a + 2 * π + 2 * π + π :=
    fun a => by push_cast; field_simp; ring
  rw [loopU_add_pi]
  unfold loopU
  rw [map_add, map_smul, map_smul, sh_mode, sh_mode, z3, z5, mode_add_pi, mode_add_pi,
    mode_add_two_pi, mode_add_two_pi, mode_add_two_pi, smul_neg, smul_neg, neg_add]

lemma isJet_loopU (hj : 0 < j) (γ : ℝ) : IsJet j (loopU τ j b h γ) :=
  ((isJet_mode hj _ _).smul _).add ((isJet_mode hj _ _).smul _)

lemma norm_loopU_le (hj : j = 2 * h) (h0 : 0 < j) (hτ : 0 ≤ τ) (γ : ℝ) :
    ‖loopU τ j b h γ‖ ≤ 34 * τ := by
  have n : ∀ (m : ℕ) (a : ℝ), 1 ≤ m → ‖mode j ((m * h : ℕ) : ℤ) a‖ ≤ (m:ℝ) ^ 2 := fun m a hm => by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    refine norm_mode_le _ _ hm' ?_
    rw [show 2 * (((m * h : ℕ) : ℤ) : ℝ) = m * j by rw [hj]; push_cast; ring,
      mul_div_assoc, div_self h0.ne', mul_one, abs_of_nonneg (by linarith)]
  have a1 : |τ * cos γ| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_of_le_one_right hτ (abs_cos_le_one _)
  have a2 : |τ * sin γ| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hτ]; exact mul_le_of_le_one_right hτ (abs_sin_le_one _)
  unfold loopU
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have b1 := n 3 ((3:ℕ) * b) (by norm_num)
  have b2 := n 5 ((5:ℕ) * b) (by norm_num)
  calc _ ≤ τ * ((3:ℕ):ℝ) ^ 2 + τ * ((5:ℕ):ℝ) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

end

/-- Joint continuity of the rotation. -/
lemma continuous_sh {X : Type*} [TopologicalSpace X] {a : X → ℝ} {v : X → JS} (ha : Continuous a)
    (hv : Continuous v) : Continuous fun x => sh (a x) (v x) := by
  let T : C(ℝ, C(Circ, Circ)) := ContinuousMap.curry
    ⟨fun p : ℝ × Circ => p.2 + (p.1 : Circ),
      continuous_snd.add ((AddCircle.continuous_mk' π).comp continuous_fst)⟩
  have : (fun x => sh (a x) (v x)) = fun x => (v x).comp (T (a x)) := by
    funext x; ext y : 1; rfl
  rw [this]
  exact hv.compCM (T.continuous.comp ha)

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ} (θ : Fin 1 → ℝ)

lemma lP_loopU (hh : 1 ≤ h) (τ b γ : ℝ) :
    lP j r h (opB H (loopU τ j b h γ) (lPhi θ j h)) = 0 := by
  refine lP_of_prP ?_
  unfold loopU
  rw [opB_add_left, opB_smul_left, opB_smul_left, lPhi, opB_modeY, opB_modeY]
  simp only [map_add, map_smul]
  rw [prP_cosY, prP_cosY, prP_cosY, prP_cosY, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- The equation at a solution. -/
lemma equation_of_FSol {C η ζ : ℝ} (hh : 1 ≤ h) (hrPhi : Phi (2 * r + 3) (2 * h) = 0)
    (hη : η = j * ζ) (hβ : betaC j r h ≠ 0) (hq : IsResonant (2 * h) (2 * r + 3)) {u₀ : JS}
    (hp0 : lP j r h (opB H u₀ (lPhi θ j h)) = 0) {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (rem H ζ) (lPhi θ j h) (lP j r h)
      u₀ x) {u w : JS} (hu : u = u₀ + lC θ j h x.1)
    (hw : w = lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2) :
    opN H 0 w + ζ • opB H u w + ζ • rem H ζ u w = 0 := by
  have h0 := H.j0.ne'
  obtain ⟨-, -, es, ee⟩ := hx
  rw [← hu, ← hw] at es ee
  simp only [opBL_apply] at es ee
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
  have e5 : opN H 0 w = ζ • x.2 := by
    rw [hw, opN_add, opN_lPhi θ H hq, zero_add, opN_smul, e3, smul_smul, hη]
    congr 1; field_simp
  rw [e5]
  conv_lhs => rw [ee]
  rw [smul_neg, smul_add]; abel

/-- The symmetry of the system. -/
lemma FSol.turn {C η ζ : ℝ} (hh : 1 ≤ h) (hrPhi : Phi (2 * r + 3) (2 * h) = 0) (hj : j = 2 * h)
    (h0 : 0 < ζ) (h1 : 4 * ζ ≤ 1) {u₀ : JS} {x : (ℝ × ℝ) × YS}
    (hx : FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (rem H ζ) (lPhi θ j h) (lP j r h)
      u₀ x) (n1 : ‖u₀ + lC θ j h x.1‖ ≤ 2)
    (n2 : ‖lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi) x.2‖ ≤ 2) :
    FSol C η (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (rem H ζ) (lPhi θ j h) (lP j r h)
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
    rw [e1, e2, e3, bn, bs, rem_neg, rem_sh H _ h0 h1 n1 n2, smul_neg, ← neg_add, ← map_smul,
      ← map_add, map_neg, lP_shY hh, neg_neg]
    exact es
  · simp only
    rw [e1, e2, e3, bn, bs, rem_neg, rem_sh H _ h0 h1 n1 n2, ← neg_add, ← map_add, neg_neg]
    conv_lhs => rw [ee]
    rw [map_neg, neg_neg]

end

end FixedWidths
