module

public import FixedWidths.Lower
public import FixedWidths.Far

@[expose] public section

/-! # The lower half of the threshold, unconditionally -/

open Real Set

namespace FixedWidths

section
variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) {j r : ℝ} {h : ℕ} (H : Reg j r)

lemma lP_lC (hh : 1 ≤ h) (hb : betaC j r h ≠ 0) (σ : ℝ × ℝ) :
    lP j r h (opB H (lC θ j h σ) (lPhi θ j h)) = σ := by
  obtain ⟨a1, a2⟩ := p_B H hh (phB θ j) (phB θ j)
  obtain ⟨b1, b2⟩ := p_B H hh (phB θ j - π / 2) (phB θ j)
  rw [sub_self, cos_zero, mul_one] at a1
  rw [sub_self, sin_zero, neg_zero, mul_zero] at a2
  rw [show phB θ j - π / 2 - phB θ j = -(π / 2) by ring] at b1 b2
  rw [cos_neg, cos_pi_div_two, mul_zero] at b1
  rw [sin_neg, sin_pi_div_two, neg_neg, mul_one] at b2
  have e : opB H (lC θ j h σ) (lPhi θ j h) =
      σ.1 • opB H (mode j ((2 * h : ℕ) : ℤ) (phB θ j)) (mode j h (phB θ j)) +
      σ.2 • opB H (mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2)) (mode j h (phB θ j)) := by
    rw [← opB_smul_left, ← opB_smul_left, ← opB_add_left]; rfl
  rw [e]
  refine Prod.ext ?_ ?_
  · change (betaC j r h)⁻¹ * p1 h _ = _
    rw [map_add, map_smul, map_smul, a1, b1, smul_zero, add_zero, smul_eq_mul, ← betaC]
    field_simp
  · change (betaC j r h)⁻¹ * p2 h _ = _
    rw [map_add, map_smul, map_smul, a2, b2, smul_zero, zero_add, smul_eq_mul, ← betaC]
    field_simp

omit [NeZero k] in
lemma prP_of_lP (hh : 1 ≤ h) (hb : betaC j r h ≠ 0) (e : YS) (he : lP j r h e = 0) :
    prP h e = 0 := by
  have h1 : (betaC j r h)⁻¹ * p1 h e = 0 := congrArg Prod.fst he
  have h2 : (betaC j r h)⁻¹ * p2 h e = 0 := congrArg Prod.snd he
  have hb' := inv_ne_zero hb
  rw [prP_eq hh, (mul_eq_zero.mp h1).resolve_left hb', (mul_eq_zero.mp h2).resolve_left hb',
    zero_smul, zero_smul, add_zero]

lemma lP_of_prP {e : YS} (he : prP h e = 0) : lP j r h e = 0 := by
  refine Prod.ext ?_ ?_
  · change (betaC j r h)⁻¹ * p1 h e = 0
    rw [p1_of_prP he, mul_zero]
  · change (betaC j r h)⁻¹ * p2 h e = 0
    rw [p2_of_prP he, mul_zero]

omit [NeZero k] in
lemma norm_lP_le (hb : 1 / 8 ≤ |betaC j r h|) (e : YS) : ‖lP j r h e‖ ≤ 16 * ‖e‖ := by
  have h1 : |(betaC j r h)⁻¹| ≤ 8 := by
    rw [abs_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h2 : ∀ x : ℝ, |x| ≤ 2 * ‖e‖ → ‖(betaC j r h)⁻¹ * x‖ ≤ 16 * ‖e‖ := fun x hx => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 8 * (2 * ‖e‖) := mul_le_mul h1 hx (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  exact max_le (h2 _ (abs_p1_le h e)) (h2 _ (abs_p2_le h e))

lemma opN_lOm (hj : j = 2 * h) (hh : 1 ≤ h) (hr : IsResonant (2 * h) (2 * r + 3))
    (a : Fin k → ℝ × ℝ) :
    opN H 0 (lOm θ j r h a) = (-j⁻¹) • opB H (lPsi θ j h a) (lPhi θ j h) := by
  have e1 := map_comb (opL H) (fun t : Fin k => om j r h (t + 1) (phB θ j) (phK θ j))
    (fun t => om j r h (t + 1) (phB θ j) (phK θ j - π / 2)) a
  have e2 := map_comb ((-j⁻¹) • (opBL H).flip (lPhi θ j h))
    (fun t : Fin k => mode j ((2 * h + (t + 1) : ℕ) : ℤ) (phK θ j))
    (fun t => mode j ((2 * h + (t + 1) : ℕ) : ℤ) (phK θ j - π / 2)) a
  refine e1.trans (Eq.trans ?_ e2.symm)
  congr 2 <;> funext t
  · exact opN_om H hj hh (by omega) hr _ _
  · exact opN_om H hj hh (by omega) hr _ _

/-- The mode at five times the resonant frequency does not meet the resonant frequency. -/
lemma lP_five (hh : 1 ≤ h) (τ a : ℝ) :
    lP j r h (opB H (τ • mode j ((5 * h : ℕ) : ℤ) a) (lPhi θ j h)) = 0 := by
  refine lP_of_prP ?_
  rw [opB_smul_left, lPhi, opB_modeY, map_smul, map_add, map_smul, map_smul, prP_cosY, prP_cosY,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- The corrections have no component at the frequencies `j` and `5 j`. -/
lemma prP_corr {m : ℕ} (hk : k < h) (hm : m = h ∨ m = 5 * h) (hh : 1 ≤ h) (a : Fin k → ℝ × ℝ)
    (η : ℝ) (σ : ℝ × ℝ) : prP m (c1 (lPsi θ j h a + η • lC θ j h σ)) = 0 := by
  have z : ∀ (n : ℕ) (b : ℝ), n ≠ m → prP m (c1 (mode j (n : ℤ) b)) = 0 := fun n b hn => by
    rw [c1_mode, prP_cosY, ite_eq_right (by simpa using hn)]
  have e1 : prP m (c1 (lPsi θ j h a)) = 0 := by
    refine (map_comb ((prP m).comp c1) _ _ a).trans ?_
    rw [comb_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := z (2 * h + (t + 1)) (phK θ j) (by omega)
    have h2 := z (2 * h + (t + 1)) (phK θ j - π / 2) (by omega)
    change (a t).1 • prP m (c1 _) + (a t).2 • prP m (c1 _) = 0
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  have e2 : lC θ j h σ = σ.1 • mode j ((2 * h : ℕ) : ℤ) (phB θ j) +
    σ.2 • mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2) := rfl
  have h1 := z (2 * h) (phB θ j) (by omega)
  have h2 := z (2 * h) (phB θ j - π / 2) (by omega)
  rw [e2]
  simp only [map_add, map_smul, e1, h1, h2, smul_zero, add_zero]

lemma opN_lPhi (hr : IsResonant (2 * h) (2 * r + 3)) : opN H 0 (lPhi θ j h) = 0 := by
  rw [lPhi, opN_modeY, show (2 * (h:ℤ)).natAbs = 2 * h by omega, hr.2, zero_div, zero_smul]

lemma norm_modes {n : ℕ} (hj : j = 2 * h) (h0 : 0 < j) (hn : n ≤ 4 * h) (a : ℝ) :
    ‖mode j (n : ℤ) a‖ ≤ 16 := by
  refine (norm_mode_le (M := 4) _ a (by norm_num) ?_).trans (by norm_num)
  have hn' : (n:ℝ) ≤ 4 * h := by exact_mod_cast hn
  have : (0:ℝ) ≤ n := n.cast_nonneg
  rw [abs_of_nonneg (by push_cast; positivity), div_le_iff₀ h0, hj]
  push_cast; linarith

lemma norm_lPhi (hj : j = 2 * h) (h0 : 0 < j) : ‖lPhi θ j h‖ ≤ 1 := by
  refine (norm_mode_le (M := 1) _ _ le_rfl ?_).trans (by norm_num)
  rw [show 2 * ((h:ℤ):ℝ) = j by rw [hj]; push_cast; ring, div_self h0.ne', abs_one]

lemma norm_lPsi (hj : j = 2 * h) (h0 : 0 < j) (hk : k ≤ h) (a : Fin k → ℝ × ℝ) :
    ‖lPsi θ j h a‖ ≤ 32 * k * ‖a‖ := by
  refine (norm_comb_le (by norm_num : (0:ℝ) ≤ 16) (fun t => norm_modes hj h0 (by omega) _)
    (fun t => norm_modes hj h0 (by omega) _) a).trans (le_of_eq (by ring))

lemma norm_om {C : ℝ} {s : ℕ} (hj : j = 2 * h) (h0 : 0 < j) (hs : s ≤ h)
    (hP : |respPlus (2 * r + 3) (2 * h) s / j| ≤ C)
    (hM : |respMinus (2 * r + 3) (2 * h) s / j| ≤ C) (b a : ℝ) :
    ‖om j r h s b a‖ ≤ 32 * C := by
  have hC := (abs_nonneg _).trans hP
  rw [om, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ C * 16 + C * 16 := by
        gcongr
        · exact norm_modes hj h0 (by omega) _
        · exact norm_modes hj h0 (by omega) _
    _ = _ := by ring

lemma norm_lC (hj : j = 2 * h) (h0 : 0 < j) (σ : ℝ × ℝ) : ‖lC θ j h σ‖ ≤ 32 * ‖σ‖ := by
  have e : lC θ j h σ = σ.1 • mode j ((2 * h : ℕ) : ℤ) (phB θ j) +
    σ.2 • mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2) := rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc _ ≤ ‖σ‖ * 16 + ‖σ‖ * 16 := by
        gcongr
        · exact norm_fst_le σ
        · exact norm_modes hj h0 (by omega) _
        · exact norm_snd_le σ
        · exact norm_modes hj h0 (by omega) _
    _ = _ := by ring

end

/-- The constant of the linear data. -/
noncomputable def bigC (k : ℕ) (C₀ Q : ℝ) : ℝ :=
  1 + 32 * k + 64 * k * C₀ + 32 + lamC + 32 * opC + 16 + Q

/-- Lower half of the threshold at large even roots, with a pair of origin-symmetric bodies which
stay at distance `c' δ` under all scalings, rotations and reflections. -/
def LowerFar {k : ℕ} [NeZero k] (θ : Fin k → ℝ) : Prop :=
  ∃ a > 0, ∃ c > 0, ∃ c' > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j ≤ c * (j:ℝ) ^ 3 * δ →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        (∀ i, width K (θ i) = width L (θ i)) ∧ FarPair (c' * δ) K L

set_option maxHeartbeats 1000000 in
/-- **Lower half of the threshold** for distinct directions. -/
theorem lowerFar_of_distinct {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    LowerFar θ := by
  obtain ⟨CR, hCR, hR⟩ := exists_rightInverse hθ
  obtain ⟨c₀, hc₀, C₀, hC₀, j₀, hresp⟩ := response_bounds k
  have hl := lamC_pos
  have ho := opC_pos
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have hQ : 0 < CR / c₀ := by positivity
  have hkC : 0 ≤ (k:ℝ) * C₀ := by positivity
  set C := bigC k C₀ (CR / c₀) with hC
  have hC1 : 1 ≤ C := by rw [hC, bigC]; linarith
  set ε := epsC C with hε
  have ε0 : 0 < ε := epsC_pos hC1
  have ε1 : ε ≤ 1 / 256 := by
    rw [hε, epsC]
    have := one_le_pow₀ hC1 (n := 8)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set B := 2 * k * C₀ with hB
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨ε / 1000, by positivity, ε / (12 * π * (1 + B)), by positivity, ε / 4800, by positivity,
    max j₀ (max ⌈(2 * B + 1) / ε⌉₊ (2 * k + 4)), fun n hn hn2 hnJ q hq δ δ0 hδ hres => ?_⟩
  obtain ⟨h, rfl⟩ := hn.two_dvd
  have hj0 : j₀ ≤ 2 * h := (le_max_left _ _).trans hnJ
  have hkh : 2 * k + 4 ≤ 2 * h := (le_max_right _ _).trans ((le_max_right _ _).trans hnJ)
  have hjε : (2 * B + 1) / ε ≤ ((2 * h : ℕ) : ℝ) := Nat.ceil_le.mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hnJ))
  have R1 := hresp (2 * h) hn hj0 q hq
  have q1 := resonant_ge hn hn2 hq
  have q2 := resonant_le hn hq
  have hmix := mixed_two_le hn hn2 hq
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  set j : ℝ := ((2 * h : ℕ) : ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef]; push_cast; ring
  have j4 : 4 ≤ j := by
    rw [hjdef]; exact_mod_cast (by omega : 4 ≤ 2 * h)
  have j0 : 0 < j := by linarith
  have H : Reg j r := ⟨by linarith, by nlinarith, by nlinarith⟩
  have hh : 1 ≤ h := by omega
  have hjinv : (2 * B + 1) / j ≤ ε := by
    rw [div_le_iff₀ ε0] at hjε
    rw [div_le_iff₀ j0]; linarith
  -- the scales
  set ζ := δ * j ^ 2 / 12 with hζ
  set η := j * ζ with hη
  have ζ0 : 0 < ζ := by positivity
  have η0 : 0 < η := by positivity
  have hη3 : 12 * η = j ^ 3 * δ := by rw [hη, hζ]; ring
  have hη13 : 12 * η ≤ ε / 1000 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  have hη12 : 12 * η ≤ ε := by linarith
  have hζη : ζ ≤ ε * η := by
    have h1 : 1 / j ≤ ε := by
      refine le_trans ?_ hjinv
      gcongr; linarith
    rw [div_le_iff₀ j0] at h1
    calc ζ = 1 * ζ := (one_mul _).symm
      _ ≤ ε * j * ζ := by gcongr
      _ = _ := by rw [hη]; ring
  have ζ1 : ζ ≤ 1 / 256 := by
    have : ε * η ≤ 1 * (1 / 256) := by gcongr <;> linarith
    linarith
  -- the defects
  have hdef : ∀ i, |defect θ j i| ≤ ε * η / (1 + B) := fun i => by
    refine (abs_defect_le θ j0 rfl i).trans ?_
    calc _ ≤ π * (ε / (12 * π * (1 + B)) * j ^ 3 * δ) :=
          mul_le_mul_of_nonneg_left hres pi_pos.le
      _ = ε * (j ^ 3 * δ) / (12 * (1 + B)) := by have := pi_pos.ne'; field_simp
      _ = _ := by rw [← hη3]; field_simp
  -- the response coefficients
  have R2 : ∀ t : Fin k, c₀ ≤ respMinus (2 * r + 3) (2 * h) (t + 1) / j ∧
      |respMinus (2 * r + 3) (2 * h) (t + 1) / j| ≤ C₀ ∧
      |respPlus (2 * r + 3) (2 * h) (t + 1) / j| ≤ C₀ / j := fun t => by
    obtain ⟨a1, a2, a3⟩ := R1 (t + 1) (by omega) (by omega)
    refine ⟨a1, by rw [abs_of_nonneg (hc₀.le.trans a1)]; exact a2, ?_⟩
    rw [abs_div, abs_of_pos j0]
    gcongr
  have hCj : C₀ / j ≤ C₀ := div_le_self hC₀.le (by linarith)
  -- the coefficient at the resonant frequency
  have hβ : 1 / 8 ≤ |betaC j r h| := by
    have h1 : betaC j r h ≤ -(1 / 8) := by
      unfold betaC
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hmix
        _ = _ := by ring
    rw [abs_of_neg (by linarith)]; linarith
  have hβ0 : betaC j r h ≠ 0 := fun h0 => by rw [h0, abs_zero] at hβ; norm_num at hβ
  obtain ⟨R, hR1, hR2⟩ := exists_lR (r := r) (j := j) (h := h) θ hc₀ hR
    fun t => (R2 t).1.trans (le_abs_self _)
  have hrPhi : Phi (2 * r + 3) (2 * h) = 0 := hq.2
  set τ := ε / 25 with hτ
  have τ0 : 0 < τ := by positivity
  have hS : Sys C ε η ζ (τ • mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j)) (lPsi θ j h) (lC θ j h) (lOm θ j r h) (j⁻¹ • Lam H hh hrPhi) (opBL H)
      (rem H ζ) (lPhi θ j h) (lP j r h) R (ev θ) (lD θ j r h) (η⁻¹ • ev θ (lPhi θ j h)) := by
    have up : ∀ {x y z : ℝ}, x ≤ y * z → 0 ≤ z → y ≤ C → x ≤ C * z := fun h1 h2 h3 =>
      h1.trans (mul_le_mul_of_nonneg_right h3 h2)
    refine
      { hC := hC1, hε := le_rfl, hη := η0, hηε := by linarith, hζ := ζ0.le, hζη := hζη
        hu₀ := ?_
        hΨ := fun a => up (norm_lPsi θ hj j0 (by omega) a) (norm_nonneg a) (by
          rw [hC, bigC]; linarith)
        hc := fun a => up (norm_lC θ hj j0 a) (norm_nonneg a) (by rw [hC, bigC]; linarith)
        hOm := fun a => up (y := 64 * k * C₀) ?_ (norm_nonneg a) (by rw [hC, bigC]; linarith)
        hL := fun a => up (y := lamC) ?_ (norm_nonneg a) (by rw [hC, bigC]; linarith)
        hB := fun v w => up (norm_opB_le H v w) (by positivity) (by rw [hC, bigC]; linarith)
        hS0 := up (norm_rem_le H ζ0 (by linarith) (by simp)
          ((norm_lPhi θ hj j0).trans (by norm_num))) ζ0.le (by rw [hC, bigC]; linarith)
        hS := fun u u' w w' a1 a2 a3 a4 => (norm_rem_sub_le H ζ0 (by linarith) a1 a2 a3 a4).trans
          (by
            have : 32 * opC ≤ C := by rw [hC, bigC]; linarith
            gcongr)
        hφ := norm_lPhi θ hj j0
        hp := fun a => up (norm_lP_le hβ a) (norm_nonneg a) (by rw [hC, bigC]; linarith)
        hR := fun a => up (hR1 a) (norm_nonneg a) (by rw [hC, bigC]; linarith)
        hev := norm_ev_le θ
        hD := fun a => ?_
        hd := ?_ }
    · rw [norm_smul, Real.norm_of_nonneg τ0.le]
      have : ‖mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j)‖ ≤ 5 ^ 2 := by
        refine norm_mode_le _ _ (by norm_num) ?_
        rw [show 2 * (((5 * h : ℕ) : ℤ) : ℝ) = 5 * j by rw [hj]; push_cast; ring,
          mul_div_assoc, div_self j0.ne']
        norm_num
      calc _ ≤ τ * 5 ^ 2 := by gcongr
        _ = ε := by rw [hτ]; ring
    · refine (norm_comb_le (K := 32 * C₀) (by positivity) (fun t => norm_om hj j0 (by omega)
        ((R2 t).2.2.trans hCj) (R2 t).2.1 _ _) (fun t => norm_om hj j0 (by omega)
        ((R2 t).2.2.trans hCj) (R2 t).2.1 _ _) a).trans (le_of_eq (by ring))
    · have e : (j⁻¹ • Lam H hh hrPhi) a = j⁻¹ • Lam H hh hrPhi a := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ j0]
      exact (norm_Lam_le H hh hrPhi hj a).trans (le_of_eq (by ring))
    · refine (norm_lD_le θ hj (K := C₀ / j + C₀ * (ε / (2 * (1 + B)))) (by positivity)
        (fun t i => add_le_add (R2 t).2.2 (mul_le_mul (R2 t).2.1 ((hdef i).trans ?_)
          (abs_nonneg _) hC₀.le)) a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
      · calc ε * η / (1 + B) ≤ ε * (1 / 2) / (1 + B) := by gcongr; linarith
          _ = _ := by field_simp
      · have e : 2 * k * (C₀ / j + C₀ * (ε / (2 * (1 + B)))) =
            B / j + ε / 2 * (B / (1 + B)) := by rw [hB]; field_simp
        have h1 : B / (1 + B) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h2 : B / j ≤ ε / 2 := by
          have : (2 * B + 1) / j = 2 * (B / j) + 1 / j := by field_simp
          have : 0 < 1 / j := by positivity
          linarith
        rw [e]
        calc _ ≤ ε / 2 + ε / 2 * 1 := by gcongr
          _ = _ := by ring
    · refine abs_comp_le _ ε0.le fun i => ?_
      change |η⁻¹ * (lPhi θ j h (θ i : Circ)).1| ≤ ε
      rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ η0]
      refine (abs_lPhi_dir θ hj i).trans ((hdef i).trans ?_)
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ ε * η * B := by positivity
      linarith
  have hδζ : 12 * ζ / j ^ 2 = δ := by rw [hζ]; field_simp
  obtain ⟨a, σ, ω, u, w, hu, hw, hω, jp, jm, n1, n2, A1, A2, hs, hwd⟩ :=
    exists_jets_of_sys (M0 := lM θ j r h) (h := h) H hS rfl (by linarith) ζ0
    (by linarith) (lP_lC θ H hh hβ0) (lP_five θ H hh _ _) (prP_of_lP hh hβ0) (opN_lOm θ H hj hh hq)
    (fun e => by
      change opN H 0 (j⁻¹ • Lam H hh hrPhi e) = _
      rw [opN_smul, opL_Lam])
    (opN_lPhi θ H hq)
    (fun a => by
      change _ = lM θ j r h a + (ev θ (lOm θ j r h a) - lM θ j r h a)
      abel) hR2 (by rw [smul_inv_smul₀ η0.ne']) ((isJet_mode j0 _ _).smul _) (isJet_comb (fun t => isJet_mode j0 _ _)
      (fun t => isJet_mode j0 _ _)) (fun σ => ((isJet_mode j0 _ _).smul _).add
      ((isJet_mode j0 _ _).smul _)) (isJet_comb
      (fun t => (((isJet_mode j0 _ _).smul _).add ((isJet_mode j0 _ _).smul _)).neg)
      (fun t => (((isJet_mode j0 _ _).smul _).add ((isJet_mode j0 _ _).smul _)).neg))
    (fun e => (isJet_Lam H hh hrPhi hj e).smul _) (isJet_mode j0 _ _) hδζ.le
  · have V := isSmoothSupp H jp (n1.trans (by linarith))
    have U := isSmoothSupp H jm (n2.trans (by linarith))
    refine ⟨_, _, A1, A2, hs, hwd, ⟨fun x => ?_, fun x => ?_, fun ρ s α hρ hs => ?_,
      abs_supp_wulff_sub_one H jp (n1.trans (by linarith)),
      abs_supp_wulff_sub_one H jm (n2.trans (by linarith))⟩⟩
    · rw [V.supp_wulff, V.supp_wulff, jh_per]
    · rw [U.supp_wulff, U.supp_wulff, jh_per]
    · obtain ⟨x, hx⟩ := far_of_jets H hh hu hw hω (prP_corr θ (by omega) (Or.inl rfl) hh a η σ)
        (prP_corr θ (by omega) (Or.inr rfl) hh a η σ) τ0 (by linarith) η0.le (by linarith) ζ0 ζ1
        n1 n2 ρ s α hρ hs
      refine ⟨x, ?_⟩
      rw [V.supp_wulff, U.supp_wulff]
      refine le_trans (le_of_eq ?_) hx
      rw [← hδζ, hτ]; field_simp; norm_num

/-- The bodies of the lower half are not similar. -/
lemma FarPair.not_similar {κ δ : ℝ} {K L : Set Plane} (h : FarPair κ K L) (hκ : 0 < κ)
    (hK : Admissible δ K) (hL : Admissible δ L) : ¬ Similar K L :=
  not_similar_of_far hK.body hL.body h.symm_left h.symm_right hκ h.far

/-- **Lower half of the threshold** for distinct directions. -/
theorem lowerLocal_of_distinct {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    LowerLocal θ := by
  obtain ⟨a, ha, c, hc, c', hc', J, H⟩ := lowerFar_of_distinct hθ
  refine ⟨a, ha, c, hc, J, fun j hj h2 hJ q hq δ hδ h1 h3 hD => ?_⟩
  obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H j hj h2 hJ q hq δ hδ h1 h3
  exact hf.not_similar (by positivity) hK hL (hD.sim K L hK hL hs fun i _ => hw i)

/-- **Optimality of the exponent, unconditionally**: no configuration of `k` distinct directions
identifies at a scale `b q ^ (-γ)` with `γ < γ_k`; this fails at infinitely many even roots. -/
theorem not_determines_of_lt_gammaExp {k : ℕ} [NeZero k] (hk : 2 ≤ k) {θ : Fin k → ℝ}
    (hθ : DistinctDirections θ) {γ b : ℝ} (hγ : γ < gammaExp k) (hb : 0 < b) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧
      ¬ Determines q (b * q ^ (-γ)) θ Finset.univ :=
  not_determines_of_lt_gammaExp_of_local hk θ (lowerLocal_of_distinct hθ) hγ hb M

end FixedWidths
