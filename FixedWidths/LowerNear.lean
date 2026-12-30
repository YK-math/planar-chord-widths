module

public import FixedWidths.SolveNear
public import FixedWidths.NearSmall
public import FixedWidths.LowerMain

@[expose] public section

/-!
# Failure of the identification near a resonant exponent

If the simultaneous approximation error and the normalised multiplier `|Φ_j(q)| / j` are both at
most a small constant times `j³ δ`, two non-similar bodies near the unit disc have the same chord
measure and the same widths in all the given directions. The exponent `q` is not required to be
resonant.
-/

open Real Set

namespace FixedWidths.NearRes

section
variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) {j r : ℝ} {h : ℕ} (H : Reg j r)

lemma opN_lOm (hj : j = 2 * h) (hh : 1 ≤ h) (hr : NearRes (2 * h) (2 * r + 3))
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

lemma opN_lPhi : opN H 0 (lPhi θ j h) = (Phi (2 * r + 3) (2 * h) / j ^ 2) • cosY h (phB θ j) := by
  rw [lPhi, opN_modeY, show (2 * (h:ℤ)).natAbs = 2 * h by omega]

/-- The shift of the coefficients at the double frequency. -/
lemma lC_add (σ σ' : ℝ × ℝ) : lC θ j h σ + lC θ j h σ' = lC θ j h (σ + σ') := (map_add _ _ _).symm

lemma norm_cosY_le (n : ℤ) (a : ℝ) : ‖cosY n a‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
    induction x using QuotientAddGroup.induction_on with | H x => exact abs_cos_le_one _

end

/-- Failure at large even degrees, with a pair of origin-symmetric bodies which stay at distance
`c' δ` under all scalings, rotations and reflections. The exponent need not be resonant. -/
def LowerFarAll {k : ℕ} [NeZero k] (θ : Fin k → ℝ) : Prop :=
  ∃ a > 0, ∃ c > 0, ∃ c' > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, 7 ≤ q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        (∀ i, width K (θ i) = width L (θ i)) ∧ FarPair (c' * δ) K L

set_option maxHeartbeats 1000000 in
/-- **Failure near the resonant exponents** for distinct directions. -/
theorem lowerFarAll_of_distinct {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    LowerFarAll θ := by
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
  refine ⟨ε / 1000, by positivity, ε / (16384 * (1 + B)), by positivity, ε / 9600, by positivity,
    max j₀ (max ⌈(2 * B + 1) / ε⌉₊ (2 * k + 32)), fun n hn hn2 hnJ q q7 δ δ0 hδ hL => ?_⟩
  obtain ⟨h, rfl⟩ := hn.two_dvd
  have hj0 : j₀ ≤ 2 * h := (le_max_left _ _).trans hnJ
  have hkh : 2 * k + 32 ≤ 2 * h := (le_max_right _ _).trans ((le_max_right _ _).trans hnJ)
  have hjε : (2 * B + 1) / ε ≤ ((2 * h : ℕ) : ℝ) := Nat.ceil_le.mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hnJ))
  have hc1 : ε / (16384 * (1 + B)) ≤ ε / 16384 := by gcongr; linarith
  have jp : (0:ℝ) < ((2 * h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h)
  have hres : resonance θ (2 * h) ≤ ε / (16384 * (1 + B)) * ((2 * h : ℕ) : ℝ) ^ 3 * δ :=
    (le_add_of_nonneg_right (by positivity)).trans hL
  have hPhi : |Phi q (2 * h)| / ((2 * h : ℕ) : ℝ) ≤ ε / 16384 * (((2 * h : ℕ) : ℝ) ^ 3 * δ) := by
    refine ((le_add_of_nonneg_left (resonance_nonneg θ _)).trans hL).trans ?_
    rw [mul_assoc]; gcongr
  have hq : NearRes (2 * h) q := by
    refine nearRes_of_small hn (by omega) q7 ?_
    have h1 : ((2 * h : ℕ) : ℝ) ^ 3 * δ ≤ ε / 1000 := by
      rw [le_div_iff₀ (by positivity)] at hδ; linarith
    have h2 : ε / 16384 * (((2 * h : ℕ) : ℝ) ^ 3 * δ) ≤ 1 / 16384 * (1 / 1000) := by
      gcongr
      · linarith
      · refine h1.trans ?_; gcongr; linarith
    rw [div_le_iff₀ jp] at hPhi
    refine hPhi.trans ?_
    calc _ ≤ 1 / 16384 * (1 / 1000) * ((2 * h : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by linarith
  have R1 := hresp (2 * h) hn hj0 q hq
  have q1 := hq.ge hn hn2
  have q2 := hq.le
  have hmix := mixed_two_le hn (by omega) hq
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  set j : ℝ := ((2 * h : ℕ) : ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef]; push_cast; ring
  have j4 : 32 ≤ j := by
    rw [hjdef]; exact_mod_cast (by omega : 32 ≤ 2 * h)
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
    calc _ ≤ 4 * (ε / (16384 * (1 + B)) * j ^ 3 * δ) :=
          mul_le_mul pi_le_four hres (resonance_nonneg θ _) (by norm_num)
      _ = ε * (j ^ 3 * δ) / (1 + B) * (1 / 4096) := by field_simp; norm_num
      _ = ε * η / (1 + B) * (12 / 4096) := by rw [← hη3]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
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
  set τ := ε / 50 with hτ
  have τ0 : 0 < τ := by positivity
  -- the constant term
  set G : YS := (ζ⁻¹ * (Phi (2 * r + 3) (2 * h) / j ^ 2)) • cosY h (phB θ j) with hGdef
  have hφ0 : opN H 0 (lPhi θ j h) = ζ • G := by
    rw [opN_lPhi, hGdef, smul_smul, mul_inv_cancel_left₀ ζ0.ne']
  have nG : ‖G‖ ≤ ε / 1024 := by
    rw [hGdef, norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_cosY_le _ _)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ζ0), abs_div, abs_of_pos (by positivity : 0 < j ^ 2),
      inv_mul_le_iff₀ ζ0]
    have e : |Phi (2 * r + 3) (2 * h)| / j ^ 2 = |Phi (2 * r + 3) (2 * h)| / j / j := by
      field_simp
    rw [e, div_le_iff₀ j0]
    refine hPhi.trans ?_
    rw [← hη3, hη]
    have : 0 ≤ ε * (j * ζ) := by positivity
    linarith
  set σ₀ : ℝ × ℝ := -lP j r h G with hσ₀
  have nσ₀ : ‖σ₀‖ ≤ ε / 64 := by
    rw [hσ₀, norm_neg]
    exact (norm_lP_le hβ G).trans (by linarith)
  have hp0 : lP j r h (opB H (τ • mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j) + lC θ j h σ₀) (lPhi θ j h) + G) = 0 := by
    rw [opB_add_left, map_add, map_add, lP_five θ H hh, lP_lC θ H hh hβ0, zero_add, hσ₀, neg_add_cancel]
  have hS : Sys C ε η ζ (τ • mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j) + lC θ j h σ₀) (lPsi θ j h) (lC θ j h) (lOm θ j r h) (j⁻¹ • Lam H hh hq) (opBL H)
      (rem H ζ) (lPhi θ j h) (lP j r h) R (ev θ) (lD θ j r h) (η⁻¹ • ev θ (lPhi θ j h)) G := by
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
        hd := ?_
        hG := nG.trans (by linarith) }
    · have nC : ‖lC θ j h σ₀‖ ≤ ε / 2 := (norm_lC θ hj j0 σ₀).trans (by linarith)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg τ0.le]
      have : ‖mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j)‖ ≤ 5 ^ 2 := by
        refine norm_mode_le _ _ (by norm_num) ?_
        rw [show 2 * (((5 * h : ℕ) : ℤ) : ℝ) = 5 * j by rw [hj]; push_cast; ring,
          mul_div_assoc, div_self j0.ne']
        norm_num
      calc _ ≤ τ * 5 ^ 2 + ε / 2 := by gcongr
        _ = ε := by rw [hτ]; ring
    · refine (norm_comb_le (K := 32 * C₀) (by positivity) (fun t => norm_om hj j0 (by omega)
        ((R2 t).2.2.trans hCj) (R2 t).2.1 _ _) (fun t => norm_om hj j0 (by omega)
        ((R2 t).2.2.trans hCj) (R2 t).2.1 _ _) a).trans (le_of_eq (by ring))
    · have e : (j⁻¹ • Lam H hh hq) a = j⁻¹ • Lam H hh hq a := rfl
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ j0]
      exact (norm_Lam_le H hh hq hj a).trans (le_of_eq (by ring))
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
    (by linarith) (lP_lC θ H hh hβ0) hp0 (prP_of_lP hh hβ0) (opN_lOm θ H hj hh hq)
    (fun e => by
      change opN H 0 (j⁻¹ • Lam H hh hq e) = _
      rw [opN_smul, opL_Lam])
    hφ0
    (fun a => by
      change _ = lM θ j r h a + (ev θ (lOm θ j r h a) - lM θ j r h a)
      abel) hR2 (by rw [smul_inv_smul₀ η0.ne']) (((isJet_mode j0 _ _).smul _).add (((isJet_mode j0 _ _).smul _).add
      ((isJet_mode j0 _ _).smul _))) (isJet_comb (fun t => isJet_mode j0 _ _)
      (fun t => isJet_mode j0 _ _)) (fun σ => ((isJet_mode j0 _ _).smul _).add
      ((isJet_mode j0 _ _).smul _)) (isJet_comb
      (fun t => (((isJet_mode j0 _ _).smul _).add ((isJet_mode j0 _ _).smul _)).neg)
      (fun t => (((isJet_mode j0 _ _).smul _).add ((isJet_mode j0 _ _).smul _)).neg))
    (fun e => (isJet_Lam H hh hq hj e).smul _) (isJet_mode j0 _ _) hδζ.le
  · have V := isSmoothSupp H jp (n1.trans (by linarith))
    have U := isSmoothSupp H jm (n2.trans (by linarith))
    refine ⟨_, _, A1, A2, hs, hwd, ⟨fun x => ?_, fun x => ?_, fun ρ s α hρ hs => ?_,
      abs_supp_wulff_sub_one H jp (n1.trans (by linarith)),
      abs_supp_wulff_sub_one H jm (n2.trans (by linarith))⟩⟩
    · rw [V.supp_wulff, V.supp_wulff, jh_per]
    · rw [U.supp_wulff, U.supp_wulff, jh_per]
    · have hu' : u = τ • mode j ((5 * h : ℕ) : ℤ) (5 * phB θ j) +
          (lPsi θ j h a + (1:ℝ) • lC θ j h (σ₀ + η • σ)) := by
        rw [hu, one_smul, ← lC_add, map_smul]; abel
      obtain ⟨x, hx⟩ := far_of_jets H hh hu' hw hω (prP_corr θ (by omega) (Or.inl rfl) hh a 1 (σ₀ + η • σ))
        (prP_corr θ (by omega) (Or.inr rfl) hh a 1 (σ₀ + η • σ)) τ0 (by linarith) η0.le (by linarith) ζ0 ζ1
        n1 n2 ρ s α hρ hs
      refine ⟨x, ?_⟩
      rw [V.supp_wulff, U.supp_wulff]
      refine le_trans (le_of_eq ?_) hx
      rw [← hδζ, hτ]; field_simp; norm_num

/-- **Failure near the resonant exponents**: no identification in the class of radius `δ`. -/
theorem not_determines_near {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, 7 ≤ q →
      ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ →
        ¬ Determines q δ θ Finset.univ := by
  obtain ⟨a, ha, c, hc, c', hc', J, H⟩ := lowerFarAll_of_distinct hθ
  refine ⟨a, ha, c, hc, J, fun j hj h2 hJ q hq δ hδ h1 h3 hD => ?_⟩
  obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H j hj h2 hJ q hq δ hδ h1 h3
  exact hf.not_similar (by positivity) hK hL (hD.sim K L hK hL hs fun i _ => hw i)

end FixedWidths.NearRes
