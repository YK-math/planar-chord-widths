module

public import FixedWidths.LoopNear

@[expose] public section

/-! # The loop of jet fields near every even root -/

open Real Set Filter Topology

namespace FixedWidths.NearRes

set_option maxHeartbeats 1000000 in
/-- **Loops of jet fields near every even root.** The exponent need not be resonant. -/
theorem exists_loopFam : ∃ a > 0, ∃ c > 0, ∃ c' > 0, ∀ n : ℕ, Even n → 2 ≤ n → ∀ q, 7 ≤ q →
    ∀ δ, 0 < δ → δ ≤ a / (n:ℝ) ^ 3 → |Phi q n| / n ≤ c * (n:ℝ) ^ 3 * δ → ∃ (r : ℝ) (h : ℕ) (v₁ v₂ : ℝ → JS), n = 2 * h ∧
      q = 2 * r + 3 ∧ Reg (n:ℝ) r ∧ LoopFam n r δ (c' * δ) h v₁ v₂ := by
  obtain ⟨C1, C2, C3, C4, C5⟩ := loopC_ge
  set C := loopC with hC
  have C0 : 0 < C := by linarith
  have ho := opC_pos
  have F0 := famC_pos C1
  set τ : ℝ := 1 / (272 * C) with hτ
  have τ0 : 0 < τ := by positivity
  have Fτ : famC C / 100 ≤ τ / 200 := by
    rw [famC, hτ, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : C ≤ C ^ 6 := le_self_pow₀ C1 (by norm_num)
    linarith
  have F1 : famC C ≤ 1 / 1024 := by
    rw [famC]
    have := one_le_pow₀ C1 (n := 6)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have τ25 : τ ≤ 1 / 25 := by
    rw [hτ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨famC C / 100, by positivity, famC C / 100, by positivity, τ / 384, by positivity,
    fun n hn hn2 q q7 δ δ0 hδ hPhi => ?_⟩
  obtain ⟨h, rfl⟩ := hn.two_dvd
  have jp : (0:ℝ) < ((2 * h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h)
  have hsm : |Phi q (2 * h)| ≤ ((2 * h : ℕ) : ℝ) / 1000 := by
    have h1 : ((2 * h : ℕ) : ℝ) ^ 3 * δ ≤ famC C / 100 := by
      rw [le_div_iff₀ (by positivity)] at hδ; linarith
    rw [div_le_iff₀ jp] at hPhi
    refine hPhi.trans ?_
    calc _ = famC C / 100 * (((2 * h : ℕ) : ℝ) ^ 3 * δ) * ((2 * h : ℕ) : ℝ) := by ring
      _ ≤ 1 / 100 * (1 / 100) * ((2 * h : ℕ) : ℝ) := by gcongr <;> linarith
      _ ≤ _ := by linarith
  have hq := nearRes_of_le hn hn2 q7 hsm
  have hmix := mixed_two_le_of_small hn hn2 q7 hsm
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 3 := ⟨(q - 3) / 2, by ring⟩
  have q1 := hq.ge hn hn2
  have q2 := hq.le
  have H : Reg ((2 * h : ℕ) : ℝ) r := by
    have j2 : (2:ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast hn2
    refine ⟨j2, ?_, by linarith⟩
    rcases hn2.eq_or_lt with e | e
    · rw [← e]; push_cast; linarith
    · have : 4 ≤ 2 * h := by omega
      have : (4:ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith
  set j : ℝ := ((2 * h : ℕ) : ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef]; push_cast; ring
  have j0 := H.j0
  have hh : 1 ≤ h := by omega
  have hh0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hrPhi : NearRes (2 * h) (2 * r + 3) := hq
  -- the scales
  set ζ := δ * j ^ 2 / 12 with hζ
  set η := j * ζ with hη
  have ζ0 : 0 < ζ := by positivity
  have η0 : 0 < η := by positivity
  have hη3 : 12 * η = j ^ 3 * δ := by rw [hη, hζ]; ring
  have hη1 : 12 * η ≤ famC C / 100 := by
    rw [le_div_iff₀ (by positivity)] at hδ; linarith
  have hζη : ζ ≤ η := by
    rw [hη]; exact le_mul_of_one_le_left ζ0.le H.j1
  have ζ1 : ζ ≤ 1 / 256 := by linarith
  have hβ : 1 / 8 ≤ |betaC j r h| := by
    have h1 : betaC j r h ≤ -(1 / 8) := by
      unfold betaC
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hmix
        _ = _ := by ring
    rw [abs_of_neg (by linarith)]; linarith
  have hβ0 : betaC j r h ≠ 0 := fun h0 => by rw [h0, abs_zero] at hβ; norm_num at hβ
  let θ : Fin 1 → ℝ := fun _ => -(π / (2 * j))
  have hb : phB θ j = 0 := by
    have := j0.ne'
    simp only [phB, θ]; field_simp; ring
  set g : ℝ := ζ⁻¹ * (Phi (2 * r + 3) (2 * h) / j ^ 2) with hg
  have hG : opN H 0 (lPhi θ j h) = ζ • g • cosY h (phB θ j) := by
    rw [opN_lPhi, hg, smul_smul, mul_inv_cancel_left₀ ζ0.ne']
  have nG : ‖g • cosY h (phB θ j)‖ ≤ famC C / 2 := by
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_cosY_le _ _)).trans ?_
    rw [hg, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ζ0), abs_div,
      abs_of_pos (by positivity : 0 < j ^ 2), inv_mul_le_iff₀ ζ0]
    have e : |Phi (2 * r + 3) (2 * h)| / j ^ 2 = |Phi (2 * r + 3) (2 * h)| / j / j := by
      field_simp
    rw [e, div_le_iff₀ j0]
    refine hPhi.trans ?_
    rw [mul_assoc, ← hη3, hη]
    have : 0 ≤ famC C * (j * ζ) := by positivity
    linarith
  have S : FSys C η (famC C) (lC θ j h) (j⁻¹ • Lam H hh hrPhi) (opBL H) (remG H ζ g h (phB θ j)) (lPhi θ j h)
      (lP j r h) := by
    have up : ∀ {x y z : ℝ}, x ≤ y * z → 0 ≤ z → y ≤ C → x ≤ C * z := fun h1 h2 h3 =>
      h1.trans (mul_le_mul_of_nonneg_right h3 h2)
    exact
      { hC := C1, hη := η0.le, hη1 := by linarith, hζ := F0.le, hζ1 := le_rfl
        hc := fun a => up (norm_lC θ hj j0 a) (norm_nonneg a) C2
        hL := fun a => by
          refine up (y := lamC) ?_ (norm_nonneg a) C3
          change ‖j⁻¹ • Lam H hh hrPhi a‖ ≤ _
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ j0]
          exact (norm_Lam_le H hh hrPhi hj a).trans (le_of_eq (by ring))
        hB := fun v w => up (norm_opB_le H v w) (by positivity) (by linarith)
        hS0 := by
          have a1 : ‖rem H ζ 0 (lPhi θ j h)‖ ≤ C * ζ := up (norm_rem_le H ζ0 (by linarith) (by simp)
            ((norm_lPhi θ hj j0).trans (by norm_num))) ζ0.le C4
          have a2 : C * ζ ≤ C * (famC C / 2) := by gcongr; linarith
          have a3 : famC C / 2 ≤ C * (famC C / 2) := le_mul_of_one_le_left (by positivity) C1
          refine (norm_add_le _ _).trans ?_
          linarith
        hS := fun u u' w w' a1 a2 a3 a4 => by
          have hz : ζ ≤ famC C := by linarith
          rw [remG, remG, add_sub_add_right_eq_sub]
          exact (norm_rem_sub_le H ζ0 (by linarith) a1 a2 a3 a4).trans (by gcongr)
        hφ := norm_lPhi θ hj j0
        hp := fun a => up (norm_lP_le hβ a) (norm_nonneg a) C5 }
  -- the solutions
  let U : ℝ → JS := loopU τ j (phB θ j) h
  have hU : ∀ γ, 8 * C * ‖U γ‖ ≤ 1 := fun γ => by
    have := norm_loopU_le (b := phB θ j) hj j0 τ0.le γ
    calc _ ≤ 8 * C * (34 * τ) := by gcongr
      _ = 1 := by rw [hτ]; field_simp; norm_num
  choose x hx using fun γ => S.exists_sol (hU γ)
  let u : ℝ → JS := fun γ => U γ + lC θ j h (x γ).1
  let ω : ℝ → JS := fun γ => (j⁻¹ • Lam H hh hrPhi) (x γ).2
  let w : ℝ → JS := fun γ => lPhi θ j h + η • ω γ
  have nn : ∀ γ, ‖u γ‖ ≤ 1 ∧ ‖w γ‖ ≤ 2 ∧ ‖ω γ‖ ≤ C := fun γ => S.base (hU γ) (hx γ).ns (hx γ).ne
  have ju : ∀ γ, IsJet j (u γ) := fun γ => (isJet_loopU j0 γ).add
    (((isJet_mode j0 _ _).smul _).add ((isJet_mode j0 _ _).smul _))
  have jw : ∀ γ, IsJet j (w γ) := fun γ => (isJet_mode j0 _ _).add
    (((isJet_Lam H hh hrPhi hj _).smul j⁻¹).smul η)
  let v₁ : ℝ → JS := fun γ => ζ • u γ + ζ • w γ
  let v₂ : ℝ → JS := fun γ => ζ • u γ - ζ • w γ
  have j1 : ∀ γ, IsJet j (v₁ γ) := fun γ => ((ju γ).smul ζ).add ((jw γ).smul ζ)
  have j2 : ∀ γ, IsJet j (v₂ γ) := fun γ => ((ju γ).smul ζ).sub ((jw γ).smul ζ)
  have nu : ∀ γ, ‖ζ • u γ‖ ≤ ζ := fun γ => by
    rw [norm_smul, Real.norm_of_nonneg ζ0.le]
    exact mul_le_of_le_one_right ζ0.le (nn γ).1
  have nw : ∀ γ, ‖ζ • w γ‖ ≤ 2 * ζ := fun γ => by
    rw [norm_smul, Real.norm_of_nonneg ζ0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (nn γ).2.1 ζ0.le
  have n1 : ∀ γ, ‖v₁ γ‖ ≤ 3 * ζ := fun γ => (norm_add_le _ _).trans (by linarith [nu γ, nw γ])
  have n2 : ∀ γ, ‖v₂ γ‖ ≤ 3 * ζ := fun γ => (norm_sub_le _ _).trans (by linarith [nu γ, nw γ])
  have hF : ∀ γ (y : ℝ), opF j r (v₁ γ) y = opF j r (v₂ γ) y := fun γ y => by
    have e := opF_seg H ζ0 (by linarith) ((nn γ).1.trans one_le_two) (nn γ).2.1 (ju γ) (jw γ) y
    rw [equation_of_FSol H θ hh hrPhi hη hβ0 hG (lP_loopU H θ hh _ _ _) (hx γ) rfl rfl] at e
    have h0 : (0 : YS) (y : Circ) = 0 := rfl
    rw [h0, mul_zero] at e
    exact sub_eq_zero.mp e
  -- continuity
  have cU : Continuous U := continuous_loopU
  have cx : Continuous x := by
    refine continuous_iff_continuousAt.mpr fun γ => ?_
    have t : Tendsto (fun γ' => 6 * C * ‖U γ' - U γ‖) (𝓝 γ) (𝓝 0) := by
      have : Continuous fun γ' => 6 * C * ‖U γ' - U γ‖ := by fun_prop
      have := this.tendsto γ
      rwa [sub_self, norm_zero, mul_zero] at this
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun γ' => ?_) t
    obtain ⟨a, b⟩ := S.sol_dist (hU γ') (hU γ) (hx γ') (hx γ)
    exact max_le a b
  have cu : Continuous u := cU.add ((lC θ j h).continuous.comp (continuous_fst.comp cx))
  have cw : Continuous w := continuous_const.add
    (((j⁻¹ • Lam H hh hrPhi).continuous.comp (continuous_snd.comp cx)).const_smul η)
  have c1' : Continuous v₁ := (cu.const_smul ζ).add (cw.const_smul ζ)
  have c2' : Continuous v₂ := (cu.const_smul ζ).sub (cw.const_smul ζ)
  -- the exchange
  have hxπ : ∀ γ, x (γ + π) = ((x γ).1, -shY (π / (2 * h)) (x γ).2) := fun γ => by
    refine S.sol_unique (hU (γ + π)) (hx (γ + π)) ?_
    have := FSol.turn H θ hh hrPhi hj ζ0 (by linarith) (hx γ) ((nn γ).1.trans one_le_two) (nn γ).2.1
    have e : sh (π / (2 * h)) (U γ) = U (γ + π) := sh_loopU hh γ
    rwa [e] at this
  have uπ : ∀ γ, u (γ + π) = sh (π / (2 * h)) (u γ) := fun γ => by
    change U (γ + π) + lC θ j h (x (γ + π)).1 = sh _ (U γ + lC θ j h (x γ).1)
    rw [hxπ, map_add, sh_lC θ hh]
    congr 1
    exact (sh_loopU hh γ).symm
  have wπ : ∀ γ, w (γ + π) = -sh (π / (2 * h)) (w γ) := fun γ => by
    change lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi (x (γ + π)).2) =
      -sh _ (lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi (x γ).2))
    rw [hxπ]
    simp only
    rw [map_neg, Lam_sh H _ hh hrPhi hj, map_add, sh_lPhi θ hh, map_smul, map_smul, smul_neg,
      smul_neg]
    abel
  -- the period
  have hx2 : ∀ γ, x (γ + 2 * π) = x γ := fun γ => by
    refine S.sol_unique (hU _) (hx _) ?_
    have e : U (γ + 2 * π) = U γ := by
      simp only [U, loopU, cos_add_two_pi, sin_add_two_pi]
    rw [e]; exact hx γ
  have u2 : ∀ γ, u (γ + 2 * π) = u γ := fun γ => by
    simp only [u, hx2, U, loopU, cos_add_two_pi, sin_add_two_pi]
  have w2 : ∀ γ, w (γ + 2 * π) = w γ := fun γ => by simp only [w, ω, hx2]
  -- the reflection
  have hxr : ∀ γ, x γ = (rZ (x γ).1, rfY (x γ).2) := fun γ => by
    refine S.sol_unique (hU γ) (hx γ) ?_
    refine FSol.reflect H hh hrPhi hj hb ζ0 (by linarith) (hx γ) ((nn γ).1.trans one_le_two)
      (nn γ).2.1 ?_
    simp only [U, hb]; exact rf_loopU γ
  have ur' : ∀ γ, rf (u γ) = u γ := fun γ => by
    change rf (U γ + lC θ j h (x γ).1) = U γ + lC θ j h (x γ).1
    have e := congrArg Prod.fst (hxr γ)
    simp only at e
    rw [map_add, rf_lC hb, ← e]
    congr 1
    simp only [U, hb]; exact rf_loopU γ
  have wr' : ∀ γ, rf (w γ) = w γ := fun γ => by
    change rf (lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi (x γ).2)) =
      lPhi θ j h + η • (j⁻¹ • Lam H hh hrPhi (x γ).2)
    have e := congrArg Prod.snd (hxr γ)
    simp only at e
    rw [map_add, rf_lPhi hb, map_smul, map_smul, ← Lam_rf H hh hrPhi hj, ← e]
  have hδζ : 12 * ζ / j ^ 2 = δ := by rw [hζ]; field_simp
  refine ⟨r, h, v₁, v₂, rfl, rfl, H, ⟨j1, j2, fun γ => (n1 γ).trans (by rw [← hδζ]; field_simp; norm_num),
    fun γ => (n2 γ).trans (by rw [← hδζ]; field_simp; norm_num), fun γ => (n1 γ).trans (by linarith),
    fun γ => (n2 γ).trans (by linarith), hF, c1', c2', fun γ => ?_, fun γ => ?_, fun γ => ?_,
    fun γ => ?_, fun γ => ?_, fun γ => ?_, fun γ ρ s α hρ hs => ?_, fun γ => ?_⟩⟩
  rotate_right
  · have e : v₁ γ - v₂ γ - (δ * j ^ 2 / 6) • mode j (h : ℤ) 0 = (2 * ζ * η) • ω γ := by
      have e1 : δ * j ^ 2 / 6 = 2 * ζ := by rw [hζ]; ring
      have e2 : w γ = mode j (h : ℤ) 0 + η • ω γ := by
        change lPhi θ j h + _ = _; rw [lPhi, hb]
      change ζ • u γ + ζ • w γ - (ζ • u γ - ζ • w γ) - _ = _
      rw [e1, e2, mul_smul]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * ζ * η * ‖ω γ‖ ≤ 2 * ζ * η * C := by gcongr; exact (nn γ).2.2
      _ = 2 * ζ * (C * η) := by ring
      _ ≤ 2 * ζ * (C * (j ^ 3 * δ)) := by gcongr; linarith
      _ = _ := by rw [hζ]; ring
  · change ζ • u (γ + π) + ζ • w (γ + π) = sh _ (ζ • u γ - ζ • w γ)
    rw [uπ, wπ, smul_neg, ← sub_eq_add_neg, ← map_smul, ← map_smul, ← map_sub]
  · change ζ • u (γ + π) - ζ • w (γ + π) = sh _ (ζ • u γ + ζ • w γ)
    rw [uπ, wπ, smul_neg, sub_neg_eq_add, ← map_smul, ← map_smul, ← map_add]
  · simp only [v₁, u2, w2]
  · simp only [v₂, u2, w2]
  · simp only [v₁, map_add, map_smul, ur', wr']
  · simp only [v₂, map_sub, map_smul, ur', wr']
  have z : ∀ {m : ℕ} (n : ℕ) (b : ℝ), n ≠ m → prP m (c1 (mode j (n : ℤ) b)) = 0 :=
    fun n b hn => by rw [c1_mode, prP_cosY, ite_eq_right (by simpa using hn)]
  have zC : ∀ {m : ℕ}, 2 * h ≠ m → prP m (c1 (lC θ j h (x γ).1)) = 0 := fun hm => by
    have e : lC θ j h (x γ).1 = (x γ).1.1 • mode j ((2 * h : ℕ) : ℤ) (phB θ j) +
      (x γ).1.2 • mode j ((2 * h : ℕ) : ℤ) (phB θ j - π / 2) := rfl
    rw [e]
    simp only [map_add, map_smul, z _ _ hm, smul_zero, add_zero]
  -- the normalised direction
  have hω : ‖(1 / C) • ω γ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ C0, mul_one]
    exact (nn γ).2.2
  have hwC : w γ = mode j (h : ℤ) (phB θ j) + (η * C) • ((1 / C) • ω γ) := by
    rw [smul_smul, mul_assoc, mul_one_div_cancel C0.ne', mul_one]; rfl
  have hηC : η * C ≤ τ / 200 := by
    have : 12 * (η * C) ≤ famC C / 100 * C := by nlinarith
    have e : famC C / 100 * C ≤ 12 * (τ / 200) := by
      rw [famC, hτ, div_div, div_mul_eq_mul_div, div_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : C * C ≤ C ^ 6 := by
        rw [← sq]; exact pow_le_pow_right₀ C1 (by norm_num)
      nlinarith
    linarith
  have main : ∀ t : ℝ, τ / 2 ≤ |t| → |t| ≤ τ →
      ∀ m : ℕ, FlipsAt m → 2 ≤ m → ∀ ur : JS,
      u γ = t • mode j ((m * h : ℕ) : ℤ) (m * phB θ j) + ur → prP h (c1 ur) = 0 →
      prP (m * h) (c1 ur) = 0 → ∃ y, τ / 384 * δ ≤ |jh j (v₁ γ) y - ρ * jh j (v₂ γ) (s * y + α)| := by
    intro t t1 t2 m hm m2 ur hur a1 a5
    obtain ⟨y, hy⟩ := far_of_jets_gen H hm m2 hh hur hwC hω a1 a5 (by linarith) (by linarith)
      (by positivity) (by linarith) ζ0 ζ1 (n1 γ) (n2 γ) ρ s α hρ hs
    refine ⟨y, le_trans ?_ hy⟩
    rw [← hδζ]
    calc τ / 384 * (12 * ζ / j ^ 2) = ζ * (τ / 2) / (16 * j ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have cs2 := sin_sq_add_cos_sq γ
  have amp : ∀ y : ℝ, |y| ≤ 1 → 1 / 2 ≤ |y| → τ / 2 ≤ |τ * y| ∧ |τ * y| ≤ τ := fun y h1 h2 => by
    rw [abs_mul, abs_of_pos τ0]; constructor <;> nlinarith
  by_cases hc : 1 / 2 ≤ |cos γ|
  · obtain ⟨t1, t2⟩ := amp _ (abs_cos_le_one γ) hc
    refine main (τ * cos γ) t1 t2 3 flipsAt_three (by norm_num)
      ((τ * sin γ) • mode j ((5 * h : ℕ) : ℤ) ((5 : ℕ) * phB θ j) + lC θ j h (x γ).1)
      (by change loopU _ _ _ _ _ + _ = _; unfold loopU; rw [add_assoc]) ?_ ?_
    · rw [map_add, map_add, map_smul, map_smul, z _ _ (by omega), zC (by omega), smul_zero, add_zero]
    · rw [map_add, map_add, map_smul, map_smul, z _ _ (by omega), zC (by omega), smul_zero, add_zero]
  · have hs' : 1 / 2 ≤ |sin γ| := by
      push Not at hc
      by_contra hcon
      push Not at hcon
      have a := sq_lt_sq' (by linarith [abs_nonneg (cos γ)]) hc
      have b := sq_lt_sq' (by linarith [abs_nonneg (sin γ)]) hcon
      rw [sq_abs] at a b
      linarith
    obtain ⟨t1, t2⟩ := amp _ (abs_sin_le_one γ) hs'
    refine main (τ * sin γ) t1 t2 5 flipsAt_five (by norm_num)
      ((τ * cos γ) • mode j ((3 * h : ℕ) : ℤ) ((3 : ℕ) * phB θ j) + lC θ j h (x γ).1)
      (by change loopU _ _ _ _ _ + _ = _; unfold loopU; abel) ?_ ?_
    · rw [map_add, map_add, map_smul, map_smul, z _ _ (by omega), zC (by omega), smul_zero, add_zero]
    · rw [map_add, map_add, map_smul, map_smul, z _ _ (by omega), zC (by omega), smul_zero, add_zero]

end FixedWidths.NearRes
