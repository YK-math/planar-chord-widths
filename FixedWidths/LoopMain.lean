module

public import FixedWidths.LoopFam

@[expose] public section

/-! # One continuous observation is not enough, at every even root -/

open Real Set Filter Topology

namespace FixedWidths

/-- The support function of a jet field on the circle. -/
noncomputable def jhY (j : ℝ) (v : JS) : YS := cosY 0 0 + (1 / j ^ 2) • c1 v

lemma jhY_coe (j : ℝ) (v : JS) (x : ℝ) : jhY j v (x : Circ) = jh j v x := by
  change cosY 0 0 (x : Circ) + 1 / j ^ 2 * (v (x : Circ)).1 = 1 + (v (x : Circ)).1 / j ^ 2
  rw [cosY_coe]; simp; ring

lemma continuous_jhY (j : ℝ) : Continuous (jhY j) := by unfold jhY; fun_prop

/-- A loop of pairs of origin-symmetric bodies near the unit disc: the two bodies of each pair have the same chord
measure and stay at distance `κ` under all similarities, the support functions depend continuously
on the parameter, and the two bodies are exchanged after the parameter `π`. -/
structure PairLoop (q δ κ : ℝ) (K L : ℝ → Set Plane) (f g : ℝ → YS) : Prop where
  contL : Continuous f
  contR : Continuous g
  suppL : ∀ γ x : ℝ, supp (K γ) x = f γ (x : Circ)
  suppR : ∀ γ x : ℝ, supp (L γ) x = g γ (x : Circ)
  admL : ∀ γ, Admissible δ (K γ)
  admR : ∀ γ, Admissible δ (L γ)
  chord : ∀ γ, SameChord q (K γ) (L γ)
  far : ∀ γ, FarPair κ (K γ) (L γ)
  nearL : ∀ γ x : ℝ, |supp (K γ) x - 1| ≤ δ
  nearR : ∀ γ x : ℝ, |supp (L γ) x - 1| ≤ δ
  swapL : K π = L 0
  swapR : L π = K 0
  swapfL : f π = g 0
  swapfR : g π = f 0

lemma FarPair.shift {j κ β : ℝ} {v w : JS}
    (h : ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) → ∃ x, κ ≤ |jh j v x - ρ * jh j w (s * x + α)|)
    (ρ s α : ℝ) (hρ : 0 < ρ) (hs : s = 1 ∨ s = -1) :
    ∃ x, κ ≤ |jh j (sh β v) x - ρ * jh j (sh β w) (s * x + α)| := by
  obtain ⟨x, hx⟩ := h ρ s (-(s * β) + α + β) hρ hs
  refine ⟨x - β, ?_⟩
  rw [jh_sh, jh_sh, sub_add_cancel]
  convert hx using 5; ring

/-- The bodies of a loop, after a rotation. -/
lemma LoopFam.pair {j r δ κ : ℝ} {h : ℕ} {v₁ v₂ : ℝ → JS} (Y : LoopFam j r δ κ h v₁ v₂)
    (H : Reg j r) (β γ : ℝ) {k : ℕ} (θ : Fin k → ℝ)
    (hθ : ∀ i, (sh β (v₁ γ) (θ i : Circ)).1 = (sh β (v₂ γ) (θ i : Circ)).1) :
    (Admissible δ (wulff (jh j (sh β (v₁ γ)))) ∧ Admissible δ (wulff (jh j (sh β (v₂ γ)))) ∧
      SameChord (2 * r + 3) (wulff (jh j (sh β (v₁ γ)))) (wulff (jh j (sh β (v₂ γ)))) ∧
      ∀ i, width (wulff (jh j (sh β (v₁ γ)))) (θ i) = width (wulff (jh j (sh β (v₂ γ)))) (θ i)) ∧
    (∀ x, supp (wulff (jh j (sh β (v₁ γ)))) x = jh j (sh β (v₁ γ)) x) ∧
    (∀ x, supp (wulff (jh j (sh β (v₂ γ)))) x = jh j (sh β (v₂ γ)) x) ∧
    FarPair κ (wulff (jh j (sh β (v₁ γ)))) (wulff (jh j (sh β (v₂ γ)))) := by
  have j0 := H.j0
  have m1 := (norm_sh_le β (v₁ γ)).trans (Y.m1 γ)
  have m2 := (norm_sh_le β (v₂ γ)).trans (Y.m2 γ)
  have dl : ∀ v : JS, ‖v‖ ≤ δ * j ^ 2 / 4 → 4 * ‖sh β v‖ / j ^ 2 ≤ δ := fun v hv => by
    rw [div_le_iff₀ (by positivity)]; linarith [norm_sh_le β v]
  have V1 := isSmoothSupp H (isJet_sh (Y.j1 γ) β) m1
  have V2 := isSmoothSupp H (isJet_sh (Y.j2 γ) β) m2
  refine ⟨pair_of_jets H (isJet_sh (Y.j1 γ) β) (isJet_sh (Y.j2 γ) β) m1 m2 (dl _ (Y.n1 γ))
    (dl _ (Y.n2 γ)) (fun y => by rw [opF_sh, opF_sh, Y.eqF]) hθ, V1.supp_wulff, V2.supp_wulff,
    fun y => by rw [V1.supp_wulff, V1.supp_wulff, jh_per],
    fun y => by rw [V2.supp_wulff, V2.supp_wulff, jh_per], ?_,
    abs_supp_wulff_sub_one H (isJet_sh (Y.j1 γ) β) m1, abs_supp_wulff_sub_one H (isJet_sh (Y.j2 γ) β) m2⟩
  simp only [V1.supp_wulff, V2.supp_wulff]
  exact FarPair.shift (Y.far γ)

/-- **Loops at every even root.** -/
theorem exists_pairLoop : ∃ a > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → ∃ K L f g, PairLoop q δ (c' * δ) K L f g := by
  obtain ⟨a, ha, c', hc', X⟩ := exists_loopFam
  refine ⟨a, ha, c', hc', fun n hn hn2 q hq δ δ0 hδ => ?_⟩
  obtain ⟨r, h, v₁, v₂, hnh, rfl, H, Y⟩ := X n hn hn2 q hq δ δ0 hδ
  set j : ℝ := (n:ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef, hnh]; push_cast; ring
  have cs : Continuous fun γ : ℝ => -γ / j := by fun_prop
  have s0 : ∀ v : JS, sh (-(0:ℝ) / j) v = v := fun v => by rw [neg_zero, zero_div, sh_zero]
  have sπ : ∀ v : JS, sh (-π / j) (sh (π / (2 * h)) v) = v := fun v => by
    rw [sh_sh, hj, show -π / (2 * h) + π / (2 * h) = 0 by ring, sh_zero]
  have E1 : sh (-π / j) (v₁ π) = sh (-(0:ℝ) / j) (v₂ 0) := by
    have := Y.t1 0; rw [zero_add] at this; rw [s0, this, sπ]
  have E2 : sh (-π / j) (v₂ π) = sh (-(0:ℝ) / j) (v₁ 0) := by
    have := Y.t2 0; rw [zero_add] at this; rw [s0, this, sπ]
  have j0 := H.j0
  have near : ∀ (v : JS) (β x : ℝ), ‖v‖ ≤ δ * j ^ 2 / 4 → |jh j (sh β v) x - 1| ≤ δ := fun v β x hv => by
    have h1 : |(sh β v (x : Circ)).1| ≤ δ * j ^ 2 / 4 :=
      ((norm_fst_le _).trans ((sh β v).norm_coe_le_norm _)).trans ((norm_sh_le β v).trans hv)
    have e : jh j (sh β v) x - 1 = (sh β v (x : Circ)).1 / j ^ 2 := by
      change 1 + (sh β v (x : Circ)).1 / j ^ 2 - 1 = _; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < j ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [mul_pos δ0 (by positivity : 0 < j ^ 2)]
  have P := fun γ => Y.pair H (-γ / j) γ (k := 0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨fun γ => wulff (jh j (sh (-γ / j) (v₁ γ))), fun γ => wulff (jh j (sh (-γ / j) (v₂ γ))),
    fun γ => jhY j (sh (-γ / j) (v₁ γ)), fun γ => jhY j (sh (-γ / j) (v₂ γ)),
    (continuous_jhY j).comp (continuous_sh cs Y.c1), (continuous_jhY j).comp (continuous_sh cs Y.c2),
    fun γ y => by rw [(P γ).2.1, jhY_coe], fun γ y => by rw [(P γ).2.2.1, jhY_coe],
    fun γ => (P γ).1.1, fun γ => (P γ).1.2.1, fun γ => (P γ).1.2.2.1, fun γ => (P γ).2.2.2,
    fun γ y => by rw [(P γ).2.1]; exact near _ _ _ (Y.n1 γ), fun γ y => by rw [(P γ).2.2.1]; exact near _ _ _ (Y.n2 γ),
    by simp only [E1], by simp only [E2], by simp only [E1], by simp only [E2]⟩

/-- A continuous real observation takes the same value on some pair of a loop. -/
theorem PairLoop.exists_eq {q δ κ : ℝ} {K L : ℝ → Set Plane} {f g : ℝ → YS}
    (h : PairLoop q δ κ K L f g) {Ψ : YS → ℝ} (hΨ : Continuous Ψ) :
    ∃ γ ∈ Icc 0 π, Ψ (f γ) = Ψ (g γ) := by
  let G : ℝ → ℝ := fun γ => Ψ (f γ) - Ψ (g γ)
  have hG : Continuous G := (hΨ.comp h.contL).sub (hΨ.comp h.contR)
  have e : G π = -G 0 := by simp only [G]; rw [h.swapfL, h.swapfR]; ring
  have hc : ContinuousOn G (Icc 0 π) := hG.continuousOn
  obtain ⟨γ, hγ, h0⟩ : ∃ γ ∈ Icc 0 π, G γ = 0 := by
    rcases le_total (G 0) 0 with h0 | h0
    · exact intermediate_value_Icc pi_pos.le hc ⟨h0, by rw [e]; linarith⟩
    · exact intermediate_value_Icc' pi_pos.le hc ⟨by rw [e]; linarith, h0⟩
  exact ⟨γ, hγ, sub_eq_zero.mp h0⟩

/-- **One continuous observation is not enough.** There are `a, c' > 0` such that at every even
root and for every `0 < δ ≤ a / j³`, for every continuous real function `Ψ` of the support function
there are two origin-symmetric bodies with the same chord measure and the same value of `Ψ`, whose
support functions are within `δ` of that of the unit disc and stay at distance `c' δ` from each other
under all similarities. -/
theorem one_observation_fails : ∃ a > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j →
    ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → ∀ Ψ : C(AddCircle π, ℝ) → ℝ, Continuous Ψ →
      ∃ K L, ∃ f g : C(AddCircle π, ℝ), Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        (∀ x, |supp K x - 1| ≤ δ) ∧ (∀ x, |supp L x - 1| ≤ δ) ∧
        FarPair (c' * δ) K L ∧ (∀ x : ℝ, supp K x = f (x : AddCircle π)) ∧
        (∀ x : ℝ, supp L x = g (x : AddCircle π)) ∧ Ψ f = Ψ g := by
  obtain ⟨a, ha, c', hc', h⟩ := exists_pairLoop
  refine ⟨a, ha, c', hc', fun j hj h2 q hq δ δ0 hδ Ψ hΨ => ?_⟩
  obtain ⟨K, L, f, g, P⟩ := h j hj h2 q hq δ δ0 hδ
  obtain ⟨γ, -, e⟩ := P.exists_eq hΨ
  exact ⟨K γ, L γ, f γ, g γ, P.admL γ, P.admR γ, P.chord γ, P.nearL γ, P.nearR γ, P.far γ, P.suppL γ, P.suppR γ, e⟩

lemma Admissible.mono {δ δ' : ℝ} {K : Set Plane} (h : Admissible δ K) (hd : δ ≤ δ') :
    Admissible δ' K := ⟨h.body, h.centered, h.deviation_le.trans hd⟩

/-- **One width is not enough**: at every even root, for every direction and every `δ > 0`, the
chord measure and one width do not determine the body up to similarity. -/
theorem one_width_fails {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ} (hq : IsResonant j q) {δ : ℝ}
    (hδ : 0 < δ) (θ : Fin 1 → ℝ) : ¬ DeterminesSim q δ θ Finset.univ := fun hD => by
  obtain ⟨a, ha, c', hc', h⟩ := one_observation_fails
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set d := min δ (a / (j:ℝ) ^ 3) with hd
  have d0 : 0 < d := lt_min hδ (by positivity)
  obtain ⟨K, L, f, g, hK, hL, hs, -, -, hF, hf, hg, e⟩ := h j hj h2 q hq d d0 (min_le_right _ _)
    (fun f => 2 * f ((θ 0 : ℝ) : Circ)) (by fun_prop)
  refine hF.not_similar (by positivity) hK hL (hD K L (hK.mono (min_le_left _ _))
    (hL.mono (min_le_left _ _)) hs fun i _ => ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold width
  rw [hf, hf, hg, hg, AddCircle.coe_add_period]
  linarith

end FixedWidths
