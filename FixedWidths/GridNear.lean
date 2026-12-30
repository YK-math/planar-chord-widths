module

public import FixedWidths.LoopFamNear
public import FixedWidths.Grid

@[expose] public section

/-!
# Failure of the identification near every even root

On a resonant grid the identification fails for all exponents close to an even root, at every even
degree. With the estimate for large degrees this gives one statement for all even degrees.
-/

open Real Set Filter Topology

namespace FixedWidths.NearRes

/-- **Failure on a resonant grid, near the resonant exponent.** There are `a, c, c' > 0` such that for every even `j`,
every `q ≥ 7`, every `0 < δ ≤ a / j³` with `|Φ_j(q)| / j ≤ c j³ δ` and every `θ₀`, two origin-symmetric bodies within `δ` of
the disc have the same chord measure and the same widths in all the directions `θ₀ + m π / j` and stay at distance `c' δ`
under all similarities. -/
theorem grid_fails : ∃ a > 0, ∃ c > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, 7 ≤ q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ → ∀ θ₀ : ℝ, ∃ K L, Admissible δ K ∧ Admissible δ L ∧
      SameChord q K L ∧ FarPair (c' * δ) K L ∧
      ∀ m : ℤ, width K (θ₀ + m * (π / j)) = width L (θ₀ + m * (π / j)) := by
  obtain ⟨a, ha, c, hc, c', hc', X⟩ := exists_loopFam
  refine ⟨a, ha, c, hc, c', hc', fun n hn hn2 q hq δ δ0 hδ hP θ₀ => ?_⟩
  obtain ⟨r, h, v₁, v₂, hnh, rfl, H, Y⟩ := X n hn hn2 q hq δ δ0 hδ hP
  set j : ℝ := (n:ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef, hnh]; push_cast; ring
  have j0 := H.j0
  have h0 : (h:ℝ) ≠ 0 := fun e => by rw [e, mul_zero] at hj; exact j0.ne' hj
  have hh : π / (2 * h) = π / j := by rw [hj]
  -- the difference
  let D : ℝ → ℝ → ℝ := fun γ x => (v₁ γ (x : Circ)).1 - (v₂ γ (x : Circ)).1
  have s1 : ∀ (β : ℝ) (v : JS) (x : ℝ), (sh β v (x : Circ)).1 = (v ((x + β : ℝ) : Circ)).1 :=
    fun β v x => by rw [sh_coe]
  have T : ∀ γ x, D (γ + π) x = -D γ (x + π / j) := fun γ x => by
    simp only [D]; rw [Y.t1, Y.t2, hh, s1, s1]; ring
  have P2 : ∀ γ x, D γ (x + 2 * (π / j)) = D γ x := fun γ x => by
    have e1 := T (γ + π) x
    rw [T γ, neg_neg, show γ + π + π = γ + 2 * π by ring] at e1
    have e2 : D (γ + 2 * π) x = D γ x := by simp only [D]; rw [Y.p1, Y.p2]
    rw [← e2, e1]; congr 1; ring
  have R : ∀ γ x, D γ (-x) = D γ x := fun γ x => by
    have a1 : (v₁ γ ((-x : ℝ) : Circ)).1 = (v₁ γ (x : Circ)).1 := by
      conv_rhs => rw [← Y.r1 γ]
      rfl
    have a2 : (v₂ γ ((-x : ℝ) : Circ)).1 = (v₂ γ (x : Circ)).1 := by
      conv_rhs => rw [← Y.r2 γ]
      rfl
    simp only [D]; rw [a1, a2]
  set x₀ := π / j / 2 with hx₀
  have G1 : ∀ γ, D γ (x₀ + π / j) = D γ x₀ := fun γ => by
    rw [← R γ x₀, ← P2 γ (-x₀)]; congr 1; rw [hx₀]; ring
  have G : ∀ γ (m : ℤ), D γ (x₀ + m * (π / j)) = D γ x₀ := fun γ m => by
    have per : Function.Periodic (D γ) (2 * (π / j)) := P2 γ
    obtain ⟨i, hi | hi⟩ := m.even_or_odd'
    · rw [show x₀ + m * (π / j) = x₀ + i * (2 * (π / j)) by rw [hi]; push_cast; ring]
      exact per.int_mul i _
    · rw [show x₀ + m * (π / j) = (x₀ + π / j) + i * (2 * (π / j)) by rw [hi]; push_cast; ring,
        ← G1 γ]
      exact per.int_mul i _
  -- the zero
  have hc : Continuous fun γ => D γ x₀ := by
    have ev : ∀ v : ℝ → JS, Continuous v → Continuous fun γ => (v γ (x₀ : Circ)).1 := fun v hv =>
      continuous_fst.comp ((ContinuousMap.evalCLM ℝ (x₀ : Circ)).continuous.comp hv)
    exact (ev _ Y.c1).sub (ev _ Y.c2)
  have e : D π x₀ = -D 0 x₀ := by rw [← G1 0, ← T 0, zero_add]
  obtain ⟨γ, h0'⟩ : ∃ γ, D γ x₀ = 0 := by
    rcases le_total (D 0 x₀) 0 with h1 | h1
    · obtain ⟨γ, -, h2⟩ := intermediate_value_Icc pi_pos.le hc.continuousOn
        (show (0:ℝ) ∈ Icc (D 0 x₀) (D π x₀) from ⟨h1, by rw [e]; linarith⟩)
      exact ⟨γ, h2⟩
    · obtain ⟨γ, -, h2⟩ := intermediate_value_Icc' pi_pos.le hc.continuousOn
        (show (0:ℝ) ∈ Icc (D π x₀) (D 0 x₀) from ⟨by rw [e]; linarith, h1⟩)
      exact ⟨γ, h2⟩
  have Q := Y.pair H (x₀ - θ₀) γ (k := 0) (fun i => i.elim0) (fun i => i.elim0)
  refine ⟨_, _, Q.1.1, Q.1.2.1, Q.1.2.2.1, Q.2.2.2, fun m => ?_⟩
  have W := Y.pair H (x₀ - θ₀) γ (k := 1) (fun _ => θ₀ + m * (π / j)) (fun _ => by
    have := G γ m
    rw [h0'] at this
    rw [s1, s1, show θ₀ + m * (π / j) + (x₀ - θ₀) = x₀ + m * (π / j) by ring]
    exact sub_eq_zero.mp this)
  exact W.1.2.2.2 0

/-- **Failure near the resonant exponents, at every even degree.** For distinct directions there
are `a, c, c' > 0` such that for every even `j ≥ 2`, every `q ≥ 7` and every `0 < δ ≤ a / j³` with
`r_j + |Φ_j(q)| / j ≤ c j³ δ`, two origin-symmetric bodies within `δ` of the disc have the same
chord measure and the same widths in all the given directions and stay at distance `c' δ` under all
similarities. -/
theorem lower_all {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, 7 ≤ q →
      ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ →
        ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
          (∀ i, width K (θ i) = width L (θ i)) ∧ FarPair (c' * δ) K L := by
  obtain ⟨a₁, ha₁, c₁, hc₁, d₁, hd₁, J, X⟩ := lowerFarAll_of_distinct hθ
  obtain ⟨a₂, ha₂, c₂, hc₂, d₂, hd₂, Y⟩ := grid_fails
  -- a common lower bound for the positive approximation errors at small degrees
  obtain ⟨m, hm, Hm⟩ : ∃ m > 0, ∀ j < J, resonance θ j ≠ 0 → m ≤ resonance θ j := by
    clear X
    induction J with
    | zero => exact ⟨1, one_pos, fun j hj => by omega⟩
    | succ J ih =>
      obtain ⟨m, hm, Hm⟩ := ih
      by_cases h : resonance θ J = 0
      · refine ⟨m, hm, fun j hj h0 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
        · exact Hm j h1 h0
        · exact absurd h h0
      · refine ⟨min m (resonance θ J), lt_min hm ((resonance_nonneg θ J).lt_of_ne' h),
          fun j hj h0 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
        · exact (min_le_left _ _).trans (Hm j h1 h0)
        · exact min_le_right _ _
  set c := min (min c₁ c₂) (m / 2) with hc
  have c0 : 0 < c := by positivity
  refine ⟨min (min a₁ a₂) 1, by positivity, c, c0, min d₁ d₂, by positivity,
    fun j hj h2 q hq δ δ0 hδ hL => ?_⟩
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have P0 : 0 ≤ |Phi q j| / j := by positivity
  have R0 := resonance_nonneg θ j
  have hδ' : ∀ b, min (min a₁ a₂) 1 ≤ b → δ ≤ b / (j:ℝ) ^ 3 := fun b hb => hδ.trans (by gcongr)
  have hc' : ∀ b, c ≤ b → c * (j:ℝ) ^ 3 * δ ≤ b * (j:ℝ) ^ 3 * δ := fun b hb => by gcongr
  have mono : ∀ {d K L}, min d₁ d₂ ≤ d → FarPair (d * δ) K L → FarPair (min d₁ d₂ * δ) K L :=
    fun hd hF => ⟨hF.1, hF.2, fun ρ s α h1 h3 => by
      obtain ⟨x, hx⟩ := hF.3 ρ s α h1 h3
      exact ⟨x, le_trans (by gcongr) hx⟩, hF.4, hF.5⟩
  rcases le_or_gt J j with hJ | hJ
  · obtain ⟨K, L, A, B, C, D, E⟩ := X j hj h2 hJ q hq δ δ0
      (hδ' _ ((min_le_left _ _).trans (min_le_left _ _)))
      (hL.trans (hc' _ ((min_le_left _ _).trans (min_le_left _ _))))
    exact ⟨K, L, A, B, C, D, mono (min_le_left _ _) E⟩
  · have hr : resonance θ j = 0 := by
      by_contra h0
      have h1 := Hm j hJ h0
      have h3 := hδ' 1 (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      have h4 : c * (j:ℝ) ^ 3 * δ ≤ m / 2 * 1 := by
        calc _ = c * (δ * (j:ℝ) ^ 3) := by ring
          _ ≤ _ := by gcongr; exact min_le_right _ _
      linarith
    obtain ⟨K, L, A, B, C, E, D⟩ := Y j hj h2 q hq δ δ0
      (hδ' _ ((min_le_left _ _).trans (min_le_right _ _)))
      ((le_add_of_nonneg_left R0).trans
        (hL.trans (hc' _ ((min_le_left _ _).trans (min_le_right _ _))))) (θ 0)
    refine ⟨K, L, A, B, C, fun i => ?_, mono (min_le_right _ _) E⟩
    obtain ⟨n, hn⟩ := (resonance_eq_zero θ j).mp hr i
    have : θ i = θ 0 + n * (π / j) := by
      rw [← hn]; field_simp; ring
    rw [this]; exact D n

/-- **Failure near the resonant exponents, at every even degree**: no identification in the class
of radius `δ`, not even up to similarity. -/
theorem not_determinesSim_all {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, 7 ≤ q → ∀ δ, 0 < δ →
      δ ≤ a / (j:ℝ) ^ 3 → resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ →
        ¬ DeterminesSim q δ θ Finset.univ := by
  obtain ⟨a, ha, c, hc, c', hc', H⟩ := lower_all hθ
  refine ⟨a, ha, c, hc, fun j hj h2 q hq δ hδ h1 h3 hD => ?_⟩
  obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H j hj h2 q hq δ hδ h1 h3
  exact hf.not_similar (by positivity) hK hL (hD K L hK hL hs fun i _ => hw i)

end FixedWidths.NearRes
