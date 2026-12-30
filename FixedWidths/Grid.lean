module

public import FixedWidths.LoopMain

@[expose] public section

/-!
# Directions on a resonant grid

If all the differences of the directions are multiples of `π / j`, no number of widths determines
the body at the even root `q_j`, at any scale. Together with the upper estimate this decides the
identification at every single even root.
-/

open Real Set Filter Topology

namespace FixedWidths

/-- **Failure on a resonant grid.** There are `a, c' > 0` such that at every even root, for every
`0 < δ ≤ a / j³` and every `θ₀`, two origin-symmetric bodies within `δ` of the disc have the same
chord measure and the same widths in all the directions `θ₀ + m π / j` and stay at distance `c' δ`
under all similarities. -/
theorem grid_fails : ∃ a > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → ∀ θ₀ : ℝ, ∃ K L, Admissible δ K ∧ Admissible δ L ∧
      SameChord q K L ∧ FarPair (c' * δ) K L ∧
      ∀ m : ℤ, width K (θ₀ + m * (π / j)) = width L (θ₀ + m * (π / j)) := by
  obtain ⟨a, ha, c', hc', X⟩ := exists_loopFam
  refine ⟨a, ha, c', hc', fun n hn hn2 q hq δ δ0 hδ θ₀ => ?_⟩
  obtain ⟨r, h, v₁, v₂, hnh, rfl, H, Y⟩ := X n hn hn2 q hq δ δ0 hδ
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

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ)

/-- On a resonant grid the widths do not determine the body up to similarity, at any scale. -/
theorem not_determinesSim_of_resonance {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) (hr : resonance θ j = 0) {δ : ℝ} (hδ : 0 < δ) :
    ¬ DeterminesSim q δ θ Finset.univ := fun hD => by
  obtain ⟨a, ha, c', hc', X⟩ := grid_fails
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set d := min δ (a / (j:ℝ) ^ 3) with hd
  have d0 : 0 < d := lt_min hδ (by positivity)
  obtain ⟨K, L, hK, hL, hs, hF, hw⟩ := X j hj h2 q hq d d0 (min_le_right _ _) (θ 0)
  refine hF.not_similar (by positivity) hK hL (hD K L (hK.mono (min_le_left _ _))
    (hL.mono (min_le_left _ _)) hs fun i _ => ?_)
  obtain ⟨m, hm⟩ := (resonance_eq_zero θ j).mp hr i
  have : θ i = θ 0 + m * (π / j) := by
    rw [← hm]; field_simp; ring
  rw [this]; exact hw m

/-- **Decision at a single even root.** The chord measure and the widths determine the bodies near
the disc, at some scale, if and only if the directions do not lie on a resonant grid. -/
theorem determines_iff_resonance {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) :
    (∃ δ > 0, Determines q δ θ Finset.univ) ↔ resonance θ j ≠ 0 :=
  ⟨fun ⟨_, hδ, hD⟩ hr => not_determinesSim_of_resonance θ hj h2 hq hr hδ hD.sim,
    fun hr => smallRoots θ j hj h2 q hq hr⟩

/-- The same decision up to similarity. -/
theorem determinesSim_iff_resonance {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) :
    (∃ δ > 0, DeterminesSim q δ θ Finset.univ) ↔ resonance θ j ≠ 0 :=
  ⟨fun ⟨_, hδ, hD⟩ hr => not_determinesSim_of_resonance θ hj h2 hq hr hδ hD, fun hr => by
    obtain ⟨δ, h0, hD⟩ := smallRoots θ j hj h2 q hq hr
    exact ⟨δ, h0, hD.sim⟩⟩

end FixedWidths
