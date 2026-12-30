module

public import FixedWidths.Erasures

@[expose] public section

/-! # The main statements in their final form -/

open Real Finset

namespace FixedWidths

/-- For every even `j ≥ 2` there is exactly one resonant exponent, and it lies in
`(j ^ 2, 2 j ^ 2 - 1]`. -/
theorem existsUnique_resonant_bounds {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) :
    (∃! q, IsResonant j q) ∧
      ∀ q, IsResonant j q → (j:ℝ) ^ 2 < q ∧ q ≤ 2 * (j:ℝ) ^ 2 - 1 := by
  exact ⟨existsUnique_resonant hj h2, fun q hq => ⟨sq_lt_of_resonant (by omega) hq, resonant_le hj hq⟩⟩

/-- **The threshold at one large even root.** For distinct directions, identification at the
scale `δ ≤ a / j ^ 3` is decided, up to constant factors, by the comparison of `resonance θ j`
with `j ^ 3 δ`. In the second case the two bodies are symmetric about the origin, their support functions
lie between `1/2` and `3/2`, and the distance of these functions is at least `c' δ` after all dilations,
rotations and reflections. -/
theorem local_threshold {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ C > 0, ∃ c > 0, ∃ c' > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j →
      ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
        (C * (j:ℝ) ^ 3 * δ < resonance θ j → Determines q δ θ univ) ∧
        (resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ∃ K L, Admissible δ K ∧ Admissible δ L ∧
          SameChord q K L ∧ (∀ i, width K (θ i) = width L (θ i)) ∧ ¬ Similar K L ∧
          (∀ x, supp K (x + π) = supp K x) ∧ (∀ x, supp L (x + π) = supp L x) ∧
          (∀ x, |supp K x - 1| ≤ 1 / 2) ∧ (∀ x, |supp L x - 1| ≤ 1 / 2) ∧
          ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) →
            ∃ x, c' * δ ≤ |supp K x - ρ * supp L (s * x + α)|) := by
  obtain ⟨a₁, ha₁, C, hC, J₁, H₁⟩ := upperLocal θ
  obtain ⟨a₂, ha₂, c, hc, c', hc', J₂, H₂⟩ := lowerFar_of_distinct hθ
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, C, hC, c, hc, c', hc', max J₁ J₂,
    fun j hj h2 hJ q hq δ hδ hd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact H₁ j hj h2 (by omega) q hq δ hδ
      (hd.trans (by gcongr; exact min_le_left _ _)) h
  · obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H₂ j hj h2 (by omega) q hq δ hδ
      (hd.trans (by gcongr; exact min_le_right _ _)) h
    exact ⟨K, L, hK, hL, hs, hw, hf.not_similar (by positivity) hK hL, hf.symm_left,
      hf.symm_right, hf.near_left, hf.near_right, hf.far⟩

end FixedWidths
