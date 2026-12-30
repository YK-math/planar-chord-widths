module

public import FixedWidths.BLNormal
public import FixedWidths.GridNear

@[expose] public section

/-!
# The scale of identification at every exponent `q ≥ 7`

For a fixed list of distinct directions the chord measure and the widths determine the bodies near the disc
when `r_j + |Φ_j| / j` dominates `j³ δ`, and do not determine them, not even up to similarity, when
`r_j + |Φ_j| / j` is dominated by `j³ δ`, where `r_j` is `resonance θ j`. The two constants are independent of `j`, `q`, `δ`.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- **Identification at every exponent `q ≥ 7`**, for any list of directions. -/
theorem exists_determines_all : ∃ κ > 0, ∀ (k : ℕ) [NeZero k] (θ : Fin k → ℝ) (j : ℕ) (q δ : ℝ), Even j → 2 ≤ j →
    Nearest j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * (resonance θ j + |Phi q j| / j) →
      Determines q δ θ Finset.univ := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_bl_error_all
  refine ⟨min κ (1 / 48), by positivity, fun k _ θ j q δ hj hj2 hr d0 hd K L hK hL hs hw => ?_⟩
  have r00 : 0 ≤ resonance θ j + |Phi q j| / j := add_nonneg (resonance_nonneg θ j) (by positivity)
  have r1 : resonance θ j + |Phi q j| / j ≤ 7 := by
    have a := resonance_le_half θ j
    have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have b : |Phi q j| / j ≤ 6 := (div_le_iff₀ j0).2 hr.small
    linarith
  have d1 : δ ≤ 1 / 48 := by
    have a := hd.trans (mul_le_mul (min_le_right _ _) r1 r00 (by norm_num))
    have b : (8:ℝ) ≤ (j:ℝ) ^ 3 := by
      have : (2:ℝ) ≤ j := by exact_mod_cast hj2
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
    nlinarith
  replace hd := hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) r00)
  obtain ⟨μ, hμ⟩ := exists_isChordMeas (by linarith [hr.seven] : 3 ≤ q) d0 d1 hK
  have hν : IsChordMeas q L μ := ⟨hμ.finite, fun η hη => (hμ.real_eq η hη).trans (hs η hη)⟩
  refine hK.body.eq_of_supp hL.body fun t => ?_
  have := (H k θ j q δ 0 0 K L μ μ hj hj2 hr d0 hd hK hL hμ hν le_rfl
    (fun ψ a b _ _ => by simp) (fun i => by rw [hw i (Finset.mem_univ _)]; simp) t).2
  simp only [mul_zero, add_zero, zero_div] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- **The scale of identification.** Distinct directions, all exponents `q ≥ 7`, `j` an even degree
nearest to resonance: above and below the scale `r_j + |Φ_j| / j ≍ j³ δ`, where `r_j` is `resonance θ j`. The
constants depend on the directions, but not on `j`, `q`, `δ`. -/
theorem threshold_all {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∃ C > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, Nearest j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
      (C * (j:ℝ) ^ 3 * δ ≤ resonance θ j + |Phi q j| / j → Determines q δ θ Finset.univ) ∧
      (resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ → ¬ DeterminesSim q δ θ Finset.univ) := by
  obtain ⟨κ, k0, H⟩ := exists_determines_all
  obtain ⟨a, ha, c, hc, X⟩ := NearRes.not_determinesSim_all hθ
  refine ⟨a, ha, c, hc, 1 / κ, by positivity, fun j hj h2 q hq δ hδ h1 => ⟨fun h => ?_, X j hj h2 q hq.seven δ hδ h1⟩⟩
  refine H k θ j q δ hj h2 hq hδ ?_
  have : κ * (1 / κ * (j:ℝ) ^ 3 * δ) = (j:ℝ) ^ 3 * δ := by field_simp
  nlinarith

end FixedWidths
