module
public import FixedWidths.Upper
public import FixedWidths.LowerMain

/-!
# Identification from the chord measure and `k` fixed widths

The unconditional main theorems.
-/
@[expose] public section
open Real Finset

namespace FixedWidths

variable {k : ℕ} [NeZero k]

/-- **The common scale over all even resonant roots.** For `k ≥ 2` distinct directions, the bodies with
`Δ ≤ b q ^ (-γ_k)` are identified at every even root `q`, with one constant `b > 0`, if and only if the
differences of the directions are badly approximable along the even integers. -/
theorem identifiesAt_gammaExp_iff (hk : 2 ≤ k) {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    IdentifiesAt θ (gammaExp k) ↔ BadlyApproximable θ :=
  identifiesAt_gammaExp_iff_of_local hk θ (upperLocal θ) (lowerLocal_of_distinct hθ) (smallRoots θ)

/-- There are `k` directions, the same for all even roots, which identify at the scale `q ^ (-γ_k)`. -/
theorem exists_identifiesAt (hk : 2 ≤ k) :
    ∃ θ : Fin k → ℝ, θ 0 = 0 ∧ DistinctDirections θ ∧ IdentifiesAt θ (gammaExp k) := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_badlyApproximable k hk
  exact ⟨θ, h0, h1, (identifiesAt_gammaExp_iff hk h1).2 h2⟩

/-- **The best exponent** of a common scale is `γ_k = 3/2 + 1/(2(k-1))`: it is attained by some
configuration, and no configuration of `k` distinct directions admits a smaller one. -/
theorem isLeast_gammaExp (hk : 2 ≤ k) :
    IsLeast {γ : ℝ | ∃ θ : Fin k → ℝ, DistinctDirections θ ∧ IdentifiesAt θ γ} (gammaExp k) := by
  refine ⟨?_, fun γ => ?_⟩
  · obtain ⟨θ, -, h1, h2⟩ := exists_identifiesAt (k := k) hk
    exact ⟨θ, h1, h2⟩
  · rintro ⟨θ, h1, b, hb, H⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj, hj2, -, q, hq, hn⟩ := not_determines_of_lt_gammaExp hk h1 hlt hb 0
    exact hn (H j hj hj2 q hq)

/-! ### Identification up to similarity

The two bodies of the lower half are not even similar, so that all of the statements above remain
true when congruent and homothetic bodies are not distinguished. -/

lemma DeterminesSim.mono {q δ δ' : ℝ} {k : ℕ} {θ : Fin k → ℝ} {S : Finset (Fin k)}
    (h : DeterminesSim q δ θ S) (hd : δ' ≤ δ) : DeterminesSim q δ' θ S := fun K L hK hL =>
  h K L ⟨hK.body, hK.centered, hK.deviation_le.trans hd⟩
    ⟨hL.body, hL.centered, hL.deviation_le.trans hd⟩

/-- Identification up to similarity at all even roots at the common scale `b q ^ (-γ)`. -/
def IdentifiesSimAt (θ : Fin k → ℝ) (γ : ℝ) : Prop :=
  ∃ b > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q → DeterminesSim q (b * q ^ (-γ)) θ univ

/-- Lower half of the threshold, up to similarity. -/
theorem lowerSim_of_distinct {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
      ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j ≤ c * (j:ℝ) ^ 3 * δ →
        ¬ DeterminesSim q δ θ univ := by
  obtain ⟨a, ha, c, hc, c', hc', J, H⟩ := lowerFar_of_distinct hθ
  refine ⟨a, ha, c, hc, J, fun j hj h2 hJ q hq δ hδ h1 h3 hD => ?_⟩
  obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H j hj h2 hJ q hq δ hδ h1 h3
  exact hf.not_similar (by positivity) hK hL (hD K L hK hL hs fun i _ => hw i)

/-- The common scale over all even resonant roots, up to similarity. -/
theorem identifiesSimAt_gammaExp_iff (hk : 2 ≤ k) {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    IdentifiesSimAt θ (gammaExp k) ↔ BadlyApproximable θ := by
  refine ⟨badlyApproximable_of_lower hk θ (fun q δ => DeterminesSim q δ θ univ)
    (fun q δ δ' h hD => hD.mono h) (lowerSim_of_distinct hθ), fun h => ?_⟩
  obtain ⟨b, hb, H⟩ := (identifiesAt_gammaExp_iff hk hθ).2 h
  exact ⟨b, hb, fun j hj h2 q hq => (H j hj h2 q hq).sim⟩

/-- The best exponent of a common scale, up to similarity, is `γ_k` as well. -/
theorem isLeast_gammaExp_sim (hk : 2 ≤ k) :
    IsLeast {γ : ℝ | ∃ θ : Fin k → ℝ, DistinctDirections θ ∧ IdentifiesSimAt θ γ}
      (gammaExp k) := by
  refine ⟨?_, fun γ => ?_⟩
  · obtain ⟨θ, -, h1, b, hb, H⟩ := exists_identifiesAt (k := k) hk
    exact ⟨θ, h1, b, hb, fun j hj h2 q hq => (H j hj h2 q hq).sim⟩
  · rintro ⟨θ, h1, b, hb, H⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj, hj2, -, q, hq, hn⟩ := not_of_lt_gammaExp hk θ
      (fun q δ => DeterminesSim q δ θ univ) (fun q δ δ' h hD => hD.mono h)
      (lowerSim_of_distinct h1) hlt hb 0
    exact hn (H j hj hj2 q hq)

/-- **Failure below `γ_k`, explicitly.** For any `k` distinct directions, any `γ < γ_k` and any
`b > 0`, there are arbitrarily large even roots `q` and two bodies with `Δ ≤ b q ^ (-γ)`, with the
same chord measure and the same `k` widths, which are not similar. -/
theorem exists_not_similar_of_lt_gammaExp (hk : 2 ≤ k) {θ : Fin k → ℝ}
    (hθ : DistinctDirections θ) {γ b : ℝ} (hγ : γ < gammaExp k) (hb : 0 < b) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧ ∃ K L,
      Admissible (b * q ^ (-γ)) K ∧ Admissible (b * q ^ (-γ)) L ∧ SameChord q K L ∧
      (∀ i, width K (θ i) = width L (θ i)) ∧ ¬ Similar K L := by
  obtain ⟨j, hj, hj2, hM, q, hq, hn⟩ := not_of_lt_gammaExp hk θ
    (fun q δ => DeterminesSim q δ θ univ) (fun q δ δ' h hD => hD.mono h)
    (lowerSim_of_distinct hθ) hγ hb M
  refine ⟨j, hj, hj2, hM, q, hq, ?_⟩
  unfold DeterminesSim at hn
  push Not at hn
  obtain ⟨K, L, hK, hL, hs, hw, h⟩ := hn
  exact ⟨K, L, hK, hL, hs, fun i => hw i (mem_univ i), h⟩

end FixedWidths
