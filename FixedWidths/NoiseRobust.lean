module

public import FixedWidths.NoiseMain
public import FixedWidths.Erasures

@[expose] public section

/-! # Missing and false readings together with errors

The record of the widths has at most `a` visibly missing entries, and for each of the two
candidates at most `b` entries which are off by more than `w` at unknown places. The other
readings carry an error of at most `w`, and the chord measures agree up to a relative error `ε`
on every measurable set. One configuration serves all numbers `a`, `b` with `k - a - 2 b ≥ 2`. -/

open Real Set Finset MeasureTheory

namespace FixedWidths

variable {k : ℕ}

/-- For `w = 0` this is the notion without errors. -/
lemma commonRecordTol_zero (x y : Fin k → ℝ) (a b : ℕ) :
    CommonRecordTol x y 0 a b ↔ CommonRecord x y a b := by
  have key : ∀ (r : Fin k → Option ℝ) (z : Fin k → ℝ) (i : Fin k),
      (∃ t, r i = some t ∧ 0 < |t - z i|) ↔ (r i ≠ none ∧ r i ≠ some (z i)) := by
    intro r z i
    cases h : r i with
    | none => simp
    | some t => simp [sub_eq_zero]
  simp only [CommonRecordTol, CommonRecord, key]

/-- At least `k - a - 2 b` common positions carry an error of at most `2 w`. -/
lemma CommonRecordTol.exists_good {x y : Fin k → ℝ} {w : ℝ} {a b : ℕ}
    (H : CommonRecordTol x y w a b) :
    ∃ S : Finset (Fin k), #S = k - a - 2 * b ∧ ∀ i ∈ S, |x i - y i| ≤ 2 * w := by
  obtain ⟨r, h1, h2, h3⟩ := H
  set A : Finset (Fin k) := {i | r i = none} with hA
  set B : Finset (Fin k) := {i | ∃ t, r i = some t ∧ w < |t - x i|} with hB
  set D : Finset (Fin k) := {i | ∃ t, r i = some t ∧ w < |t - y i|} with hD
  have hc : k - a - 2 * b ≤ #((A ∪ B ∪ D)ᶜ) := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le (A ∪ B) D
    have := card_union_le A B
    omega
  obtain ⟨S, hS, hn⟩ := exists_subset_card_eq hc
  refine ⟨S, hn, fun i hi => ?_⟩
  have h := hS hi
  simp only [Finset.mem_compl, Finset.mem_union, not_or, hA, hB, hD, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and, not_lt] at h
  obtain ⟨⟨h4, h5⟩, h6⟩ := h
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h4
  have h7 := h5 t ht
  have h8 := h6 t ht
  calc |x i - y i| = |(t - y i) - (t - x i)| := by congr 1; ring
    _ ≤ |t - y i| + |t - x i| := abs_sub _ _
    _ ≤ 2 * w := by linarith

/-- **Missing and false readings with errors.** The bound involves the smallest resonance `ρ` of
the sub-configurations of `h = k - a - 2 b` directions. -/
theorem exists_noise_robust : ∃ κ > 0, ∃ C > 0, ∀ (k a b h : ℕ) [NeZero h], k - a - 2 * b = h →
    ∀ (θ : Fin k → ℝ) (j : ℕ) (q δ w ε ρ W : ℝ) (K L : Set Plane),
      Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * ρ →
      (∀ e : Fin h ↪o Fin k, ρ ≤ resonance (θ ∘ e) j) →
      Admissible δ K → Admissible δ L → 0 ≤ ε → (∀ i, width K (θ i) ≤ W) →
      (∀ η, MeasurableSet η →
        |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K Set.univ) →
      CommonRecordTol (fun i => width K (θ i)) (fun i => width L (θ i)) w a b → ∀ φ,
        |width K φ - width L φ| ≤ C * (2 * w + W * ε) / ρ ∧
        |supp K φ - supp L φ| ≤ C * (j:ℝ) ^ 2 * (2 * w + W * ε) / ρ := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_noises_error
  refine ⟨κ, k0, C, C0, fun k a b h _ hh θ j q δ w ε ρ W K L hj hj2 hr d0 hd hρ hK hL hε hW hs hw φ => ?_⟩
  obtain ⟨S, hS, h1⟩ := hw.exists_good
  obtain ⟨e, he⟩ := exists_orderEmb S (hS.trans hh)
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have r0 : 0 < ρ := by
    have h2 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    exact pos_of_mul_pos_right (h2.trans_le hd) k0.le
  have h3 := hρ e
  have h4 : ∀ i, |width K ((θ ∘ e) i) - width L ((θ ∘ e) i)| ≤ 2 * w :=
    fun i => h1 _ ((he _).2 ⟨i, rfl⟩)
  have hw0 : 0 ≤ 2 * w := (abs_nonneg _).trans (h4 0)
  have h5 := (hK.body.width_pos ((θ ∘ e) 0)).le
  have h6 : width K ((θ ∘ e) 0) ≤ W := hW _
  have h7 : 0 ≤ 2 * w + width K ((θ ∘ e) 0) * ε := add_nonneg hw0 (mul_nonneg h5 hε)
  have h8 : 0 ≤ 2 * w + W * ε := h7.trans (by gcongr)
  have h9 : 0 ≤ C * (2 * w + W * ε) := mul_nonneg C0.le h8
  have h10 : 0 ≤ C * (j:ℝ) ^ 2 * (2 * w + W * ε) := by positivity
  obtain ⟨p, r⟩ := H h (θ ∘ e) j q δ (2 * w) ε K L hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hε hs h4 φ
  exact ⟨p.trans (by gcongr), r.trans (by gcongr)⟩

lemma rpow_gammaExp_le {j h : ℕ} {q : ℝ} (hj : 2 ≤ j) (h2 : 2 ≤ h) (hq : IsResonant j q) :
    (j:ℝ) ^ 3 * q ^ (-gammaExp h) ≤ (j:ℝ) ^ (-(1 / ((h:ℝ) - 1))) := by
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hh : (0:ℝ) < (h:ℝ) - 1 := by
    have : (2:ℝ) ≤ h := by exact_mod_cast h2
    linarith
  have h1 := sq_lt_of_resonant (by omega) hq
  have h3 : -gammaExp h ≤ 0 := by unfold gammaExp; have : 0 < 1 / (2 * ((h:ℝ) - 1)) := by positivity
                                  linarith
  have h4 := rpow_le_rpow_of_nonpos (by positivity) h1.le h3
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  rw [← rpow_natCast (j:ℝ) 2, ← rpow_mul jr.le, ← rpow_natCast (j:ℝ) 3, ← rpow_add jr]
  congr 1
  unfold gammaExp
  push_cast
  field_simp
  ring

/-- **One configuration for all numbers of missing and false readings, with errors.** There are
`k` distinct directions and constants `c`, `C` such that for all `a`, `b` with
`h = k - a - 2 b ≥ 2`, at every even root `q` of degree `j` and for `δ ≤ c q ^ (-γ_h)`, two bodies
compatible with the same record have widths which differ by at most
`C j ^ (1/(h-1)) (2 w + W ε)` and support functions which differ by at most `j²` times this. -/
theorem exists_robust_all_noise (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧
    ∃ c > 0, ∃ C > 0, ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j →
      ∀ q δ w ε W : ℝ, IsResonant j q → 0 < δ → δ ≤ c * q ^ (-gammaExp (k - a - 2 * b)) →
      ∀ K L, Admissible δ K → Admissible δ L → 0 ≤ ε → (∀ i, width K (θ i) ≤ W) →
      (∀ η, MeasurableSet η →
        |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K Set.univ) →
      CommonRecordTol (fun i => width K (θ i)) (fun i => width L (θ i)) w a b → ∀ φ,
        |width K φ - width L φ| ≤
          C * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w + W * ε) ∧
        |supp K φ - supp L φ| ≤
          C * (j:ℝ) ^ 2 * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w + W * ε) := by
  obtain ⟨θ, hθ, B⟩ := exists_all_badlyApproximable k
  obtain ⟨κ, k0, C, C0, H⟩ := exists_noise_robust
  -- one constant for all sub-configurations
  have key : ∀ h : Fin (k + 1), ∃ c > 0, ∀ _ : NeZero (h:ℕ), 2 ≤ (h:ℕ) →
      ∀ e : Fin (h:ℕ) ↪o Fin k, ∀ j : ℕ, Even j → 2 ≤ j →
        c ≤ (j:ℝ) ^ (1 / (((h:ℕ):ℝ) - 1)) * resonance (θ ∘ e) j := by
    intro h
    by_cases h2 : 2 ≤ (h:ℕ)
    · have : NeZero (h:ℕ) := ⟨by omega⟩
      choose c hc Hc using fun e : Fin (h:ℕ) ↪o Fin k => B h h2 e e.injective
      have : Nonempty (Fin (h:ℕ) ↪o Fin k) := ⟨Fin.castLEOrderEmb (by omega)⟩
      obtain ⟨e₀, he₀⟩ := Finite.exists_min c
      exact ⟨c e₀, hc e₀, fun _ _ e j hj hj2 => (he₀ e).trans (Hc e j hj hj2)⟩
    · exact ⟨1, one_pos, fun _ h => (h2 h).elim⟩
  choose c hc Hc using key
  obtain ⟨h₀, hh₀⟩ := Finite.exists_min c
  have m0 := hc h₀
  refine ⟨θ, hθ, κ * c h₀, by positivity, C / c h₀, by positivity,
    fun a b h2 j hj hj2 q δ w ε W hr d0 hd K L hK hL hε hW hs hw φ => ?_⟩
  set h := k - a - 2 * b with hh
  have : NeZero h := ⟨by omega⟩
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set P := (j:ℝ) ^ (1 / ((h:ℝ) - 1)) with hP
  have P0 : 0 < P := by positivity
  have eP : (j:ℝ) ^ (-(1 / ((h:ℝ) - 1))) = P⁻¹ := rpow_neg jr.le _
  have h3 := rpow_gammaExp_le hj2 h2 hr
  rw [eP] at h3
  have h4 : ∀ e : Fin h ↪o Fin k, c h₀ * P⁻¹ ≤ resonance (θ ∘ e) j := by
    intro e
    have h5 := (hh₀ ⟨h, by omega⟩).trans (Hc ⟨h, by omega⟩ this h2 e j hj hj2)
    rw [mul_inv_le_iff₀ P0, mul_comm]
    exact h5
  have h6 : (j:ℝ) ^ 3 * δ ≤ κ * (c h₀ * P⁻¹) := by
    calc (j:ℝ) ^ 3 * δ ≤ (j:ℝ) ^ 3 * (κ * c h₀ * q ^ (-gammaExp h)) := by gcongr
      _ = κ * c h₀ * ((j:ℝ) ^ 3 * q ^ (-gammaExp h)) := by ring
      _ ≤ κ * c h₀ * P⁻¹ := by gcongr
      _ = _ := by ring
  obtain ⟨p, r⟩ := H k a b h rfl θ j q δ w ε (c h₀ * P⁻¹) W K L hj hj2 hr d0 h6 h4 hK hL hε hW hs hw φ
  refine ⟨p.trans (le_of_eq ?_), r.trans (le_of_eq ?_)⟩ <;> field_simp

end FixedWidths
