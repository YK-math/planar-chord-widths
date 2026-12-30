module

public import FixedWidths.Defs
public import FixedWidths.Main
public import FixedWidths.Avoid

@[expose] public section

/-! # Missing and false width readings

Of the `k` width readings, at most `a` are visibly missing and at most `b` are false at unknown
places. With `h = k - a - 2 b`, the scale of identification is governed by the sub-configurations
of `h` directions. One configuration attains the best exponent `γ_h` for all `a`, `b` with
`h ≥ 2`, and nothing is identified for `h ≤ 1`. -/

open Real Finset

namespace FixedWidths

variable {k : ℕ}

lemma RobustDetermines.mono {q δ δ' : ℝ} {θ : Fin k → ℝ} {a b : ℕ}
    (h : RobustDetermines q δ θ a b) (hd : δ' ≤ δ) : RobustDetermines q δ' θ a b :=
  fun K L hK hL => h K L ⟨hK.body, hK.centered, hK.deviation_le.trans hd⟩
    ⟨hL.body, hL.centered, hL.deviation_le.trans hd⟩

lemma RobustDetermines.sim {q δ : ℝ} {θ : Fin k → ℝ} {a b : ℕ}
    (h : RobustDetermines q δ θ a b) : RobustDeterminesSim q δ θ a b :=
  fun K L hK hL hs hw => h K L hK hL hs hw ▸ Similar.refl K

lemma determines_comp {q δ : ℝ} (θ : Fin k → ℝ) {h : ℕ} (e : Fin h → Fin k) {S : Finset (Fin k)}
    (hS : ∀ i, i ∈ S ↔ ∃ c, e c = i) :
    Determines q δ (θ ∘ e) univ ↔ Determines q δ θ S := by
  refine ⟨fun H K L hK hL hs hw => H K L hK hL hs fun c _ => hw _ ((hS _).2 ⟨c, rfl⟩),
    fun H K L hK hL hs hw => H K L hK hL hs fun i hi => ?_⟩
  obtain ⟨c, rfl⟩ := (hS i).1 hi
  exact hw c (mem_univ c)

lemma determinesSim_comp {q δ : ℝ} (θ : Fin k → ℝ) {h : ℕ} (e : Fin h → Fin k)
    {S : Finset (Fin k)} (hS : ∀ i, i ∈ S ↔ ∃ c, e c = i) :
    DeterminesSim q δ (θ ∘ e) univ ↔ DeterminesSim q δ θ S := by
  refine ⟨fun H K L hK hL hs hw => H K L hK hL hs fun c _ => hw _ ((hS _).2 ⟨c, rfl⟩),
    fun H K L hK hL hs hw => H K L hK hL hs fun i hi => ?_⟩
  obtain ⟨c, rfl⟩ := (hS i).1 hi
  exact hw c (mem_univ c)

lemma exists_orderEmb {h : ℕ} (S : Finset (Fin k)) (hS : #S = h) :
    ∃ e : Fin h ↪o Fin k, ∀ i, i ∈ S ↔ ∃ c, e c = i :=
  ⟨S.orderEmbOfFin hS, fun i => by
    rw [← Finset.mem_coe, ← S.range_orderEmbOfFin hS, Set.mem_range]⟩

/-- Reduction to the sub-configurations of `h = k - a - 2 b` directions. -/
lemma robust_iff_sub (q δ : ℝ) (θ : Fin k → ℝ) {a b h : ℕ} (hh : k - a - 2 * b = h) :
    RobustDetermines q δ θ a b ↔ ∀ e : Fin h ↪o Fin k, Determines q δ (θ ∘ e) univ := by
  unfold RobustDetermines
  rw [robust_bodies, hh]
  constructor
  · intro H e
    refine (determines_comp θ e (S := univ.map e.toEmbedding) (by simp)).2 (H _ (by simp))
  · intro H S hS
    obtain ⟨e, he⟩ := exists_orderEmb S hS
    exact (determines_comp θ e he).1 (H e)

lemma robustSim_iff_sub (q δ : ℝ) (θ : Fin k → ℝ) {a b h : ℕ} (hh : k - a - 2 * b = h) :
    RobustDeterminesSim q δ θ a b ↔ ∀ e : Fin h ↪o Fin k, DeterminesSim q δ (θ ∘ e) univ := by
  have H := robust_finset (X := Set Plane)
    (fun K L => Admissible δ K ∧ Admissible δ L ∧ SameChord q K L) Similar
    (fun K i => width K (θ i)) a b
  have H' : RobustDeterminesSim q δ θ a b ↔ ∀ S : Finset (Fin k), #S = h →
      DeterminesSim q δ θ S := by
    rw [hh] at H
    exact ⟨fun h1 S hS K L hK hL hs hw =>
        H.1 (fun K L he hr => h1 K L he.1 he.2.1 he.2.2 hr) S hS K L ⟨hK, hL, hs⟩ hw,
      fun h1 K L hK hL hs hr =>
        H.2 (fun S hS K L he hw => h1 S hS K L he.1 he.2.1 he.2.2 hw) K L ⟨hK, hL, hs⟩ hr⟩
  rw [H']
  constructor
  · intro H e
    exact (determinesSim_comp θ e (S := univ.map e.toEmbedding) (by simp)).2 (H _ (by simp))
  · intro H S hS
    obtain ⟨e, he⟩ := exists_orderEmb S hS
    exact (determinesSim_comp θ e he).1 (H e)

lemma DistinctDirections.comp {θ : Fin k → ℝ} (hθ : DistinctDirections θ) {h : ℕ}
    {e : Fin h → Fin k} (he : Function.Injective e) : DistinctDirections (θ ∘ e) :=
  fun i i' hi n => hθ _ _ (he.ne hi) n

lemma robustAt_iff_sub (θ : Fin k → ℝ) {a b h : ℕ} [NeZero h] (hh : k - a - 2 * b = h) (γ : ℝ) :
    RobustAt θ a b γ ↔ ∀ e : Fin h ↪o Fin k, IdentifiesAt (θ ∘ e) γ := by
  constructor
  · rintro ⟨c, hc, H⟩ e
    exact ⟨c, hc, fun j hj h2 q hq => (robust_iff_sub _ _ θ hh).1 (H j hj h2 q hq) e⟩
  · intro H
    choose c hc H using H
    have : Nonempty (Fin h ↪o Fin k) := ⟨Fin.castLEOrderEmb (by omega)⟩
    obtain ⟨e₀, he₀⟩ := Finite.exists_min c
    refine ⟨c e₀, hc e₀, fun j hj h2 q hq => (robust_iff_sub _ _ θ hh).2 fun e => ?_⟩
    refine (H e j hj h2 q hq).mono ?_
    have : 0 < q := by linarith [hq.1]
    gcongr
    exact he₀ e

/-- **The criterion with missing and false readings.** With `h = k - a - 2 b ≥ 2`, the scale
`q ^ (-γ_h)` is admissible at all even roots if and only if all sub-configurations of `h`
directions are badly approximable along the even integers. -/
theorem robustAt_gammaExp_iff {θ : Fin k → ℝ} (hθ : DistinctDirections θ) {a b h : ℕ} [NeZero h]
    (hh : k - a - 2 * b = h) (h2 : 2 ≤ h) :
    RobustAt θ a b (gammaExp h) ↔ ∀ e : Fin h ↪o Fin k, BadlyApproximable (θ ∘ e) := by
  rw [robustAt_iff_sub θ hh]
  exact forall_congr' fun e => identifiesAt_gammaExp_iff h2 (hθ.comp e.injective)

/-- There are `k` distinct directions all of whose sub-configurations of at least two directions
are badly approximable. -/
theorem exists_all_badlyApproximable (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧
    ∀ (h : ℕ) [NeZero h], 2 ≤ h → ∀ e : Fin h → Fin k, Function.Injective e →
      BadlyApproximable (θ ∘ e) := by
  obtain ⟨x, H⟩ := exists_all_bad k
  refine ⟨fun i => π * x i, fun i i' hi n hn => ?_, fun h _ h2 e he => ?_⟩
  · have hx : x i - x i' = n := by
      have : π * (x i - x i') = π * n := by linarith
      exact mul_left_cancel₀ pi_ne_zero this
    obtain ⟨c, hc, H⟩ := H 1 ![i', i] le_rfl (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
    obtain ⟨l, hl⟩ := H 1 (fun _ => n) le_rfl
    fin_cases l
    simp [hx] at hl
    linarith
  · obtain ⟨d, rfl⟩ : ∃ d, h = d + 1 := ⟨h - 1, by omega⟩
    have hd : d ≠ 0 := by omega
    obtain ⟨c, hc, H⟩ := H d e (by omega) he
    refine ⟨c ^ (1 / (d:ℝ)), by positivity, fun j _ hj => ?_⟩
    have e1 : ((d + 1 : ℕ) : ℝ) - 1 = d := by push_cast; ring
    rw [e1]
    refine root_bound hd hc (by positivity) (resonance_nonneg _ j) ?_
    obtain ⟨i, hi⟩ := H j (fun i => round (j * (x (e i.succ) - x (e 0)))) (by omega)
    refine hi.trans ?_
    have h3 := le_resonance ((fun i => π * x i) ∘ e) j i.succ
    have e2 : (j:ℝ) * ((((fun i => π * x i) ∘ e) i.succ - ((fun i => π * x i) ∘ e) 0) / π) =
        j * (x (e i.succ) - x (e 0)) := by
      simp only [Function.comp]; field_simp
    rw [e2] at h3
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h3 d) (by positivity)

/-- **One configuration for all numbers of missing and false readings.** There are `k` distinct
directions and one constant `c > 0` such that, for all `a`, `b` with `h = k - a - 2 b ≥ 2` and at
every even root `q`, the bodies with `Δ ≤ c q ^ (-γ_h)` are identified from the chord measure and
any record of the `k` widths with at most `a` missing and at most `b` false readings. -/
theorem exists_robust_all (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧ ∃ c > 0,
    ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
      RobustDetermines q (c * q ^ (-gammaExp (k - a - 2 * b))) θ a b := by
  obtain ⟨θ, hθ, H⟩ := exists_all_badlyApproximable k
  refine ⟨θ, hθ, ?_⟩
  have key : ∀ p : Fin (k + 1) × Fin (k + 1), ∃ c > 0, 2 ≤ k - p.1 - 2 * p.2 →
      ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
        RobustDetermines q (c * q ^ (-gammaExp (k - p.1 - 2 * p.2))) θ p.1 p.2 := by
    rintro ⟨a, b⟩
    by_cases h2 : 2 ≤ k - (a:ℕ) - 2 * b
    · have : NeZero (k - (a:ℕ) - 2 * b) := ⟨by omega⟩
      obtain ⟨c, hc, h⟩ := (robustAt_gammaExp_iff hθ (a := a) (b := b) rfl h2).2
        fun e => H _ h2 e e.injective
      exact ⟨c, hc, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (h2 h).elim⟩
  choose c hc Hc using key
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min c
  refine ⟨c p₀, hc p₀, fun a b h2 j hj hj2 q hq => ?_⟩
  refine (Hc (⟨a, by omega⟩, ⟨b, by omega⟩) h2 j hj hj2 q hq).mono ?_
  have : 0 < q := by linarith [hq.1]
  gcongr
  exact hp₀ _

/-- **The exponent `γ_h` is best possible for every configuration**: below it, arbitrarily large
even roots admit two bodies which are not similar, with the same chord measure and a common record of
the widths. -/
theorem not_robust_of_lt_gammaExp {θ : Fin k → ℝ} (hθ : DistinctDirections θ) {a b : ℕ}
    (h2 : 2 ≤ k - a - 2 * b) {γ c : ℝ} (hγ : γ < gammaExp (k - a - 2 * b)) (hc : 0 < c) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧
      ¬ RobustDeterminesSim q (c * q ^ (-γ)) θ a b := by
  have : NeZero (k - a - 2 * b) := ⟨by omega⟩
  let e : Fin (k - a - 2 * b) ↪o Fin k := Fin.castLEOrderEmb (by omega)
  obtain ⟨j, hj, hj2, hM, q, hq, K, L, hK, hL, hs, hw, hn⟩ :=
    exists_not_similar_of_lt_gammaExp h2 (hθ.comp e.injective) hγ hc M
  refine ⟨j, hj, hj2, hM, q, hq, fun H => hn ?_⟩
  exact (robustSim_iff_sub _ _ θ rfl).1 H e K L hK hL hs fun i _ => hw i

/-- Two orthogonal directions have resonance zero at every even denominator. -/
lemma resonance_orthogonal (t : ℝ) {j : ℕ} (hj : Even j) :
    resonance (fun i : Fin 2 => t + i * (π / 2)) j = 0 := by
  obtain ⟨m, rfl⟩ := hj
  rw [resonance_eq_zero]
  intro i
  refine ⟨m * (i:ℕ), ?_⟩
  have := pi_ne_zero
  push_cast; field_simp; simp; ring

lemma distinct_orthogonal (t : ℝ) :
    DistinctDirections (fun i : Fin 2 => t + i * (π / 2)) := by
  intro i i' hi n hn
  have h1 : ((i:ℕ):ℝ) - (i':ℕ) = 2 * n := by
    have : π * (((i:ℕ):ℝ) - (i':ℕ)) = π * (2 * n) := by linarith
    exact mul_left_cancel₀ pi_ne_zero this
  have h2 : ((i:ℕ):ℤ) - (i':ℕ) = 2 * n := by exact_mod_cast h1
  have := Fin.val_ne_of_ne hi
  omega

/-- **Failure for `h ≤ 1`.** If at most one direction is sure to survive, then at every large even
root and for every `δ > 0`, however small, there are two bodies with `Δ ≤ δ` which are not similar,
with the same chord measure and a common record of the widths. -/
theorem not_robust_of_le_one (θ : Fin k → ℝ) {a b : ℕ} (h1 : k - a - 2 * b ≤ 1) :
    ∃ J : ℕ, ∀ j : ℕ, Even j → J ≤ j → ∀ q, IsResonant j q → ∀ δ > 0,
      ¬ RobustDeterminesSim q δ θ a b := by
  obtain ⟨e⟩ : Nonempty (Fin (k - a - 2 * b) ↪o Fin k) := ⟨Fin.castLEOrderEmb (by omega)⟩
  obtain ⟨t, ht⟩ : ∃ t, ∀ i, (θ ∘ e) i = t := by
    by_cases h0 : k - a - 2 * b = 0
    · exact ⟨0, fun i => absurd i.2 (by omega)⟩
    · exact ⟨θ (e ⟨0, by omega⟩), fun i => by
        rw [Function.comp, show i = ⟨0, by omega⟩ from Fin.ext (by have := i.2; simp; omega)]⟩
  obtain ⟨A, hA, c, hc, c', hc', J, H⟩ := lowerFar_of_distinct (distinct_orthogonal t)
  refine ⟨max J 2, fun j hj hJ q hq δ hδ hR => ?_⟩
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hm : 0 < min δ (A / (j:ℝ) ^ 3) := lt_min hδ (by positivity)
  obtain ⟨K, L, hK, hL, hs, hw, hf⟩ := H j hj (by omega) (by omega) q hq _ hm (min_le_right _ _)
    (by rw [resonance_orthogonal t hj]; positivity)
  have mono : ∀ {K}, Admissible (min δ (A / (j:ℝ) ^ 3)) K → Admissible δ K := fun h =>
    ⟨h.body, h.centered, h.deviation_le.trans (min_le_left _ _)⟩
  refine hf.not_similar (by positivity) hK hL
    ((robustSim_iff_sub _ _ θ rfl).1 hR e K L (mono hK) (mono hL) hs fun i _ => ?_)
  rw [ht]
  simpa using hw 0

end FixedWidths
