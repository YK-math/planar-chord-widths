module

public import FixedWidths.Defs
public import FixedWidths.Basic
public import FixedWidths.Readings

@[expose] public section

/-!
# Missing and false readings of finitely many widths

The finite counting statement `WidthReadings.robust_iff`, for the widths of actual convex
bodies with the same unnormalised chord measure.
-/

open Finset

namespace FixedWidths

lemma missing_eq_countP {I A : Type} [DecidableEq A] (r : I → Option A) (s : List I) :
    WidthReadings.missing r s = s.countP (fun i => decide (r i = none)) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [WidthReadings.missing, ih, List.countP_cons, decide_eq_true_eq]; omega

lemma errors_eq_countP {I A : Type} [DecidableEq A] (x : I → A) (r : I → Option A) (s : List I) :
    WidthReadings.errors x r s = s.countP (fun i => decide (r i ≠ none ∧ r i ≠ some (x i))) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [WidthReadings.errors, ih, List.countP_cons, decide_eq_true_eq]
    by_cases h1 : r i = none <;> by_cases h2 : r i = some (x i) <;> simp [h1, h2]; omega

lemma countP_finRange {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (List.finRange k).countP (fun i => decide (p i)) = #{i | p i} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange k).filter _)]
  congr 1; ext i; simp

lemma commonRecord_iff_joint {k : ℕ} (x y : Fin k → ℝ) (a b : ℕ) :
    CommonRecord x y a b ↔ WidthReadings.Joint x y (List.finRange k) a b b := by
  unfold CommonRecord WidthReadings.Joint
  simp only [missing_eq_countP, errors_eq_countP, countP_finRange]

/-- `robust_iff` with subsets instead of sublists. -/
theorem robust_finset {X : Type} {k : ℕ} (E R : X → X → Prop) (w : X → Fin k → ℝ) (a b : ℕ) :
    (∀ x y, E x y → CommonRecord (w x) (w y) a b → R x y) ↔
    (∀ S : Finset (Fin k), #S = k - a - 2 * b →
      ∀ x y, E x y → (∀ i ∈ S, w x i = w y i) → R x y) := by
  simp only [commonRecord_iff_joint]
  rw [WidthReadings.robust_iff E R w _ (List.nodup_finRange k) a b, List.length_finRange]
  constructor
  · intro h S hS x y he hw
    refine h ((List.finRange k).filter (· ∈ S)) List.filter_sublist ?_ x y he fun i hi => ?_
    · rw [← hS, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext i; simp
    · exact hw i (by simpa using hi)
  · intro h t ht hn x y he hw
    refine h t.toFinset ?_ x y he fun i hi => hw i (by simpa using hi)
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange k).sublist ht), hn]

/-- Identification from the exact chord measure and `k` width readings, of which at most `a` are
visibly missing and at most `b` are false, is the same as identification from every set of
`k - a - 2 b` exact widths. -/
theorem robust_bodies (q δ : ℝ) {k : ℕ} (θ : Fin k → ℝ) (a b : ℕ) :
    (∀ K L, Admissible δ K → Admissible δ L → SameChord q K L →
      CommonRecord (fun i => width K (θ i)) (fun i => width L (θ i)) a b → K = L) ↔
    ∀ S : Finset (Fin k), #S = k - a - 2 * b → Determines q δ θ S := by
  have h := robust_finset (X := Set Plane)
    (fun K L => Admissible δ K ∧ Admissible δ L ∧ SameChord q K L) Eq
    (fun K i => width K (θ i)) a b
  unfold Determines
  constructor
  · intro H S hS K L hK hL hs hw
    exact h.mp (fun K L he hr => H K L he.1 he.2.1 he.2.2 hr) S hS K L ⟨hK, hL, hs⟩ hw
  · intro H K L hK hL hs hr
    exact h.mpr (fun S hS K L he hw => H S hS K L he.1 he.2.1 he.2.2 hw) K L ⟨hK, hL, hs⟩ hr

end FixedWidths
