module
public import Mathlib

/-!
A finite model of readings with missing and false entries.
The alphabet can be any type with decidable equality. A missing entry is
visible to both candidates. The sets of false readings may differ.
-/
@[expose] public section
namespace WidthReadings

variable {I A : Type} [DecidableEq A]

def missing (r : I → Option A) : List I → Nat
  | [] => 0
  | i :: s => (if r i = none then 1 else 0) + missing r s

def errors (x : I → A) (r : I → Option A) : List I → Nat
  | [] => 0
  | i :: s => (if r i = none ∨ r i = some (x i) then 0 else 1) + errors x r s

def dist (x y : I → A) : List I → Nat
  | [] => 0
  | i :: s => (if x i = y i then 0 else 1) + dist x y s

def Joint (x y : I → A) (s : List I) (a b c : Nat) : Prop :=
  ∃ r : I → Option A, missing r s ≤ a ∧ errors x r s ≤ b ∧ errors y r s ≤ c

theorem distance_le (x y : I → A) (r : I → Option A) (s : List I) :
    dist x y s ≤ missing r s + errors x r s + errors y r s := by
  induction s with
  | nil => simp [dist, missing, errors]
  | cons i s ih =>
    have step : (if x i = y i then 0 else 1) ≤ (if r i = none then 1 else 0) +
        (if r i = none ∨ r i = some (x i) then 0 else 1) +
        (if r i = none ∨ r i = some (y i) then 0 else 1) := by
      split <;> split <;> split <;> split <;> simp_all
    simp only [dist, missing, errors]
    omega

theorem same_counts {r t : I → Option A} (x : I → A) (s : List I)
    (he : ∀ i ∈ s, r i = t i) :
    missing r s = missing t s ∧ errors x r s = errors x t s := by
  induction s with
  | nil => simp [missing, errors]
  | cons i s ih =>
    have ht := ih (fun j hj => he j (by simp [hj]))
    simp only [missing, errors, he i (by simp), ht.1, ht.2, and_self]

variable [DecidableEq I]

theorem extend {x y : I → A} {i : I} {s : List I} {a b c : Nat}
    (hi : i ∉ s) (v : Option A) (h : Joint x y s a b c) :
    Joint x y (i::s) ((if v = none then 1 else 0) + a)
      ((if v = none ∨ v = some (x i) then 0 else 1) + b)
      ((if v = none ∨ v = some (y i) then 0 else 1) + c) := by
  obtain ⟨r, hr, hx, hy⟩ := h
  let t : I → Option A := fun j => if j = i then v else r j
  have he : ∀ j ∈ s, t j = r j := by
    intro j hj
    have hn : j ≠ i := by intro e; subst j; exact hi hj
    simp [t, hn]
  have hm := same_counts x s he
  have hg := same_counts y s he
  have hti : t i = v := by simp [t]
  refine ⟨t, ?_⟩
  simp only [missing, errors, hti, hm.1, hm.2, hg.2]
  omega

theorem joint_of_budget (x y : I → A) (s : List I) (hs : s.Nodup)
    (a b c : Nat) (h : dist x y s ≤ a+b+c) : Joint x y s a b c := by
  induction s generalizing a b c with
  | nil => exact ⟨fun _ => none, by simp [missing, errors]⟩
  | cons i s ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hs
    by_cases eq : x i = y i
    · simp [dist, eq] at h
      simpa [eq] using extend hi (some (x i)) (ih ht a b c h)
    simp [dist, eq] at h
    cases a with
    | succ a =>
      simpa [Nat.add_comm] using extend hi none (ih ht a b c (by omega))
    | zero =>
      cases b with
      | succ b =>
        simpa [Ne.symm eq, Nat.add_comm] using
          extend hi (some (y i)) (ih ht 0 b c (by omega))
      | zero =>
        cases c with
        | zero => omega
        | succ c =>
          simpa [eq, Nat.add_comm] using
            extend hi (some (x i)) (ih ht 0 0 c (by omega))

theorem joint_iff (x y : I → A) (s : List I) (hs : s.Nodup) (a b c : Nat) :
    Joint x y s a b c ↔ dist x y s ≤ a+b+c := by
  constructor
  · rintro ⟨r,hr,hx,hy⟩
    have := distance_le x y r s
    omega
  · exact joint_of_budget x y s hs a b c

/-- The retained index list for two exact width functions. -/
def agree (x y : I → A) (s : List I) : List I :=
  s.filter (fun i => decide (x i = y i))

omit [DecidableEq I] in
theorem dist_add_agree (x y : I → A) (s : List I) :
    dist x y s + (agree x y s).length = s.length := by
  unfold agree
  induction s with
  | nil => simp [dist]
  | cons i s ih =>
    by_cases hi : x i = y i <;> simp [dist, hi] <;> omega

theorem joint_iff_agree (x y : I → A) (s : List I) (hs : s.Nodup) (a b : Nat) :
    Joint x y s a b b ↔ s.length - a - 2*b ≤ (agree x y s).length := by
  rw [joint_iff x y s hs]
  have := dist_add_agree x y s
  omega

theorem joint_iff_subset (x y : I → A) (s : List I) (hs : s.Nodup) (a b : Nat) :
    Joint x y s a b b ↔ ∃ t : List I, t.Sublist s ∧
      t.length = s.length - a - 2*b ∧ ∀ i ∈ t, x i = y i := by
  rw [joint_iff_agree x y s hs]
  let n := s.length - a - 2*b
  constructor
  · intro h
    have hsub : (agree x y s).Sublist s := List.filter_sublist
    refine ⟨(agree x y s).take n, (List.take_sublist _ _).trans hsub, ?_, ?_⟩
    · simp only [List.length_take]
      unfold n
      omega
    · intro i hi
      have hin : i ∈ agree x y s := List.mem_of_mem_take hi
      exact of_decide_eq_true (List.mem_filter.mp hin).2
  · rintro ⟨t, ht, he, hall⟩
    have hf : (agree x y t).Sublist (agree x y s) := ht.filter _
    have eq : agree x y t = t := by
      unfold agree
      apply List.filter_eq_self.mpr
      intro i hi
      simp [hall i hi]
    rw [eq] at hf
    exact he ▸ hf.length_le

/-- Uniform identification is equivalent to separation by every surviving
sublist. E can encode equality of the full raw measure; R can encode
equality modulo translations. Both relations are left explicit. -/
theorem robust_iff {X : Type} (E R : X → X → Prop) (w : X → I → A)
    (s : List I) (hs : s.Nodup) (a b : Nat) :
    (∀ x y, E x y → Joint (w x) (w y) s a b b → R x y) ↔
    (∀ t : List I, t.Sublist s → t.length = s.length - a - 2*b →
      ∀ x y, E x y → (∀ i ∈ t, w x i = w y i) → R x y) := by
  constructor
  · intro h t ht hn x y he hw
    exact h x y he ((joint_iff_subset _ _ s hs a b).mpr ⟨t,ht,hn,hw⟩)
  · intro h x y he hj
    obtain ⟨t,ht,hn,hw⟩ := (joint_iff_subset _ _ s hs a b).mp hj
    exact h t ht hn x y he hw

omit [DecidableEq I] in
/-- No equality test on a noisy real reading is required here. The three
flags encode visible erasure and each candidate's excess-error positions. -/
theorem common_good (s : List I) (lost badX badY : I → Bool) (a b : Nat)
    (ha : (s.filter lost).length ≤ a)
    (hx : (s.filter badX).length ≤ b)
    (hy : (s.filter badY).length ≤ b) :
    s.length - a - 2*b ≤
      (s.filter (fun i => !lost i && !badX i && !badY i)).length := by
  have aux : s.length ≤ (s.filter lost).length + (s.filter badX).length +
      (s.filter badY).length +
      (s.filter (fun i => !lost i && !badX i && !badY i)).length := by
    clear ha hx hy
    induction s with
    | nil => simp
    | cons i s ih =>
      cases h₁ : lost i <;> cases h₂ : badX i <;> cases h₃ : badY i <;>
        simp [h₁,h₂,h₃] <;> omega
  omega

end WidthReadings
end
