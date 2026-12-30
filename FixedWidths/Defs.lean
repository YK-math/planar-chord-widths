module

public import Mathlib

@[expose] public section

/-!
# The definitions used in the statements

Every definition which occurs in the main statements is in this file, in the same order as in
`Challenge.lean`, so that both versions elaborate to the same terms.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

/-! ### Bodies, widths and the chord measure -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vector at angle `θ`. -/
noncomputable def dir (θ : ℝ) : Plane := !₂[cos θ, sin θ]

/-- A planar convex body: compact, convex, with nonempty interior. -/
structure IsBody (K : Set Plane) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interior : (interior K).Nonempty

/-- The support function `h_K(θ) = max_{x ∈ K} ⟨dir θ, x⟩`. -/
noncomputable def supp (K : Set Plane) (θ : ℝ) : ℝ := sSup ((fun x => ⟪dir θ, x⟫) '' K)

/-- The full width `h_K(θ) + h_K(θ + π)`. -/
noncomputable def width (K : Set Plane) (θ : ℝ) : ℝ := supp K θ + supp K (θ + π)

/-- The first harmonic of the support function vanishes. -/
def Centered (K : Set Plane) : Prop :=
  ∫ θ in (0:ℝ)..2 * π, supp K θ * cos θ = 0 ∧ ∫ θ in (0:ℝ)..2 * π, supp K θ * sin θ = 0

/-- `Δ(K) = log (max h_K / min h_K)`. -/
noncomputable def deviation (K : Set Plane) : ℝ :=
  log ((⨆ θ, supp K θ) / ⨅ θ, supp K θ)

/-- Points of `K` with an outer unit normal in `η`. -/
def normalPreimage (K η : Set Plane) : Set Plane :=
  {x ∈ K | ∃ v ∈ η, ‖v‖ = 1 ∧ ∀ y ∈ K, ⟪v, y⟫ ≤ ⟪v, x⟫}

/-- The potential `V_K(x) = ∫_K |x - y|^(q-3) dy`. -/
noncomputable def potential (q : ℝ) (K : Set Plane) (x : Plane) : ℝ :=
  ∫ y in K, ‖x - y‖ ^ (q - 3)

/-- The unnormalised chord measure `F_q(K, η)`: the density is
`(q (q - 1) / π) ∫_K |x - y|^(q-3) dy` with respect to arclength. -/
noncomputable def chordMeasure (q : ℝ) (K η : Set Plane) : ℝ :=
  q * (q - 1) / π *
    ∫ x in normalPreimage K η, potential q K x ∂(Measure.euclideanHausdorffMeasure 1)

/-- The two bodies have the same unnormalised chord measure. -/
def SameChord (q : ℝ) (K L : Set Plane) : Prop :=
  ∀ η : Set Plane, MeasurableSet η → chordMeasure q K η = chordMeasure q L η

/-- The centred bodies with `Δ ≤ δ`. -/
structure Admissible (δ : ℝ) (K : Set Plane) : Prop where
  body : IsBody K
  centered : Centered K
  deviation_le : deviation K ≤ δ

/-- Two plane sets are similar if some similarity of the plane maps one onto the other. Scalings,
rotations, reflections and translations are allowed. -/
def Similar (K L : Set Plane) : Prop := ∃ f : Plane ≃ᵈ Plane, f '' K = L

/-! ### The resonant exponents -/

/-- `T_0 = m² / (2 (m - 1))` and `(m + 2 l) T_{l+1} = (2 l + 2 - m) T_l`, with `m = q - 1`. -/
noncomputable def T (q : ℝ) : ℕ → ℝ
  | 0 => (q - 1) ^ 2 / (2 * (q - 2))
  | l + 1 => (2 * l + 3 - q) / (q - 1 + 2 * l) * T q l

/-- The multiplier `Φ_l(q) = q - l² - (T_0 - T_l)`. -/
noncomputable def Phi (q : ℝ) (l : ℕ) : ℝ := q - l ^ 2 - (T q 0 - T q l)

/-- `q` is the resonant exponent of the even degree `j`. -/
def IsResonant (j : ℕ) (q : ℝ) : Prop := 2 < q ∧ Phi q j = 0

/-! ### Conditions on the directions -/

/-- Distance to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

/-- `r_j = max_i dist (j (θ_i - θ_0) / π, ℤ)`. -/
noncomputable def resonance {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ) : ℝ :=
  ⨆ i, distInt (j * ((θ i - θ 0) / π))

/-- The directions are distinct as directions of lines. -/
def DistinctDirections {k : ℕ} (θ : Fin k → ℝ) : Prop :=
  ∀ i i', i ≠ i' → ∀ n : ℤ, θ i - θ i' ≠ n * π

/-- The differences of the directions are badly approximable along the even denominators:
`inf j ^ (1 / (k - 1)) r_j > 0` over all even `j ≥ 2`. -/
def BadlyApproximable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) : Prop :=
  ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → c ≤ (j:ℝ) ^ (1 / ((k:ℝ) - 1)) * resonance θ j

/-- The exponent `γ_k = 3/2 + 1/(2(k-1))`. -/
noncomputable def gammaExp (k : ℕ) : ℝ := 3 / 2 + 1 / (2 * ((k:ℝ) - 1))

/-! ### Identification -/

/-- The chord measure and the widths in the directions `θ i`, `i ∈ S`, determine the admissible
bodies. -/
def Determines (q δ : ℝ) {k : ℕ} (θ : Fin k → ℝ) (S : Finset (Fin k)) : Prop :=
  ∀ K L, Admissible δ K → Admissible δ L → SameChord q K L →
    (∀ i ∈ S, width K (θ i) = width L (θ i)) → K = L

/-- The chord measure and the widths in the directions `θ i`, `i ∈ S`, determine the admissible
bodies up to similarity. -/
def DeterminesSim (q δ : ℝ) {k : ℕ} (θ : Fin k → ℝ) (S : Finset (Fin k)) : Prop :=
  ∀ K L, Admissible δ K → Admissible δ L → SameChord q K L →
    (∀ i ∈ S, width K (θ i) = width L (θ i)) → Similar K L

section

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ)

/-- Identification at all even roots at the common scale `b q ^ (-γ)`. -/
def IdentifiesAt (γ : ℝ) : Prop :=
  ∃ b > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q → Determines q (b * q ^ (-γ)) θ Finset.univ

end

open Finset in
/-- Two lists of `k` real values admit a common record with at most `a` visible erasures and at
most `b` false entries with respect to each of them. -/
def CommonRecord {k : ℕ} (x y : Fin k → ℝ) (a b : ℕ) : Prop :=
  ∃ r : Fin k → Option ℝ, #{i | r i = none} ≤ a ∧
    #{i | r i ≠ none ∧ r i ≠ some (x i)} ≤ b ∧ #{i | r i ≠ none ∧ r i ≠ some (y i)} ≤ b

section

variable {k : ℕ}

/-- Two bodies with the same chord measure and with a common record of the `k` widths, with at most
`a` missing and at most `b` false readings, are equal. -/
def RobustDetermines (q δ : ℝ) (θ : Fin k → ℝ) (a b : ℕ) : Prop :=
  ∀ K L, Admissible δ K → Admissible δ L → SameChord q K L →
    CommonRecord (fun i => width K (θ i)) (fun i => width L (θ i)) a b → K = L

/-- The same up to similarity. -/
def RobustDeterminesSim (q δ : ℝ) (θ : Fin k → ℝ) (a b : ℕ) : Prop :=
  ∀ K L, Admissible δ K → Admissible δ L → SameChord q K L →
    CommonRecord (fun i => width K (θ i)) (fun i => width L (θ i)) a b → Similar K L

/-- Robust identification at all even roots at the common scale `c q ^ (-γ)`. -/
def RobustAt (θ : Fin k → ℝ) (a b : ℕ) (γ : ℝ) : Prop :=
  ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
    RobustDetermines q (c * q ^ (-γ)) θ a b

end

end FixedWidths
