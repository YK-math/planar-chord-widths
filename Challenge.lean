module

public import Mathlib

@[expose] public section

/-!
# Identification of planar convex bodies from the chord measure and finitely many widths

At the resonant exponents `q` the chord measure does not determine a planar convex body near a disc.
This file states how large a neighbourhood of the discs is identified when the widths in `k` fixed
directions, the same for all resonant exponents, are known in addition. The best exponent is
`γ_k = 3/2 + 1/(2(k-1))`. The bodies are centred by the vanishing of the first harmonic of the support
function, and `Δ(K) = log (max h_K / min h_K)` measures the distance from the discs.

Only exponents are determined; the constants are not computed. The number of false readings has to be
bounded in advance, and is not estimated from the data.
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

/-! ### The theorems -/

/-- For every even `j ≥ 2` there is exactly one resonant exponent, and it lies in
`(j ^ 2, 2 j ^ 2 - 1]`. -/
theorem existsUnique_resonant_bounds {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) :
    ∃! q, IsResonant j q ∧ (j:ℝ) ^ 2 < q ∧ q ≤ 2 * (j:ℝ) ^ 2 - 1 := by
  sorry

/-- **Two widths suffice near the disc**, at a scale governed by `|sin (j (θ₁ - θ₀))| / j³`. -/
theorem exists_two_widths : ∃ κ > 0, κ ≤ 1 / 2 ∧
    ∀ (j : ℕ) (q δ θ0 θ1 : ℝ) (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ →
      (j:ℝ) ^ 3 * (2 * δ) ≤ κ * |sin (j * (θ1 - θ0))| →
      Admissible δ K → Admissible δ L → SameChord q K L →
      width K θ0 = width L θ0 → width K θ1 = width L θ1 → K = L := by
  sorry

/-- **The threshold at one large even root.** For distinct directions, identification at the
scale `δ ≤ a / j ^ 3` is decided, up to constant factors, by the comparison of `resonance θ j`
with `j ^ 3 δ`. In the second case the two bodies are symmetric about the origin, and the distance of
their support functions is at least `c' δ` after all dilations, rotations and reflections. -/
theorem local_threshold {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ C > 0, ∃ c > 0, ∃ c' > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j →
      ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
        (C * (j:ℝ) ^ 3 * δ < resonance θ j → Determines q δ θ Finset.univ) ∧
        (resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ∃ K L, Admissible δ K ∧ Admissible δ L ∧
          SameChord q K L ∧ (∀ i, width K (θ i) = width L (θ i)) ∧ ¬ Similar K L ∧
          (∀ x, supp K (x + π) = supp K x) ∧ (∀ x, supp L (x + π) = supp L x) ∧
          ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) →
            ∃ x, c' * δ ≤ |supp K x - ρ * supp L (s * x + α)|) := by
  sorry

section

variable {k : ℕ} [NeZero k]

/-- **The common scale over all even resonant roots.** For `k ≥ 2` distinct directions, the bodies with
`Δ ≤ b q ^ (-γ_k)` are identified at every even root `q`, with one constant `b > 0`, if and only if the
differences of the directions are badly approximable along the even integers. -/
theorem identifiesAt_gammaExp_iff (hk : 2 ≤ k) {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    IdentifiesAt θ (gammaExp k) ↔ BadlyApproximable θ := by
  sorry

/-- There are `k` directions, the same for all even roots, which identify at the scale `q ^ (-γ_k)`. -/
theorem exists_identifiesAt (hk : 2 ≤ k) :
    ∃ θ : Fin k → ℝ, θ 0 = 0 ∧ DistinctDirections θ ∧ IdentifiesAt θ (gammaExp k) := by
  sorry

/-- **The best exponent** of a common scale is `γ_k = 3/2 + 1/(2(k-1))`: it is attained by some
configuration, and no configuration of `k` distinct directions admits a smaller one. -/
theorem isLeast_gammaExp (hk : 2 ≤ k) :
    IsLeast {γ : ℝ | ∃ θ : Fin k → ℝ, DistinctDirections θ ∧ IdentifiesAt θ γ} (gammaExp k) := by
  sorry

/-- **Failure below `γ_k`, explicitly.** For any `k` distinct directions, any `γ < γ_k` and any
`b > 0`, there are arbitrarily large even roots `q` and two bodies with `Δ ≤ b q ^ (-γ)`, with the
same chord measure and the same `k` widths, which are not similar. -/
theorem exists_not_similar_of_lt_gammaExp (hk : 2 ≤ k) {θ : Fin k → ℝ}
    (hθ : DistinctDirections θ) {γ b : ℝ} (hγ : γ < gammaExp k) (hb : 0 < b) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧ ∃ K L,
      Admissible (b * q ^ (-γ)) K ∧ Admissible (b * q ^ (-γ)) L ∧ SameChord q K L ∧
      (∀ i, width K (θ i) = width L (θ i)) ∧ ¬ Similar K L := by
  sorry

end

section

variable {k : ℕ}

/-- **The criterion with missing and false readings.** With `h = k - a - 2 b ≥ 2`, the scale
`q ^ (-γ_h)` is admissible at all even roots if and only if all sub-configurations of `h`
directions are badly approximable along the even integers. -/
theorem robustAt_gammaExp_iff {θ : Fin k → ℝ} (hθ : DistinctDirections θ) {a b h : ℕ} [NeZero h]
    (hh : k - a - 2 * b = h) (h2 : 2 ≤ h) :
    RobustAt θ a b (gammaExp h) ↔ ∀ e : Fin h ↪o Fin k, BadlyApproximable (θ ∘ e) := by
  sorry

/-- **One configuration for all numbers of missing and false readings.** There are `k` distinct
directions and one constant `c > 0` such that, for all `a`, `b` with `h = k - a - 2 b ≥ 2` and at
every even root `q`, the bodies with `Δ ≤ c q ^ (-γ_h)` are identified from the chord measure and
any record of the `k` widths with at most `a` missing and at most `b` false readings. -/
theorem exists_robust_all (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧ ∃ c > 0,
    ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
      RobustDetermines q (c * q ^ (-gammaExp (k - a - 2 * b))) θ a b := by
  sorry

/-- **The exponent `γ_h` is best possible for every configuration**: below it, arbitrarily large
even roots admit two bodies which are not similar, with the same chord measure and a common record of
the widths. -/
theorem not_robust_of_lt_gammaExp {θ : Fin k → ℝ} (hθ : DistinctDirections θ) {a b : ℕ}
    (h2 : 2 ≤ k - a - 2 * b) {γ c : ℝ} (hγ : γ < gammaExp (k - a - 2 * b)) (hc : 0 < c) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧
      ¬ RobustDeterminesSim q (c * q ^ (-γ)) θ a b := by
  sorry

/-- **Failure for `h ≤ 1`.** If at most one direction is sure to survive, then at every large even
root and for every `δ > 0`, however small, there are two bodies with `Δ ≤ δ` which are not similar,
with the same chord measure and a common record of the widths. -/
theorem not_robust_of_le_one (θ : Fin k → ℝ) {a b : ℕ} (h1 : k - a - 2 * b ≤ 1) :
    ∃ J : ℕ, ∀ j : ℕ, Even j → J ≤ j → ∀ q, IsResonant j q → ∀ δ > 0,
      ¬ RobustDeterminesSim q δ θ a b := by
  sorry

end

end FixedWidths
