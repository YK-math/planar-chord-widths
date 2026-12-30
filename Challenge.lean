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

The second group of theorems treats all exponents `q ≥ 7`, errors in the chord measure and in the widths,
the sharpness of these bounds, and the bodies with the chord measure of the disc.

Only exponents and orders of magnitude are determined; the constants are not computed. The number of false
readings has to be bounded in advance, and is not estimated from the data.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace NNReal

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

/-! ### Pairs which are not similar, and exponents which are not resonant -/

/-- Two origin-symmetric bodies whose support functions lie between `1/2` and `3/2` and which stay
at distance `κ` from each other under every scaling, rotation and reflection. The bounds on the
support functions fix the scale at which `κ` is measured. -/
structure FarPair (κ : ℝ) (K L : Set Plane) : Prop where
  symm_left : Function.Periodic (supp K) π
  symm_right : Function.Periodic (supp L) π
  far : ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) → ∃ x, κ ≤ |supp K x - ρ * supp L (s * x + α)|
  near_left : ∀ x, |supp K x - 1| ≤ 1 / 2
  near_right : ∀ x, |supp L x - 1| ≤ 1 / 2

/-- The even degree `j` is nearest to resonance at the exponent `q`: its multiplier is at most `6 j`, all other
even multipliers have the size which they have at a resonant exponent, and `q` is comparable with `j²`. -/
structure Nearest (j : ℕ) (q : ℝ) : Prop where
  seven : 7 ≤ q
  le : q ≤ 5 * (j:ℝ) ^ 2
  sq_le : (j:ℝ) ^ 2 ≤ 2 * q
  small : |Phi q j| ≤ 6 * j
  gap : ∀ l : ℕ, Even l → l ≠ j → |(l:ℝ) - j| * (l + j) ≤ 2 * |Phi q l|

/-- The smallest value over all phases of the largest `|cos (j θ_i - φ)|`. It lies between `r_j` and `π r_j`. -/
noncomputable def obsv {k : ℕ} (θ : Fin k → ℝ) (j : ℕ) : ℝ := ⨅ φ : ℝ, ⨆ i, |cos (j * θ i - φ)|

/-! ### Errors in the chord measure and in the widths -/

/-- `μ` is the Borel measure `η ↦ F_q(K, η)`. -/
structure IsChordMeas (q : ℝ) (K : Set Plane) (μ : Measure Plane) : Prop where
  finite : IsFiniteMeasure μ
  real_eq : ∀ η, MeasurableSet η → μ.real η = chordMeasure q K η

/-- `‖μ - ν‖_BL ≤ E`, where the test functions are normed by the supremum plus the Lipschitz constant. -/
def BLClose (μ ν : Measure Plane) (E : ℝ) : Prop :=
  ∀ (ψ : Plane → ℝ) (a : ℝ) (b : ℝ≥0), (∀ u, |ψ u| ≤ a) → LipschitzWith b ψ →
    |∫ u, ψ u ∂μ - ∫ u, ψ u ∂ν| ≤ E * (a + b)

/-- The probability measure proportional to `μ`. -/
noncomputable def probOf (μ : Measure Plane) : Measure Plane := (μ Set.univ)⁻¹ • μ

/-- The radius of the centred disc whose chord measure has the same total mass as that of `K`. -/
noncomputable def chordRadius (q : ℝ) (K : Set Plane) : ℝ :=
  (chordMeasure q K Set.univ / chordMeasure q (Metric.closedBall 0 1) Set.univ) ^ (1 / q)

open Finset in
/-- `x` and `y` are both compatible with one record: at most `a` entries are missing, and for each
of `x`, `y` at most `b` of the visible entries are off by more than `w`. -/
def CommonRecordTol {k : ℕ} (x y : Fin k → ℝ) (w : ℝ) (a b : ℕ) : Prop :=
  ∃ r : Fin k → Option ℝ, #{i | r i = none} ≤ a ∧
    #{i | ∃ t, r i = some t ∧ w < |t - x i|} ≤ b ∧
    #{i | ∃ t, r i = some t ∧ w < |t - y i|} ≤ b

/-! ### The cubic coefficient at the disc -/

/-- `S_l = (β²/4 - l²) / (β - 1) T_l`, `β = q - 3`. -/
noncomputable def kS (q : ℝ) (l : ℕ) : ℝ := ((q - 3) ^ 2 / 4 - l ^ 2) / (q - 4) * T q l

/-- `A_l = p₀ (p₀ - 1) T_l + S_l`, `p₀ = (q - 1) / 2`. -/
noncomputable def kA (q : ℝ) (l : ℕ) : ℝ := (q - 1) / 2 * ((q - 1) / 2 - 1) * T q l + kS q l

/-- `B_l = p₀² T_l - S_l`. -/
noncomputable def kB (q : ℝ) (l : ℕ) : ℝ := ((q - 1) / 2) ^ 2 * T q l - kS q l

/-- `c₃ = q (q - 1) (q - 2) - 4 A_0 - 3 B_0`. -/
noncomputable def kc3 (q : ℝ) : ℝ := q * (q - 1) * (q - 2) - 4 * kA q 0 - 3 * kB q 0

/-- `d₀ = q j² / 4`. -/
noncomputable def kd0 (q : ℝ) (j : ℕ) : ℝ := q * j ^ 2 / 4

/-- `d₂ = ((q + 2) j² - p₀ (T_0 - T_{2j})) / 4`. -/
noncomputable def kd2 (q : ℝ) (j : ℕ) : ℝ :=
  ((q + 2) * j ^ 2 - (q - 1) / 2 * (T q 0 - T q (2 * j))) / 4

/-- `b₃ = (c₃ + 4 A_j + 2 B_0 + B_{2j} - 4 j² + 3 j⁴) / 8`. -/
noncomputable def kb3 (q : ℝ) (j : ℕ) : ℝ :=
  (kc3 q + 4 * kA q j + 2 * kB q 0 + kB q (2 * j) - 4 * j ^ 2 + 3 * (j ^ 2) ^ 2) / 8

/-- `κ_j = b₃ - 4 d₀² / q - 2 d₂² / Φ_{2j}`. -/
noncomputable def kappa (q : ℝ) (j : ℕ) : ℝ :=
  kb3 q j - 4 * kd0 q j ^ 2 / q - 2 * kd2 q j ^ 2 / Phi q (2 * j)

/-! ### The theorems -/

/-- For every even `j ≥ 2` there is exactly one resonant exponent, and it lies in
`(j ^ 2, 2 j ^ 2 - 1]`. -/
theorem existsUnique_resonant_bounds {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) :
    (∃! q, IsResonant j q) ∧
      ∀ q, IsResonant j q → (j:ℝ) ^ 2 < q ∧ q ≤ 2 * (j:ℝ) ^ 2 - 1 := by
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
with `j ^ 3 δ`. In the second case the two bodies are symmetric about the origin, their support functions
lie between `1/2` and `3/2`, and the distance of these functions is at least `c' δ` after all dilations,
rotations and reflections. -/
theorem local_threshold {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ C > 0, ∃ c > 0, ∃ c' > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j →
      ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
        (C * (j:ℝ) ^ 3 * δ < resonance θ j → Determines q δ θ Finset.univ) ∧
        (resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ∃ K L, Admissible δ K ∧ Admissible δ L ∧
          SameChord q K L ∧ (∀ i, width K (θ i) = width L (θ i)) ∧ ¬ Similar K L ∧
          (∀ x, supp K (x + π) = supp K x) ∧ (∀ x, supp L (x + π) = supp L x) ∧
          (∀ x, |supp K x - 1| ≤ 1 / 2) ∧ (∀ x, |supp L x - 1| ≤ 1 / 2) ∧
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

/-! ### One observation, and the decision at a single exponent -/

/-- **One continuous observation is not enough.** There are `a, c' > 0` such that at every even
root and for every `0 < δ ≤ a / j³`, for every continuous real function `Ψ` of the support function
there are two origin-symmetric bodies with the same chord measure and the same value of `Ψ`, whose
support functions are within `δ` of that of the unit disc and stay at distance `c' δ` from each other
under all similarities. -/
theorem one_observation_fails : ∃ a > 0, ∃ c' > 0, ∀ j : ℕ, Even j → 2 ≤ j →
    ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → ∀ Ψ : C(AddCircle π, ℝ) → ℝ, Continuous Ψ →
      ∃ K L, ∃ f g : C(AddCircle π, ℝ), Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        (∀ x, |supp K x - 1| ≤ δ) ∧ (∀ x, |supp L x - 1| ≤ δ) ∧
        FarPair (c' * δ) K L ∧ (∀ x : ℝ, supp K x = f (x : AddCircle π)) ∧
        (∀ x : ℝ, supp L x = g (x : AddCircle π)) ∧ Ψ f = Ψ g := by
  sorry

section

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ)

/-- **Decision at a single even root.** The chord measure and the widths determine the bodies near
the disc, at some scale, if and only if the directions do not lie on a resonant grid. -/
theorem determines_iff_resonance {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) :
    (∃ δ > 0, Determines q δ θ Finset.univ) ↔ resonance θ j ≠ 0 := by
  sorry

/-- The same decision up to similarity. -/
theorem determinesSim_iff_resonance {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) :
    (∃ δ > 0, DeterminesSim q δ θ Finset.univ) ↔ resonance θ j ≠ 0 := by
  sorry

end

/-! ### All exponents `q ≥ 7` -/

/-- Every exponent `q ≥ 7` has an even degree nearest to resonance in the sense of `Nearest`. -/
theorem exists_nearest {q : ℝ} (hq : 7 ≤ q) : ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ Nearest j q := by
  sorry

/-- **The scale of identification.** Distinct directions, all exponents `q ≥ 7`, `j` an even degree
nearest to resonance: above and below the scale `r_j + |Φ_j| / j ≍ j³ δ`, where `r_j` is `resonance θ j`. The
constants depend on the directions, but not on `j`, `q`, `δ`. -/
theorem threshold_all {k : ℕ} [NeZero k] {θ : Fin k → ℝ} (hθ : DistinctDirections θ) :
    ∃ a > 0, ∃ c > 0, ∃ C > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, Nearest j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
      (C * (j:ℝ) ^ 3 * δ ≤ resonance θ j + |Phi q j| / j → Determines q δ θ Finset.univ) ∧
      (resonance θ j + |Phi q j| / j ≤ c * (j:ℝ) ^ 3 * δ → ¬ DeterminesSim q δ θ Finset.univ) := by
  sorry

/-! ### Errors in the chord measure and in the widths -/

/-- Every admissible body near a disc has a chord measure in the sense of `IsChordMeas`. -/
theorem exists_isChordMeas {q δ : ℝ} {K : Set Plane} (hq : 3 ≤ q) (d0 : 0 < δ) (d1 : δ ≤ 1 / 48) (hK : Admissible δ K) :
    ∃ μ, IsChordMeas q K μ := by
  sorry

/-- **Errors in the measure and in the widths, for every exponent `q ≥ 7`.** Two bodies near the disc whose chord
measures have bounded-Lipschitz distance at most `ε F_q(K, ·)(plane)` and whose widths in the given directions
differ by at most `w`. The widths in all directions and the support functions are bounded with the strength
`r_j + |Φ_j| / j` of the observation. The constants `κ`, `C` are absolute. -/
theorem exists_bl_error_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ) (q δ w ε : ℝ)
    (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose μ ν (ε * chordMeasure q K Set.univ) →
      (∀ i, |width K (φ i) - width L (φ i)| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ C * (w + width K (φ 0) * ε) / (resonance φ j + |Phi q j| / j) ∧
        |supp K θ - supp L θ| ≤ C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
          ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * (width K (φ 0) * ε)) := by
  sorry

/-- **Identification with normalised errors.** `ε` bounds the bounded-Lipschitz distance of the two probability
measures and `w` the difference of the widths after division by the chord radii. The constants are absolute. -/
theorem exists_normal_error_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ)
    (q δ w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ / chordRadius q K - width L θ / chordRadius q L| ≤
          C * (w + ε) / (resonance φ j + |Phi q j| / j) ∧
        |supp K θ / chordRadius q K - supp L θ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
            ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * ε) := by
  sorry

/-- **Return to the original scale.** The additional term is a multiple of the difference of the two chord radii,
which the normalised data do not see. -/
theorem exists_original_scale_all : ∃ κ > 0, ∃ C > 0, ∀ (k : ℕ) [NeZero k] (φ : Fin k → ℝ) (j : ℕ)
    (q δ w ε : ℝ) (K L : Set Plane) (μ ν : Measure Plane), Even j → 2 ≤ j → Nearest j q → 0 < δ →
      (j:ℝ) ^ 3 * δ ≤ κ * (resonance φ j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      (∀ i, |width K (φ i) / chordRadius q K - width L (φ i) / chordRadius q L| ≤ w) → ∀ θ,
        |width K θ - width L θ| ≤ chordRadius q K * (C * (w + ε) / (resonance φ j + |Phi q j| / j)) +
          64 * |chordRadius q K - chordRadius q L| ∧
        |supp K θ - supp L θ| ≤
          chordRadius q K * (C * ((1 + (j:ℝ) ^ 4 * δ) * (w / (resonance φ j + |Phi q j| / j)) +
            ((j:ℝ) ^ 2 + 1 / (resonance φ j + |Phi q j| / j)) * ε)) +
          32 * |chordRadius q K - chordRadius q L| := by
  sorry

/-- **One configuration for all numbers of missing and false readings, with errors.** There are
`k` distinct directions and constants `c`, `C` such that for all `a`, `b` with
`h = k - a - 2 b ≥ 2`, for every exponent `q ≥ 7` with nearest even degree `j` and for
`δ ≤ c j ^ (-(3 + 1/(h-1)))`, two bodies
whose normalised widths are compatible with the same record and whose normalised chord measures have
bounded-Lipschitz distance at most `ε` have normalised widths which differ by at most
`C j ^ (1/(h-1)) (2 w + ε)` and normalised support functions which differ by at most
`C ((1 + j⁴ δ) j ^ (1/(h-1)) (2 w) + j² ε)`. -/
theorem exists_robust_all_exponents (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧
    ∃ c > 0, ∃ C > 0, ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j →
      ∀ q δ w ε : ℝ, Nearest j q → 0 < δ →
      δ ≤ c * ((j:ℝ) ^ 3 * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)))⁻¹ →
      ∀ K L μ ν, Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      CommonRecordTol (fun i => width K (θ i) / chordRadius q K)
        (fun i => width L (θ i) / chordRadius q L) w a b → ∀ φ,
        |width K φ / chordRadius q K - width L φ / chordRadius q L| ≤
          C * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w + ε) ∧
        |supp K φ / chordRadius q K - supp L φ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w) +
            (j:ℝ) ^ 2 * ε) := by
  sorry

/-! ### Sharpness of the bounds -/

/-- **The upper bound for the amplification** at equal chord measures, `(λ - C j³ δ) ‖g‖ ≤ max_i |g (θ_i)|`, where
`g` is the difference of the widths and `λ = obsv θ j`. -/
theorem sharp_upper : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ) (q δ w : ℝ)
    (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ →
    Admissible δ K → Admissible δ L → SameChord q K L → (∀ i, |width K (θ i) - width L (θ i)| ≤ w) →
    ∀ x, (obsv θ j - C * ((j:ℝ) ^ 3 * δ)) * |width K x - width L x| ≤ w := by
  sorry

/-- **The ratio `1 / λ` is reached in every neighbourhood of the disc**: at every even root, for
every `δ > 0` and every `ε > 0` there are two non-similar bodies in the class of radius `δ` with the
same chord measure whose widths in the prescribed directions differ by at most `(λ + ε) |g (x)|`, where `g` is
the difference of the widths and `λ = obsv θ j`. -/
theorem sharp_lower_lim {k : ℕ} [NeZero k] (θ : Fin k → ℝ) {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧ ¬ Similar K L ∧
      ∃ x, 0 < |width K x - width L x| ∧
        ∀ i, |width K (θ i) - width L (θ i)| ≤ (obsv θ j + ε) * |width K x - width L x| := by
  sorry

/-- **Amplification of errors in the measure, at every exponent `q ≥ 7`.** The constant `c` depends
only on the directions. The observation has the strength `r_j + |Φ_j(q)| / j`. -/
theorem measure_amplification_all {k : ℕ} [NeZero k] {φ : Fin k → ℝ} (hφ : DistinctDirections φ) :
    ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, Nearest j q → ∀ ρ, 0 < ρ →
      resonance φ j + |Phi q j| / j ≤ ρ →
      ∀ δ, 0 < δ → ∃ K L μ ν, ∃ ε > 0, Admissible δ K ∧ Admissible δ L ∧
        IsChordMeas q K μ ∧ IsChordMeas q L ν ∧ BLClose μ ν (ε * chordMeasure q K Set.univ) ∧
        (∀ i, width K (φ i) = width L (φ i)) ∧
        ∃ x, c * (width K (φ 0) * ε) / ρ ≤ |width K x - width L x| := by
  sorry

/-- **Amplification at equal chord measures**, for all even degrees `j ≥ 2`. For
`j³ δ ≤ κ ρ` the factor `(1 + j⁴ δ) / ρ` which multiplies the error of the widths in the bound for the support
function is necessary up to a constant, even if the chord measures agree exactly. -/
theorem supp_amplification : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ),
    Even j → 2 ≤ j → ∀ q, IsResonant j q → ∀ ρ, 0 < ρ → ρ ≤ 1 → resonance θ j ≤ ρ →
    ∀ δ, 0 < δ → δ ≤ κ * ρ / (j:ℝ) ^ 3 →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        ∃ x, 0 < |supp K x - supp L x| ∧
          ∀ i, (1 + (j:ℝ) ^ 4 * δ) * |width K (θ i) - width L (θ i)| ≤ C * ρ * |supp K x - supp L x| := by
  sorry

/-- **The factor `j²` in the bound for the support function is necessary.** For every `q ≥ 7` and
every `δ > 0` there are two admissible bodies with the same widths in all directions whose chord
measures differ by a relative error of at most `ε`, while the support functions differ by at least
`q (width · ε) / 512`. At an even root of degree `j` one has `j² < q`. -/
theorem exists_noise_supp_sharp {q : ℝ} (hq : 7 ≤ q) {δ : ℝ} (d0 : 0 < δ) :
    ∃ K L, ∃ ε > 0, Admissible δ K ∧ Admissible δ L ∧ (∀ θ, width K θ = width L θ) ∧
      (∀ η, MeasurableSet η →
        |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K Set.univ) ∧
      q * (width K 0 * ε) / 512 ≤ |supp K 0 - supp L 0| := by
  sorry

/-! ### Bodies with the chord measure of the disc -/

local notation "𝔻" => Metric.closedBall (0 : Plane) 1

/-- **The disc is alone at a root and slightly below it**: no other body near the disc has its chord measure. -/
theorem eq_disc_of_le {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ η > 0, ∀ q, 7 ≤ q → q₀ - η < q → q ≤ q₀ → ∀ δ < η, ∀ K, Admissible δ K → SameChord q K 𝔻 →
      K = 𝔻 := by
  sorry

/-- **The bodies with the chord measure of the disc, slightly above a root.** They are the disc and
the bodies of one rotation orbit, none of which is similar to the disc. -/
theorem classification_above {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ε > 0, ∀ q, q₀ < q → q < q₀ + ε →
      ∃ K : ℝ → Set Plane, (∀ α θ, supp (K α) θ = supp (K 0) (θ + α)) ∧
        (∀ α, ¬ Similar (K α) 𝔻) ∧ (∃ α β, K α ≠ K β) ∧
        ∀ L, (Admissible δ L ∧ SameChord q L 𝔻) ↔ (L = 𝔻 ∨ ∃ α, L = K α) := by
  sorry

/-- **The boundary of the class.** Near a root the class of size `δ` contains a noncircular body with
the chord measure of the disc if `0 < Φ ≤ (1 - ε) (-κ/4) δ²`, and only if
`0 < Φ ≤ (1 + ε) (-κ/4) δ²`. -/
theorem boundary {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) {q₀ : ℝ} (hq : IsResonant n q₀)
    {ε : ℝ} (hε : 0 < ε) : 0 < -kappa q₀ n / 4 ∧ ∃ η > 0, ∀ q, 7 ≤ q → |q - q₀| < η → ∀ δ, 0 < δ →
      δ < η →
      ((0 < Phi q n ∧ Phi q n ≤ (1 - ε) * (-kappa q₀ n / 4) * δ ^ 2) →
        ∃ K, Admissible δ K ∧ SameChord q K 𝔻 ∧ ¬ Similar K 𝔻) ∧
      ((∃ K, Admissible δ K ∧ SameChord q K 𝔻 ∧ K ≠ 𝔻) →
        0 < Phi q n ∧ Phi q n ≤ (1 + ε) * (-kappa q₀ n / 4) * δ ^ 2) := by
  sorry

/-- The value at the first root. -/
theorem kappa_first_root : kappa 7 2 = -63 / 10 := by
  sorry

/-- The formula for `κ_j` is negative of exact order `j ^ 6` at all even roots. -/
theorem kappa_bounds {j : ℕ} {q : ℝ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) :
    -2 * ((j:ℝ) ^ 2) ^ 3 ≤ kappa q j ∧ kappa q j ≤ -(1 / 40) * ((j:ℝ) ^ 2) ^ 3 := by
  sorry

end FixedWidths
