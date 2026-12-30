module

public import Mathlib

@[expose] public section

/-!
# The definitions used in the statements

Every definition which occurs in the main statements is in this file, in the same order as in
`Challenge.lean`, so that both versions elaborate to the same terms.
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

end FixedWidths
