module
public import Mathlib

/-!
# Chord measures of planar convex bodies
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit vector of angle `θ`. -/
noncomputable def dir (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The Riesz potential `∫_K |x - y| ^ (q - 3) dy`. -/
noncomputable def potential (q : ℝ) (K : Set Plane) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y in K, ENNReal.ofReal (‖x - y‖ ^ (q - 3))

/-- `u` is an outer unit normal of `K` at `x`. -/
def IsOuterNormal (K : Set Plane) (x u : Plane) : Prop :=
  ‖u‖ = 1 ∧ ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫

open scoped Classical in
/-- The outer unit normal at the points where it is unique, and `0` elsewhere. -/
noncomputable def gaussMap (K : Set Plane) (x : Plane) : Plane :=
  if h : ∃! u, IsOuterNormal K x u then h.choose else 0

/-- The unnormalised `L_p` chord measure with chord exponent `q`: the image under the Gauss map
of the measure `2 ⟨x, ν(x)⟩ ^ (1 - p) (∫_K |x - y| ^ (q - 3) dy) dH¹(x)` on the boundary. -/
noncomputable def chordMeasure (p q : ℝ) (K : Set Plane) : Measure Plane :=
  Measure.map (gaussMap K) ((μH[1].restrict (frontier K)).withDensity fun x =>
    ENNReal.ofReal (⟪x, gaussMap K x⟫ ^ (1 - p)) * (2 * potential q K x))

end FixedWidths.Planar
