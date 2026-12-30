module
public import FixedWidths.Weak.Defs

/-!
# Cartesian coordinates, frames and the rescaling of an edge integral
-/
@[expose] public section
namespace FixedWidths.Planar
open MeasureTheory Measure Set Filter Topology Real
open scoped RealInnerProductSpace ENNReal

/-- Rotation of the plane by `θ`. -/
noncomputable def rot (θ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 * cos θ - y.2 * sin θ, y.1 * sin θ + y.2 * cos θ)

/-- The point with given Cartesian coordinates. -/
noncomputable def toPl (y : ℝ × ℝ) : Plane := !₂[y.1, y.2]

theorem measurePreserving_toPl : MeasurePreserving toPl := by
  have := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert this using 1
  funext y; ext i; fin_cases i <;> rfl

theorem measurableEmbedding_toPl : MeasurableEmbedding toPl := by
  have := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  convert this using 1
  funext y; ext i; fin_cases i <;> rfl

theorem inner_toPl (y : ℝ × ℝ) (θ : ℝ) : ⟪toPl y, dir θ⟫ = y.1 * cos θ + y.2 * sin θ := by
  simp [toPl, dir, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [dir, Fin.sum_univ_two]

theorem norm_toPl_sub (x y : ℝ × ℝ) : ‖toPl x - toPl y‖ =
    √((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [toPl, Fin.sum_univ_two]

theorem measurePreserving_rot (θ : ℝ) : MeasurePreserving (rot θ) := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have h2 := (rotation (Circle.exp θ)).measurePreserving
  have h3 := (h1.comp h2).comp h1.symm
  convert h3 using 1
  funext y
  simp only [Function.comp, rot]
  ext
  · simp [Complex.measurableEquivRealProd, Complex.exp_re, Complex.exp_im, Circle.coe_exp]
    ring
  · simp [Complex.measurableEquivRealProd, Complex.exp_re, Complex.exp_im, Circle.coe_exp]
    ring

theorem rot_neg_rot (θ : ℝ) (y : ℝ × ℝ) : rot θ (rot (-θ) y) = y := by
  have h := sin_sq_add_cos_sq θ
  ext
  · simp only [rot, cos_neg, sin_neg]; linear_combination y.1 * h
  · simp only [rot, cos_neg, sin_neg]; linear_combination y.2 * h

theorem measurable_rot (θ : ℝ) : Measurable (rot θ) := by unfold rot; fun_prop

theorem measurableEmbedding_rot (θ : ℝ) : MeasurableEmbedding (rot θ) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := rot (-θ)) (measurable_rot θ) ?_
    (measurable_rot _) fun y => by simpa using rot_neg_rot (-θ) y
  have : range (rot θ) = univ := range_eq_univ.2 fun y => ⟨_, rot_neg_rot θ y⟩
  rw [this]; exact MeasurableSet.univ

end FixedWidths.Planar
