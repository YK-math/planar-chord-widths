module

public import FixedWidths.Approx

@[expose] public section

/-!
# A uniformly bounded right inverse for `k` directions

For `k` distinct directions the `2 k` functions `sin (2 r x)`, `cos (2 r x)`, `1 ≤ r ≤ k`, can be
given arbitrary values at the `k` points `θ_i + φ`, with a bound independent of `φ`.
-/

open Real

namespace FixedWidths

variable {k : ℕ}

/-- `e^{2 i x}`. -/
noncomputable def node (x : ℝ) : ℂ := Complex.exp ((2 * x : ℝ) * Complex.I)

lemma norm_node (x : ℝ) : ‖node x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma node_ne_zero (x : ℝ) : node x ≠ 0 := Complex.exp_ne_zero _

lemma node_injective {θ : Fin k → ℝ} (h : DistinctDirections θ) :
    Function.Injective fun i => node (θ i) := by
  intro i i' he
  by_contra hne
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h2 := congrArg Complex.im hn
  simp at h2
  exact h i i' hne n (by linarith)

/-- The complex Vandermonde system is solved by a fixed continuous linear map. -/
lemma exists_complex_solution {θ : Fin k → ℝ} (h : DistinctDirections θ) :
    ∃ L : (Fin k → ℝ) →L[ℝ] (Fin k → ℂ), ∀ y i,
      ∑ r : Fin k, L y r * node (θ i) ^ ((r : ℕ) + 1) = y i := by
  let V : Matrix (Fin k) (Fin k) ℂ := Matrix.vandermonde fun i => node (θ i)
  have hV : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (node_injective h))
  let D : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℂ) :=
    { toFun := fun y i => (y i : ℂ) * (node (θ i))⁻¹
      map_add' := fun y z => by ext i; simp [add_mul]
      map_smul' := fun c y => by ext i; simp [mul_assoc] }
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℂ) := (V⁻¹.mulVecLin.restrictScalars ℝ) ∘ₗ D
  refine ⟨LinearMap.toContinuousLinearMap L, fun y i => ?_⟩
  have e : V.mulVec (L y) = D y := by
    simp only [L, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]
  have e2 := congrFun e i
  simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, D, LinearMap.coe_mk,
    AddHom.coe_mk] at e2
  have : ∑ r : Fin k, L y r * node (θ i) ^ ((r : ℕ) + 1) =
      (∑ r : Fin k, node (θ i) ^ (r : ℕ) * L y r) * node (θ i) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
  change ∑ r : Fin k, L y r * node (θ i) ^ ((r : ℕ) + 1) = y i
  rw [this, e2, mul_assoc, inv_mul_cancel₀ (node_ne_zero _), mul_one]

lemma node_add_pow (x φ : ℝ) (n : ℕ) :
    node (x + φ) ^ n = node x ^ n * Complex.exp ((2 * φ * n : ℝ) * Complex.I) := by
  unfold node
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma node_pow (x : ℝ) (n : ℕ) :
    node x ^ n = ⟨cos (2 * n * x), sin (2 * n * x)⟩ := by
  unfold node
  rw [← Complex.exp_natCast_mul,
    show (n : ℂ) * ((2 * x : ℝ) * Complex.I) = ((2 * n * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

/-- The weighted real system of Section 3.3, solved with a bound that depends only on the
directions and on a lower bound of the weights. -/
theorem exists_rightInverse {θ : Fin k → ℝ} (h : DistinctDirections θ) :
    ∃ C > 0, ∀ (φ c : ℝ) (A : Fin k → ℝ), 0 < c → (∀ r, c ≤ |A r|) →
      ∃ R : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ × ℝ), (∀ y, ‖R y‖ ≤ C / c * ‖y‖) ∧
        ∀ y i, ∑ r : Fin k, A r * ((R y r).1 * sin (2 * ((r : ℕ) + 1 : ℕ) * (θ i + φ)) -
          (R y r).2 * cos (2 * ((r : ℕ) + 1 : ℕ) * (θ i + φ))) = y i := by
  obtain ⟨L, hL⟩ := exists_complex_solution h
  refine ⟨‖L‖ + 1, by positivity, fun φ c A hc hA => ?_⟩
  let u : Fin k → ℂ := fun r => Complex.exp ((-(2 * φ * ((r : ℕ) + 1 : ℕ)) : ℝ) * Complex.I)
  have hu : ∀ r, ‖u r‖ = 1 := fun r => Complex.norm_exp_ofReal_mul_I _
  have hA0 : ∀ r, A r ≠ 0 := fun r h0 => by have := hA r; simp [h0] at this; linarith
  let R₀ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ × ℝ) :=
    { toFun := fun y r => (-(A r)⁻¹ * (L y r * u r).im, -(A r)⁻¹ * (L y r * u r).re)
      map_add' := fun y z => by
        ext r <;> simp [add_mul] <;> ring
      map_smul' := fun t y => by
        ext r <;> simp <;> ring }
  have hb : ∀ y, ‖R₀ y‖ ≤ (‖L‖ + 1) / c * ‖y‖ := fun y => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => ?_
    have h1 : ‖L y r * u r‖ ≤ (‖L‖ + 1) * ‖y‖ := by
      rw [norm_mul, hu, mul_one]
      refine (norm_le_pi_norm (L y) r).trans ((L.le_opNorm y).trans ?_)
      nlinarith [norm_nonneg y]
    have h2 : |(A r)⁻¹| ≤ c⁻¹ := by
      rw [abs_inv]; exact inv_anti₀ hc (hA r)
    have h3 : ∀ t : ℝ, |t| ≤ ‖L y r * u r‖ → ‖-(A r)⁻¹ * t‖ ≤ (‖L‖ + 1) / c * ‖y‖ := fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc |(A r)⁻¹| * |t| ≤ c⁻¹ * ((‖L‖ + 1) * ‖y‖) :=
            mul_le_mul h2 (ht.trans h1) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact max_le (h3 _ (Complex.abs_im_le_norm _)) (h3 _ (Complex.abs_re_le_norm _))
  refine ⟨R₀.mkContinuous _ hb, hb, fun y i => ?_⟩
  have e := congrArg Complex.re (hL y i)
  rw [Complex.re_sum, Complex.ofReal_re] at e
  rw [← e]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e2 : L y r * node (θ i) ^ ((r : ℕ) + 1) =
      (L y r * u r) * node (θ i + φ) ^ ((r : ℕ) + 1) := by
    rw [node_add_pow, mul_mul_mul_comm]
    have : u r * Complex.exp ((2 * φ * ((r : ℕ) + 1 : ℕ) : ℝ) * Complex.I) = 1 := by
      simp only [u]
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel]; simp
    rw [mul_comm (u r), ← mul_assoc, mul_assoc (L y r * _), mul_comm _ (u r), this, mul_one]
  rw [e2, node_pow]
  change A r * (-(A r)⁻¹ * (L y r * u r).im * _ - -(A r)⁻¹ * (L y r * u r).re * _) = _
  rw [Complex.mul_re (L y r * u r)]
  have := hA0 r
  field_simp
  ring

end FixedWidths
