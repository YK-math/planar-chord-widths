module
public import FixedWidths.Bridge
public import FixedWidths.WeakF

/-!
# From a setwise error of the chord measures to a finite measure on the angles

If two finite measures on the unit circle differ by at most `ε` on every Borel set, the difference of the
integrals of a function is at most the integral of its absolute value against a finite measure of mass
at most `2 ε`.
-/
@[expose] public section
open Real MeasureTheory Measure Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace FixedWidths

/-- An angle of a vector. -/
noncomputable def ang (u : Plane) : ℝ := Complex.arg ⟨u 0, u 1⟩

lemma measurable_ang : Measurable ang := by
  have h : Measurable fun u : Plane => (⟨u 0, u 1⟩ : ℂ) := by
    refine Complex.measurableEquivRealProd.symm.measurable.comp (f := fun u : Plane => (u 0, u 1)) ?_
    fun_prop
  exact Complex.measurable_arg.comp h

lemma dir_ang {u : Plane} (h : ‖u‖ = 1) : dir (ang u) = u := by
  have h2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [h, Fin.sum_univ_two, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs] at this; linarith
  have h3 : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show u 0 * u 0 + u 1 * u 1 = 1 by linarith, sqrt_one]
  have h0 : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := fun h => by rw [h] at h3; simp at h3
  ext i
  fin_cases i
  · simp [dir, ang, Complex.cos_arg h0, h3]
  · simp [dir, ang, Complex.sin_arg, h3]

/-- Two finite measures close on every set differ by a small finite measure. -/
theorem exists_dom_measure {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ ε) :
    ∃ m : Measure α, IsFiniteMeasure m ∧ m ≤ μ + ν ∧ m.real univ ≤ 2 * ε ∧
      ∀ ψ : α → ℝ, Integrable ψ μ → Integrable ψ ν → |∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν| ≤ ∫ x, |ψ x| ∂m := by
  obtain ⟨s, hs, h1, h2⟩ := hahn_decomposition μ ν
  have l1 : ν.restrict s ≤ μ.restrict s := Measure.le_iff.2 fun t ht => by
    rw [restrict_apply ht, restrict_apply ht]; exact h1 _ (ht.inter hs) inter_subset_right
  have l2 : μ.restrict sᶜ ≤ ν.restrict sᶜ := Measure.le_iff.2 fun t ht => by
    rw [restrict_apply ht, restrict_apply ht]; exact h2 _ (ht.inter hs.compl) inter_subset_right
  set a := μ.restrict s - ν.restrict s with ha
  set b := ν.restrict sᶜ - μ.restrict sᶜ with hb
  have ea : a + ν.restrict s = μ.restrict s := sub_add_cancel_of_le l1
  have eb : b + μ.restrict sᶜ = ν.restrict sᶜ := sub_add_cancel_of_le l2
  have la : a ≤ μ := sub_le.trans restrict_le_self
  have lb : b ≤ ν := sub_le.trans restrict_le_self
  haveI fa : IsFiniteMeasure a := isFiniteMeasure_of_le μ la
  haveI fb : IsFiniteMeasure b := isFiniteMeasure_of_le ν lb
  have ra : a.real univ ≤ ε := by
    have : a.real univ + (ν.restrict s).real univ = (μ.restrict s).real univ := by rw [← measureReal_add_apply, ea]
    simp only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at this
    have := (abs_le.1 (h s hs)).2; linarith
  have rb : b.real univ ≤ ε := by
    have : b.real univ + (μ.restrict sᶜ).real univ = (ν.restrict sᶜ).real univ := by rw [← measureReal_add_apply, eb]
    simp only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at this
    have := (abs_le.1 (h sᶜ hs.compl)).1; linarith
  refine ⟨a + b, inferInstance, add_le_add la lb, by rw [measureReal_add_apply]; linarith, fun ψ i1 i2 => ?_⟩
  have ia : Integrable ψ a := i1.mono_measure la
  have ib : Integrable ψ b := i2.mono_measure lb
  have e1 : ∫ x in s, ψ x ∂μ = ∫ x, ψ x ∂a + ∫ x in s, ψ x ∂ν := by
    rw [← ea, integral_add_measure ia i2.restrict]
  have e2 : ∫ x in sᶜ, ψ x ∂ν = ∫ x, ψ x ∂b + ∫ x in sᶜ, ψ x ∂μ := by
    rw [← eb, integral_add_measure ib i1.restrict]
  have e : ∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν = ∫ x, ψ x ∂a - ∫ x, ψ x ∂b := by
    rw [← integral_add_compl hs i1, ← integral_add_compl hs i2]; linarith
  rw [e, integral_add_measure ia.abs ib.abs]
  exact (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs) (abs_integral_le_integral_abs))

variable {K L : Set Plane} {r R q : ℝ}

lemma chordMeasure_inter_sphere (η : Set Plane) : chordMeasure q K (η ∩ Metric.sphere 0 1) = chordMeasure q K η := by
  have : normalPreimage K (η ∩ Metric.sphere 0 1) = normalPreimage K η := by
    ext x; constructor
    · rintro ⟨hx, v, hv, h⟩; exact ⟨hx, v, hv.1, h⟩
    · rintro ⟨hx, v, hv, h⟩; exact ⟨hx, v, ⟨hv, by simpa using h.1⟩, h⟩
  rw [chordMeasure, chordMeasure, this]

/-- The chord measure lives on the unit circle. -/
lemma chordMeasure_compl_sphere (B : Planar.Between r R K) (hq : 3 ≤ q) :
    Planar.chordMeasure 1 q K (Metric.sphere 0 1)ᶜ = 0 := by
  haveI := B.isFiniteMeasure_chordMeasure 1 hq
  have hm : MeasurableSet ((Metric.sphere (0:Plane) 1)ᶜ) := Metric.isClosed_sphere.measurableSet.compl
  have h1 := chord_eq B hq hm
  rw [← chordMeasure_inter_sphere, compl_inter_self] at h1
  have h2 := chord_eq B hq MeasurableSet.empty
  rw [h2, measureReal_empty] at h1
  have := (mul_left_cancel₀ (cH_pos hq).ne' h1).symm
  rwa [measureReal_eq_zero_iff] at this

/-- **The error functional.** -/
theorem exists_err_measure {r' R' ε : ℝ} (B : Planar.Between r R K) (B' : Planar.Between r' R' L) (hq : 3 ≤ q)
    (h : ∀ η, MeasurableSet η → |chordMeasure q K η - chordMeasure q L η| ≤ ε) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.real univ ≤ 2 * ε ∧ ∀ (v : ℝ → ℝ) (ψ : Plane → ℝ), Continuous ψ →
      (∃ M, ∀ u, |ψ u| ≤ M) → (∀ θ, ψ (dir θ) = v θ) →
      |cH q * ∫ u, ψ u ∂Planar.chordMeasure 1 q K - cH q * ∫ u, ψ u ∂Planar.chordMeasure 1 q L| ≤ ∫ t, |v t| ∂m := by
  haveI := B.isFiniteMeasure_chordMeasure 1 hq
  haveI := B'.isFiniteMeasure_chordMeasure 1 hq
  have c0 := cH_pos hq
  obtain ⟨m, fm, hm, hu, hψ⟩ := exists_dom_measure (Planar.chordMeasure 1 q K) (Planar.chordMeasure 1 q L) (ε := ε / cH q)
    fun s hs => by
      have := h s hs
      rw [chord_eq B hq hs, chord_eq B' hq hs, ← mul_sub, abs_mul, abs_of_pos c0] at this
      rwa [le_div_iff₀ c0, mul_comm]
  have hc : ENNReal.ofReal (cH q) ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.ofReal (cH q) • m).map ang, ?_, ?_, fun v ψ cψ hM hv => ?_⟩
  · haveI : IsFiniteMeasure (ENNReal.ofReal (cH q) • m) := smul_finite m hc
    infer_instance
  · rw [measureReal_def, map_apply measurable_ang MeasurableSet.univ, preimage_univ, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal c0.le, ← measureReal_def]
    calc _ ≤ cH q * (2 * (ε / cH q)) := by gcongr
      _ = _ := by field_simp
  · obtain ⟨M, hM⟩ := hM
    have int : ∀ μ : Measure Plane, IsFiniteMeasure μ → Integrable ψ μ := fun μ _ =>
      (integrable_const M).mono' cψ.aestronglyMeasurable (Eventually.of_forall hM)
    have h1 := hψ ψ (int _ inferInstance) (int _ inferInstance)
    rw [← mul_sub, abs_mul, abs_of_pos c0]
    have cv : Continuous v := by
      have : v = fun θ => ψ (dir θ) := funext fun θ => (hv θ).symm
      rw [this]; exact cψ.comp continuous_dir
    rw [integral_map measurable_ang.aemeasurable cv.abs.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal c0.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq (integral_congr_ae ?_))) c0.le
    have z : m (Metric.sphere 0 1)ᶜ = 0 := by
      refine le_antisymm ((hm _).trans ?_) bot_le
      rw [add_apply, chordMeasure_compl_sphere B hq, chordMeasure_compl_sphere B' hq, add_zero]
    have z' : ∀ᵐ u ∂m, u ∈ Metric.sphere (0:Plane) 1 := by rw [ae_iff]; exact z
    filter_upwards [z'] with u hu
    rw [← hv, dir_ang (by simpa using hu)]

end FixedWidths
