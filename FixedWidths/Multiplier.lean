module

public import FixedWidths.Modes
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# Square-summable Fourier multipliers on continuous functions

A multiplier `l` with `∑ ‖l n‖² ≤ A²` maps continuous functions to continuous functions, with
norm at most `A`. Real-linear maps on `C(ℝ/πℤ, ℝ)` are determined by the cosine modes.
-/

open Real MeasureTheory Set
open AddCircle (haarAddCircle)

namespace FixedWidths

/-- Continuous complex functions. -/
abbrev CS := C(Circ, ℂ)

/-- Post-composition with a continuous linear map. -/
noncomputable def postL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E →L[ℝ] F) : C(Circ, E) →L[ℝ] C(Circ, F) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => g (f x), g.continuous.comp f.continuous⟩
      map_add' := fun f f' => by ext x; simp
      map_smul' := fun c f => by ext x; simp } ‖g‖
    (fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      (g.le_opNorm _).trans (by gcongr; exact f.norm_coe_le_norm x))

@[simp] lemma postL_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E →L[ℝ] F) (f : C(Circ, E)) (x : Circ) :
    postL g f x = g (f x) := rfl

lemma norm_postL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E →L[ℝ] F} (hg : ‖g‖ ≤ 1) (f : C(Circ, E)) :
    ‖postL g f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)).trans (f.norm_coe_le_norm x)

/-- A square-summable multiplier. -/
structure IsMult (l : ℤ → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  le : ∀ u : Finset ℤ, ∑ n ∈ u, ‖l n‖ ^ 2 ≤ A ^ 2

lemma sum_sq_coeff_le (G : CS) (u : Finset ℤ) : ∑ n ∈ u, ‖AddCircle.fourierCoeff G n‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  have h := AddCircle.hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ G)
  simp only [AddCircle.fourierCoeff_toLp] at h
  refine (h.summable.sum_le_tsum u fun _ _ => by positivity).trans (h.tsum_eq.trans_le ?_)
  have e : ∫ t : Circ, ‖(ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ G) t‖ ^ 2 ∂haarAddCircle =
      ∫ t : Circ, ‖G t‖ ^ 2 ∂haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle G] with t ht
    rw [ht]
  rw [e]
  calc _ ≤ ∫ _t : Circ, ‖G‖ ^ 2 ∂haarAddCircle := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun t => ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (G.norm_coe_le_norm t) 2
    _ = _ := by simp

namespace IsMult
variable {l : ℤ → ℂ} {A : ℝ} (h : IsMult l A)
include h

lemma sum_le (G : CS) (u : Finset ℤ) :
    ∑ n ∈ u, ‖(l n * AddCircle.fourierCoeff G n) • (AddCircle.fourier n : CS)‖ ≤ A * ‖G‖ := by
  simp only [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt u _ _).trans ?_
  refine mul_le_mul ?_ ?_ (sqrt_nonneg _) h.nonneg
  · exact (sqrt_le_sqrt (h.le u)).trans_eq (sqrt_sq h.nonneg)
  · exact (sqrt_le_sqrt (sum_sq_coeff_le G u)).trans_eq (sqrt_sq (norm_nonneg _))

lemma summable_norm (G : CS) :
    Summable fun n => ‖(l n * AddCircle.fourierCoeff G n) • (AddCircle.fourier n : CS)‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (h.sum_le G)

lemma summable (G : CS) :
    Summable fun n => (l n * AddCircle.fourierCoeff G n) • (AddCircle.fourier n : CS) :=
  .of_norm (h.summable_norm G)

/-- The multiplier operator. -/
noncomputable def mulC : CS →L[ℂ] CS :=
  LinearMap.mkContinuous
    { toFun := fun G => ∑' n, (l n * AddCircle.fourierCoeff G n) • (AddCircle.fourier n : CS)
      map_add' := fun f g => by
        rw [← (h.summable f).tsum_add (h.summable g)]
        refine tsum_congr fun n => ?_
        have hi : ∀ f : CS, Integrable f (haarAddCircle (T := π)) := fun f =>
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
        rw [FunLike.coe_add, AddCircle.fourierCoeff_add (hi f) (hi g), Pi.add_apply, mul_add, add_smul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← tsum_const_smul'' c]
        refine tsum_congr fun n => ?_
        rw [FunLike.coe_smul, AddCircle.fourierCoeff_const_smul, smul_smul, smul_eq_mul,
          mul_left_comm] } A
    (fun G => (norm_tsum_le_tsum_norm (h.summable_norm G)).trans
      (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (h.sum_le G)))

lemma mulC_fourier (m : ℤ) : h.mulC (AddCircle.fourier m) = l m • (AddCircle.fourier m : CS) := by
  change ∑' n, (l n * AddCircle.fourierCoeff (AddCircle.fourier m : CS) n) • (AddCircle.fourier n : CS) = _
  rw [AddCircle.fourierCoeff_fourier, tsum_eq_single m]
  · simp
  · intro n hn; simp [Pi.single_eq_of_ne hn]

lemma norm_mulC_le (G : CS) : ‖h.mulC G‖ ≤ A * ‖G‖ :=
  (norm_tsum_le_tsum_norm (h.summable_norm G)).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (h.sum_le G))

/-- The real operator. -/
noncomputable def mulR : YS →L[ℝ] YS :=
  (postL Complex.reCLM).comp ((h.mulC.restrictScalars ℝ).comp (postL Complex.ofRealCLM))

lemma norm_mulR_le (G : YS) : ‖h.mulR G‖ ≤ A * ‖G‖ := by
  refine (norm_postL_le Complex.reCLM_norm.le _).trans ((h.norm_mulC_le _).trans ?_)
  exact mul_le_mul_of_nonneg_left (norm_postL_le Complex.ofRealCLM_norm.le _) h.nonneg

end IsMult

/-- The function `cos (2 n x + a)`. -/
noncomputable def cosY (n : ℤ) (a : ℝ) : YS :=
  ofPer (fun x => cos (2 * n * x + a)) (by fun_prop) (fun x => cos_per n a x)

@[simp] lemma cosY_coe (n : ℤ) (a x : ℝ) : cosY n a (x : Circ) = cos (2 * n * x + a) := rfl

lemma fourier_pi (n : ℤ) (x : ℝ) :
    (AddCircle.fourier n : CS) (x : Circ) = Complex.exp ((2 * n * x : ℝ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast; field_simp

lemma ofReal_cosY (n : ℤ) (a : ℝ) : postL Complex.ofRealCLM (cosY n a) =
    (Complex.exp (a * Complex.I) / 2) • (AddCircle.fourier n : CS) +
      (Complex.exp (-(a * Complex.I)) / 2) • (AddCircle.fourier (-n) : CS) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change ((cos (2 * n * x + a) : ℝ) : ℂ) = _ * (AddCircle.fourier n : CS) (x : Circ) +
    _ * (AddCircle.fourier (-n) : CS) (x : Circ)
  rw [fourier_pi, fourier_pi, Complex.ofReal_cos, Complex.cos, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, ← add_div]
  congr 3 <;> · push_cast; ring_nf

lemma IsMult.mulR_cosY {l : ℤ → ℂ} {A : ℝ} (h : IsMult l A) (n : ℤ) (a x : ℝ)
    (hl : l (-n) = (starRingEnd ℂ) (l n)) : h.mulR (cosY n a) (x : Circ) =
      (l n * Complex.exp ((2 * n * x + a : ℝ) * Complex.I)).re := by
  change (h.mulC (postL Complex.ofRealCLM (cosY n a)) (x : Circ)).re = _
  rw [ofReal_cosY, map_add, map_smul, map_smul, h.mulC_fourier, h.mulC_fourier, hl]
  change (_ * (_ * (AddCircle.fourier n : CS) (x : Circ)) + _ * (_ * (AddCircle.fourier (-n) : CS) (x : Circ))).re = _
  have e : Complex.exp ((2 * n * x + a : ℝ) * Complex.I) =
      Complex.exp (a * Complex.I) * (AddCircle.fourier n : CS) (x : Circ) := by
    rw [fourier_pi, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-(a * Complex.I)) = (starRingEnd ℂ) (Complex.exp (a * Complex.I)) := by
    rw [← Complex.exp_conj]; simp
  rw [e, e2, AddCircle.fourier_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- Continuous real-linear maps are determined by the cosine modes. -/
theorem ext_cosY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : YS →L[ℝ] E}
    (h : ∀ n a, f (cosY n a) = g (cosY n a)) : f = g := by
  let S : Submodule ℂ CS :=
    { carrier := {F | ∀ c : ℂ, f (postL Complex.reCLM (c • F)) = g (postL Complex.reCLM (c • F))}
      add_mem' := fun {a b} ha hb c => by rw [smul_add, map_add, map_add, map_add, ha c, hb c]
      zero_mem' := fun c => by simp
      smul_mem' := fun d F hF c => by rw [smul_smul]; exact hF _ }
  have hc : IsClosed (S : Set CS) := by
    have : (S : Set CS) = ⋂ c : ℂ, {F | f (postL Complex.reCLM (c • F)) =
        g (postL Complex.reCLM (c • F))} := by ext F; simp [S]
    rw [this]
    exact isClosed_iInter fun c => isClosed_eq
      (f.continuous.comp ((postL _).continuous.comp (continuous_const_smul c)))
      (g.continuous.comp ((postL _).continuous.comp (continuous_const_smul c)))
  have hS : Submodule.span ℂ (range (AddCircle.fourier (T := π))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩ c
    have e : postL Complex.reCLM (c • (AddCircle.fourier n : CS)) = ‖c‖ • cosY n c.arg := by
      ext x
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      change (c * (AddCircle.fourier n : CS) (x : Circ)).re = ‖c‖ * cos (2 * n * x + c.arg)
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
      rw [fourier_pi, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, add_comm]
    rw [e, map_smul, map_smul, h]
  have ht : (⊤ : Submodule ℂ CS) ≤ S := by
    rw [← AddCircle.span_fourier_closure_eq_top (T := π)]
    exact Submodule.topologicalClosure_minimal _ hS hc
  ext1 G
  have := ht (Submodule.mem_top (x := postL Complex.ofRealCLM G)) 1
  have e : postL Complex.reCLM ((1:ℂ) • postL Complex.ofRealCLM G) = G := by ext x; simp
  rwa [e] at this

end FixedWidths
