module

public import FixedWidths.Operators
public import FixedWidths.Cone

@[expose] public section

/-!
# The curvature-potential product and its variation

`opF v x` is the product of the radius of curvature and the potential, up to a constant. For jet
fields the difference `opF (v + w) - opF (v - w)` is the integral of the linearised operator
along the segment.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace FixedWidths

/-- `v` is the scaled jet of its first component. -/
structure IsJet (j : ℝ) (v : JS) : Prop where
  d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v t).1) (j * (v t).2.1) t
  d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v t).2.1) (j * (v t).2.2) t

namespace IsJet
variable {j : ℝ} {v w : JS}

lemma add (hv : IsJet j v) (hw : IsJet j w) : IsJet j (v + w) where
  d1 t := ((hv.d1 t).add (hw.d1 t)).congr_deriv (by simp; ring)
  d2 t := ((hv.d2 t).add (hw.d2 t)).congr_deriv (by simp; ring)

lemma smul (c : ℝ) (hv : IsJet j v) : IsJet j (c • v) where
  d1 t := ((hv.d1 t).const_mul c).congr_deriv (by simp; ring)
  d2 t := ((hv.d2 t).const_mul c).congr_deriv (by simp; ring)

lemma neg (hv : IsJet j v) : IsJet j (-v) := by simpa using hv.smul (-1)

lemma sub (hv : IsJet j v) (hw : IsJet j w) : IsJet j (v - w) := by
  simpa [sub_eq_add_neg] using hv.add hw.neg

lemma zero : IsJet j 0 where
  d1 t := by simpa using hasDerivAt_const t (0:ℝ)
  d2 t := by simpa using hasDerivAt_const t (0:ℝ)

variable (hv : IsJet j v) (hj : 0 < j) (x s : ℝ)
include hv hj

lemma hasDerivAt_beta :
    HasDerivAt (fun s => beta j s (pt v x s)) (beta' j s (pt v x s)) s := by
  have a := (hv.d1 (x + s)).comp_const_add x s
  have := ((a.const_mul (1 / j ^ 2)).add
    (((hasDerivAt_cos s).div_const (j ^ 2)).mul_const (v x).1)).add
    ((((hasDerivAt_sin s).const_mul j).div_const (j ^ 2)).mul_const (v x).2.1)
  refine this.congr_deriv ?_
  simp only [beta'_apply, pt, AddCircle.coe_add]; ring

lemma hasDerivAt_beta' : HasDerivAt (fun s => beta' j s (pt v x s))
    (rhoA j (pt v x s) - beta j s (pt v x s)) s := by
  have a := (hv.d2 (x + s)).comp_const_add x s
  have := ((a.const_mul (j / j ^ 2)).add
    (((hasDerivAt_sin s).fun_neg.div_const (j ^ 2)).mul_const (v x).1)).add
    ((((hasDerivAt_cos s).const_mul j).div_const (j ^ 2)).mul_const (v x).2.1)
  refine this.congr_deriv ?_
  simp only [beta_apply, rhoA_apply, pt, AddCircle.coe_add]; field_simp; ring

end IsJet

/-- Fubini on a rectangle for a continuous integrand. -/
lemma integral_swap_of_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {a b c d : ℝ} (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hcd]
  refine intervalIntegral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d)))).mono_set
    (prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)

/-- The integrand of the curvature-potential product. -/
noncomputable def fI (j r s : ℝ) (p : Jet2) : ℝ :=
  nI j s p ^ r * bI j s p * (1 + rhoA j p) * (1 + rhoT j p)

/-- The curvature-potential product. -/
noncomputable def opF (j r : ℝ) (v : JS) (x : Circ) : ℝ := ∫ s in -π..π, fI j r s (pt v x s)

/-- The boundary term. -/
noncomputable def eI (j r s : ℝ) (p w : Jet2) : ℝ :=
  nI j s p ^ r * (bI j s p * beta' j s w - beta j s w * bI' j s p)

/-- The `s`-derivative of the boundary term. -/
noncomputable def eI' (j r s : ℝ) (p w : Jet2) : ℝ :=
  r * nI j s p ^ (r - 1) * (2 * bI' j s p * (1 + rhoA j p)) *
      (bI j s p * beta' j s w - beta j s w * bI' j s p) +
    nI j s p ^ r * (bI j s p * (rhoA j w - beta j s w) -
      beta j s w * ((1 + rhoA j p) - bI j s p))

section
variable {j r : ℝ} (H : Reg j r)
include H

lemma hasDerivAt_eI {v w : JS} (hv : IsJet j v) (hw : IsJet j w) (x s : ℝ) :
    HasDerivAt (fun s => eI j r s (pt v x s) (pt w x s)) (eI' j r s (pt v x s) (pt w x s)) s := by
  have b : HasDerivAt (fun s => bI j s (pt v x s)) (bI' j s (pt v x s)) s :=
    (((hasDerivAt_cos s).const_add 1).add (hv.hasDerivAt_beta H.j0 x s))
  have b' : HasDerivAt (fun s => bI' j s (pt v x s))
      ((1 + rhoA j (pt v x s)) - bI j s (pt v x s)) s :=
    ((hasDerivAt_sin s).fun_neg.add (hv.hasDerivAt_beta' H.j0 x s)).congr_deriv
      (by unfold bI; ring)
  have c := hw.hasDerivAt_beta H.j0 x s
  have c' := hw.hasDerivAt_beta' H.j0 x s
  have n : HasDerivAt (fun s => nI j s (pt v x s))
      (2 * bI' j s (pt v x s) * (1 + rhoA j (pt v x s))) s :=
    ((b.fun_pow 2).add (b'.fun_pow 2)).congr_deriv (by push_cast; ring)
  have n2 := n.rpow_const (p := r) (Or.inr (by linarith [H.r2]))
  refine (n2.fun_mul ((b.fun_mul c').fun_sub (c.fun_mul b'))).congr_deriv ?_
  unfold eI'; ring

lemma nI_rpow_split (s : ℝ) (p : Jet2) :
    nI j s p ^ r = nI j s p ^ (r - 1) * (bI j s p ^ 2 + bI' j s p ^ 2) := by
  have h := nI_nonneg j s p
  have := H.r2
  rcases h.eq_or_lt with h | h
  · rw [← h, zero_rpow (by linarith), zero_rpow (by linarith), zero_mul]
  · rw [show bI j s p ^ 2 + bI' j s p ^ 2 = nI j s p from rfl, ← rpow_add_one h.ne']; simp

/-- The derivative along a segment. -/
lemma hasDerivAt_fI (s : ℝ) (p w : Jet2) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fI j r s (p + t • w))
      (gI j r s (p + t • w) w + (1 + rhoT j (p + t • w)) * eI' j r s (p + t • w) w) t := by
  have l : ∀ L : Jet2 →L[ℝ] ℝ, HasDerivAt (fun t : ℝ => L (p + t • w)) (L w) t := fun L => by
    have := ((hasDerivAt_id t).smul_const w).const_add p
    exact (L.hasFDerivAt.comp_hasDerivAt t this).congr_deriv (by simp)
  have b : HasDerivAt (fun t => bI j s (p + t • w)) (beta j s w) t := (l _).const_add _
  have b' : HasDerivAt (fun t => bI' j s (p + t • w)) (beta' j s w) t := (l _).const_add _
  have n : HasDerivAt (fun t => nI j s (p + t • w)) (2 * bI j s (p + t • w) * beta j s w +
      2 * bI' j s (p + t • w) * beta' j s w) t :=
    ((b.fun_pow 2).add (b'.fun_pow 2)).congr_deriv (by push_cast; ring)
  have n2 := n.rpow_const (p := r) (Or.inr (by linarith [H.r2]))
  refine (((n2.fun_mul b).fun_mul ((l (rhoA j)).const_add 1)).fun_mul
    ((l (rhoT j)).const_add 1)).congr_deriv ?_
  have e := nI_rpow_split H s (p + t • w)
  simp only [gI, eI', add_apply, smul_apply, smul_eq_mul]
  have e2 : (rhoT j w * (1 + cos s) + (2 * r + 2) * beta j s w) + (rhoT j w * beta j s (p + t • w) +
      (2 * r + 2) * beta j s w * rhoT j (p + t • w)) = rhoT j w * bI j s (p + t • w) +
      (2 * r + 2) * beta j s w * (1 + rhoT j (p + t • w)) := by unfold bI; ring
  rw [e2, e]; ring

lemma eI_periodic (v w : JS) (x : Circ) :
    eI j r π (pt v x π) (pt w x π) = eI j r (-π) (pt v x (-π)) (pt w x (-π)) := by
  have h1 : ((π : ℝ) : Circ) = 0 := AddCircle.coe_period π
  have h2 : ((-π : ℝ) : Circ) = 0 := by rw [AddCircle.coe_neg, h1, neg_zero]
  simp only [pt, h1, h2, eI, nI, bI, bI', beta_apply, beta'_apply, sin_neg, cos_neg, sin_pi,
    neg_zero]

lemma continuous_fI {X : Type*} [TopologicalSpace X] {f : X → ℝ} {p : X → Jet2}
    (hf : Continuous f) (hp : Continuous p) : Continuous fun x => fI j r (f x) (p x) :=
  (((continuous_nI_rpow hf hp j H.r0.le).mul (continuous_bI hf hp j)).mul
    (continuous_const.add ((rhoA j).continuous.comp hp))).mul
    (continuous_const.add ((rhoT j).continuous.comp hp))

lemma continuous_eI' {X : Type*} [TopologicalSpace X] {f : X → ℝ} {p w : X → Jet2}
    (hf : Continuous f) (hp : Continuous p) (hw : Continuous w) :
    Continuous fun x => eI' j r (f x) (p x) (w x) := by
  have a := continuous_nI_rpow hf hp j H.r0.le
  have a' := continuous_nI_rpow hf hp j (r := r - 1) (by linarith [H.r2])
  have b := continuous_bI hf hp j
  have b' := continuous_bI' hf hp j
  have c := continuous_beta hf hw j
  have c' := continuous_beta' hf hw j
  have d : Continuous fun x => rhoA j (p x) := (rhoA j).continuous.comp hp
  have e : Continuous fun x => rhoA j (w x) := (rhoA j).continuous.comp hw
  unfold eI'
  fun_prop

lemma continuous_pt_right (u : JS) (x : Circ) : Continuous fun s : ℝ => pt u x s :=
  (continuous_pt u).comp (Continuous.prodMk_right x)

lemma continuous_segment (v w : JS) (x : Circ) :
    Continuous fun q : ℝ × ℝ => gI j r q.2 (pt v x q.2 + q.1 • pt w x q.2) (pt w x q.2) +
      (1 + rhoT j (pt v x q.2 + q.1 • pt w x q.2)) *
        eI' j r q.2 (pt v x q.2 + q.1 • pt w x q.2) (pt w x q.2) := by
  have cp : Continuous fun q : ℝ × ℝ => pt v x q.2 + q.1 • pt w x q.2 :=
    ((continuous_pt_right H v x).comp continuous_snd).add
      (continuous_fst.smul ((continuous_pt_right H w x).comp continuous_snd))
  have cw : Continuous fun q : ℝ × ℝ => pt w x q.2 :=
    (continuous_pt_right H w x).comp continuous_snd
  exact (continuous_gI continuous_snd cp cw j H.r0.le).add
    ((continuous_const.add ((rhoT j).continuous.comp cp)).mul
      (continuous_eI' H continuous_snd cp cw))

lemma fI_sub_eq (v w : JS) (x : Circ) (s : ℝ) :
    fI j r s (pt (v + w) x s) - fI j r s (pt (v - w) x s) =
      ∫ t in (-1:ℝ)..1, (gI j r s (pt v x s + t • pt w x s) (pt w x s) +
        (1 + rhoT j (pt v x s + t • pt w x s)) *
          eI' j r s (pt v x s + t • pt w x s) (pt w x s)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_fI H s (pt v x s) (pt w x s) t)
    (((continuous_segment H v w x).comp (Continuous.prodMk_left s)).intervalIntegrable _ _)]
  rw [pt_add, pt_sub, one_smul, neg_one_smul, ← sub_eq_add_neg]

lemma integral_boundary {u w : JS} (hu : IsJet j u) (hw : IsJet j w) (x : ℝ) :
    ∫ s in -π..π, (1 + rhoT j (pt u x s)) * eI' j r s (pt u x s) (pt w x s) = 0 := by
  have h : ∀ s, rhoT j (pt u x s) = rhoT j (pt u x 0) := fun s => by simp only [rhoT_apply, pt]
  simp only [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_eI H hu hw x s)
    ((continuous_eI' H continuous_id (continuous_pt_right H u x)
      (continuous_pt_right H w x)).intervalIntegrable _ _),
    eI_periodic H, sub_self, mul_zero]

end

end FixedWidths
