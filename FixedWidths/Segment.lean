module

public import FixedWidths.Variation

@[expose] public section

/-! # The exact difference of the curvature-potential product along a segment -/

open Real MeasureTheory Set

namespace FixedWidths

variable {j r : ℝ} (H : Reg j r)
include H

lemma integral_segment {v w : JS} (hv : IsJet j v) (hw : IsJet j w) (x t : ℝ) :
    ∫ s in -π..π, (gI j r s (pt v x s + t • pt w x s) (pt w x s) +
      (1 + rhoT j (pt v x s + t • pt w x s)) * eI' j r s (pt v x s + t • pt w x s) (pt w x s)) =
      ∫ s in -π..π, gI j r s (pt (v + t • w) x s) (pt w x s) := by
  have hvt := hv.add (hw.smul t)
  have cu := continuous_pt_right H (v + t • w) x
  have cw := continuous_pt_right H w x
  have e2 := integral_boundary H hvt hw x
  have a := intervalIntegral.integral_add (μ := volume) (a := -π) (b := π)
    ((continuous_gI continuous_id cu cw j H.r0.le).intervalIntegrable _ _)
    ((((continuous_const (y := (1:ℝ))).add ((rhoT j).continuous.comp cu)).mul
      (continuous_eI' H continuous_id cu cw)).intervalIntegrable _ _)
  exact a.trans ((congrArg _ e2).trans (add_zero _))

lemma intF (u : JS) (x : ℝ) :
    IntervalIntegrable (fun s => fI j r s (pt u x s)) volume (-π) π :=
  (continuous_fI H continuous_id (continuous_pt_right H u x)).intervalIntegrable _ _

omit H in
lemma swap_aux (F : ℝ × ℝ → ℝ) (hF : Continuous F) (a b : ℝ) :
    ∫ s in a..b, ∫ t in (-1:ℝ)..1, F (t, s) = ∫ t in (-1:ℝ)..1, ∫ s in a..b, F (t, s) :=
  integral_swap_of_continuous (f := fun s t => F (t, s))
    (hF.comp (continuous_snd.prodMk continuous_fst)) (by norm_num)

lemma swap_segment (v w : JS) (x : ℝ) :
    ∫ s in -π..π, ∫ t in (-1:ℝ)..1, (gI j r s (pt v x s + t • pt w x s) (pt w x s) +
      (1 + rhoT j (pt v x s + t • pt w x s)) * eI' j r s (pt v x s + t • pt w x s) (pt w x s)) =
    ∫ t in (-1:ℝ)..1, ∫ s in -π..π, (gI j r s (pt v x s + t • pt w x s) (pt w x s) +
      (1 + rhoT j (pt v x s + t • pt w x s)) *
        eI' j r s (pt v x s + t • pt w x s) (pt w x s)) :=
  swap_aux _ (continuous_segment H v w x) (-π) π

/-- The exact difference along a segment. -/
theorem opF_sub {v w : JS} (hv : IsJet j v) (hw : IsJet j w) (x : ℝ) :
    opF j r (v + w) x - opF j r (v - w) x =
      ∫ t in (-1:ℝ)..1, ∫ s in -π..π, gI j r s (pt (v + t • w) x s) (pt w x s) := by
  have e1 : opF j r (v + w) x - opF j r (v - w) x =
      ∫ s in -π..π, (fI j r s (pt (v + w) x s) - fI j r s (pt (v - w) x s)) :=
    (intervalIntegral.integral_sub (intF H _ _) (intF H _ _)).symm
  have e2 := swap_segment H v w x
  have e3 := intervalIntegral.integral_congr (μ := volume) (a := -1) (b := 1)
    fun t _ => integral_segment H hv hw x t
  refine e1.trans (Eq.trans ?_ (e2.trans e3))
  exact intervalIntegral.integral_congr fun s _ => fI_sub_eq H _ _ _ _
end FixedWidths
