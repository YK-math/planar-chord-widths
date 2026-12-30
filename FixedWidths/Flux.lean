module

public import FixedWidths.Calculus
public import FixedWidths.Kernel

@[expose] public section

/-!
# The pointwise integrand of the linearised curvature-potential product

A normal perturbation `h = 1 + u / j²` of the disc is recorded by its scaled jet
`(u, u'/j, u''/j²)` at `x` and at `x + s`. Here `beta`, `beta'`, `rhoA`, `rhoT` are the
perturbations of the support distance, of its `s`-derivative and of the two radii of curvature;
`gI` is the integrand of the derivative of `ρ · V`, `dgI` its derivative at the disc.
-/

open Real

namespace FixedWidths

/-- A scaled two-jet. -/
abbrev VecJet := ℝ × ℝ × ℝ

/-- A pair of scaled two-jets. -/
abbrev Jet2 := VecJet × VecJet

/-- The scaled parameters: `j` large and `r = (q-3)/2` comparable to `j²`. -/
structure Reg (j r : ℝ) : Prop where
  hj : 2 ≤ j
  lo : j ^ 2 / 2 ≤ r
  hi : r ≤ j ^ 2

namespace Reg
variable {j r : ℝ} (H : Reg j r)
include H
lemma j0 : 0 < j := by linarith [H.hj]
lemma j1 : 1 ≤ j := by linarith [H.hj]
lemma r2 : 2 ≤ r := by nlinarith [H.hj, H.lo]
lemma r0 : 0 < r := by linarith [H.r2]
end Reg

section defs
variable (j : ℝ) (s : ℝ)

/-- The first coordinates. -/
noncomputable def cA (i : Fin 3) : Jet2 →L[ℝ] ℝ :=
  match i with
  | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ VecJet VecJet)
  | 1 => ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ VecJet VecJet)
  | 2 => ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ VecJet VecJet)

/-- The second coordinates. -/
noncomputable def cB (i : Fin 3) : Jet2 →L[ℝ] ℝ :=
  match i with
  | 0 => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ VecJet VecJet)
  | 1 => ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ VecJet VecJet)
  | 2 => ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.snd ℝ VecJet VecJet)

/-- Perturbation of the support distance. -/
noncomputable def beta : Jet2 →L[ℝ] ℝ :=
  (1 / j ^ 2) • cB 0 + (cos s / j ^ 2) • cA 0 + (j * sin s / j ^ 2) • cA 1

/-- Its derivative in `s`. -/
noncomputable def beta' : Jet2 →L[ℝ] ℝ :=
  (j / j ^ 2) • cB 1 + (-sin s / j ^ 2) • cA 0 + (j * cos s / j ^ 2) • cA 1

/-- Perturbation of the radius of curvature at `x + s`. -/
noncomputable def rhoA : Jet2 →L[ℝ] ℝ := (1 / j ^ 2) • cB 0 + (1:ℝ) • cB 2

/-- Perturbation of the radius of curvature at `x`. -/
noncomputable def rhoT : Jet2 →L[ℝ] ℝ := (1 / j ^ 2) • cA 0 + (1:ℝ) • cA 2

end defs

section apply
variable (j s : ℝ) (p : Jet2)

lemma beta_apply : beta j s p =
    1 / j ^ 2 * p.2.1 + cos s / j ^ 2 * p.1.1 + j * sin s / j ^ 2 * p.1.2.1 := rfl
lemma beta'_apply : beta' j s p =
    j / j ^ 2 * p.2.2.1 + -sin s / j ^ 2 * p.1.1 + j * cos s / j ^ 2 * p.1.2.1 := rfl
lemma rhoA_apply : rhoA j p = 1 / j ^ 2 * p.2.1 + 1 * p.2.2.2 := rfl
lemma rhoT_apply : rhoT j p = 1 / j ^ 2 * p.1.1 + 1 * p.1.2.2 := rfl

lemma norm_cA (i : Fin 3) : ‖cA i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul]
  fin_cases i
  · exact (norm_fst_le p.1).trans (norm_fst_le p)
  · exact ((norm_fst_le p.1.2).trans (norm_snd_le p.1)).trans (norm_fst_le p)
  · exact ((norm_snd_le p.1.2).trans (norm_snd_le p.1)).trans (norm_fst_le p)

lemma norm_cB (i : Fin 3) : ‖cB i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul]
  fin_cases i
  · exact (norm_fst_le p.2).trans (norm_snd_le p)
  · exact ((norm_fst_le p.2.2).trans (norm_snd_le p.2)).trans (norm_snd_le p)
  · exact ((norm_snd_le p.2.2).trans (norm_snd_le p.2)).trans (norm_snd_le p)

lemma norm_smul_le_of {l : Jet2 →L[ℝ] ℝ} (hl : ‖l‖ ≤ 1) {c C : ℝ} (hc : |c| ≤ C) :
    ‖c • l‖ ≤ C := by
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ C * 1 := mul_le_mul hc hl (norm_nonneg _) ((abs_nonneg _).trans hc)
    _ = C := mul_one C

end apply

variable {j r : ℝ}

lemma norm_beta (hj : 1 ≤ j) (s : ℝ) : ‖beta j s‖ ≤ (2 + j * |s|) / j ^ 2 := by
  have h0 : 0 < j := by linarith
  have a1 : |1 / j ^ 2| ≤ 1 / j ^ 2 := (abs_of_nonneg (by positivity)).le
  have a2 : |cos s / j ^ 2| ≤ 1 / j ^ 2 := by
    rw [abs_div, abs_of_pos (show 0 < j ^ 2 by positivity)]; gcongr; exact abs_cos_le_one s
  have a3 : |j * sin s / j ^ 2| ≤ j * |s| / j ^ 2 := by
    rw [abs_div, abs_of_pos (show 0 < j ^ 2 by positivity), abs_mul, abs_of_pos h0]
    have : |sin s| ≤ |s| := abs_sin_le_abs
    gcongr ?_ / _
    exact mul_le_mul_of_nonneg_left this h0.le
  calc _ ≤ 1 / j ^ 2 + 1 / j ^ 2 + j * |s| / j ^ 2 :=
        norm_add₃_le.trans (add_le_add (add_le_add (norm_smul_le_of (norm_cB 0) a1)
          (norm_smul_le_of (norm_cA 0) a2)) (norm_smul_le_of (norm_cA 1) a3))
    _ = _ := by ring

lemma norm_beta' (hj : 1 ≤ j) (s : ℝ) : ‖beta' j s‖ ≤ 3 / j := by
  have h0 : 0 < j := by linarith
  have e : j / j ^ 2 = 1 / j := by field_simp
  have hj2 : 1 / j ^ 2 ≤ 1 / j := by
    apply one_div_le_one_div_of_le h0; nlinarith
  have a1 : |j / j ^ 2| ≤ 1 / j := by rw [e, abs_of_nonneg (by positivity)]
  have a2 : |-sin s / j ^ 2| ≤ 1 / j := by
    rw [abs_div, abs_neg, abs_of_pos (show 0 < j ^ 2 by positivity)]
    refine le_trans ?_ hj2; gcongr; exact abs_sin_le_one s
  have a3 : |j * cos s / j ^ 2| ≤ 1 / j := by
    rw [abs_div, abs_of_pos (show 0 < j ^ 2 by positivity), abs_mul, abs_of_pos h0, ← e]
    gcongr; exact mul_le_of_le_one_right h0.le (abs_cos_le_one s)
  calc _ ≤ 1 / j + 1 / j + 1 / j :=
        norm_add₃_le.trans (add_le_add (add_le_add (norm_smul_le_of (norm_cB 1) a1)
          (norm_smul_le_of (norm_cA 0) a2)) (norm_smul_le_of (norm_cA 1) a3))
    _ = _ := by ring

lemma norm_rhoA (hj : 1 ≤ j) : ‖rhoA j‖ ≤ 2 := by
  have h0 : 0 < j := by linarith
  have a1 : |1 / j ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  calc _ ≤ (1:ℝ) + 1 := (norm_add_le _ _).trans
        (add_le_add (norm_smul_le_of (norm_cB 0) a1) (norm_smul_le_of (norm_cB 2) (by simp)))
    _ = 2 := by norm_num

lemma norm_rhoT (hj : 1 ≤ j) : ‖rhoT j‖ ≤ 2 := by
  have h0 : 0 < j := by linarith
  have a1 : |1 / j ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith
  calc _ ≤ (1:ℝ) + 1 := (norm_add_le _ _).trans
        (add_le_add (norm_smul_le_of (norm_cA 0) a1) (norm_smul_le_of (norm_cA 2) (by simp)))
    _ = 2 := by norm_num

/-- Support distance. -/
noncomputable def bI (j s : ℝ) (p : Jet2) : ℝ := (1 + cos s) + beta j s p
/-- Its derivative. -/
noncomputable def bI' (j s : ℝ) (p : Jet2) : ℝ := -sin s + beta' j s p
/-- Squared chord length. -/
noncomputable def nI (j s : ℝ) (p : Jet2) : ℝ := bI j s p ^ 2 + bI' j s p ^ 2
/-- The derivative of the squared chord length. -/
noncomputable def nI' (j s : ℝ) (p : Jet2) : Jet2 →L[ℝ] ℝ :=
  (2 * bI j s p) • beta j s + (2 * bI' j s p) • beta' j s

lemma nI_nonneg (j s : ℝ) (p : Jet2) : 0 ≤ nI j s p := by unfold nI; positivity

lemma nI_zero (j s : ℝ) : nI j s 0 = 2 + 2 * cos s := by
  simp only [nI, bI, bI', map_zero, add_zero]
  linear_combination sin_sq_add_cos_sq s

lemma hasFDerivAt_nI (j s : ℝ) (p : Jet2) : HasFDerivAt (nI j s) (nI' j s p) p := by
  have a : HasFDerivAt (bI j s) (beta j s) p := (beta j s).hasFDerivAt.const_add _
  have b : HasFDerivAt (bI' j s) (beta' j s) p := (beta' j s).hasFDerivAt.const_add _
  refine ((a.pow 2).add (b.pow 2)).congr_fderiv ?_
  simp [nI']

section bounds
variable (H : Reg j r) {s : ℝ} (hs : |s| ≤ π)
include H

lemma beta_small : (2 + j * |s|) / j ^ 2 ≤ 2 + j * |s| := by
  have := H.j0
  exact div_le_self (by positivity) (by nlinarith [H.hj])

include hs

lemma abs_bI_le {p : Jet2} (hp : ‖p‖ ≤ 1) : |bI j s p| ≤ 5 := by
  have h0 := H.j0
  have a1 : |1 + cos s| ≤ 2 := by
    rw [abs_of_nonneg (one_add_cos_nonneg s)]; linarith [cos_le_one s]
  have a2 : |beta j s p| ≤ (2 + j * |s|) / j ^ 2 :=
    ((beta j s).le_opNorm p).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      (norm_beta H.j1 s))
  have a3 : (2 + j * |s|) / j ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : j * |s| ≤ j * 4 := by gcongr; linarith [pi_lt_four]
    nlinarith [H.hj]
  exact (abs_add_le _ _).trans (by linarith)

omit hs in
lemma abs_bI'_le {p : Jet2} (hp : ‖p‖ ≤ 1) : |bI' j s p| ≤ (3 + j * |s|) / j := by
  have h0 := H.j0
  have a2 : |beta' j s p| ≤ 3 / j :=
    ((beta' j s).le_opNorm p).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      (norm_beta' H.j1 s))
  have a1 : |-sin s| ≤ |s| := by rw [abs_neg]; exact abs_sin_le_abs
  refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  field_simp; ring

lemma norm_nI'_le {p : Jet2} (hp : ‖p‖ ≤ 1) : ‖nI' j s p‖ ≤ 38 * (1 + j * |s|) / j ^ 2 := by
  have h0 := H.j0
  have hz : 0 ≤ j * |s| := by positivity
  calc _ ≤ 2 * 5 * ((2 + j * |s|) / j ^ 2) + 2 * ((3 + j * |s|) / j) * (3 / j) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        have b1 := abs_bI_le H hs hp
        have b2 := abs_bI'_le H (s := s) hp
        have b3 := norm_beta H.j1 s
        have b4 := norm_beta' H.j1 s
        gcongr
    _ = (38 + 16 * (j * |s|)) / j ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

lemma nI_le_major {p : Jet2} (hp : ‖p‖ ≤ 1) : nI j s p ≤ major j s := by
  have h := Bd.mvt (R := 1) (hasFDerivAt_nI j s) (fun p hp => norm_nI'_le H hs hp) hp
    (show ‖(0 : Jet2)‖ ≤ 1 by simp)
  rw [sub_zero, nI_zero] at h
  have h0 := H.j0
  have h2 : 38 * (1 + j * |s|) / j ^ 2 * ‖p‖ ≤ 38 * (1 + j * |s|) / j ^ 2 :=
    mul_le_of_le_one_right (by positivity) hp
  have h3 := cos_major hs
  have := le_abs_self (nI j s p - (2 + 2 * cos s))
  unfold major; linarith

/-- The unit in which derivatives are measured. -/
lemma bd_pow : Bd (fun p => nI j s p ^ r) (fun p => (r * nI j s p ^ (r - 1)) • nI' j s p)
    (major j s ^ r) (2 * (19 * (1 + j * |s|))) := by
  have h0 := H.j0
  have hM := two_le_major h0 hs
  have hz : 0 ≤ j * |s| := by positivity
  have hu : 2 / j ^ 2 ≤ major j s / r := by
    rw [div_le_div_iff₀ (by positivity) H.r0]; nlinarith [H.hi, H.r0]
  refine Bd.rpow H.r2 (by linarith) (by positivity) (hasFDerivAt_nI j s) (nI_nonneg j s)
    (fun p hp => nI_le_major H hs hp) (fun p hp => (norm_nI'_le H hs hp).trans ?_)
    fun p p' _ _ => ?_
  · calc _ = 2 / j ^ 2 * (19 * (1 + j * |s|)) := by ring
      _ ≤ _ := by gcongr
  · have e : nI' j s p - nI' j s p' = (2 * beta j s (p - p')) • beta j s +
        (2 * beta' j s (p - p')) • beta' j s := by
      simp only [nI', bI, bI', map_sub]; module
    rw [e]
    calc _ ≤ 2 * ((2 + j * |s|) / j ^ 2 * ‖p - p'‖) * ((2 + j * |s|) / j ^ 2) +
          2 * (3 / j * ‖p - p'‖) * (3 / j) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
          have b3 := norm_beta H.j1 s
          have b4 := norm_beta' H.j1 s
          have b1 : |beta j s (p - p')| ≤ (2 + j * |s|) / j ^ 2 * ‖p - p'‖ :=
            ((beta j s).le_opNorm _).trans (by gcongr)
          have b2 : |beta' j s (p - p')| ≤ 3 / j * ‖p - p'‖ :=
            ((beta' j s).le_opNorm _).trans (by gcongr)
          gcongr
      _ = 2 / j ^ 2 * ((2 + j * |s|) * ((2 + j * |s|) / j ^ 2) + 9) * ‖p - p'‖ := by
          field_simp; ring
      _ ≤ 2 / j ^ 2 * (19 * (1 + j * |s|)) ^ 2 * ‖p - p'‖ := by
          have := beta_small H (s := s)
          gcongr
          calc _ ≤ (2 + j * |s|) * (2 + j * |s|) + 9 := by gcongr
            _ ≤ _ := by nlinarith
      _ ≤ _ := by gcongr

end bounds

/-- The integrand of the linearisation: `N^r R_α (ρ_θ(w) B + m R_θ B(w))`. -/
noncomputable def gI (j r s : ℝ) (p w : Jet2) : ℝ :=
  nI j s p ^ r * (1 + rhoA j p) *
    ((rhoT j w * (1 + cos s) + (2 * r + 2) * beta j s w) +
      (rhoT j w • beta j s + ((2 * r + 2) * beta j s w) • rhoT j) p)

/-- The derivative of `gI` in the first argument at `0`. -/
noncomputable def dgI (j r s : ℝ) (p w : Jet2) : ℝ :=
  (2 + 2 * cos s) ^ r * (rhoT j w * beta j s p + (2 * r + 2) * beta j s w * rhoT j p) +
    (rhoT j w * (1 + cos s) + (2 * r + 2) * beta j s w) * ((2 + 2 * cos s) ^ r * rhoA j p +
      r * (2 + 2 * cos s) ^ (r - 1) * (2 * (1 + cos s) * beta j s p - 2 * sin s * beta' j s p))

/-- The full derivative of `gI` in the first argument. -/
noncomputable def gI' (j r s : ℝ) (w p : Jet2) : Jet2 →L[ℝ] ℝ :=
  (nI j s p ^ r * (1 + rhoA j p)) • (rhoT j w • beta j s + ((2 * r + 2) * beta j s w) • rhoT j) +
    ((rhoT j w * (1 + cos s) + (2 * r + 2) * beta j s w) +
      (rhoT j w • beta j s + ((2 * r + 2) * beta j s w) • rhoT j) p) •
      (nI j s p ^ r • rhoA j + (1 + rhoA j p) • ((r * nI j s p ^ (r - 1)) • nI' j s p))

lemma gI'_zero (j r s : ℝ) (w p : Jet2) : gI' j r s w 0 p = dgI j r s p w := by
  simp only [gI', nI', nI_zero, bI, bI', dgI, map_zero, add_zero, mul_one,
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- Uniform bounds for `gI`. -/
theorem bd_gI (H : Reg j r) {s : ℝ} (hs : |s| ≤ π) (w : Jet2) :
    Bd (fun p => gI j r s p w) (gI' j r s w) (96 * (1 + j * |s|) * major j s ^ r * ‖w‖)
      (152 * (1 + j * |s|)) := by
  have h0 := H.j0
  have hz : 0 ≤ j * |s| := by positivity
  have hw := norm_nonneg w
  have hM := two_le_major h0 hs
  have hN : 0 ≤ major j s ^ r := rpow_nonneg (by linarith) _
  have b1 := bd_pow H hs
  have b2 : Bd (fun p => 1 + rhoA j p) (fun _ => rhoA j) 3 (2 * (19 * (1 + j * |s|))) :=
    Bd.affine 1 _ (by rw [abs_one]; linarith [norm_rhoA H.j1]) (by linarith)
  have t1 : |rhoT j w| ≤ 2 * ‖w‖ := ((rhoT j).le_opNorm w).trans (by gcongr; exact norm_rhoT H.j1)
  have t2 : |(2 * r + 2) * beta j s w| ≤ 4 * (2 + j * |s|) * ‖w‖ := by
    have hr := H.r0
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc _ ≤ (4 * j ^ 2) * ((2 + j * |s|) / j ^ 2 * ‖w‖) := by
          have : |beta j s w| ≤ (2 + j * |s|) / j ^ 2 * ‖w‖ :=
            ((beta j s).le_opNorm w).trans (by gcongr; exact norm_beta H.j1 s)
          have : 2 * r + 2 ≤ 4 * j ^ 2 := by nlinarith [H.hi, H.hj]
          gcongr
      _ = _ := by field_simp
  have b3 : Bd (fun p => (rhoT j w * (1 + cos s) + (2 * r + 2) * beta j s w) +
      (rhoT j w • beta j s + ((2 * r + 2) * beta j s w) • rhoT j) p)
      (fun _ => rhoT j w • beta j s + ((2 * r + 2) * beta j s w) • rhoT j)
      (32 * (1 + j * |s|) * ‖w‖) (2 * (2 * (19 * (1 + j * |s|)))) := by
    refine Bd.affine _ _ ?_ (by linarith)
    have c1 : |rhoT j w * (1 + cos s)| ≤ 2 * ‖w‖ * 2 := by
      rw [abs_mul, abs_of_nonneg (one_add_cos_nonneg s)]
      have := cos_le_one s
      have := one_add_cos_nonneg s
      gcongr; linarith
    have c2 : ‖rhoT j w • beta j s‖ ≤ 2 * ‖w‖ * (2 + j * |s|) := by
      rw [norm_smul]
      have := (norm_beta H.j1 s).trans (beta_small H)
      gcongr
      exact t1
    have c3 : ‖((2 * r + 2) * beta j s w) • rhoT j‖ ≤ 4 * (2 + j * |s|) * ‖w‖ * 2 := by
      rw [norm_smul]
      have := norm_rhoT H.j1
      gcongr
      exact t2
    calc _ ≤ (2 * ‖w‖ * 2 + 4 * (2 + j * |s|) * ‖w‖) +
          (2 * ‖w‖ * (2 + j * |s|) + 4 * (2 + j * |s|) * ‖w‖ * 2) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add c1 t2))
            ((norm_add_le _ _).trans (add_le_add c2 c3))
      _ ≤ _ := by nlinarith [mul_nonneg hz hw]
  have := (b1.mul b2 (by positivity)).mul b3 (by positivity)
  have e1 : major j s ^ r * 3 * (32 * (1 + j * |s|) * ‖w‖) =
      96 * (1 + j * |s|) * major j s ^ r * ‖w‖ := by ring
  have e2 : 2 * (2 * (2 * (19 * (1 + j * |s|)))) = 152 * (1 + j * |s|) := by ring
  rw [e1, e2] at this
  exact this

/-- The absolute constant in the pointwise bounds. -/
noncomputable def ptC : ℝ := 96 * 152 ^ 2

lemma abs_dgI_le (H : Reg j r) {s : ℝ} (hs : |s| ≤ π) (p w : Jet2) :
    |dgI j r s p w| ≤ ptC * ‖p‖ * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 3) := by
  have h0 := H.j0
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ r := rpow_nonneg (by linarith [two_le_major h0 hs]) _
  rw [← gI'_zero]
  calc _ ≤ 96 * (1 + j * |s|) * major j s ^ r * ‖w‖ * (152 * (1 + j * |s|)) * ‖p‖ :=
        ((gI' j r s w 0).le_opNorm p).trans
          (mul_le_mul_of_nonneg_right ((bd_gI H hs w).d1 0 (by simp)) (norm_nonneg _))
    _ = 96 * 152 * ‖p‖ * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 2) := by ring
    _ ≤ _ := by
        unfold ptC
        gcongr <;> linarith

lemma abs_gI_zero_le (H : Reg j r) {s : ℝ} (hs : |s| ≤ π) (p w : Jet2) (hp : ‖p‖ ≤ 1) :
    |gI j r s p w| ≤ ptC * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 3) := by
  have h0 := H.j0
  have hz : 0 ≤ j * |s| := by positivity
  have hN : 0 ≤ major j s ^ r := rpow_nonneg (by linarith [two_le_major h0 hs]) _
  calc _ ≤ 96 * (1 + j * |s|) * major j s ^ r * ‖w‖ := (bd_gI H hs w).val p hp
    _ = 96 * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 1) := by ring
    _ ≤ _ := by
        unfold ptC
        gcongr <;> linarith

lemma abs_taylor_le (H : Reg j r) {s : ℝ} (hs : |s| ≤ π) {R : ℝ} (hR : R ≤ 1) {p p' : Jet2}
    (hp : ‖p‖ ≤ R) (hp' : ‖p'‖ ≤ R) (w : Jet2) :
    |(gI j r s p w - gI j r s 0 w - dgI j r s p w) -
      (gI j r s p' w - gI j r s 0 w - dgI j r s p' w)| ≤
      ptC * R * ‖p - p'‖ * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 3) := by
  have := (bd_gI H hs w).taylor hR hp hp'
  rw [gI'_zero, gI'_zero] at this
  refine this.trans (le_of_eq ?_)
  unfold ptC; ring

end FixedWidths
