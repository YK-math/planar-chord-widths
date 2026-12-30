module
public import FixedWidths.Upper

/-!
# Equal chord measures and widths known up to an error

Two centred bodies close to a disc with the same chord measure at an even resonant exponent, whose
widths in two directions differ by at most `w`, have widths differing by at most
`C * w / |sin (j (θ₁ - θ₀))|` in every direction. The support functions, whose odd part is not seen by
widths, then differ by at most `C * j ^ 2 * w / |sin (j (θ₁ - θ₀))|`.
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths
open Jet

namespace Pair
variable {p e Q R : ℝ} {h0 h1 : ℝ → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ} (Y : Pair p e Q R h0 h1 φ ν)
  {M : ℝ} (Z : Y.Size M) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j (Q ^ 2))

lemma Size.mono (Z : Y.Size M) {M' : ℝ} (h : M ≤ M') : Y.Size M' where
  gM N t := (Z.gM N t).trans h
  g1M N t := (Z.g1M N t).trans (by have := Y.Qp; gcongr)
  rM N t := (Z.rM N t).trans (by have := (Y.mass N).nn t; gcongr)

include Z hφ hj hj2 hr in
/-- If the even part is small in two directions it is small everywhere, up to the error term. -/
theorem Size.even_small_err {x0 x1 w : ℝ} (z0 : |Y.Gf x0| ≤ w) (z1 : |Y.Gf x1| ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (j:ℝ) ^ 3 * e ≤ ε * |sin (j * (x1 - x0))|) (y : ℝ) :
    |Y.Gf y| ≤ 2 * cI * ε * M + 3 * w / |sin (j * (x1 - x0))| := by
  have hM := Z.M0
  have hc := cI_pos
  have hw : 0 ≤ w := (abs_nonneg _).trans z0
  set s := |sin (j * (x1 - x0))| with hs
  have s1 : s ≤ 1 := abs_sin_le_one _
  have s0 : 0 ≤ s := abs_nonneg _
  have h1 := Z.interp Y hφ hj hj2 hr x0 (x1 - x0)
  have h2 := Z.interp Y hφ hj hj2 hr x0 (y - x0)
  rw [show x0 + (x1 - x0) = x1 by ring] at h1
  rw [show x0 + (y - x0) = y by ring] at h2
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hs0 : 0 < s := by
    have : 0 < (j:ℝ) ^ 3 * e := by have := Y.e0; positivity
    by_contra hh
    have : s = 0 := le_antisymm (not_lt.1 hh) s0
    rw [this, mul_zero] at h; linarith
  have hc0 : ∀ x : ℝ, |cos x * Y.Gf x0| ≤ w := fun x => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans z0
  have h3 : |Y.Gf (x0 + π / (2 * j))| ≤ cI * ε * M + 2 * w / s := by
    have h4 : s * |Y.Gf (x0 + π / (2 * j))| ≤ cI * ((j:ℝ) ^ 3 * e) * M + 2 * w := by
      rw [hs, ← abs_mul]
      have a := abs_le.1 h1; have b := abs_le.1 z1; have c := abs_le.1 (hc0 (j * (x1 - x0)))
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    refine le_of_mul_le_mul_left (h4.trans ?_) hs0
    calc _ ≤ cI * (ε * s) * M + 2 * w := by gcongr
      _ = _ := by field_simp
  have h4 : cI * ((j:ℝ) ^ 3 * e) * M ≤ cI * ε * M := by
    have : ε * s ≤ ε := mul_le_of_le_one_right hε s1
    have := h.trans this
    gcongr
  have h5 := (abs_mul (sin (j * (y - x0))) _).le.trans (mul_le_mul (abs_sin_le_one (j * (y - x0))) h3 (abs_nonneg _) zero_le_one)
  have h6 : w ≤ w / s := by rw [le_div_iff₀ hs0]; exact mul_le_of_le_one_right hw s1
  have e3 : 3 * w / s = w / s + 2 * w / s := by ring
  have a := abs_le.1 (h2.trans h4); have b := abs_le.1 h5; have c := abs_le.1 (hc0 (j * (y - x0)))
  rw [abs_le, e3]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

variable {x0 x1 w : ℝ}
  (z0 : |Y.Gf x0| ≤ w) (z1 : |Y.Gf x1| ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
  (h : (j:ℝ) ^ 3 * e ≤ ε * |sin (j * (x1 - x0))|) (c1 : 2 * cI * ε ≤ 1 / 1000)
  (c2 : 37828 * cK * (√e * Q) ≤ 1 / 1000) (c3 : 2 * cE * cO * (e * Q ^ 3) ≤ 1 / 1000)

include Z hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- One step of the contraction, valid while the size dominates the error. -/
theorem Size.half_err (hM' : 1000 * (3 * w / |sin (j * (x1 - x0))|) ≤ M) : Y.Size (M / 2) := by
  have hM := Z.M0
  have hQ := Y.Qp
  have hg : ∀ N t, |(Y.fN N).G t| ≤ (2 * cI * ε + 1 / 1000) * M :=
    Y.G_of_Gf fun y => (Z.even_small_err Y hφ hj hj2 hr z0 z1 hε h y).trans (by linarith)
  have hk : kap e Q (2 * cI * ε + 1 / 1000) ≤ 4 / 1000 := by unfold kap; linarith
  refine ⟨fun N t => (hg N t).trans ?_, fun N t => (Z.G1_small Y hφ hg N t).trans ?_,
    fun N t => (Z.rho_small Y hφ hg N t).trans ?_⟩
  · nlinarith
  · have : 0 ≤ Q * M := by positivity
    nlinarith
  · have h1 : 0 ≤ (Y.U N).rho t := (Y.mass N).nn t
    have h2 : 0 ≤ Q ^ 2 * M := by positivity
    refine mul_le_mul_of_nonneg_right ?_ h1
    nlinarith

include hφ hj hj2 hr z0 z1 hε h c1 c2 c3 in
/-- The size of the difference is at most a constant multiple of the scaled width error. -/
theorem size_err (hw : 0 < w) : Y.Size (3000 * w / |sin (j * (x1 - x0))|) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hs0 : 0 < |sin (j * (x1 - x0))| := by
    have : 0 < (j:ℝ) ^ 3 * e := by have := Y.e0; positivity
    refine lt_of_le_of_ne (abs_nonneg _) fun hh => ?_
    rw [← hh, mul_zero] at h; linarith
  set A := 3000 * w / |sin (j * (x1 - x0))| with hA
  have hA' : 1000 * (3 * w / |sin (j * (x1 - x0))|) = A := by rw [hA]; ring
  have A0 : 0 < A := by positivity
  have hs : ∀ n : ℕ, Y.Size (max (40 / 2 ^ n) A) := fun n => by
    induction n with
    | zero => exact Y.size_init.mono Y (by simp)
    | succ n ih =>
      refine (ih.half_err Y hφ hj hj2 hr z0 z1 hε h c1 c2 c3 (by rw [hA']; exact le_max_right _ _)).mono Y ?_
      rw [div_le_iff₀ two_pos, max_le_iff]
      constructor
      · have := le_max_left (40 / 2 ^ (n + 1)) A
        have e1 : (40:ℝ) / 2 ^ n = 40 / 2 ^ (n + 1) * 2 := by rw [pow_succ]; field_simp
        rw [e1]; linarith
      · have := le_max_right (40 / 2 ^ (n + 1)) A
        linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (40 / A) one_lt_two
  have h1 : 40 / 2 ^ n ≤ A := by
    rw [div_lt_iff₀ A0] at hn
    rw [div_le_iff₀ (by positivity)]; linarith
  simpa [max_eq_right h1] using hs n

/-- The even part inherits the size. -/
lemma Size.Gf_le (Z : Y.Size M) (y : ℝ) : |Y.Gf y| ≤ M :=
  le_of_tendsto ((Y.tendsto_fN y).add (Y.tendsto_fN (y + π))).abs (Eventually.of_forall fun N => Z.gM N y)

/-- Up to a first harmonic, the difference is at most `Q ^ 2` times the size. -/
lemma Size.near_harmonic (Z : Y.Size M) (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (2 * π)) :
    |(Y.fN N).f0 t - ((Y.fN N).f0 0 * cos t + (Y.fN N).f1 0 * sin t)| ≤ 66 * (Q ^ 2 * M) := by
  have hQ := Y.Qp
  have hM := Z.M0
  have h1 := (Y.fN N).B_from 0 0 t
  rw [S_self, B_self] at h1
  simp only [mul_zero, zero_add, zero_mul] at h1
  have e1 : (Y.fN N).f0 t - ((Y.fN N).f0 0 * cos t + (Y.fN N).f1 0 * sin t) = (Y.fN N).B 0 t := by
    simp only [B, sub_zero]; ring
  rw [e1, h1]
  refine (abs_int_mono (b := fun s => Q ^ 2 * M * (Y.U N).rho s) ht.1 (by fun_prop) (by fun_prop) fun s _ => ?_).trans ?_
  · have := Z.rM N s
    rw [abs_mul]
    nlinarith [abs_nonneg ((Y.fN N).rho s), abs_sin_le_one (t - s), abs_nonneg (sin (t - s))]
  · rw [intervalIntegral.integral_const_mul]
    have := (Y.mass N).mass_le ht.1
    have h40 : 40 / Q ≤ 40 := div_le_self (by norm_num) Y.hQ
    have : 4 * (t - 0) + 40 / Q ≤ 66 := by have := ht.2; have := pi_lt_d2; linarith
    have h0 : 0 ≤ Q ^ 2 * M := by positivity
    nlinarith

end Pair
end FixedWidths
