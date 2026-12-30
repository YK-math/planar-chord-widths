module
public import FixedWidths.NoiseCore
public import FixedWidths.WidthError

/-!
# Interpolation of the even part, with an error in the chord measure
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet
open Pair (cI cI_pos)

namespace NPair
variable {p e Q R E : ℝ} {h0 h1 X : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : NPair p e Q R E h0 h1 X Λ φ ν)
  {M : ℝ} (Z : Y.Size M) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)

include Y in
lemma Qp : 0 < Q := by linarith [Y.hQ]
include Y in
lemma p2 : 2 ≤ p := by linarith [Y.hQ7, Y.hp]
include Z in
lemma Size.M0 : 0 ≤ M := (abs_nonneg _).trans (Z.gM 0 0)

include hφ in
lemma fN_eq (N : ℕ) (y : ℝ) : (Y.fN N).f0 y =
    ∑ l ∈ range (nn N), cc N l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  have hf := Y.cf'
  show ∫ t in (0:ℝ)..2 * π, Y.f t * (φ N).f0 (y - t) = _
  have e : ∀ t, Y.f t * (φ N).f0 (y - t) = ∑ l ∈ range (nn N), cc N l * (Y.f t * cos (l * (t - y))) := fun t => by
    rw [hφ, trig_f0, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [show (l:ℝ) * (y - t - 0) = -(l * (t - y)) by ring, cos_neg]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]

/-- Testing against a trigonometric polynomial. -/
lemma test_trig (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : ∫ θ in (0:ℝ)..2 * π, Y.f θ * DF p (const 1) (trig a n y) θ =
    Zk p / (2 * p + 2) * ∑ l ∈ range n, Phi (Q ^ 2) l * a l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  have hf := Y.cf'
  have e : ∀ t, Y.f t * DF p (const 1) (trig a n y) t = Zk p / (2 * p + 2) *
      ∑ l ∈ range n, Phi (Q ^ 2) l * a l * (Y.f t * cos (l * (t - y))) := fun t => by
    rw [DF_trig Y.p2, Y.hp, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul]

/-- The coefficient integrals under a half turn. -/
lemma coef_pi (l : ℕ) (y : ℝ) : ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - (y + π))) =
    (-1) ^ l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  have e : ∀ t, Y.f t * cos (l * (t - (y + π))) = (-1) ^ l * (Y.f t * cos (l * (t - y))) := fun t => by
    have := cos_nat_add_pi l (t - (y + π))
    rw [show t - (y + π) + π = t - y by ring] at this
    rw [this]
    rcases neg_one_pow_eq_or ℝ l with h | h <;> rw [h] <;> ring
  simp only [e, intervalIntegral.integral_const_mul]

include hφ in
lemma fN_G (N : ℕ) (y : ℝ) : (Y.fN N).G y =
    ∑ l ∈ range (nn N), (1 + (-1) ^ l) * cc N l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) := by
  rw [G, Y.fN_eq hφ, Y.fN_eq hφ, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [Y.coef_pi]; ring

variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : IsResonant j (Q ^ 2))

include Z hφ hj hj2 hr in
/-- The even part minus its resonant component is small. -/
lemma Size.res (N : ℕ) (y : ℝ) : |(Y.fN N).G y - (if j < nn N then 2 * cc N j else 0) *
    ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - y))| ≤ cI / 3 * ((j:ℝ) ^ 3 * e) * M + cN * E := by
  have hQ := Y.Qp
  have hp := Y.p2
  have hZ := Zk_pos hp
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have k := Y.k N
  rw [hφ] at k
  have h1 := Z.linear Y (trig (aE (Q ^ 2) j (nn N) (cc N)) (nn N) y)
  have hs := Y.sup _ (trig (aE (Q ^ 2) j (nn N) (cc N)) (nn N) y).c0 (trig (aE (Q ^ 2) j (nn N) (cc N)) (nn N) y).per cN
    fun t => sup_even k hj hj2 hr Y.hQ7 hQ rfl y t
  have h2 := NY_even k hj hj2 hr Y.hQ7 hQ rfl y
  have h3 := pow_le_Zk hp Y.hQ Y.hp
  have hm : 0 < 2 * p + 2 := by linarith
  have hM := Z.M0
  have he := Y.e0.le
  have cp := cE_pos
  have cnp := cN_pos
  have hny := NY_nonneg (Q := Q) (trig (aE (Q ^ 2) j (nn N) (cc N)) (nn N) y) hQ
  have hq2 : Q ^ 2 ≤ 2 * (j:ℝ) ^ 2 := by linarith [resonant_le hj hr]
  rw [Y.test_trig] at h1
  have e1 : ∑ l ∈ range (nn N), Phi (Q ^ 2) l * aE (Q ^ 2) j (nn N) (cc N) l *
        ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) =
      (Y.fN N).G y - (if j < nn N then 2 * cc N j else 0) * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - y)) := by
    have e2 : (if j < nn N then 2 * cc N j else 0) * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - y)) =
        ∑ l ∈ range (nn N), (if l = j then 2 * cc N l * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y)) else 0) := by
      rw [sum_ite_eq']
      simp only [Finset.mem_range]; split_ifs <;> ring
    rw [e2, Y.fN_G hφ, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rcases Nat.even_or_odd l with ho | ho
    · rcases eq_or_ne l j with h | h
      · subst h; simp [aE, ho.neg_one_pow]; ring
      · have hP := Phi_ne_zero hj ho h hr
        simp only [aE, hl', ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
        field_simp; ring
    · have hne : l ≠ j := by rintro rfl; exact (Nat.not_even_iff_odd.2 ho) hj
      simp [aE, ho.neg_one_pow, hne, Nat.not_even_iff_odd.2 ho]
  rw [e1, abs_mul, abs_of_pos (by positivity)] at h1
  set A := |(Y.fN N).G y - (if j < nn N then 2 * cc N j else 0) * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - y))|
  have h1 := h1.trans (add_le_add_right hs _)
  have h4 : Zk p / (2 * p + 2) * A ≤ Zk p / (2 * p + 2) * (cI / 3 * ((j:ℝ) ^ 3 * e) * M + cN * E) := by
    calc _ ≤ cE * (e * Q ^ 2) * (2 * Zk p) * M * (cN / j) + Zk p / (2 * p + 2) * (E * cN) := h1.trans (by gcongr)
      _ = Zk p / (2 * p + 2) * (2 * cE * cN * e * M / j * (Q ^ 2 * (2 * p + 2)) + E * cN) := by field_simp
      _ ≤ Zk p / (2 * p + 2) * (2 * cE * cN * e * M / j * ((2 * (j:ℝ) ^ 2) * (2 * (j:ℝ) ^ 2)) + E * cN) := by
          have : 2 * p + 2 ≤ 2 * (j:ℝ) ^ 2 := by linarith [Y.hp]
          gcongr
      _ = _ := by unfold cI; field_simp; ring
  exact le_of_mul_le_mul_left h4 (by positivity)

include Z hφ hj hj2 hr in
lemma Size.interpN (N : ℕ) (x D : ℝ) : |(Y.fN N).G (x + D) - cos (j * D) * (Y.fN N).G x -
    sin (j * D) * (Y.fN N).G (x + π / (2 * j))| ≤ cI * ((j:ℝ) ^ 3 * e) * M + 3 * cN * E := by
  have hf := Y.cf'
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have a1 := abs_le.1 (Z.res Y hφ hj hj2 hr N (x + D))
  have a2 := Z.res Y hφ hj hj2 hr N x
  have a3 := Z.res Y hφ hj hj2 hr N (x + π / (2 * j))
  set s := (if j < nn N then 2 * cc N j else 0)
  set B := cI / 3 * ((j:ℝ) ^ 3 * e) * M + cN * E with hB
  have key : ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - (x + D))) =
      cos (j * D) * (∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - x))) +
        sin (j * D) * ∫ t in (0:ℝ)..2 * π, Y.f t * cos (j * (t - (x + π / (2 * j)))) := by
    have c1 : Continuous fun t => cos (j * D) * (Y.f t * cos (j * (t - x))) := by fun_prop
    have c2 : Continuous fun t => sin (j * D) * (Y.f t * cos (j * (t - (x + π / (2 * j))))) := by fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have e1 : (j:ℝ) * (t - (x + π / (2 * j))) = j * (t - x) - π / 2 := by field_simp; ring
    have e2 : (j:ℝ) * (t - (x + D)) = j * (t - x) - j * D := by ring
    simp only [e1, e2]
    rw [cos_sub_pi_div_two, cos_sub]; ring
  have b2 := abs_le.1 ((abs_mul (cos (j * D)) _).le.trans (mul_le_mul (abs_cos_le_one (j * D)) a2 (abs_nonneg _) zero_le_one))
  have b3 := abs_le.1 ((abs_mul (sin (j * D)) _).le.trans (mul_le_mul (abs_sin_le_one (j * D)) a3 (abs_nonneg _) zero_le_one))
  rw [key] at a1
  have e3 : cI * ((j:ℝ) ^ 3 * e) * M + 3 * cN * E = 3 * B := by rw [hB]; ring
  rw [e3, abs_le]
  constructor <;> linarith [a1.1, a1.2, b2.1, b2.2, b3.1, b3.2]

/-- The even part of the difference. -/
noncomputable def Gf (y : ℝ) : ℝ := Y.f y + Y.f (y + π)

lemma tendsto_fN (y : ℝ) : Tendsto (fun N => (Y.fN N).f0 y) atTop (𝓝 (Y.f y)) := by
  have hR := Y.g0.R0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N => 2 * (R + R) * ν N) (fun _ => norm_nonneg _) (fun N => ?_) (by simpa using Y.νl.const_mul (2 * (R + R)))
  refine (Y.k N).conv_near Y.cf' Y.fper y (Y.ν0 N) (by linarith) fun a b => ?_
  have h1 := abs_le.1 (Y.g1.lip a b)
  have h2 := abs_le.1 (Y.g0.lip a b)
  unfold f
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

include Z hφ hj hj2 hr in
lemma Size.interp (x D : ℝ) : |Y.Gf (x + D) - cos (j * D) * Y.Gf x -
    sin (j * D) * Y.Gf (x + π / (2 * j))| ≤ cI * ((j:ℝ) ^ 3 * e) * M + 3 * cN * E := by
  have h : ∀ y, Tendsto (fun N => (Y.fN N).G y) atTop (𝓝 (Y.Gf y)) := fun y =>
    (Y.tendsto_fN y).add (Y.tendsto_fN (y + π))
  exact le_of_tendsto ((((h (x + D)).sub ((h x).const_mul _)).sub ((h (x + π / (2 * j))).const_mul _)).abs)
    (Eventually.of_forall fun N => Z.interpN Y hφ hj hj2 hr N x D)

lemma Size.mono (Z : Y.Size M) {M' : ℝ} (h : M ≤ M') : Y.Size M' where
  gM N t := (Z.gM N t).trans h
  g1M N t := (Z.g1M N t).trans (by have := Y.Qp; gcongr)
  rM N t := (Z.rM N t).trans (by have := (Y.mass N).nn t; gcongr)

include Z hφ hj hj2 hr in
/-- If the even part is small in two directions it is small everywhere, up to the error term. -/
theorem Size.even_small_err {x0 x1 w : ℝ} (z0 : |Y.Gf x0| ≤ w) (z1 : |Y.Gf x1| ≤ w) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (j:ℝ) ^ 3 * e ≤ ε * |sin (j * (x1 - x0))|) (y : ℝ) :
    |Y.Gf y| ≤ 2 * cI * ε * M + 3 * (w + 3 * cN * E) / |sin (j * (x1 - x0))| := by
  have hM := Z.M0
  have hc := cI_pos
  have hw : 0 ≤ w := (abs_nonneg _).trans z0
  have hcn : 0 ≤ 3 * cN * E := by have := cN_pos; have := Y.E0; positivity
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
  have h3 : |Y.Gf (x0 + π / (2 * j))| ≤ cI * ε * M + (2 * w + 3 * cN * E) / s := by
    have h4 : s * |Y.Gf (x0 + π / (2 * j))| ≤ cI * ((j:ℝ) ^ 3 * e) * M + (2 * w + 3 * cN * E) := by
      rw [hs, ← abs_mul]
      have a := abs_le.1 h1; have b := abs_le.1 z1; have c := abs_le.1 (hc0 (j * (x1 - x0)))
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    refine le_of_mul_le_mul_left (h4.trans ?_) hs0
    calc _ ≤ cI * (ε * s) * M + (2 * w + 3 * cN * E) := by gcongr
      _ = _ := by field_simp
  have h4 : cI * ((j:ℝ) ^ 3 * e) * M ≤ cI * ε * M := by
    have : ε * s ≤ ε := mul_le_of_le_one_right hε s1
    have := h.trans this
    gcongr
  have h5 := (abs_mul (sin (j * (y - x0))) _).le.trans (mul_le_mul (abs_sin_le_one (j * (y - x0))) h3 (abs_nonneg _) zero_le_one)
  have h6 : w ≤ w / s := by rw [le_div_iff₀ hs0]; exact mul_le_of_le_one_right hw s1
  have h7 : 3 * cN * E ≤ 3 * cN * E / s := by rw [le_div_iff₀ hs0]; exact mul_le_of_le_one_right hcn s1
  have h8 : 0 ≤ 3 * cN * E / s := by positivity
  have e3 : 3 * (w + 3 * cN * E) / s = w / s + (2 * w + 3 * cN * E) / s + 2 * (3 * cN * E / s) := by ring
  have a := abs_le.1 (h2.trans (add_le_add_left h4 _)); have b := abs_le.1 h5; have c := abs_le.1 (hc0 (j * (y - x0)))
  rw [e3, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end NPair
end FixedWidths
