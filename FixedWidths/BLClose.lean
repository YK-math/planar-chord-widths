module
public import FixedWidths.BLLow

/-!
# One step of the bootstrap
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet
namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {M B : ℝ} (Z : Y.Boot cc nn M B)
variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (Q ^ 2))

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

lemma II_add (hj0 : (j:ℝ) ≠ 0) (x D : ℝ) : Y.II j (x + D) = cos (j * D) * Y.II j x + sin (j * D) * Y.II j (x + π / (2 * j)) := by
  have hf := Y.cf'
  unfold II
  have c1 : Continuous fun t => cos (j * D) * (Y.f t * cos (j * (t - x))) := by fun_prop
  have c2 : Continuous fun t => sin (j * D) * (Y.f t * cos (j * (t - (x + π / (2 * j))))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e1 : (j:ℝ) * (t - (x + π / (2 * j))) = j * (t - x) - π / 2 := by field_simp; ring
  have e2 : (j:ℝ) * (t - (x + D)) = j * (t - x) - j * D := by ring
  simp only [e1, e2]
  rw [cos_sub_pi_div_two, cos_sub]; ring

include hj hj2 hr in
/-- The even part of the smoothed difference is its resonant component plus a small test value. -/
lemma sN_G (N : ℕ) (y : ℝ) : (Y.sN cc nn N).G y = (if j < nn N then 2 * (tm p j * (tm p j * cc N j)) else 0) * Y.II j y +
    Y.Dl (eT p j (nn N) (cc N) y) := by
  have hr' : Nearest j (2 * p + 3) := Y.hp ▸ hr
  have e2 : (if j < nn N then 2 * (tm p j * (tm p j * cc N j)) else 0) * Y.II j y =
      ∑ l ∈ range (nn N), (if l = j then 2 * (tm p l * (tm p l * cc N l)) * Y.II l y else 0) := by
    rw [sum_ite_eq']
    simp only [Finset.mem_range]; split_ifs <;> ring
  rw [sN, conv_G', e2, eT, Dl_trig, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  change _ = _ + _ * Y.II l y
  rcases Nat.even_or_odd l with ho | ho
  · rcases eq_or_ne l j with h | h
    · subst h
      have : aE (2 * p + 3) l (nn N) (cc N) l = 0 := by simp [aE]
      rw [this, ho.neg_one_pow, if_pos rfl]; ring
    · have hP := hr'.ne_zero hj2 ho h
      simp only [aE, hl', ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      field_simp; ring
  · have hne : l ≠ j := by rintro rfl; exact (Nat.not_even_iff_odd.2 ho) hj
    simp [aE, ho.neg_one_pow, hne, Nat.not_even_iff_odd.2 ho]

/-- The odd part of the curvature. -/
lemma sN_rho (N : ℕ) (y : ℝ) : (Y.sN cc nn N).rho y - (Y.sN cc nn N).rho (y + π) =
    2 * Q ^ 2 * Y.Dl (trig (aO p (nn N) (cc N)) (nn N) y) := by
  rw [sN, conv_rho', conv_rho', Dl_trig, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  change _ = 2 * Q ^ 2 * (_ * Y.II l y)
  have q0 : 2 * p + 3 ≠ 0 := by linarith [Y.p2]
  rw [II_pi, Y.hp]
  rcases Nat.even_or_odd l with ho | ho
  · simp [aO, ho.neg_one_pow, Nat.not_odd_iff_even.2 ho]
  · rcases eq_or_ne l 1 with h | h
    · subst h; simp [aO]
    · have h3 : 3 ≤ l := by obtain ⟨a, ha⟩ := ho; omega
      have q7 : 7 ≤ 2 * p + 3 := by linarith [Y.p2]
      have hP : Phi (2 * p + 3) l ≠ 0 := by
        have l0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
        rcases le_total ((l:ℝ) ^ 2) (2 * p + 3) with g | g
        · exact abs_pos.1 (lt_of_lt_of_le (by positivity) (Phi_odd_low q7 ho h3 g))
        · exact abs_pos.1 (lt_of_lt_of_le (by positivity) (Phi_odd_high q7 ho h3 g))
      simp only [aO, hl', ho, h, ho.neg_one_pow, ne_eq, not_false_eq_true, and_self, ite_true]
      field_simp; ring

/-- Smallness of the even part of the difference passes to the smoothed part. -/
lemma sN_even {g : ℝ} (hg : ∀ y, |Y.Gf y| ≤ g) (hφ : ∀ N, φ N = trig (cc N) (nn N) 0) (N : ℕ) (t : ℝ) :
    |(Y.sN cc nn N).G t| ≤ 36 * g ∧ |(Y.sN cc nn N).G1 t| ≤ Q * (72 * g) ∧
      |(Y.sN cc nn N).rho t + (Y.sN cc nn N).rho (t + π)| ≤ Q ^ 2 * (108 * g) := by
  have hQ := Y.hQ
  have g0 : 0 ≤ g := (abs_nonneg _).trans (hg 0)
  have cG : Continuous Y.Gf := by have := Y.cf'; unfold Gf; fun_prop
  have pG : Function.Periodic Y.Gf (2 * π) := fun t => by
    unfold Gf; rw [Y.fper, show t + 2 * π + π = t + π + 2 * π by ring, Y.fper]
  have k := Y.ker_trig hφ N
  have i0 : ∀ t, |(conv Y.Gf cG (trig (cc N) (nn N) 0)).f0 t| ≤ g := fun t => by
    rw [conv_f0' _ _ _ pG]; exact k.abs_avg_le (by fun_prop) fun s => hg _
  have i1 := fun x => (((TR_trig Y.p2 (cc N) (nn N) 0).conv Y.p2 cG).sup Y.p2 i0 x).1
  obtain ⟨a, b, d⟩ := ((TR_trig Y.p2 (fun l => tm p l * cc N l) (nn N) 0).conv Y.p2 cG).sup Y.p2 i1 t
  set ψ := trig (fun l => tm p l * (tm p l * cc N l)) (nn N) 0 with hψ
  have h1 : √(2 * p + 2) ≤ Q := by rw [sqrt_le_left Y.Qp.le]; linarith [Y.hp]
  have e0 : (conv Y.Gf cG ψ).f0 t = (Y.sN cc nn N).G t := int_half Y.cf' ψ.c0 Y.fper ψ.per t
  have e1 : (conv Y.Gf cG ψ).f1 t = (Y.sN cc nn N).G1 t := int_half Y.cf' ψ.c1 Y.fper ψ.per1 t
  have e2 : (conv Y.Gf cG ψ).f2 t = (Y.sN cc nn N).f2 t + (Y.sN cc nn N).f2 (t + π) := int_half Y.cf' ψ.c2 Y.fper ψ.per2 t
  rw [e0] at a; rw [e1] at b; rw [e2] at d
  refine ⟨a.trans (le_of_eq (by ring)), b.trans ?_, ?_⟩
  · calc _ ≤ 12 * Q * (6 * g) := by gcongr
      _ = _ := by ring
  · have : (Y.sN cc nn N).rho t + (Y.sN cc nn N).rho (t + π) = (Y.sN cc nn N).G t + ((Y.sN cc nn N).f2 t + (Y.sN cc nn N).f2 (t + π)) := by
      simp only [rho, G]; ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add a d).trans ?_)
    have q1 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    have q2 : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
    have q3 : 6 * (6 * g) ≤ Q ^ 2 * (6 * (6 * g)) := le_mul_of_one_le_left (by positivity) q1
    calc _ ≤ Q ^ 2 * (6 * (6 * g)) + 12 * Q ^ 2 * (6 * g) := by gcongr
      _ = _ := by ring

include hφ Z hj hj2 hr in
lemma Boot.r_small (N : ℕ) (y : ℝ) : |(Y.rN cc nn N).f0 y| ≤ cL * Y.XX j M B := by
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have := Y.Qp
  obtain ⟨q1, -⟩ := Y.Qj hj hj2 hr
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have a : e * Q ^ 2 ≤ 3 * ((j:ℝ) ^ 3 * e) := by
    calc _ ≤ e * (5 * (j:ℝ) ^ 2) := by gcongr
      _ ≤ e * ((3 * (j:ℝ)) * (j:ℝ) ^ 2) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 224 * cE * (3 * ((j:ℝ) ^ 3 * e)) * M + 42 * cS * (√e * Q) * Q * B + 84 * E := (Z.r_sup Y hφ N y).trans (by gcongr)
    _ = 672 * cE * ((j:ℝ) ^ 3 * e * M) + 42 * cS * (√e * Q * Q * B) + 84 * E := by ring
    _ ≤ cL * ((j:ℝ) ^ 3 * e * M) + cL * (√e * Q * Q * B) + cL * E := by
        have : 672 * cE ≤ cL := by unfold cL; linarith
        have : 42 * cS ≤ cL := by unfold cL; linarith
        have : 84 ≤ cL := by unfold cL; linarith
        gcongr
    _ = _ := by unfold XX; ring

include hφ Z hj hj2 hr in
lemma Boot.Gf_interp (x D : ℝ) : |Y.Gf (x + D) - cos (j * D) * Y.Gf x - sin (j * D) * Y.Gf (x + π / (2 * j))| ≤
    9 * (cL * Y.XX j M B) := by
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have lim : ∀ y, Tendsto (fun N => (Y.fN N).G y) atTop (𝓝 (Y.Gf y)) := fun y =>
    (Y.tendsto_fN y).add (Y.tendsto_fN (y + π))
  refine le_of_tendsto ((((lim (x + D)).sub ((lim x).const_mul _)).sub ((lim (x + π / (2 * j))).const_mul _)).abs)
    (Eventually.of_forall fun N => ?_)
  have k : ∀ y, |(Y.fN N).G y - (if j < nn N then 2 * (tm p j * (tm p j * cc N j)) else 0) * Y.II j y| ≤ 3 * (cL * Y.XX j M B) := fun y => by
    have e : (Y.fN N).G y = (Y.sN cc nn N).G y + ((Y.rN cc nn N).f0 y + (Y.rN cc nn N).f0 (y + π)) := by
      rw [Y.fN_split N hφ]; simp only [G, lin_f0]; ring
    rw [e, Y.sN_G hj hj2 hr]
    have a := abs_le.1 (Z.even_Dl Y hφ hj hj2 hr N y)
    have b := abs_le.1 (Z.r_small Y hφ hj hj2 hr N y)
    have c := abs_le.1 (Z.r_small Y hφ hj hj2 hr N (y + π))
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have a1 := abs_le.1 (k (x + D))
  have b2 := abs_le.1 ((abs_mul (cos (j * D)) _).le.trans (mul_le_mul (abs_cos_le_one (j * D)) (k x) (abs_nonneg _) zero_le_one))
  have b3 := abs_le.1 ((abs_mul (sin (j * D)) _).le.trans (mul_le_mul (abs_sin_le_one (j * D)) (k (x + π / (2 * j))) (abs_nonneg _) zero_le_one))
  rw [Y.II_add hj0] at a1
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, b2.1, b2.2, b3.1, b3.2]

/-- A bound for the even part in terms of the error `W` and the state of the bootstrap. The number `s` is the
strength of the observation. -/
def Obs (cc : ℕ → ℕ → ℝ) (nn : ℕ → ℕ) (j : ℕ) (W s : ℝ) : Prop :=
  0 ≤ W ∧ 0 < s ∧ s ≤ 1 ∧ ∀ M B, Y.Boot cc nn M B → ∀ y, |Y.Gf y| ≤ 3 * (W + 9 * (cL * Y.XX j M B)) / s

include hφ hj hj2 hr in
/-- Two widths observe the resonant component. -/
lemma obs_of_widths {x0 x1 w : ℝ} (z0 : |Y.Gf x0| ≤ w) (z1 : |Y.Gf x1| ≤ w) (hs : 0 < |sin (j * (x1 - x0))|) :
    Y.Obs cc nn j w |sin (j * (x1 - x0))| :=
  ⟨(abs_nonneg _).trans z0, hs, abs_sin_le_one _, fun _ _ Z => small_of_interp (Z.Gf_interp Y hφ hj hj2 hr) z0 z1 hs⟩

include hφ hj hj2 hr in
/-- Away from the resonant exponent the chord measure alone observes the component of degree `j`. -/
lemma obs_of_phi (hP : Phi (Q ^ 2) j ≠ 0) : Y.Obs cc nn j 0 (|Phi (Q ^ 2) j| / (6 * j)) := by
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have P0 := abs_pos.2 hP
  refine ⟨le_rfl, by positivity, by rw [div_le_one (by positivity)]; exact hr.small, fun M B Z y => ?_⟩
  have hX := mul_nonneg cL_pos.le (Y.XX_nn hφ Z hj hj2 hr)
  refine le_of_tendsto (((Y.tendsto_fN y).add (Y.tendsto_fN (y + π))).abs) (Eventually.of_forall fun N => ?_)
  have ee : (Y.fN N).f0 y + (Y.fN N).f0 (y + π) = (Y.sN cc nn N).G y + ((Y.rN cc nn N).f0 y + (Y.rN cc nn N).f0 (y + π)) := by
    rw [Y.fN_split N hφ]; simp only [G, lin_f0]; ring
  rw [ee, Y.sN_G hj hj2 hr]
  have a := abs_le.1 (Z.even_Dl Y hφ hj hj2 hr N y)
  have b := abs_le.1 (Z.r_small Y hφ hj hj2 hr N y)
  have c := abs_le.1 (Z.r_small Y hφ hj hj2 hr N (y + π))
  have d := Z.cos_Dl Y hφ hj hj2 hr N y
  set X := cL * Y.XX j M B
  rw [abs_mul, mul_comm, ← le_div_iff₀ P0] at d
  have t := (abs_tm_le Y.p2 (by omega : 1 ≤ j)).1
  have co : |if j < nn N then 2 * (tm p j * (tm p j * cc N j)) else 0| ≤ 18 := by
    split_ifs with h
    · have := c_le (Y.ker_trig hφ N) j (Finset.mem_range.2 h)
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * (3 * (3 * (1:ℝ))) := by gcongr
        _ = _ := by norm_num
    · simp
  have f : |(if j < nn N then 2 * (tm p j * (tm p j * cc N j)) else 0) * Y.II j y| ≤ 18 * (j * X / |Phi (Q ^ 2) j|) := by
    rw [abs_mul]; gcongr
  have f := abs_le.1 f
  have g : X ≤ 6 * (j * X / |Phi (Q ^ 2) j|) := by
    rw [← mul_div_assoc, le_div_iff₀ P0]
    calc _ ≤ X * (6 * j) := by gcongr; exact hr.small
      _ = _ := by ring
  have e1 : 3 * (0 + 9 * X) / (|Phi (Q ^ 2) j| / (6 * j)) = 162 * (j * X / |Phi (Q ^ 2) j|) := by field_simp; ring
  have : 0 ≤ j * X / |Phi (Q ^ 2) j| := by positivity
  rw [e1, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, f.1, f.2]

variable {w s : ℝ} (O : Y.Obs cc nn j w s)

include hφ Z hj hj2 hr O in
/-- One step of the bootstrap. -/
theorem Boot.step : Y.Boot cc nn ((216 * w + 2000 * (cL * Y.XX j M B)) / s)
    (cS * (√e * Q) * (168 * π * M + 56 * B) + 112 * E / Q) := by
  refine ⟨fun N => ?_, Z.r_B1 Y hφ⟩
  obtain ⟨hw, hs, s1, hO⟩ := O
  have hX := mul_nonneg cL_pos.le (Y.XX_nn hφ Z hj hj2 hr)
  have hg := hO M B Z
  set X := cL * Y.XX j M B
  set g := 3 * (w + 9 * X) / s with hg'
  have g0 : 0 ≤ g := by positivity
  have hs' := Y.sN_even hg hφ N
  have hX' : X ≤ X / s := by rw [le_div_iff₀ hs]; exact mul_le_of_le_one_right hX s1
  have e : (216 * w + 2000 * X) / s = 72 * g + 56 * (X / s) := by rw [hg']; ring
  have hQ := Y.Qp
  have hXs : 0 ≤ X / s := by positivity
  rw [e]
  refine ⟨fun t => (hs' t).1.trans (by linarith), fun t => (hs' t).2.1.trans (by gcongr; linarith), fun t => ?_⟩
  have o := Z.odd_Dl Y hφ hj hj2 hr N t
  have r1 := Y.sN_rho (cc := cc) (nn := nn) N t
  have r2 := abs_le.1 (hs' t).2.2
  have r3 : |2 * Q ^ 2 * Y.Dl (trig (aO p (nn N) (cc N)) (nn N) t)| ≤ 2 * Q ^ 2 * X := by
    rw [abs_mul, abs_of_pos (by positivity)]; gcongr
  rw [← r1] at r3
  have r3 := abs_le.1 r3
  have f : Q ^ 2 * X ≤ Q ^ 2 * (X / s) := by gcongr
  have f' : 0 ≤ Q ^ 2 * g := by positivity
  have : |(Y.sN cc nn N).rho t| ≤ Q ^ 2 * (72 * g + 56 * (X / s)) := by
    have : 0 ≤ Q ^ 2 * (X / s) := by positivity
    rw [abs_le]; constructor <;> nlinarith [r2.1, r2.2, r3.1, r3.2]
  exact this.trans (le_mul_of_one_le_right (by positivity) ((Y.win N (x := 0) (by simp)).U1 t))
end BPair
end FixedWidths
