module
public import FixedWidths.BLHigh
public import FixedWidths.BLEven
public import FixedWidths.BLOdd

/-!
# The low-frequency tests
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet

lemma NY_of {v : Jet} {Q a b c : ℝ} (hQ : 0 < Q) (ha : ∀ t, |v.G t| ≤ a) (hb : ∀ t, |v.G1 t| ≤ Q * b)
    (hc : ∀ t, |v.rho t| ≤ Q ^ 2 * c) : NY Q v ≤ 2 * π * (a + b + c) := by
  have i : ∀ {f : ℝ → ℝ} {A : ℝ}, Continuous f → (∀ t, |f t| ≤ A) → ∫ t in (0:ℝ)..2 * π, |f t| ≤ 2 * π * A := fun cf h => by
    have h1 := intervalIntegral.integral_mono_on two_pi_pos.le (cf.abs.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable _ _) fun t _ => h t
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h1 := i (by fun_prop) ha
  have h2 := i (by fun_prop) hb
  have h3 := i (by fun_prop) hc
  unfold NY
  calc _ ≤ 2 * π * a + 2 * π * (Q * b) / Q + 2 * π * (Q ^ 2 * c) / Q ^ 2 := by gcongr
    _ = _ := by field_simp

/-- Integrals against a translate by a half turn. -/
lemma int_half {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (pf : Function.Periodic f (2 * π))
    (pg : Function.Periodic g (2 * π)) (t : ℝ) : ∫ s in (0:ℝ)..2 * π, (f s + f (s + π)) * g (t - s) =
      (∫ s in (0:ℝ)..2 * π, f s * g (t - s)) + ∫ s in (0:ℝ)..2 * π, f s * g (t + π - s) := by
  have per : Function.Periodic (fun s => f s * g (t + π - s)) (2 * π) := fun s => by
    beta_reduce
    have := pg (t + π - (s + 2 * π))
    rw [show t + π - (s + 2 * π) + 2 * π = t + π - s by ring] at this
    rw [pf s, ← this]
  have h : ∫ s in (0:ℝ)..2 * π, f (s + π) * g (t - s) = ∫ s in (0:ℝ)..2 * π, f s * g (t + π - s) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π) (fun s => f s * g (t + π - s)) π
    have h2 := per.intervalIntegral_add_eq 0 (0 + π)
    rw [zero_add] at h2
    rw [show (0:ℝ) + π + 2 * π = 2 * π + π by ring, zero_add] at h2
    rw [h2, zero_add] at *
    rw [← h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce; rw [show t + π - (s + π) = t - s by ring]
  simp only [add_mul]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), h]

/-- If the interpolation identity holds up to `δ` and the function is small at two points it is small. -/
lemma small_of_interp {F : ℝ → ℝ} {J a δ w x0 x1 : ℝ} (h : ∀ x D, |F (x + D) - cos (J * D) * F x - sin (J * D) * F (x + a)| ≤ δ)
    (z0 : |F x0| ≤ w) (z1 : |F x1| ≤ w) (hs : 0 < |sin (J * (x1 - x0))|) (y : ℝ) :
    |F y| ≤ 3 * (w + δ) / |sin (J * (x1 - x0))| := by
  have hw : 0 ≤ w := (abs_nonneg _).trans z0
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0 0)
  set s := |sin (J * (x1 - x0))| with hs'
  have s1 : s ≤ 1 := abs_sin_le_one _
  have h1 := h x0 (x1 - x0)
  have h2 := h x0 (y - x0)
  rw [show x0 + (x1 - x0) = x1 by ring] at h1
  rw [show x0 + (y - x0) = y by ring] at h2
  have hc0 : ∀ x : ℝ, |cos x * F x0| ≤ w := fun x => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans z0
  have h3 : |F (x0 + a)| ≤ (2 * w + δ) / s := by
    rw [le_div_iff₀ hs, mul_comm, hs', ← abs_mul]
    have a := abs_le.1 h1; have b := abs_le.1 z1; have c := abs_le.1 (hc0 (J * (x1 - x0)))
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have h5 := (abs_mul (sin (J * (y - x0))) _).le.trans (mul_le_mul (abs_sin_le_one (J * (y - x0))) h3 (abs_nonneg _) zero_le_one)
  have h6 : w + δ ≤ (w + δ) / s := by rw [le_div_iff₀ hs]; exact mul_le_of_le_one_right (by positivity) s1
  have h8 : 0 ≤ δ / s := by positivity
  have e3 : 3 * (w + δ) / s = (w + δ) / s + (2 * w + δ) / s + δ / s := by ring
  have a := abs_le.1 h2; have b := abs_le.1 h5; have c := abs_le.1 (hc0 (J * (y - x0)))
  rw [e3, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The even test function. -/
noncomputable def eT (p : ℝ) (j n : ℕ) (c : ℕ → ℝ) (y : ℝ) : Jet :=
  trig (fun l => tm p l * (tm p l * aE (2 * p + 3) j n c l)) n y

lemma eT_sup {p Q ν : ℝ} (hp : 2 ≤ p) (hq : Q ^ 2 = 2 * p + 3) (hQ : 1 ≤ Q) {c : ℕ → ℝ} {n j : ℕ} (k : Ker ν (trig c n 0))
    (hn : 0 < n) (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (2 * p + 3)) (y t : ℝ) :
    |(eT p j n c y).f0 t| ≤ 32256 / j ∧ |(eT p j n c y).f1 t| ≤ Q * (64512 / j) ∧ |(eT p j n c y).f2 t| ≤ Q ^ 2 * (64512 / j) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have i0 := even_test_sup k hn hj hj2 hr y
  have i1 := fun x => ((TR_trig hp (aE (2 * p + 3) j n c) n y).sup hp i0 x).1
  obtain ⟨a, b, d⟩ := (TR_trig hp (fun l => tm p l * aE (2 * p + 3) j n c l) n y).sup hp i1 t
  have h1 : √(2 * p + 2) ≤ Q := by rw [sqrt_le_left (by linarith)]; linarith
  refine ⟨a.trans (le_of_eq (by ring)), b.trans ?_, d.trans ?_⟩
  · calc _ ≤ 12 * Q * (6 * (896 / (j:ℝ))) := by gcongr
      _ = _ := by ring
  · calc _ ≤ 12 * Q ^ 2 * (6 * (896 / (j:ℝ))) := by gcongr; linarith
      _ = _ := by ring

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {M B : ℝ} (Z : Y.Boot cc nn M B)

/-- The coefficient integrals. -/
noncomputable def II (l : ℕ) (y : ℝ) : ℝ := ∫ t in (0:ℝ)..2 * π, Y.f t * cos (l * (t - y))

lemma II_pi (l : ℕ) (y : ℝ) : Y.II l (y + π) = (-1) ^ l * Y.II l y := by
  have e : ∀ t, Y.f t * cos (l * (t - (y + π))) = (-1) ^ l * (Y.f t * cos (l * (t - y))) := fun t => by
    have := cos_nat_add_pi l (t - (y + π))
    rw [show t - (y + π) + π = t - y by ring] at this
    rw [this]
    rcases neg_one_pow_eq_or ℝ l with h | h <;> rw [h] <;> ring
  simp only [II, e, intervalIntegral.integral_const_mul]

lemma conv_G' (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : (conv Y.f Y.cf' (trig a n 0)).G y =
    ∑ l ∈ range n, (1 + (-1) ^ l) * a l * Y.II l y := by
  rw [G, conv_trig, conv_trig, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have := Y.II_pi l y; unfold II at this
  rw [this, II]; ring

lemma conv_rho' (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : (conv Y.f Y.cf' (trig a n 0)).rho y =
    ∑ l ∈ range n, (1 - (l:ℝ) ^ 2) * a l * Y.II l y := by
  have := Y.conv_trig (fun l => (1 - (l:ℝ) ^ 2) * a l) n y
  rw [conv_rho]
  refine Eq.trans ?_ this
  rw [conv_f0]
  refine intervalIntegral.integral_congr fun t _ => ?_
  beta_reduce; rw [trig_rho, trig_f0]

include Y hφ in
lemma nn_pos (N : ℕ) : 0 < nn N := by
  by_contra h
  have k := Y.ker_trig hφ N
  have := k.mass
  simp [show nn N = 0 by omega, trig_f0] at this

/-- The combined error. -/
noncomputable def XX (_ : BPair p e Q R E h0 h1 Λ φ ν) (j : ℕ) (M B : ℝ) : ℝ := (j:ℝ) ^ 3 * e * M + √e * Q * Q * B + E

variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (Q ^ 2))

include hj hj2 hr in
include Y in
lemma Qj : Q ^ 2 ≤ 5 * (j:ℝ) ^ 2 ∧ Q ≤ 3 * j := by
  have a := hr.le
  have : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  exact ⟨by linarith, by nlinarith [Y.Qp]⟩

/-- The constant of the low-frequency tests. -/
noncomputable def cL : ℝ := 10 ^ 9 * (cE + cS + 1)
lemma cL_pos : 0 < cL := by have := cE_pos; have := cS_pos; unfold cL; positivity

include Z hφ hj hj2 hr

lemma XX_nn : 0 ≤ Y.XX j M B := by
  have := Z.M0 Y; have := Z.B0 Y; have := Y.e0; have := Y.Qp; have := Y.E0
  unfold XX; positivity

theorem Boot.even_Dl (N : ℕ) (y : ℝ) : |Y.Dl (eT p j (nn N) (cc N) y)| ≤ cL * Y.XX j M B := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨q1, q2⟩ := Y.Qj hj hj2 hr
  have s := eT_sup Y.p2 Y.hp hQ (Y.ker_trig hφ N) (Y.nn_pos hφ N) hj hj2 (Y.hp ▸ hr) y
  set v := eT p j (nn N) (cc N) y
  have g0 : ∀ t, |v.G t| ≤ 129024 / j := fun t => (abs_add_le _ _).trans ((add_le_add (s t).1 (s (t + π)).1).trans (by
    rw [← add_div]; gcongr; norm_num))
  have g1 : ∀ t, |v.G1 t| ≤ Q * (129024 / j) := fun t => (abs_add_le _ _).trans ((add_le_add (s t).2.1 (s (t + π)).2.1).trans
    (le_of_eq (by ring)))
  have g2 : ∀ t, |v.rho t| ≤ Q ^ 2 * (129024 / j) := fun t => (abs_add_le _ _).trans ((add_le_add (s t).1 (s t).2.2).trans (by
    have : 32256 / (j:ℝ) ≤ Q ^ 2 * (64512 / j) := by
      have : 32256 / (j:ℝ) ≤ 1 ^ 2 * (64512 / j) := by rw [one_pow, one_mul]; gcongr; norm_num
      exact this.trans (by gcongr)
    calc _ ≤ Q ^ 2 * (64512 / j) + Q ^ 2 * (64512 / (j:ℝ)) := by gcongr
      _ = _ := by ring))
  have hS : ∀ N, Siz (129024 / j) Q (Y.U N) v := fun N => ⟨g0, g1, fun t => (g2 t).trans (le_mul_of_one_le_right (by positivity)
    ((Y.win N (x := 0) (by simp)).U1 t))⟩
  have h := Z.low Y hφ v hS (fun t => (s t).1) (fun t => (s t).2.1)
  have hn := NY_of Q0 g0 g1 g2
  have := NY_nonneg (Q := Q) v Q0
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have pi4 := pi_le_four
  have j2 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have a1 : Q ^ 2 * Q ^ 2 / j ≤ 25 * (j:ℝ) ^ 3 := by
    rw [div_le_iff₀ hj0]
    calc _ ≤ 5 * (j:ℝ) ^ 2 * (5 * (j:ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have a2 : Q ^ 2 / j ≤ 3 * Q := by rw [div_le_iff₀ hj0]; nlinarith
  have a3 : Q / j ≤ 3 := by rw [div_le_iff₀ hj0]; exact q2
  have a4 : 1 / (j:ℝ) ≤ 1 := by rw [div_le_one hj0]; exact j2
  calc _ ≤ Q ^ 2 * (2 * cE * (e * Q ^ 2) * M * (2 * 4 * (129024 / j + 129024 / j + 129024 / j)) + cS * (√e * Q) * (129024 / j) * B) +
        E * (32256 / j + Q * (64512 / j)) := by
        refine h.trans ?_
        gcongr
        exact hn.trans (by gcongr)
    _ = 6193152 * cE * e * M * (Q ^ 2 * Q ^ 2 / j) + 129024 * cS * (√e * Q) * B * (Q ^ 2 / j) + E * (32256 * (1 / j) + 64512 * (Q / j)) := by
        field_simp; ring
    _ ≤ 6193152 * cE * e * M * (25 * (j:ℝ) ^ 3) + 129024 * cS * (√e * Q) * B * (3 * Q) + E * (32256 * 1 + 64512 * 3) := by gcongr
    _ = 154828800 * cE * ((j:ℝ) ^ 3 * e * M) + 387072 * cS * (√e * Q * Q * B) + 225792 * E := by ring
    _ ≤ cL * ((j:ℝ) ^ 3 * e * M) + cL * (√e * Q * Q * B) + cL * E := by
        have : 154828800 * cE ≤ cL := by unfold cL; linarith
        have : 387072 * cS ≤ cL := by unfold cL; linarith
        have : 225792 ≤ cL := by unfold cL; linarith
        gcongr
    _ = _ := by unfold XX; ring

/-- The odd tests. -/
theorem Boot.odd_Dl (N : ℕ) (y : ℝ) : |Y.Dl (trig (aO p (nn N) (cc N)) (nn N) y)| ≤ cL * Y.XX j M B := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨q1, q2⟩ := Y.Qj hj hj2 hr
  have k := Y.ker_trig hφ N
  have hc : ∀ l, l < nn N → |cc N l| ≤ 1 := fun l hl => c_le k l (Finset.mem_range.2 hl)
  have s0 := aO_sup Y.p2 hc y
  have s1 := aO_deriv Y.p2 Y.hp hQ k (Y.nn_pos hφ N) y
  have g2 : ∀ t, |(trig (aO p (nn N) (cc N)) (nn N) y).rho t| ≤ Q ^ 2 * (756 / Q) := fun t =>
    (aO_rho Y.p2 Y.hp hQ hc y t).trans (le_of_eq (by field_simp))
  have g0 : ∀ t, |(trig (aO p (nn N) (cc N)) (nn N) y).G t| ≤ 0 := fun t => by rw [(aO_G Y.p2 y t).1, abs_zero]
  have g1 : ∀ t, |(trig (aO p (nn N) (cc N)) (nn N) y).G1 t| ≤ Q * 0 := fun t => by rw [(aO_G Y.p2 y t).2, abs_zero, mul_zero]
  set v := trig (aO p (nn N) (cc N)) (nn N) y
  have hS : ∀ N, Siz (756 / Q) Q (Y.U N) v := fun N => ⟨fun t => (g0 t).trans (by positivity),
    fun t => (g1 t).trans (by rw [mul_zero]; positivity), fun t => (g2 t).trans (le_mul_of_one_le_right (by positivity)
    ((Y.win N (x := 0) (by simp)).U1 t))⟩
  have h := Z.low Y hφ v hS s0 s1
  have hn := NY_of Q0 g0 g1 g2
  have := NY_nonneg (Q := Q) v Q0
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have pi4 := pi_le_four
  have a1 : Q * Q ^ 2 ≤ 15 * (j:ℝ) ^ 3 := by
    calc _ ≤ 3 * (j:ℝ) * (5 * (j:ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ Q ^ 2 * (2 * cE * (e * Q ^ 2) * M * (2 * 4 * (0 + 0 + 756 / Q)) + cS * (√e * Q) * (756 / Q) * B) +
        E * (126 + 1911258) := by
        refine h.trans ?_
        gcongr
        exact hn.trans (by gcongr)
    _ = 12096 * cE * e * M * (Q * Q ^ 2) + 756 * cS * (√e * Q * Q * B) + 1911384 * E := by
        field_simp; ring
    _ ≤ 12096 * cE * e * M * (15 * (j:ℝ) ^ 3) + 756 * cS * (√e * Q * Q * B) + 1911384 * E := by gcongr
    _ = 181440 * cE * ((j:ℝ) ^ 3 * e * M) + 756 * cS * (√e * Q * Q * B) + 1911384 * E := by ring
    _ ≤ cL * ((j:ℝ) ^ 3 * e * M) + cL * (√e * Q * Q * B) + cL * E := by
        have : 181440 * cE ≤ cL := by unfold cL; linarith
        have : 756 * cS ≤ cL := by unfold cL; linarith
        have : 1911384 ≤ cL := by unfold cL; linarith
        gcongr
    _ = _ := by unfold XX; ring

/-- The test with the single frequency `j`. -/
theorem Boot.cos_Dl (N : ℕ) (y : ℝ) : |Phi (Q ^ 2) j * Y.II j y| ≤ j * (cL * Y.XX j M B) := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  obtain ⟨q1, q2⟩ := Y.Qj hj hj2 hr
  have jq := hr.sq_le
  have jQ : (j:ℝ) ≤ 2 * Q := by nlinarith
  set v := trig (fun l => if l = j then 1 else 0) (j + 1) y with hv
  have e0 : ∀ t, v.f0 t = cos (j * (t - y)) := fun t => by simp [hv, trig_f0, Finset.sum_ite_eq']
  have e1 : ∀ t, v.f1 t = -(j * sin (j * (t - y))) := fun t => by simp [hv, trig, Finset.sum_ite_eq']
  have e2 : ∀ t, v.rho t = (1 - (j:ℝ) ^ 2) * cos (j * (t - y)) := fun t => by simp [hv, trig_rho, Finset.sum_ite_eq']
  have b0 : ∀ t, |v.f0 t| ≤ 1 := fun t => by rw [e0]; exact abs_cos_le_one _
  have b1 : ∀ t, |v.f1 t| ≤ j := fun t => by
    rw [e1, abs_neg, abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have g0 : ∀ t, |v.G t| ≤ 4 := fun t => (abs_add_le _ _).trans ((add_le_add (b0 t) (b0 (t + π))).trans (by norm_num))
  have g1 : ∀ t, |v.G1 t| ≤ Q * 4 := fun t => (abs_add_le _ _).trans ((add_le_add (b1 t) (b1 (t + π))).trans (by linarith))
  have g2 : ∀ t, |v.rho t| ≤ Q ^ 2 * 4 := fun t => by
    rw [e2, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    rw [abs_le]; constructor <;> nlinarith
  have hS : ∀ N, Siz 4 Q (Y.U N) v := fun N => ⟨g0, g1, fun t => (g2 t).trans (le_mul_of_one_le_right (by positivity)
    ((Y.win N (x := 0) (by simp)).U1 t))⟩
  have h := Z.low Y hφ v hS b0 b1
  have hn := NY_of Q0 g0 g1 g2
  have ev : Y.Dl v = Phi (Q ^ 2) j * Y.II j y := by
    rw [hv, Y.Dl_trig, Y.hp, sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.self_mem_range_succ j) h)]
    simp [II]
  rw [← ev]
  have := NY_nonneg (Q := Q) v Q0
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have pi4 := pi_le_four
  have a1 : Q ^ 2 * Q ^ 2 ≤ 25 * (j * (j:ℝ) ^ 3) := by
    calc _ ≤ 5 * (j:ℝ) ^ 2 * (5 * (j:ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ Q ^ 2 * (2 * cE * (e * Q ^ 2) * M * (2 * 4 * (4 + 4 + 4)) + cS * (√e * Q) * 4 * B) + E * (1 + j) := by
        refine h.trans ?_
        gcongr
        exact hn.trans (by gcongr)
    _ = 192 * cE * e * M * (Q ^ 2 * Q ^ 2) + 4 * cS * (√e * Q) * B * (Q * Q) + E * (1 + j) := by ring
    _ ≤ 192 * cE * e * M * (25 * (j * (j:ℝ) ^ 3)) + 4 * cS * (√e * Q) * B * (3 * j * Q) + E * (j + j) := by gcongr
    _ = j * (4800 * cE * ((j:ℝ) ^ 3 * e * M) + 12 * cS * (√e * Q * Q * B) + 2 * E) := by ring
    _ ≤ j * (cL * ((j:ℝ) ^ 3 * e * M) + cL * (√e * Q * Q * B) + cL * E) := by
        have : 4800 * cE ≤ cL := by unfold cL; linarith
        have : 12 * cS ≤ cL := by unfold cL; linarith
        have : 2 ≤ cL := by unfold cL; linarith
        gcongr
    _ = _ := by unfold XX; ring
end BPair
end FixedWidths
