module

public import FixedWidths.CubicSolve

@[expose] public section

/-!
# Two solutions of the reduced equation have the same amplitude

The difference of two solutions satisfies a linear equation. Its scalar part is incompatible with
the scalar condition of the two solutions, unless the amplitudes agree.
-/

open Set

namespace FixedWidths
namespace Red

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {C z : ℝ} {φ : V} {L : Y →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] Y} {S : ℝ → V → V → Y}
    {p : Y →L[ℝ] ℝ} {a b : ℝ} (H : Red C z φ L B S p a b)

include H

/-- The solution to leading order. -/
lemma e_approx {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e : Y}
    (he : ‖e‖ ≤ 8 * C) (h : GR φ L B S ζ e = e) : ‖e + B φ φ‖ ≤ 40 * C ^ 3 * ζ := by
  have hC := H.hC
  have C0 : 0 < C := by linarith
  have hw := H.norm_wR h0 h1 he
  have hc := H.norm_corr h0 he
  have hφ2 : ‖φ‖ ≤ 2 := by linarith [H.hφ]
  have ew : wR φ L ζ e - φ = ζ • L e := by simp [wR]
  have a1 := H.B_sub hw hφ2
  have a2 := H.hS ζ h0 hz _ _ hw hφ2
  have a3 := H.hS0 ζ h0 hz
  rw [ew] at a1 a2
  have E : e + B φ φ = -((B (wR φ L ζ e) (wR φ L ζ e) - B φ φ) +
      (S ζ (wR φ L ζ e) (wR φ L ζ e) - S ζ φ φ) + S ζ φ φ) := by
    nth_rewrite 1 [← h]; rw [GR]; abel
  have b1 : 4 * C * ‖ζ • L e‖ ≤ 4 * C * (8 * C ^ 2 * ζ) := by gcongr
  have b2 : 2 * C * ζ * ‖ζ • L e‖ ≤ 2 * C * ζ * 1 := by gcongr; linarith [mul_pos (pow_pos C0 2) h0]
  have b3 : C * ζ ≤ C ^ 3 * ζ := by
    have : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
    gcongr
  rw [E, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [mul_pos (pow_pos C0 3) h0]

set_option maxHeartbeats 3200000 in
/-- **Two solutions with the same linear coefficient have the same amplitude.** -/
theorem amp_eq (hsym : p (B φ (L (B φ φ))) = p (B (L (B φ φ)) φ)) (hab : 1 / 20 < b - a) {K : ℝ}
    (hK : C ≤ K) {ζ₁ ζ₂ : ℝ} (h1 : 0 < ζ₁) (h2 : 0 < ζ₂) (hz : ζ₁ + ζ₂ ≤ z)
    (hs : 30000 * K ^ 6 * (ζ₁ + ζ₂) ≤ 1) {e₁ e₂ : Y} (n1 : ‖e₁‖ ≤ 8 * C) (n2 : ‖e₂‖ ≤ 8 * C)
    (g1 : GR φ L B S ζ₁ e₁ = e₁) (g2 : GR φ L B S ζ₂ e₂ = e₂) {Q : ℝ} (q1 : ζ₁ * p e₁ = Q)
    (q2 : ζ₂ * p e₂ = Q) {T : V → V → Y}
    (T1 : ∀ u w, ‖u‖ ≤ 2 → ‖w‖ ≤ 2 → ‖T u w‖ ≤ K * (ζ₁ + ζ₂) * ‖w‖)
    (T2 : ∀ u u' w w', ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 → ‖T u w - T u' w'‖ ≤
      K * (ζ₁ + ζ₂) * ((‖u - u'‖ + ‖w - w'‖) * ‖w‖ + ‖w - w'‖))
    {c : ℝ} (hc : c * (ζ₁ + ζ₂) = ζ₁ - ζ₂)
    (T3 : |p (T φ (c • φ)) - c * (ζ₁ + ζ₂) * (a * (3 + c ^ 2) / 4)| ≤
      1 / 100 * (ζ₁ + ζ₂) * |c|)
    {u w : V} (hu : (ζ₁ + ζ₂) • u = ζ₁ • wR φ L ζ₁ e₁ + ζ₂ • wR φ L ζ₂ e₂)
    (hw : (ζ₁ + ζ₂) • w = ζ₁ • wR φ L ζ₁ e₁ - ζ₂ • wR φ L ζ₂ e₂)
    {N : Y} (hN : N = -((ζ₁ + ζ₂) • (B u w + T u w))) (hwN : w = c • φ + L N) (hpN : p N = c * Q) :
    ζ₁ = ζ₂ := by
  have hC := H.hC
  have K1 : 1 ≤ K := hC.trans hK
  have K0 : 0 < K := by linarith
  have C0 : 0 < C := by linarith
  set ζ := ζ₁ + ζ₂ with hζ
  have z0 : 0 < ζ := by positivity
  have K2 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ K1 (by norm_num)
  have CK2 : C ^ 2 ≤ K ^ 2 := by gcongr
  have CK3 : C ^ 3 ≤ K ^ 3 := by gcongr
  have CK6 : C ^ 6 ≤ K ^ 6 := by gcongr
  have s2 : 30000 * K ^ 2 * ζ ≤ 1 := le_trans (by gcongr) hs
  have k2 : 0 < K ^ 2 * ζ := by positivity
  have small : ∀ t, 0 < t → t ≤ ζ → 12 * C ^ 2 * t ≤ 1 := fun t t0 ht => by
    calc _ ≤ 30000 * K ^ 2 * ζ := by gcongr; norm_num
      _ ≤ 1 := s2
  have l1 : ζ₁ ≤ ζ := by linarith
  have l2 : ζ₂ ≤ ζ := by linarith
  have c1 : |c| ≤ 1 := by
    have : c = (ζ₁ - ζ₂) / ζ := by rw [eq_div_iff z0.ne', hc]
    rw [this, abs_div, abs_of_pos z0, div_le_one z0, abs_le]; constructor <;> linarith
  have hB : ∀ v v', ‖B v v'‖ ≤ K * (‖v‖ * ‖v'‖) := fun v v' => (H.hB v v').trans (by gcongr)
  have hL : ∀ y, ‖L y‖ ≤ K * ‖y‖ := fun y => (H.hL y).trans (by gcongr)
  have hp : ∀ y, |p y| ≤ K * ‖y‖ := fun y => (H.hp y).trans (by gcongr)
  have W1 := H.norm_wR h1 (small _ h1 l1) n1
  have W2 := H.norm_wR h2 (small _ h2 l2) n2
  have A1 := H.e_approx h1 (l1.trans hz) (small _ h1 l1) n1 g1
  have A2 := H.e_approx h2 (l2.trans hz) (small _ h2 l2) n2 g2
  set Ψ := L (B φ φ) with hΨ
  -- the mean field
  have eu : ζ • (u - φ) = ζ₁ ^ 2 • L e₁ + ζ₂ ^ 2 • L e₂ := by
    rw [smul_sub, hu, hζ]; simp only [wR]; module
  have nLe : ∀ e : Y, ‖e‖ ≤ 8 * C → ‖L e‖ ≤ 8 * K ^ 2 := fun e he => by
    calc _ ≤ K * (8 * K) := (hL e).trans (by gcongr; exact he.trans (by gcongr))
      _ = _ := by ring
  have sq : ζ₁ ^ 2 + ζ₂ ^ 2 ≤ ζ ^ 2 := by rw [hζ]; nlinarith
  have cube : ζ₁ ^ 3 + ζ₂ ^ 3 ≤ ζ ^ 3 := by rw [hζ]; nlinarith [mul_pos h1 h2, mul_pos (mul_pos h1 h2) z0]
  have nu : ‖u - φ‖ ≤ 8 * K ^ 2 * ζ := by
    have a1 : ζ * ‖u - φ‖ ≤ ζ₁ ^ 2 * (8 * K ^ 2) + ζ₂ ^ 2 * (8 * K ^ 2) := by
      rw [← norm_smul_pos z0.le, eu]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul_pos (by positivity)]; gcongr; exact nLe _ n1
      · rw [norm_smul_pos (by positivity)]; gcongr; exact nLe _ n2
    refine le_of_mul_le_mul_left (a1.trans ?_) z0
    calc _ = (ζ₁ ^ 2 + ζ₂ ^ 2) * (8 * K ^ 2) := by ring
      _ ≤ ζ ^ 2 * (8 * K ^ 2) := by gcongr
      _ = _ := by ring
  have nφ := H.hφ
  have nu2 : ‖u‖ ≤ 2 := by
    have := norm_add_le (u - φ) φ
    rw [sub_add_cancel] at this; linarith
  have nw2 : ‖w‖ ≤ 2 := by
    have a1 : ζ * ‖w‖ ≤ ζ₁ * 2 + ζ₂ * 2 := by
      rw [← norm_smul_pos z0.le, hw]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul_pos h1.le]; gcongr
      · rw [norm_smul_pos h2.le]; gcongr
    refine le_of_mul_le_mul_left (a1.trans (le_of_eq ?_)) z0
    rw [hζ]; ring
  -- the difference is close to a multiple of the base field
  set y := w - c • φ with hy
  have yN : y = L N := by rw [hy]; nth_rewrite 1 [hwN]; abel
  have nN : ‖N‖ ≤ ζ * (3 * K * ‖w‖) := by
    rw [hN, norm_neg, norm_smul_pos z0.le]
    have b1 : ‖B u w‖ ≤ K * (2 * ‖w‖) := (hB _ _).trans (by gcongr)
    have b2 : ‖T u w‖ ≤ K * 1 * ‖w‖ := (T1 u w nu2 nw2).trans (by
      gcongr; nlinarith [one_le_pow₀ (n := 2) K1])
    have := norm_add_le (B u w) (T u w)
    gcongr; linarith
  have ny : ‖y‖ ≤ 3 * (K ^ 2 * ζ) * ‖w‖ := by
    rw [yN]
    calc _ ≤ K * (ζ * (3 * K * ‖w‖)) := (hL _).trans (by gcongr)
      _ = _ := by ring
  have ncφ : ‖c • φ‖ ≤ |c| := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) nφ
  have nw : ‖w‖ ≤ 2 * |c| := by
    have a1 : ‖w‖ ≤ ‖y‖ + ‖c • φ‖ := by
      have := norm_add_le y (c • φ); rwa [hy, sub_add_cancel] at this
    have a2 : 3 * (K ^ 2 * ζ) * ‖w‖ ≤ 1 / 2 * ‖w‖ := by gcongr; linarith
    linarith
  have ny' : ‖y‖ ≤ 6 * K ^ 2 * ζ * |c| := by
    calc _ ≤ 3 * (K ^ 2 * ζ) * (2 * |c|) := ny.trans (by gcongr)
      _ = _ := by ring
  have ew : w = c • φ + y := by rw [hy]; abel
  -- second order terms
  have r1 : ‖y + (ζ * c) • Ψ‖ ≤ 24 * K ^ 4 * ζ ^ 2 * |c| := by
    have e : y + (ζ * c) • Ψ = -(ζ • L (B φ y + B (u - φ) w + T u w)) := by
      have : B u w = c • B φ φ + (B φ y + B (u - φ) w) := by
        have e1 : B u w = B φ w + B (u - φ) w := by rw [map_sub, sub_apply]; abel
        have e2 : B φ w = c • B φ φ + B φ y := by nth_rewrite 1 [ew]; rw [map_add, map_smul]
        rw [e1, e2]; abel
      have y2 : y = -(ζ • L (B u w + T u w)) := by rw [yN, hN, map_neg, map_smul]
      nth_rewrite 1 [y2]
      rw [this, hΨ]
      simp only [map_smul, map_add, smul_add, mul_smul]; abel
    rw [e, norm_neg, norm_smul_pos z0.le]
    have b1 : ‖B φ y‖ ≤ K * (1 * (6 * K ^ 2 * ζ * |c|)) := (hB _ _).trans (by gcongr)
    have b2 : ‖B (u - φ) w‖ ≤ K * (8 * K ^ 2 * ζ * (2 * |c|)) := (hB _ _).trans (by gcongr)
    have b3 : ‖T u w‖ ≤ K * ζ * (2 * |c|) := (T1 u w nu2 nw2).trans (by gcongr)
    have b4 : K * ζ * (2 * |c|) ≤ K ^ 3 * ζ * (2 * |c|) := by
      gcongr; exact le_self_pow₀ K1 (by norm_num)
    have b5 : ‖B φ y + B (u - φ) w + T u w‖ ≤ 24 * K ^ 3 * ζ * |c| := by
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith
    calc _ ≤ ζ * (K * (24 * K ^ 3 * ζ * |c|)) := by
          gcongr; exact (hL _).trans (by gcongr)
      _ = _ := by ring
  have r2 : ‖(u - φ) + (ζ * ((1 + c ^ 2) / 2)) • Ψ‖ ≤ 40 * K ^ 4 * ζ ^ 2 := by
    have e : ζ • ((u - φ) + (ζ * ((1 + c ^ 2) / 2)) • Ψ) =
        ζ₁ ^ 2 • L (e₁ + B φ φ) + ζ₂ ^ 2 • L (e₂ + B φ φ) := by
      have t : ζ * (ζ * ((1 + c ^ 2) / 2)) = ζ₁ ^ 2 + ζ₂ ^ 2 := by
        have : ζ * (ζ * ((1 + c ^ 2) / 2)) = (ζ ^ 2 + (c * ζ) ^ 2) / 2 := by ring
        rw [this, hc, hζ]; ring
      rw [smul_add, eu, smul_smul, t, map_add, map_add]; module
    have n : ∀ {t : ℝ} {e : Y}, 0 < t → ‖e + B φ φ‖ ≤ 40 * C ^ 3 * t →
        ‖t ^ 2 • L (e + B φ φ)‖ ≤ t ^ 3 * (40 * K ^ 4) := fun {t e} t0 h => by
      rw [norm_smul_pos (by positivity)]
      calc _ ≤ t ^ 2 * (K * (40 * K ^ 3 * t)) := by
            gcongr; refine (hL _).trans ?_; gcongr; exact h.trans (by gcongr)
        _ = _ := by ring
    have a1 : ζ * ‖(u - φ) + (ζ * ((1 + c ^ 2) / 2)) • Ψ‖ ≤ (ζ₁ ^ 3 + ζ₂ ^ 3) * (40 * K ^ 4) := by
      rw [← norm_smul_pos z0.le, e, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (n h1 A1) (n h2 A2))
    refine le_of_mul_le_mul_left (a1.trans ?_) z0
    calc _ ≤ ζ ^ 3 * (40 * K ^ 4) := by gcongr
      _ = _ := by ring
  -- the scalar condition of the difference
  have hβ1 : p (B φ Ψ) = b / 2 := by
    have := H.hb; rw [map_add, ← hsym] at this; linarith
  have hβ2 : p (B Ψ φ) = b / 2 := by rw [← hsym, hβ1]
  have P1 : |p (B u w) + c * ζ * (b * (3 + c ^ 2) / 4)| ≤ 112 * K ^ 6 * ζ ^ 2 * |c| := by
    have e : p (B u w) + c * ζ * (b * (3 + c ^ 2) / 4) =
        p (B φ (y + (ζ * c) • Ψ)) + c * p (B ((u - φ) + (ζ * ((1 + c ^ 2) / 2)) • Ψ) φ) +
          p (B (u - φ) y) := by
      have : B u w = c • B φ φ + B φ y + c • B (u - φ) φ + B (u - φ) y := by
        rw [ew]; simp only [map_add, map_smul, map_sub, sub_apply, smul_sub]; abel
      rw [this]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, H.hpB, hβ1, hβ2]
      ring
    have b1 : |p (B φ (y + (ζ * c) • Ψ))| ≤ K * (K * (1 * (24 * K ^ 4 * ζ ^ 2 * |c|))) :=
      (hp _).trans (by gcongr; exact (hB _ _).trans (by gcongr))
    have b2 : |c * p (B ((u - φ) + (ζ * ((1 + c ^ 2) / 2)) • Ψ) φ)| ≤
        |c| * (K * (K * (40 * K ^ 4 * ζ ^ 2 * 1))) := by
      rw [abs_mul]; gcongr
      exact (hp _).trans (by gcongr; exact (hB _ _).trans (by gcongr))
    have b3 : |p (B (u - φ) y)| ≤ K * (K * (8 * K ^ 2 * ζ * (6 * K ^ 2 * ζ * |c|))) :=
      (hp _).trans (by gcongr; exact (hB _ _).trans (by gcongr))
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add b1 b2) b3).trans (le_of_eq (by ring))))
  have P2 : |p (T u w) - c * ζ * (a * (3 + c ^ 2) / 4)| ≤
      (34 * K ^ 6 * ζ + 1 / 100) * ζ * |c| := by
    have b1 : |p (T u w) - p (T φ (c • φ))| ≤ 34 * K ^ 6 * ζ * ζ * |c| := by
      rw [← map_sub]
      refine (hp _).trans ?_
      have t := T2 u φ w (c • φ) nu2 (nφ.trans one_le_two) nw2 (ncφ.trans (c1.trans one_le_two))
      rw [← hy] at t
      have t2 : (‖u - φ‖ + ‖y‖) * ‖w‖ + ‖y‖ ≤ 34 * K ^ 2 * ζ * |c| := by
        have : ‖y‖ ≤ 6 * K ^ 2 * ζ := ny'.trans (mul_le_of_le_one_right (by positivity) c1)
        calc _ ≤ (8 * K ^ 2 * ζ + 6 * K ^ 2 * ζ) * (2 * |c|) + 6 * K ^ 2 * ζ * |c| := by gcongr
          _ = _ := by ring
      calc _ ≤ K * (K * ζ * (34 * K ^ 2 * ζ * |c|)) := by gcongr; exact t.trans (by gcongr)
        _ = 34 * K ^ 4 * ζ * ζ * |c| := by ring
        _ ≤ _ := by gcongr <;> norm_num [K1]
    have := abs_sub_le (p (T u w)) (p (T φ (c • φ))) (c * ζ * (a * (3 + c ^ 2) / 4))
    linarith
  have P3 : |c| * |Q - ζ ^ 2 * ((b - a) * (3 + c ^ 2) / 4)| ≤
      |c| * (ζ ^ 2 * (146 * K ^ 6 * ζ + 1 / 100)) := by
    have e : c * (Q - ζ ^ 2 * ((b - a) * (3 + c ^ 2) / 4)) =
        -(ζ * ((p (B u w) + c * ζ * (b * (3 + c ^ 2) / 4)) +
          (p (T u w) - c * ζ * (a * (3 + c ^ 2) / 4)))) := by
      rw [mul_sub, ← hpN, hN, map_neg, map_smul, map_add, smul_eq_mul]; ring
    rw [← abs_mul, e, abs_neg, abs_mul, abs_of_pos z0]
    calc _ ≤ ζ * (112 * K ^ 6 * ζ ^ 2 * |c| + (34 * K ^ 6 * ζ + 1 / 100) * ζ * |c|) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add P1 P2)
      _ = _ := by ring
  by_contra hne
  have c0 : 0 < |c| := abs_pos.2 fun h => hne (by rw [h, zero_mul] at hc; linarith)
  have P4 := (abs_le.1 (le_of_mul_le_mul_left P3 c0)).1
  -- the scalar condition at the smaller amplitude
  have up : ∀ {t : ℝ} {e : Y}, 0 < t → t ≤ ζ / 2 → ‖e‖ ≤ 8 * C → GR φ L B S t e = e → t * p e = Q →
      Q ≤ ζ ^ 2 * ((b - a) / 4) + ζ ^ 2 * (135 * K ^ 6 * ζ) := fun {t e} t0 ht ne g q => by
    have x := (abs_le.1 (H.p_sol t0 ((ht.trans (by linarith)).trans hz)
      (small t t0 (by linarith)) ne g)).2
    have x1 : t * p e ≤ t * (t * (b - a) + 135 * C ^ 6 * t ^ 2) := by gcongr; linarith
    have ab : 0 < b - a := by linarith
    calc _ ≤ t * (t * (b - a) + 135 * C ^ 6 * t ^ 2) := q ▸ x1
      _ = t ^ 2 * (b - a) + t ^ 3 * (135 * C ^ 6) := by ring
      _ ≤ (ζ / 2) ^ 2 * (b - a) + ζ ^ 3 * (135 * K ^ 6) := by gcongr; linarith
      _ = _ := by ring
  have P5 : Q ≤ ζ ^ 2 * ((b - a) / 4) + ζ ^ 2 * (135 * K ^ 6 * ζ) := by
    rcases le_total ζ₁ ζ₂ with h | h
    · exact up h1 (by rw [hζ]; linarith) n1 g1 q1
    · exact up h2 (by rw [hζ]; linarith) n2 g2 q2
  have P6 : ζ ^ 2 * ((b - a) * 3 / 4) ≤ ζ ^ 2 * ((b - a) * (3 + c ^ 2) / 4) := by
    have ab : 0 < b - a := by linarith
    have := sq_nonneg c
    gcongr; linarith
  have P7 : ζ ^ 2 * ((b - a) / 2) ≤ ζ ^ 2 * (281 * K ^ 6 * ζ + 1 / 100) := by linarith
  have P8 := le_of_mul_le_mul_left P7 (by positivity)
  linarith

end Red
end FixedWidths
