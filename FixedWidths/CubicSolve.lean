module

public import FixedWidths.Solve

@[expose] public section

/-!
# The abstract reduced equation of third order

A quadratic equation with a small higher order remainder is solved up to one scalar condition. If the
third order coefficient of the scalar condition is negative, then it has a solution of small
positive amplitude for every small positive value of the linear coefficient.
-/

open Set Filter Topology

namespace FixedWidths

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The data of the reduced equation. -/
structure Red (C z : ℝ) (φ : V) (L : Y →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] Y) (S : ℝ → V → V → Y)
    (p : Y →L[ℝ] ℝ) (a b : ℝ) : Prop where
  hC : 1 ≤ C
  hφ : ‖φ‖ ≤ 1
  hL : ∀ y, ‖L y‖ ≤ C * ‖y‖
  hB : ∀ v w, ‖B v w‖ ≤ C * (‖v‖ * ‖w‖)
  hS0 : ∀ ζ, 0 < ζ → ζ ≤ z → ‖S ζ φ φ‖ ≤ C * ζ
  hS : ∀ ζ, 0 < ζ → ζ ≤ z → ∀ u u', ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 →
    ‖S ζ u u - S ζ u' u'‖ ≤ 2 * C * ζ * ‖u - u'‖
  hSc : ∀ u, ‖u‖ ≤ 2 → ContinuousOn (fun ζ => S ζ u u) (Ioc 0 z)
  hp : ∀ y, |p y| ≤ C * ‖y‖
  hpB : p (B φ φ) = 0
  hpS : ∀ ζ, 0 < ζ → ζ ≤ z → |p (S ζ φ φ) - ζ * a| ≤ C * ζ ^ 2
  hb : p (B φ (L (B φ φ)) + B (L (B φ φ)) φ) = b

namespace Red
variable {C z : ℝ} {φ : V} {L : Y →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] Y} {S : ℝ → V → V → Y}
    {p : Y →L[ℝ] ℝ} {a b : ℝ} (H : Red C z φ L B S p a b)

/-- The field. -/
noncomputable def wR (φ : V) (L : Y →L[ℝ] V) (ζ : ℝ) (e : Y) : V := φ + ζ • L e

/-- The right hand side. -/
noncomputable def GR (φ : V) (L : Y →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] Y) (S : ℝ → V → V → Y)
    (ζ : ℝ) (e : Y) : Y :=
  -(B (wR φ L ζ e) (wR φ L ζ e) + S ζ (wR φ L ζ e) (wR φ L ζ e))

include H

lemma norm_corr {ζ : ℝ} (h0 : 0 < ζ) {e : Y} (he : ‖e‖ ≤ 8 * C) :
    ‖ζ • L e‖ ≤ 8 * C ^ 2 * ζ := by
  have C0 : 0 < C := by linarith [H.hC]
  rw [norm_smul_pos h0.le]
  calc _ ≤ ζ * (C * (8 * C)) := by gcongr; exact (H.hL e).trans (by gcongr)
    _ = _ := by ring

lemma norm_wR {ζ : ℝ} (h0 : 0 < ζ) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e : Y} (he : ‖e‖ ≤ 8 * C) :
    ‖wR φ L ζ e‖ ≤ 2 := by
  have h2 := H.norm_corr h0 he
  have C0 : 0 < C ^ 2 := by have := H.hC; positivity
  have := mul_pos C0 h0
  exact (norm_add_le _ _).trans (by linarith [H.hφ])

lemma wR_sub {ζ : ℝ} (h0 : 0 < ζ) (e e' : Y) :
    ‖wR φ L ζ e - wR φ L ζ e'‖ ≤ C * ζ * ‖e - e'‖ := by
  have : wR φ L ζ e - wR φ L ζ e' = ζ • L (e - e') := by
    simp only [wR, map_sub, smul_sub]; abel
  rw [this, norm_smul_pos h0.le]
  calc _ ≤ ζ * (C * ‖e - e'‖) := by gcongr; exact H.hL _
    _ = _ := by ring

lemma B_sub {u u' : V} (hu : ‖u‖ ≤ 2) (hu' : ‖u'‖ ≤ 2) : ‖B u u - B u' u'‖ ≤ 4 * C * ‖u - u'‖ := by
  have C0 : 0 < C := by linarith [H.hC]
  have e : B u u - B u' u' = B (u - u') u + B u' (u - u') := by
    simp only [map_sub, sub_apply]; abel
  rw [e]
  calc _ ≤ C * (‖u - u'‖ * ‖u‖) + C * (‖u'‖ * ‖u - u'‖) :=
        (norm_add_le _ _).trans (add_le_add (H.hB _ _) (H.hB _ _))
    _ ≤ C * (‖u - u'‖ * 2) + C * (2 * ‖u - u'‖) := by gcongr
    _ = _ := by ring

lemma GR_sub {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e e' : Y}
    (he : ‖e‖ ≤ 8 * C) (he' : ‖e'‖ ≤ 8 * C) :
    ‖GR φ L B S ζ e - GR φ L B S ζ e'‖ ≤ 1 / 2 * ‖e - e'‖ := by
  have hC := H.hC
  have C0 : 0 < C := by linarith
  have w1 := H.norm_wR h0 h1 he
  have w2 := H.norm_wR h0 h1 he'
  have w3 := H.wR_sub h0 e e'
  have a1 := H.B_sub w1 w2
  have a2 := H.hS ζ h0 hz _ _ w1 w2
  have hζ : ζ ≤ 1 := by nlinarith [one_le_pow₀ (n := 2) hC]
  simp only [GR]
  generalize wR φ L ζ e = u at *
  generalize wR φ L ζ e' = u' at *
  have : -(B u u + S ζ u u) - -(B u' u' + S ζ u' u') =
      -((B u u - B u' u') + (S ζ u u - S ζ u' u')) := by abel
  rw [this, norm_neg]
  calc _ ≤ 4 * C * ‖u - u'‖ + 2 * C * 1 * ‖u - u'‖ :=
        (norm_add_le _ _).trans (add_le_add a1 (a2.trans (by gcongr)))
    _ = 6 * C * ‖u - u'‖ := by ring
    _ ≤ 6 * C * (C * ζ * ‖e - e'‖) := by gcongr
    _ = (12 * C ^ 2 * ζ) / 2 * ‖e - e'‖ := by ring
    _ ≤ _ := by gcongr

/-- The solution of the complementary equation. -/
lemma exists_sol {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) :
    ∃ e, ‖e‖ ≤ 8 * C ∧ GR φ L B S ζ e = e := by
  have hC := H.hC
  have C0 : 0 < C := by linarith
  set M := 8 * C with hM
  have M0 : 0 < M := by positivity
  have hs : ∀ x : Y, ‖x‖ ≤ 1 → ‖M • x‖ ≤ 8 * C := fun x hx => by
    rw [norm_smul_pos M0.le]; nlinarith
  obtain ⟨x, hx, hf⟩ := exists_fixed_of_ball (fun x : Y => M⁻¹ • GR φ L B S ζ (M • x)) (by
      rw [smul_zero, norm_smul_pos (by positivity)]
      have : ‖GR φ L B S ζ 0‖ ≤ 4 * C := by
        have e : wR φ L ζ 0 = φ := by simp [wR]
        rw [GR, e, norm_neg]
        have b1 := H.hB φ φ
        have b2 : ‖φ‖ * ‖φ‖ ≤ 1 := by nlinarith [H.hφ, norm_nonneg φ]
        have b3 := H.hS0 ζ h0 hz
        have b4 : ζ ≤ 1 := by nlinarith [one_le_pow₀ (n := 2) hC]
        refine (norm_add_le _ _).trans ?_
        nlinarith
      calc _ ≤ M⁻¹ * (4 * C) := by gcongr
        _ = _ := by rw [hM]; field_simp; norm_num) fun x y hx hy => by
      beta_reduce
      rw [← smul_sub, norm_smul_pos (by positivity)]
      have := H.GR_sub h0 hz h1 (hs x hx) (hs y hy)
      rw [← smul_sub, norm_smul_pos M0.le] at this
      calc _ ≤ M⁻¹ * (1 / 2 * (M * ‖x - y‖)) := by gcongr
        _ = _ := by field_simp
  refine ⟨M • x, hs x hx, ?_⟩
  conv_rhs => rw [← hf]
  exact (smul_inv_smul₀ M0.ne' _).symm

lemma sol_unique {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e e' : Y}
    (he : ‖e‖ ≤ 8 * C) (he' : ‖e'‖ ≤ 8 * C) (h : GR φ L B S ζ e = e) (h' : GR φ L B S ζ e' = e') :
    e = e' := by
  have := H.GR_sub h0 hz h1 he he'
  rw [h, h'] at this
  have := norm_nonneg (e - e')
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

/-- The expansion of the scalar condition. -/
lemma p_sol {ζ : ℝ} (h0 : 0 < ζ) (hz : ζ ≤ z) (h1 : 12 * C ^ 2 * ζ ≤ 1) {e : Y}
    (he : ‖e‖ ≤ 8 * C) (h : GR φ L B S ζ e = e) : |p e - ζ * (b - a)| ≤ 135 * C ^ 6 * ζ ^ 2 := by
  have hC := H.hC
  have C0 : 0 < C := by linarith
  have hw := H.norm_wR h0 h1 he
  have hc := H.norm_corr h0 he
  have hφ2 : ‖φ‖ ≤ 2 := by linarith [H.hφ]
  set s := S ζ (wR φ L ζ e) (wR φ L ζ e) with hs
  have hs1 : ‖s - S ζ φ φ‖ ≤ 16 * C ^ 3 * ζ ^ 2 := by
    refine (H.hS ζ h0 hz _ _ hw hφ2).trans ?_
    have : wR φ L ζ e - φ = ζ • L e := by simp [wR]
    rw [this]
    calc _ ≤ 2 * C * ζ * (8 * C ^ 2 * ζ) := by gcongr
      _ = _ := by ring
  have hs2 : ‖s‖ ≤ 3 * C * ζ := by
    have a1 : ‖s‖ ≤ ‖s - S ζ φ φ‖ + ‖S ζ φ φ‖ := by
      have := norm_add_le (s - S ζ φ φ) (S ζ φ φ); rwa [sub_add_cancel] at this
    have a2 := H.hS0 ζ h0 hz
    have a3 : 16 * C ^ 3 * ζ ^ 2 ≤ 2 * C * ζ := by
      have : 16 * C ^ 3 * ζ ^ 2 = 4 / 3 * (C * ζ) * (12 * C ^ 2 * ζ) := by ring
      rw [this]; nlinarith [mul_pos C0 h0]
    linarith
  -- the equation
  have E : e = -B φ φ - ζ • (B φ (L e) + B (L e) φ) - ζ ^ 2 • B (L e) (L e) - s := by
    conv_lhs => rw [← h]
    rw [GR, ← hs]
    simp only [wR, map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
    rw [sq]; abel
  have nLe : ‖L e‖ ≤ 8 * C ^ 2 := (H.hL e).trans (by nlinarith)
  have n1 : ∀ y, ‖B φ (L y) + B (L y) φ‖ ≤ 2 * C ^ 2 * ‖y‖ := fun y => by
    calc _ ≤ C * (‖φ‖ * ‖L y‖) + C * (‖L y‖ * ‖φ‖) :=
          (norm_add_le _ _).trans (add_le_add (H.hB _ _) (H.hB _ _))
      _ ≤ C * (1 * (C * ‖y‖)) + C * ((C * ‖y‖) * 1) := by
          gcongr <;> first | exact H.hφ | exact H.hL y
      _ = _ := by ring
  have n2 : ‖B (L e) (L e)‖ ≤ 64 * C ^ 5 := by
    calc _ ≤ C * (‖L e‖ * ‖L e‖) := H.hB _ _
      _ ≤ C * (8 * C ^ 2 * (8 * C ^ 2)) := by gcongr
      _ = _ := by ring
  set δ := e + B φ φ with hδ
  have nδ : ‖δ‖ ≤ 27 * C ^ 3 * ζ := by
    have eδ : δ = -(ζ • (B φ (L e) + B (L e) φ) + ζ ^ 2 • B (L e) (L e) + s) := by
      rw [hδ]; nth_rewrite 1 [E]; abel
    rw [eδ, norm_neg]
    have a1 : ‖ζ • (B φ (L e) + B (L e) φ)‖ ≤ ζ * (2 * C ^ 2 * (8 * C)) := by
      rw [norm_smul_pos h0.le]; gcongr; exact (n1 e).trans (by gcongr)
    have a2 : ‖ζ ^ 2 • B (L e) (L e)‖ ≤ ζ ^ 2 * (64 * C ^ 5) := by
      rw [norm_smul_pos (by positivity)]; gcongr
    have a3 : ζ ^ 2 * (64 * C ^ 5) ≤ 8 * C ^ 3 * ζ := by
      have : ζ ^ 2 * (64 * C ^ 5) = 16 / 3 * (C ^ 3 * ζ) * (12 * C ^ 2 * ζ) := by ring
      rw [this]; nlinarith [mul_pos (pow_pos C0 3) h0]
    have a4 : C * ζ ≤ C ^ 3 * ζ := by
      gcongr; exact le_self_pow₀ hC (by norm_num)
    have := norm_add₃_le (a := ζ • (B φ (L e) + B (L e) φ)) (b := ζ ^ 2 • B (L e) (L e)) (c := s)
    linarith
  have P : p e - ζ * (b - a) = -(ζ * p (B φ (L δ) + B (L δ) φ)) - ζ ^ 2 * p (B (L e) (L e)) -
      (p (S ζ φ φ) - ζ * a) - p (s - S ζ φ φ) := by
    have e1 : p e = -p (B φ φ) - ζ * p (B φ (L e) + B (L e) φ) - ζ ^ 2 * p (B (L e) (L e)) - p s := by
      conv_lhs => rw [E]
      simp only [map_sub, map_neg, map_smul, smul_eq_mul]
    have e2 : p (B φ (L δ) + B (L δ) φ) = p (B φ (L e) + B (L e) φ) + b := by
      rw [← H.hb, ← map_add]; congr 1
      simp only [hδ, map_add, add_apply]; abel
    rw [e1, e2, H.hpB, map_sub]; ring
  rw [P]
  have q1 : |ζ * p (B φ (L δ) + B (L δ) φ)| ≤ 54 * C ^ 6 * ζ ^ 2 := by
    rw [abs_mul, abs_of_pos h0]
    calc _ ≤ ζ * (C * (2 * C ^ 2 * (27 * C ^ 3 * ζ))) := by
          gcongr; exact (H.hp _).trans (by gcongr; exact (n1 δ).trans (by gcongr))
      _ = _ := by ring
  have q2 : |ζ ^ 2 * p (B (L e) (L e))| ≤ 64 * C ^ 6 * ζ ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ ζ ^ 2 * (C * (64 * C ^ 5)) := by
          gcongr; exact (H.hp _).trans (by gcongr)
      _ = _ := by ring
  have q3 := H.hpS ζ h0 hz
  have q4 : |p (s - S ζ φ φ)| ≤ 16 * C ^ 4 * ζ ^ 2 := by
    calc _ ≤ C * (16 * C ^ 3 * ζ ^ 2) := (H.hp _).trans (by gcongr)
      _ = _ := by ring
  have r1 : C * ζ ^ 2 ≤ C ^ 6 * ζ ^ 2 := by gcongr; exact le_self_pow₀ hC (by norm_num)
  have r2 : C ^ 4 * ζ ^ 2 ≤ C ^ 6 * ζ ^ 2 := by gcongr; norm_num
  rw [abs_le] at q1 q2 q3 q4 ⊢
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]

/-- The solution depends continuously on the amplitude. -/
lemma continuousOn_sol {z' : ℝ} (hz' : z' ≤ z) (h1 : 12 * C ^ 2 * z' ≤ 1) {f : ℝ → Y}
    (hf : ∀ ζ, 0 < ζ → ζ ≤ z' → ‖f ζ‖ ≤ 8 * C ∧ GR φ L B S ζ (f ζ) = f ζ) :
    ContinuousOn f (Ioc 0 z') := by
  have hC := H.hC
  have C0 : 0 < C := by linarith
  intro t ht
  have small : ∀ ζ ∈ Ioc 0 z', 12 * C ^ 2 * ζ ≤ 1 := fun ζ hζ =>
    le_trans (by gcongr; exact hζ.2) h1
  obtain ⟨t1, t2⟩ := hf t ht.1 ht.2
  set u : ℝ → V := fun ζ => wR φ L ζ (f t) with hu
  have hut : ‖u t‖ ≤ 2 := H.norm_wR ht.1 (small t ht) t1
  have cu : Continuous u := by simp only [hu, wR]; fun_prop
  -- the right hand side with the second argument fixed
  set g : ℝ → ℝ := fun ζ => 2 * (4 * C * ‖u ζ - u t‖ + (2 * C * ζ * ‖u ζ - u t‖ +
    ‖S ζ (u t) (u t) - S t (u t) (u t)‖)) with hg
  have cg : ContinuousWithinAt g (Ioc 0 z') t := by
    have c1 : ContinuousWithinAt (fun ζ => S ζ (u t) (u t)) (Ioc 0 z') t :=
      ((H.hSc _ hut) t ⟨ht.1, ht.2.trans hz'⟩).mono (Ioc_subset_Ioc_right hz')
    have c2 : ContinuousWithinAt u (Ioc 0 z') t := cu.continuousWithinAt
    exact ((((c2.sub continuousWithinAt_const).norm).const_mul (4 * C)).add
      (((continuousWithinAt_id.const_mul (2 * C)).mul (c2.sub continuousWithinAt_const).norm).add
        (c1.sub continuousWithinAt_const).norm)).const_mul 2
  have g0 : g t = 0 := by simp [hg]
  have hle : ∀ ζ ∈ Ioc 0 z', ‖f ζ - f t‖ ≤ g ζ := fun ζ hζ => by
    obtain ⟨s1, s2⟩ := hf ζ hζ.1 hζ.2
    have a1 := H.GR_sub hζ.1 (hζ.2.trans hz') (small ζ hζ) s1 t1
    have huz : ‖u ζ‖ ≤ 2 := H.norm_wR hζ.1 (small ζ hζ) t1
    have a2 : ‖GR φ L B S ζ (f t) - GR φ L B S t (f t)‖ ≤ 4 * C * ‖u ζ - u t‖ +
        (2 * C * ζ * ‖u ζ - u t‖ + ‖S ζ (u t) (u t) - S t (u t) (u t)‖) := by
      have e : GR φ L B S ζ (f t) - GR φ L B S t (f t) = -((B (u ζ) (u ζ) - B (u t) (u t)) +
          ((S ζ (u ζ) (u ζ) - S ζ (u t) (u t)) + (S ζ (u t) (u t) - S t (u t) (u t)))) := by
        simp only [GR, hu]; abel
      rw [e, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (H.B_sub huz hut)
        ((norm_add_le _ _).trans (add_le_add_left (H.hS ζ hζ.1 (hζ.2.trans hz') _ _ huz hut) _)))
    have a3 : ‖f ζ - f t‖ ≤ ‖GR φ L B S ζ (f ζ) - GR φ L B S ζ (f t)‖ +
        ‖GR φ L B S ζ (f t) - GR φ L B S t (f t)‖ := by
      have := norm_add_le (GR φ L B S ζ (f ζ) - GR φ L B S ζ (f t))
        (GR φ L B S ζ (f t) - GR φ L B S t (f t))
      rw [sub_add_sub_cancel, s2, t2] at this
      rwa [s2, t2]
    simp only [hg]; linarith
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have := cg.tendsto
  rw [g0] at this
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall hle) this

end Red

/-- **Bifurcation at a negative third order coefficient.** -/
theorem exists_reduced_zero {C z c : ℝ} (hC : 1 ≤ C) (hz : 0 < z) (hc : 0 < c) :
    ∃ ζ₀ > 0, ζ₀ ≤ z ∧ 12 * C ^ 2 * ζ₀ ≤ 1 ∧ ∀ {φ : V} {L : Y →L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] Y}
      {S : ℝ → V → V → Y} {p : Y →L[ℝ] ℝ} {a b : ℝ}, Red C z φ L B S p a b → c ≤ b - a →
      ∀ ζ₁, 0 < ζ₁ → ζ₁ ≤ ζ₀ → ∀ m, 0 < m → 4 * m ≤ c * ζ₁ ^ 2 →
        ∃ ζ, 0 < ζ ∧ ζ ≤ ζ₁ ∧ ∃ e, ‖e‖ ≤ 8 * C ∧ Red.GR φ L B S ζ e = e ∧ ζ * p e = m := by
  have C0 : 0 < C := by linarith
  refine ⟨min z (min (1 / (12 * C ^ 2)) (c / (270 * C ^ 6))), by positivity, min_le_left _ _, ?_, ?_⟩
  · have := (min_le_right z _).trans (min_le_left (1 / (12 * C ^ 2)) (c / (270 * C ^ 6)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  intro φ L B S p a b H hab ζ₁ h0 hζ m m0 hm
  have b1 : ζ₁ ≤ z := hζ.trans (min_le_left _ _)
  have b2 : 12 * C ^ 2 * ζ₁ ≤ 1 := by
    have := hζ.trans ((min_le_right z _).trans (min_le_left (1 / (12 * C ^ 2)) _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have b3 : 270 * C ^ 6 * ζ₁ ≤ c := by
    have := hζ.trans ((min_le_right z _).trans (min_le_right _ (c / (270 * C ^ 6))))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have ex : ∀ ζ, ∃ e, 0 < ζ → ζ ≤ ζ₁ → ‖e‖ ≤ 8 * C ∧ Red.GR φ L B S ζ e = e := fun ζ => by
    by_cases h : 0 < ζ ∧ ζ ≤ ζ₁
    · obtain ⟨e, he⟩ := H.exists_sol h.1 (h.2.trans b1) (le_trans (by gcongr; exact h.2) b2)
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using ex
  have cf := H.continuousOn_sol b1 b2 hf
  set ζ₂ := min ζ₁ (m / (16 * C ^ 2)) with hζ₂
  have z20 : 0 < ζ₂ := by positivity
  have z21 : ζ₂ ≤ ζ₁ := min_le_left _ _
  have z22 : 16 * C ^ 2 * ζ₂ ≤ m := by
    have := min_le_right ζ₁ (m / (16 * C ^ 2))
    rw [← hζ₂, le_div_iff₀ (by positivity)] at this; linarith
  have cF : ContinuousOn (fun ζ => ζ * p (f ζ)) (Icc ζ₂ ζ₁) :=
    continuousOn_id.mul (p.continuous.comp_continuousOn
      (cf.mono fun ζ hζ => ⟨z20.trans_le hζ.1, hζ.2⟩))
  have lo : ζ₂ * p (f ζ₂) ≤ m := by
    have h1 := (le_abs_self _).trans ((H.hp (f ζ₂)).trans
      (mul_le_mul_of_nonneg_left (hf ζ₂ z20 z21).1 C0.le))
    calc _ ≤ ζ₂ * (C * (8 * C)) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (pow_pos C0 2) z20]
  have hi : m ≤ ζ₁ * p (f ζ₁) := by
    have h1 := (abs_le.1 (H.p_sol h0 b1 b2 (hf ζ₁ h0 le_rfl).1 (hf ζ₁ h0 le_rfl).2)).1
    have h2 : ζ₁ * c / 2 ≤ p (f ζ₁) := by
      have h3 : ζ₁ * c ≤ ζ₁ * (b - a) := by gcongr
      have h4 : 135 * C ^ 6 * ζ₁ ^ 2 ≤ ζ₁ * c / 2 := by nlinarith
      linarith
    nlinarith
  obtain ⟨ζ, hζm, he⟩ := intermediate_value_Icc z21 cF ⟨lo, hi⟩
  have z0 := z20.trans_le hζm.1
  exact ⟨ζ, z0, hζm.2, f ζ, (hf ζ z0 hζm.2).1, (hf ζ z0 hζm.2).2, he⟩

end FixedWidths
