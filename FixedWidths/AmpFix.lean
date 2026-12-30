module

public import FixedWidths.AmpRes

@[expose] public section

/-!
# The fixed point of the projected equation

A map of a ball for the size `SB` which halves the size of differences has a unique fixed point.
We solve the equation of the amplified pair modulo the frequencies `1` and `j`.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

section SB
variable {j : ℕ} {s s' : ℝ} {g g' : YS}

lemma SB.s0 (h : SB j s g) : 0 ≤ s := (norm_nonneg _).trans h.b

lemma SB.mono (h : SB j s g) (hs : s ≤ s') : SB j s' g :=
  ⟨h.b.trans hs, fun n hn b => (h.c n hn b).trans (by gcongr)⟩

lemma SB.add (h : SB j s g) (h' : SB j s' g') : SB j (s + s') (g + g') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.b h'.b), fun n hn b => ?_⟩
  rw [map_add]
  calc _ ≤ (j:ℝ) ^ 2 * (|CF n b g| + |CF n b g'|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith [h.c n hn b, h'.c n hn b]

lemma SB.neg (h : SB j s g) : SB j s (-g) := by
  refine ⟨(norm_neg g).trans_le h.b, fun n hn b => ?_⟩
  rw [map_neg, abs_neg]; exact h.c n hn b

lemma SB.sub (h : SB j s g) (h' : SB j s' g') : SB j (s + s') (g - g') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

/-- Removal of the frequencies `1` and `j`. -/
lemma SB.q (h : SB j s g) : SB j (3 * s) (g - Pr j g) := by
  refine ⟨(norm_sub_le _ _).trans (by linarith [norm_Pr_le j g, h.b]), fun n hn b => ?_⟩
  have h1 := h.c n hn b
  have h0 := h.s0
  have h2 : 0 ≤ (n:ℝ) ^ 2 * s := by positivity
  rw [map_sub, CF_Pr]
  split_ifs
  · simp; linarith
  · rw [zero_mul, sub_zero]; linarith

/-- The size is controlled by the sup norm. -/
lemma SB.triv (hj : 1 ≤ j) (g : YS) : SB j (2 * π * (j:ℝ) ^ 2 * ‖g‖) g := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hg := norm_nonneg g
  have h1 : (1:ℝ) ≤ (j:ℝ) ^ 2 := one_le_pow₀ hj'
  have h2 : (1:ℝ) ≤ 2 * π * (j:ℝ) ^ 2 := by nlinarith [pi_gt_three]
  refine ⟨le_mul_of_one_le_left hg h2, fun n hn b => ?_⟩
  have h3 : (1:ℝ) ≤ (n:ℝ) ^ 2 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs this
    rw [← sq_abs]; exact one_le_pow₀ this
  calc _ ≤ (j:ℝ) ^ 2 * (2 * π * ‖g‖) := by gcongr; exact abs_CF_le n b g
    _ = 2 * π * (j:ℝ) ^ 2 * ‖g‖ := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) h3

lemma SB.lim {f : ℕ → YS} (h : ∀ k, SB j s (f k)) (hf : Tendsto f atTop (𝓝 g)) : SB j s g :=
  ⟨le_of_tendsto hf.norm (Eventually.of_forall fun k => (h k).b), fun n hn b =>
    le_of_tendsto (((((CF n b).continuous.tendsto g).comp hf).abs).const_mul _) (Eventually.of_forall fun k => (h k).c n hn b)⟩

variable {Ψ Ψ' : YS → YS} {r : ℝ}

/-- Two approximate fixed points. -/
theorem fix_close (hj : 1 ≤ j) (hc : ∀ g g' s, SB j r g → SB j r g' → SB j s (g - g') → SB j (s / 2) (Ψ g - Ψ g'))
    (h : SB j r g) (h' : SB j r g') (e : Ψ g = g) (e' : Ψ' g' = g') :
    ‖g - g'‖ ≤ 2 * (2 * π * (j:ℝ) ^ 2 * ‖Ψ g' - Ψ' g'‖) := by
  set η := 2 * π * (j:ℝ) ^ 2 * ‖Ψ g' - Ψ' g'‖
  have k : ∀ k : ℕ, SB j (2 * r / 2 ^ k + 2 * η) (g - g') := fun k => by
    induction k with
    | zero => exact (h.sub h').mono (by have : 0 ≤ η := by positivity
                                        simp; linarith)
    | succ k ih =>
      have := (hc g g' _ h h' ih).add (SB.triv hj (Ψ g' - Ψ' g'))
      have e2 : Ψ g - Ψ g' + (Ψ g' - Ψ' g') = g - g' := by rw [sub_add_sub_cancel, e, e']
      rw [e2] at this
      exact this.mono (le_of_eq (by change _ + η = _; rw [pow_succ]; field_simp; ring))
  have t : Tendsto (fun k : ℕ => 2 * r / 2 ^ k + 2 * η) atTop (𝓝 (0 + 2 * η)) :=
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).add_const _
  rw [zero_add] at t
  exact ge_of_tendsto t (Eventually.of_forall fun n => (k n).b)

/-- Existence of the fixed point. -/
theorem fix_exists (hj : 1 ≤ j) (hr : 0 ≤ r) (h0 : SB j (r / 2) (Ψ 0))
    (hc : ∀ g g' s, SB j r g → SB j r g' → SB j s (g - g') → SB j (s / 2) (Ψ g - Ψ g')) :
    ∃ g, SB j r g ∧ Ψ g = g := by
  have z : SB j r 0 := ⟨by simpa using hr, fun n _ b => by rw [map_zero]; simp; positivity⟩
  have mp : ∀ g, SB j r g → SB j r (Ψ g) := fun g hg => by
    have := (hc g 0 r hg z (by simpa using hg)).add h0
    rw [sub_add_cancel, add_halves] at this; exact this
  let f : ℕ → YS := fun k => Ψ^[k] 0
  have fs : ∀ k, f (k + 1) = Ψ (f k) := fun k => Function.iterate_succ_apply' _ _ _
  have hf : ∀ k, SB j r (f k) := fun k => by
    induction k with
    | zero => exact z
    | succ k ih => rw [fs]; exact mp _ ih
  have hd : ∀ k, SB j (r / 2 / 2 ^ k) (f (k + 1) - f k) := fun k => by
    induction k with
    | zero => simpa [f] using h0
    | succ k ih =>
      have := hc _ _ _ (hf (k + 1)) (hf k) ih
      rw [← fs, ← fs] at this
      exact this.mono (le_of_eq (by rw [pow_succ]; field_simp))
  have hC : CauchySeq f := cauchySeq_of_le_geometric_two (C := r) fun k => by
    rw [dist_comm, dist_eq_norm]; exact (hd k).b
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  have hgr : SB j r g := SB.lim hf hg
  refine ⟨g, hgr, ?_⟩
  have t1 : Tendsto (fun k => f (k + 1)) atTop (𝓝 g) := (tendsto_add_atTop_iff_nat 1).2 hg
  have t2 : Tendsto (fun k => f (k + 1)) atTop (𝓝 (Ψ g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t3 : Tendsto (fun k => 2 * π * (j:ℝ) ^ 2 * ‖f k - g‖ / 2) atTop (𝓝 (2 * π * (j:ℝ) ^ 2 * 0 / 2)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 hg).const_mul _).div_const _
    rw [mul_zero, zero_div] at t3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t3
    rw [fs]; exact (hc _ _ _ (hf k) hgr (SB.triv hj _)).b
  exact tendsto_nhds_unique t2 t1

end SB

namespace Amp
variable {p : ℝ} {j : ℕ} (H : Amp (2 * p + 3) j) (R : Reg j p)

/-- The smallness conditions. -/
structure Ok (v : Jet) (e D B : ℝ) : Prop where
  sv : SJ j D v
  D1 : 6 * D ≤ 1
  e0 : 0 < e
  B0 : 0 < B
  eB : e * (1 + 3 * B) ≤ D
  hB : ∀ g, SJ j (B * ‖g‖) (H.LamJ g)
  sm : 12 * eeK * D * lamK * j ≤ 1

/-- The map of the projected equation. -/
noncomputable def PsiE (v : Jet) (e : ℝ) (g : YS) : YS := -(H.EE R v e g - Pr j (H.EE R v e g))

include R in
omit H in
lemma cosJ_one (a : ℝ) : SJ j 1 (cosJ j a) := by
  have := cosJ_SJ (n := (j:ℤ)) R.j0 le_rfl (by simp) a
  simpa using this

include H in
lemma wJ_lin (g g' : YS) : H.wJ g = (H.wJ g').lin 1 (H.LamJ (g - g')) := by
  have := H.lin_LamJ g' (g - g') 1
  rw [one_smul, add_sub_cancel] at this
  rw [wJ, wJ, this]
  exact ext' fun t => by simp; ring

include H in
lemma wJ_zero : H.wJ 0 = cosJ j 0 := by
  rw [wJ, H.LamJ_zero]; exact ext' fun t => by simp

variable {H} {v : Jet} {e D B : ℝ} (O : H.Ok v e D B)
include O

lemma Ok.D0 : 0 < D := (mul_pos O.e0 (by linarith [O.B0])).trans_le O.eB

include R in
lemma Ok.wJ_SJ {g : YS} (hg : ‖g‖ ≤ 1) : SJ j (1 + B) (H.wJ g) := by
  have hB := O.B0
  exact ((cosJ_one R 0).lin (O.hB g) 1).mono (by rw [abs_one, one_mul]; nlinarith) R.j0.le

/-- The segment conditions. -/
lemma Ok.cl {w z : Jet} (h : ∀ x ∈ Icc (0:ℝ) 1, SJ j (1 + 3 * B) (w.lin x z)) :
    Cl j e (2 * D) v (const 0) w z := by
  have hD := O.D0
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have k : ∀ e' : ℝ, |e'| = e → ∀ x ∈ Icc (0:ℝ) 1, SJ j (2 * D) (v.lin e' (w.lin x z)) := fun e' he x hx =>
    (O.sv.lin (h x hx) e').mono (by rw [he]; linarith [O.eB]) hj
  have k1 := k e (abs_of_pos O.e0)
  have k2 := k (-e) (by rw [abs_neg, abs_of_pos O.e0])
  have z : ∀ u : Jet, u.lin (-1) (const 0) = u := fun u => ext' fun t => by simp
  have m : 2 * D ≤ 1 / 3 := by linarith [O.D1]
  exact ⟨⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩, fun x hx => (k1 x hx).mono m hj,
    fun x hx => (k2 x hx).mono m hj, fun x hx => by rw [z]; exact k1 x hx, fun x hx => by rw [z]; exact k2 x hx⟩

omit O in
lemma EE_half (v : Jet) (e θ : ℝ) (g : YS) : H.EE R v e g ((θ / 2 : ℝ) : Circ) =
    Tq p j e v (H.wJ g) θ - NN j p (const 0) (H.LamJ g) θ := by
  rw [H.NN_LamJ R, ← TY_half R]; rfl

/-- The remainder at zero. -/
lemma Ok.EE_zero : SB j (4 * eeK * D) (H.EE R v e 0) := by
  have hj := R.j0.le
  have hB := O.B0
  have c : Cl j e (2 * D) v (const 0) (const 0) (cosJ j 0) := O.cl fun x hx =>
    ((SJ.lin (D := 0) ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩ (cosJ_one R 0) x)).mono (by
      rw [abs_of_nonneg hx.1]; linarith [hx.2]) hj
  refine (sb_of R O.e0.ne' c ((cosJ_one R 0).mb R.j1) fun θ => ?_).mono (le_of_eq (by ring))
  have e1 : (const 0).lin 1 (cosJ j 0) = cosJ j 0 := ext' fun t => by simp
  have n0 : NN j p (const 0) (cosJ j 0) θ = 0 := by
    have := NN_zero_cosJ R (j:ℤ) 0 θ
    rw [Int.natAbs_natCast, H.root, zero_div, zero_mul] at this
    exact this
  rw [EE_half, e1, n0, Tq_zero, H.wJ_zero, H.LamJ_zero, NN_const_zero]; ring

/-- The remainder on differences. -/
lemma Ok.EE_sub {g g' : YS} {s : ℝ} (hg : ‖g‖ ≤ 1) (hg' : ‖g'‖ ≤ 1) (hs : SB j s (g - g')) :
    SB j (eeK * (2 * D) * (lamK * j * s)) (H.EE R v e g - H.EE R v e g') := by
  have hj := R.j0.le
  have hB := O.B0
  have hd : ‖g - g'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have c : Cl j e (2 * D) v (const 0) (H.wJ g') (H.LamJ (g - g')) := O.cl fun x hx =>
    ((O.wJ_SJ R hg').lin (O.hB (g - g')) x).mono (by
      rw [abs_of_nonneg hx.1]
      have : x * (B * ‖g - g'‖) ≤ 1 * (B * 2) := by gcongr; exact hx.2
      linarith) hj
  refine sb_of R O.e0.ne' c (H.LamJ_MB hs) fun θ => ?_
  change H.EE R v e g _ - H.EE R v e g' _ = _
  rw [EE_half, EE_half, ← H.wJ_lin]
  have := NN_LamJ H R (g - g') θ
  rw [this, NN_LamJ H R, NN_LamJ H R, map_sub]
  change _ = _ - (g _ - g' _ - (Pr j g _ - Pr j g' _)); ring

/-- The radius of the ball. -/
lemma Ok.r1 : 24 * eeK * D ≤ 1 := by
  have h := O.sm
  have h1 := eeK_pos
  have h2 := O.D0
  have hj := H.r2
  have h3 : (70:ℝ) ≤ lamK := by unfold lamK; linarith [invA_pos]
  have h4 : 0 < eeK * D := by positivity
  nlinarith [mul_le_mul h3 hj (by norm_num) (by linarith)]

lemma Ok.contr {g g' : YS} {s : ℝ} (hg : SB j (24 * eeK * D) g) (hg' : SB j (24 * eeK * D) g') (hs : SB j s (g - g')) :
    SB j (s / 2) (H.PsiE R v e g - H.PsiE R v e g') := by
  have h := (O.EE_sub R (hg.b.trans O.r1) (hg'.b.trans O.r1) hs).q.neg
  have e1 : H.PsiE R v e g - H.PsiE R v e g' =
      -(H.EE R v e g - H.EE R v e g' - Pr j (H.EE R v e g - H.EE R v e g')) := by
    rw [PsiE, PsiE, map_sub]; abel
  rw [e1]
  refine h.mono ?_
  have := mul_le_mul_of_nonneg_right O.sm hs.s0
  linarith

/-- **Solution of the projected equation.** -/
theorem Ok.exists_fix : ∃ g, SB j (24 * eeK * D) g ∧ H.PsiE R v e g = g := by
  have := eeK_pos; have := O.D0
  refine fix_exists (by have := H.j2; omega) (by positivity) ?_ fun g g' s hg hg' hs => O.contr R hg hg' hs
  exact ((O.EE_zero R).q.neg).mono (le_of_eq (by ring))

/-- At a fixed point the quotient has only the frequencies `1` and `j`. -/
lemma Ok.fix_eq {g : YS} (h : H.PsiE R v e g = g) :
    Pr j g = 0 ∧ TY R v (H.wJ g) e = Pr j (TY R v (H.wJ g) e) := by
  have idem : ∀ g, Pr j (Pr j g) = Pr j g := fun g => by
    have : (Pr j).comp (Pr j) = Pr j := ext_cosY fun n a => by
      change Pr j (Pr j (cosY n a)) = Pr j (cosY n a)
      rw [Pr_cosY, map_smul, Pr_cosY]; split_ifs <;> simp
    exact congrArg (fun f : YS →L[ℝ] YS => f g) this
  have h1 : Pr j g = 0 := by
    rw [← h, PsiE, map_neg, map_sub, idem, sub_self, neg_zero]
  refine ⟨h1, ?_⟩
  have h2 : H.EE R v e g = TY R v (H.wJ g) e - g := by rw [EE, h1, sub_zero]
  rw [PsiE, h2, map_sub, h1, sub_zero] at h
  have h3 := congrArg Neg.neg h
  rw [neg_neg] at h3
  have : TY R v (H.wJ g) e - Pr j (TY R v (H.wJ g) e) = 0 := by
    calc _ = (TY R v (H.wJ g) e - g - Pr j (TY R v (H.wJ g) e)) + g := by abel
      _ = 0 := by rw [h3, neg_add_cancel]
  exact sub_eq_zero.1 this

end Amp
end FixedWidths
