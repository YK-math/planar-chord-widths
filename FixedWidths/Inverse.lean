module

public import FixedWidths.Multiplier
public import FixedWidths.Mixed

@[expose] public section

/-!
# The inverse of the linearised operator off the resonance

If `Φ_{2h} = 0`, the linearised operator can be inverted on functions without the frequency `2h`,
with a loss of one factor `j = 2h` from continuous functions to scaled two-jets.
-/

open Real MeasureTheory Set

namespace FixedWidths

/-- `Φ_l + l²/2` is nonincreasing on the even degrees. -/
lemma Phi_gap_ge {q : ℝ} (hq : 2 < q) {l : ℕ} (hl : Even l) :
    2 * ((l:ℝ) + 1) ≤ Phi q l - Phi q (l + 2) := by
  have h := Phi_gap hq l
  have h0 : (0:ℝ) ≤ l := l.cast_nonneg
  have hd : 0 < q + 1 + 2 * (l:ℝ) := by linarith
  have key : 1 / 2 ≤ 1 + (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by
    rcases le_total (2 * (l:ℝ)) (q - 1) with h1 | h1
    · have := div_nonneg (step_nonneg hq hl h1) hd.le
      linarith
    · have h2 := (abs_le.mp (abs_step_le hq l)).1
      have : -(1 / 2) ≤ (T q l - T q (l + 1)) / (q + 1 + 2 * l) := by
        rw [le_div_iff₀ hd]; linarith
      linarith
  rw [h]; nlinarith

lemma Phi_sub_ge {q : ℝ} (hq : 2 < q) (a d : ℕ) :
    ((2 * (a + d) : ℕ) : ℝ) ^ 2 - ((2 * a : ℕ) : ℝ) ^ 2 ≤
      2 * (Phi q (2 * a) - Phi q (2 * (a + d))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := Phi_gap_ge hq (even_two_mul (a + d))
    rw [show 2 * (a + (d + 1)) = 2 * (a + d) + 2 by ring]
    push_cast at *; nlinarith

/-- The spectral gap at the resonance. -/
lemma Phi_abs_ge {q : ℝ} (hq : 2 < q) {h : ℕ} (hr : Phi q (2 * h) = 0) (n : ℕ) :
    |(2 * (n:ℝ)) ^ 2 - (2 * h) ^ 2| ≤ 2 * |Phi q (2 * n)| := by
  rcases le_total h n with hn | hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := Phi_sub_ge hq h d
    rw [hr] at this
    push_cast at *
    rw [abs_of_nonneg (by nlinarith [(h.cast_nonneg : (0:ℝ) ≤ h), (d.cast_nonneg : (0:ℝ) ≤ d)])]
    linarith [neg_le_abs (Phi q (2 * (h + d)))]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := Phi_sub_ge hq n d
    rw [hr] at this
    push_cast at *
    rw [abs_sub_comm,
      abs_of_nonneg (by nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n), (d.cast_nonneg : (0:ℝ) ≤ d)])]
    linarith [le_abs_self (Phi q (2 * n))]

/-- `∑ 1/n²` over the nonzero integers. -/
noncomputable def sqSum : ℝ := ∑' n : ℤ, 1 / (n:ℝ) ^ 2

lemma sqSum_nonneg : 0 ≤ sqSum := tsum_nonneg fun n => by positivity

lemma sum_shift_le (u : Finset ℤ) (a : ℤ) : ∑ n ∈ u, 1 / ((n:ℝ) + a) ^ 2 ≤ sqSum := by
  have hs : Summable fun n : ℤ => 1 / (n:ℝ) ^ 2 := Real.summable_one_div_int_pow.mpr one_lt_two
  have h1 : Summable fun n : ℤ => 1 / (((n + a : ℤ)):ℝ) ^ 2 :=
    (Equiv.addRight a).summable_iff.mpr hs
  have h2 := (Equiv.addRight a).tsum_eq (fun n : ℤ => 1 / (n:ℝ) ^ 2)
  refine le_trans ?_ ((h1.sum_le_tsum u fun _ _ => by positivity).trans h2.le)
  exact (Finset.sum_congr rfl fun n _ => by push_cast; rfl).le

/-- The constant of the multipliers. -/
noncomputable def invA : ℝ := 2 * sqSum + 1

lemma invA_pos : 0 < invA := by unfold invA; linarith [sqSum_nonneg]

lemma isMult_of_le {l : ℤ → ℂ} {h : ℕ} (hh : 1 ≤ h)
    (hl : ∀ n : ℤ, ‖l n‖ ^ 2 ≤ (2 * (h:ℝ)) ^ 2 *
      (1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2)) :
    IsMult l (invA * (2 * h)) where
  nonneg := by have := invA_pos; positivity
  le u := by
    have h0 := sqSum_nonneg
    calc _ ≤ ∑ n ∈ u, (2 * (h:ℝ)) ^ 2 *
          (1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2) :=
          Finset.sum_le_sum fun n _ => hl n
      _ = (2 * (h:ℝ)) ^ 2 * (∑ n ∈ u, 1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 +
          ∑ n ∈ u, 1 / ((n:ℝ) + (h:ℤ)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 * (h:ℝ)) ^ 2 * (sqSum + sqSum) := by
          gcongr <;> exact sum_shift_le u _
      _ ≤ (2 * (h:ℝ)) ^ 2 * invA ^ 2 := by
          gcongr; unfold invA; nlinarith
      _ = _ := by ring

/-- The inverse symbol, zero at the resonance. -/
noncomputable def muS (q : ℝ) (h : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs = h then 0 else (2 * h) ^ 2 / Phi q (2 * n).natAbs

lemma muS_neg (q : ℝ) (h : ℕ) (n : ℤ) : muS q h (-n) = muS q h n := by
  simp [muS]

lemma muS_bound {q : ℝ} (hq : 2 < q) {h : ℕ} (hh : 1 ≤ h) (hr : Phi q (2 * h) = 0) (n : ℤ) :
    ((1 + |2 * (n:ℝ) / (2 * h)|) * |muS q h n|) ^ 2 ≤ (2 * (h:ℝ)) ^ 2 *
      (1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0:ℝ) < h := by linarith
  unfold muS
  split_ifs with hn
  · simp; positivity
  have e : (2 * n).natAbs = 2 * n.natAbs := by simp [Int.natAbs_mul]
  rw [e]
  have g := Phi_abs_ge hq hr n.natAbs
  have hN : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hN] at g
  set N := |(n:ℝ)| with hNdef
  have hN0 : 0 ≤ N := abs_nonneg _
  have hne : N ≠ h := by rw [← hN]; exact_mod_cast hn
  have hd : 0 < |N - h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have g2 : 2 * (N + h) * |N - h| ≤ |Phi q (2 * n.natAbs)| := by
    have : |(2 * N) ^ 2 - (2 * h) ^ 2| = 4 * (N + h) * |N - h| := by
      rw [show (2 * N) ^ 2 - (2 * (h:ℝ)) ^ 2 = 4 * (N + h) * (N - h) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    linarith
  have hP : 0 < |Phi q (2 * n.natAbs)| := lt_of_lt_of_le (by positivity) g2
  have b1 : (1 + |2 * (n:ℝ) / (2 * h)|) * |(2 * (h:ℝ)) ^ 2 / Phi q (2 * n.natAbs)| ≤
      2 * h / |N - h| := by
    have : |2 * (n:ℝ) / (2 * h)| = N / h := by
      rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hh0, ← hNdef]; field_simp
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (2 * (h:ℝ)) ^ 2)]
    calc _ = 4 * h * (N + h) / |Phi q (2 * n.natAbs)| := by field_simp; ring
      _ ≤ 4 * h * (N + h) / (2 * (N + h) * |N - h|) := by gcongr
      _ = _ := by field_simp; ring
  have b2 : 1 / (N - h) ^ 2 ≤ 1 / ((n:ℝ) + (-(h:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (h:ℤ)) ^ 2 := by
    push_cast
    rcases abs_cases (n:ℝ) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hNdef, e, ← sub_eq_add_neg]; linarith [show 0 ≤ 1 / ((n:ℝ) + h) ^ 2 by positivity]
    · rw [hNdef, e, show (-(n:ℝ) - h) ^ 2 = (n + h) ^ 2 by ring]
      linarith [show 0 ≤ 1 / ((n:ℝ) + -h) ^ 2 by positivity]
  calc _ ≤ (2 * h / |N - h|) ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
    _ = (2 * (h:ℝ)) ^ 2 * (1 / (N - h) ^ 2) := by rw [div_pow, sq_abs]; ring
    _ ≤ _ := by gcongr

section
variable {q : ℝ} (hq : 2 < q) {h : ℕ} (hh : 1 ≤ h) (hr : Phi q (2 * h) = 0)
include hq hh hr

lemma mult1 : IsMult (fun n => (muS q h n : ℂ)) (invA * (2 * h)) :=
  isMult_of_le hh fun n => (muS_bound hq hh hr n).trans' (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) ?_) 2
    linarith [abs_nonneg (2 * (n:ℝ) / (2 * h))])

lemma mult2 : IsMult (fun n => ((2 * (n:ℝ) / (2 * h) * muS q h n : ℝ) : ℂ) * Complex.I)
    (invA * (2 * h)) :=
  isMult_of_le hh fun n => (muS_bound hq hh hr n).trans' (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) 2
    linarith [abs_nonneg (2 * (n:ℝ) / (2 * h))])

end

/-- The projection to the frequency `2h`. -/
lemma multP (h : ℕ) : IsMult (fun n => if n.natAbs = h then 1 else 0) 2 where
  nonneg := by norm_num
  le u := by
    have e : ∀ n : ℤ, ‖(if n.natAbs = h then (1:ℂ) else 0)‖ ^ 2 =
        if n.natAbs = h then (1:ℝ) else 0 := fun n => by split_ifs <;> simp
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (u.filter fun n => n.natAbs = h) ⊆ {(h:ℤ), -(h:ℤ)} := fun n hn => by
      have := (Finset.mem_filter.mp hn).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := (Finset.card_le_card this).trans Finset.card_le_two
    have : ((u.filter fun n => n.natAbs = h).card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith

/-- The projection operator. -/
noncomputable def prP (h : ℕ) : YS →L[ℝ] YS := (multP h).mulR

lemma prP_cosY (h : ℕ) (n : ℤ) (a : ℝ) :
    prP h (cosY n a) = if n.natAbs = h then cosY n a else 0 := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change prP h (cosY n a) (x : Circ) = _
  rw [prP, (multP h).mulR_cosY n a x (by simp only [Int.natAbs_neg]; split_ifs <;> simp)]
  split_ifs
  · rw [one_mul, Complex.exp_ofReal_mul_I_re]; rfl
  · simp

/-- The first coefficient at the frequency `2h`. -/
noncomputable def p1 (h : ℕ) : YS →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ((0:ℝ) : Circ)).comp (prP h)
/-- The second coefficient at the frequency `2h`. -/
noncomputable def p2 (h : ℕ) : YS →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ((π / (4 * h) : ℝ) : Circ)).comp (prP h)

lemma p1_cosY (h : ℕ) (n : ℤ) (a : ℝ) :
    p1 h (cosY n a) = if n.natAbs = h then cos a else 0 := by
  change prP h (cosY n a) ((0:ℝ) : Circ) = _
  rw [prP_cosY]; split_ifs
  · rw [cosY_coe, mul_zero, zero_add]
  · rfl

lemma p2_cosY {h : ℕ} (hh : 1 ≤ h) (n : ℤ) (a : ℝ) :
    p2 h (cosY n a) = if n = h then -sin a else if n = -h then sin a else 0 := by
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  change prP h (cosY n a) ((π / (4 * h) : ℝ) : Circ) = _
  rw [prP_cosY]
  by_cases h1 : n = h
  · subst h1
    rw [ite_eq_left (by simp), ite_eq_left rfl, cosY_coe]
    rw [show 2 * ((h:ℤ):ℝ) * (π / (4 * h)) + a = a + π / 2 by push_cast; field_simp; ring,
      cos_add_pi_div_two]
  by_cases h2 : n = -h
  · subst h2
    rw [ite_eq_left (by simp), ite_eq_right h1, ite_eq_left rfl, cosY_coe]
    rw [show 2 * ((-(h:ℤ) : ℤ):ℝ) * (π / (4 * h)) + a = a - π / 2 by
      push_cast; field_simp; ring, cos_sub_pi_div_two]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; rfl

lemma prP_eq {h : ℕ} (hh : 1 ≤ h) (G : YS) :
    prP h G = p1 h G • cosY h 0 + p2 h G • cosY h (-(π / 2)) := by
  have : prP h = (p1 h).smulRight (cosY h 0) + (p2 h).smulRight (cosY h (-(π / 2))) := by
    refine ext_cosY fun n a => ?_
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, prP_cosY, p1_cosY, p2_cosY hh]
    by_cases h1 : n = h
    · subst h1
      simp only [Int.natAbs_natCast, ite_true]
      ext x
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      change cos (2 * (h:ℤ) * x + a) = cos a * cos (2 * (h:ℤ) * x + 0) +
        -sin a * cos (2 * (h:ℤ) * x + -(π / 2))
      rw [cos_add, add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two]; ring
    by_cases h2 : n = -h
    · subst h2
      simp only [Int.natAbs_neg, Int.natAbs_natCast, ite_true, ite_eq_right h1]
      ext x
      induction x using QuotientAddGroup.induction_on with | H x => ?_
      change cos (2 * ((-(h:ℤ) : ℤ):ℝ) * x + a) = cos a * cos (2 * (h:ℤ) * x + 0) +
        sin a * cos (2 * (h:ℤ) * x + -(π / 2))
      rw [add_zero, ← sub_eq_add_neg, cos_sub_pi_div_two, Int.cast_neg,
        show 2 * -((h:ℤ):ℝ) * x + a = a - 2 * (h:ℤ) * x by ring, cos_sub]
    · have h3 : ¬ n.natAbs = h := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, zero_smul, add_zero]
  rw [this]; rfl

lemma norm_prP_le (h : ℕ) (G : YS) : ‖prP h G‖ ≤ 2 * ‖G‖ := (multP h).norm_mulR_le G

lemma abs_p1_le (h : ℕ) (G : YS) : |p1 h G| ≤ 2 * ‖G‖ :=
  ((prP h G).norm_coe_le_norm _).trans (norm_prP_le h G)
lemma abs_p2_le (h : ℕ) (G : YS) : |p2 h G| ≤ 2 * ‖G‖ :=
  ((prP h G).norm_coe_le_norm _).trans (norm_prP_le h G)

end FixedWidths
