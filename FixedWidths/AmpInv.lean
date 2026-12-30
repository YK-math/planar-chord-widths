module

public import FixedWidths.OddMult
public import FixedWidths.NYBound
public import FixedWidths.Lambda

@[expose] public section

/-!
# Multipliers on the full frequency range

Here the circle of length `π` carries the half angle, so that `cosY n a` is `cos (n θ + a)`
with `θ = 2 x` and all integer frequencies occur. We bound the symbols of the inverse of the
linearised operator: the even part and the high odd part have the size given by the spectral gap,
and the low odd part is a finite sum which is controlled by weighted coefficients.
-/

open Real MeasureTheory Set

namespace FixedWidths

lemma isMult_gap {l : ℤ → ℂ} {j : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ n : ℤ, n.natAbs = j → l n = 0) (hl : ∀ n : ℤ, ‖l n‖ * |(n.natAbs : ℝ) - j| ≤ A) :
    IsMult l (invA * A) where
  nonneg := by have := invA_pos; positivity
  le u := by
    have hs := sqSum_nonneg
    have key : ∀ n : ℤ, ‖l n‖ ^ 2 ≤ A ^ 2 * (1 / ((n:ℝ) + (-(j:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (j:ℤ)) ^ 2) := by
      intro n
      by_cases hn : n.natAbs = j
      · rw [h0 n hn]; simp; positivity
      have hN : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have hne : (n.natAbs : ℝ) ≠ j := by exact_mod_cast hn
      have hd : 0 < |(n.natAbs : ℝ) - j| := abs_pos.2 (sub_ne_zero.2 hne)
      have b1 : ‖l n‖ ≤ A / |(n.natAbs : ℝ) - j| := (le_div_iff₀ hd).2 (hl n)
      have b2 : 1 / ((n.natAbs : ℝ) - j) ^ 2 ≤ 1 / ((n:ℝ) + (-(j:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (j:ℤ)) ^ 2 := by
        rw [hN]; push_cast
        rcases abs_cases (n:ℝ) with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e, ← sub_eq_add_neg]; linarith [show 0 ≤ 1 / ((n:ℝ) + j) ^ 2 by positivity]
        · rw [e, show (-(n:ℝ) - j) ^ 2 = (n + j) ^ 2 by ring]
          linarith [show 0 ≤ 1 / ((n:ℝ) + -j) ^ 2 by positivity]
      calc _ ≤ (A / |(n.natAbs : ℝ) - j|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
        _ = A ^ 2 * (1 / ((n.natAbs : ℝ) - j) ^ 2) := by rw [div_pow, sq_abs]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ ∑ n ∈ u, A ^ 2 * (1 / ((n:ℝ) + (-(j:ℤ) : ℤ)) ^ 2 + 1 / ((n:ℝ) + (j:ℤ)) ^ 2) :=
          Finset.sum_le_sum fun n _ => key n
      _ = A ^ 2 * (∑ n ∈ u, 1 / ((n:ℝ) + (-(j:ℤ) : ℤ)) ^ 2 + ∑ n ∈ u, 1 / ((n:ℝ) + (j:ℤ)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ A ^ 2 * (sqSum + sqSum) := by gcongr <;> exact sum_shift_le u _
      _ ≤ A ^ 2 * invA ^ 2 := by gcongr; unfold invA; nlinarith
      _ = _ := by ring

lemma isMult_fin {l : ℤ → ℂ} (j : ℕ) (h : ∀ n : ℤ, j < n.natAbs → l n = 0) : ∃ A, IsMult l A := by
  refine ⟨√(∑ n ∈ Finset.Icc (-(j:ℤ)) j, ‖l n‖ ^ 2), sqrt_nonneg _, fun u => ?_⟩
  rw [sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  calc _ = ∑ n ∈ u.filter (· ∈ Finset.Icc (-(j:ℤ)) j), ‖l n‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with hn
        · rfl
        · rw [h n (by rw [Finset.mem_Icc] at hn; omega)]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
        fun _ _ _ => by positivity

lemma IsMult.add {a b : ℤ → ℂ} {A B : ℝ} (ha : IsMult a A) (hb : IsMult b B) :
    IsMult (fun n => a n + b n) (2 * (A + B)) where
  nonneg := by have := ha.nonneg; have := hb.nonneg; positivity
  le u := by
    have h1 := ha.le u
    have h2 := hb.le u
    calc _ ≤ ∑ n ∈ u, (2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a n) (b n)) 2
          nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]
      _ ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg ha.nonneg hb.nonneg, sq_nonneg A, sq_nonneg B]

/-- The multiplier with a symbol which need not be square summable (then it is zero). -/
noncomputable def Mul (l : ℤ → ℂ) : YS →L[ℝ] YS :=
  open Classical in if h : ∃ A, IsMult l A then h.choose_spec.mulR else 0

lemma Mul_eq {l : ℤ → ℂ} {A : ℝ} (h : IsMult l A) : Mul l = h.mulR := by
  rw [Mul, dif_pos ⟨A, h⟩]
  rfl

lemma norm_Mul_le {l : ℤ → ℂ} {A : ℝ} (h : IsMult l A) (g : YS) : ‖Mul l g‖ ≤ A * ‖g‖ := by
  rw [Mul_eq h]; exact h.norm_mulR_le g

/-- Real even symbols. -/
noncomputable def RM (m : ℕ → ℝ) : YS →L[ℝ] YS := Mul fun n => (m n.natAbs : ℂ)
/-- The derivative of a real even symbol. -/
noncomputable def DM (m : ℕ → ℝ) : YS →L[ℝ] YS := Mul fun n => ((n * m n.natAbs : ℝ) : ℂ) * Complex.I

lemma RM_cosY {m : ℕ → ℝ} (h : ∃ A, IsMult (fun n => (m n.natAbs : ℂ)) A) (n : ℤ) (a : ℝ) :
    RM m (cosY n a) = m n.natAbs • cosY n a := by
  obtain ⟨A, h⟩ := h
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  rw [RM, Mul_eq h]
  refine (h.mulR_cosY n a x (by simp)).trans ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; rfl

lemma DM_cosY {m : ℕ → ℝ} (h : ∃ A, IsMult (fun n => ((n * m n.natAbs : ℝ) : ℂ) * Complex.I) A) (n : ℤ) (a x : ℝ) :
    DM m (cosY n a) (x : Circ) = -(n * m n.natAbs * sin (2 * n * x + a)) := by
  obtain ⟨A, h⟩ := h
  rw [DM, Mul_eq h]
  refine (h.mulR_cosY n a x (by simp)).trans ?_
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im]; ring

/-- The resonant setting. -/
structure Amp (q : ℝ) (j : ℕ) : Prop where
  hq : 7 ≤ q
  j2 : 2 ≤ j
  ev : Even j
  root : Phi q j = 0
  lo : (j:ℝ) ^ 2 ≤ q
  hi : q ≤ 2 * (j:ℝ) ^ 2 + 3

/-- The symbol of the inverse. -/
noncomputable def mu (q : ℝ) (j a : ℕ) : ℝ := if a = 1 ∨ a = j then 0 else (j:ℝ) ^ 2 / Phi q a
/-- The symbol `j² τ / Φ`. -/
noncomputable def nu (q : ℝ) (j a : ℕ) : ℝ := if a = 1 ∨ a = j then 0 else (j:ℝ) ^ 2 * tau q a / Phi q a
/-- Low odd frequencies. -/
def Lo (j a : ℕ) : Prop := Odd a ∧ a ≤ j
instance (j a : ℕ) : Decidable (Lo j a) := by unfold Lo; infer_instance
/-- Removal of the low odd frequencies. -/
noncomputable def cutL (j : ℕ) (m : ℕ → ℝ) (a : ℕ) : ℝ := if Lo j a then 0 else m a
/-- The even part. -/
noncomputable def evn (m : ℕ → ℝ) (a : ℕ) : ℝ := if Even a then m a else 0

namespace Amp
variable {q : ℝ} {j : ℕ} (H : Amp q j)
include H

lemma r2 : (2:ℝ) ≤ j := by exact_mod_cast H.j2
lemma r0 : (0:ℝ) < j := by linarith [H.r2]
lemma q3 : q ≤ 3 * (j:ℝ) ^ 2 := by nlinarith [H.hi, H.r2]

lemma even_ge {a : ℕ} (ha : Even a) : |(a:ℝ) - j| * (a + j) ≤ 2 * |Phi q a| :=
  Phi_even_ge (by linarith [H.hq]) H.ev ha H.root

/-- Lower bound for the odd symbols. -/
lemma odd_ge {a : ℕ} (ha : Odd a) (h1 : a ≠ 1) :
    0 < |Phi q a| ∧ (a:ℝ) ^ 2 * ((a:ℝ) ^ 2 - 1) ≤ |Phi q a| * (9 * (q + (a:ℝ) ^ 2)) := by
  have hq := H.hq
  refine ⟨abs_pos.2 (Phi_odd_ne hq ha h1), ?_⟩
  obtain ⟨n, rfl⟩ := ha
  have := (Phi_odd_le hq n).trans (neg_le_abs _)
  rwa [div_le_iff₀ (by positivity)] at this

lemma high_ge {a : ℕ} (ha : Odd a) (hj : j < a) : ((a:ℝ) ^ 2 - 1) ≤ 36 * |Phi q a| := by
  have h := (H.odd_ge ha (by have := H.j2; omega)).2
  have h1 : (j:ℝ) ≤ a := by exact_mod_cast hj.le
  have h2 := H.r2
  have h3 : (j:ℝ) ^ 2 ≤ (a:ℝ) ^ 2 := by gcongr
  have h4 := H.q3
  have h5 : |Phi q a| * (9 * (q + (a:ℝ) ^ 2)) ≤ |Phi q a| * (36 * (a:ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h6 : 0 < (a:ℝ) ^ 2 := by nlinarith
  have : (a:ℝ) ^ 2 * ((a:ℝ) ^ 2 - 1) ≤ (a:ℝ) ^ 2 * (36 * |Phi q a|) := by linarith
  exact le_of_mul_le_mul_left this h6

lemma phi_ne {a : ℕ} (h : ¬(a = 1 ∨ a = j)) : 0 < |Phi q a| := by
  push Not at h
  rcases Nat.even_or_odd a with e | e
  · have := H.even_ge e
    have h1 : 0 < |(a:ℝ) - j| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast h.2))
    have : 0 < |(a:ℝ) - j| * (a + j) := mul_pos h1 (by have := H.r0; positivity)
    linarith
  · exact (H.odd_ge e h.1).1

/-- The gap bound: even or high odd frequencies. -/
lemma gap {a : ℕ} (h : ¬(a = 1 ∨ a = j)) (hl : ¬Lo j a) :
    (a + j) * |(a:ℝ) - j| ≤ 72 * |Phi q a| := by
  rcases Nat.even_or_odd a with e | e
  · linarith [H.even_ge e, abs_nonneg (Phi q a)]
  · have hj : j < a := by
      by_contra hh; exact hl ⟨e, by omega⟩
    have h1 : (j:ℝ) + 1 ≤ a := by exact_mod_cast hj
    have := H.high_ge e hj
    have h2 := H.r2
    rw [abs_of_nonneg (by linarith)]
    nlinarith

lemma mu_gap (a : ℕ) : (a + j) * (|cutL j (mu q j) a| * |(a:ℝ) - j|) ≤ 72 * (j:ℝ) ^ 2 := by
  unfold cutL mu
  split_ifs with h1 h2
  · simp
  · simp
  · have hP := H.phi_ne h2
    rw [abs_div, abs_of_pos (by have := H.r0; positivity : 0 < (j:ℝ) ^ 2)]
    calc _ = (j:ℝ) ^ 2 * ((a + j) * |(a:ℝ) - j|) / |Phi q a| := by ring
      _ ≤ (j:ℝ) ^ 2 * (72 * |Phi q a|) / |Phi q a| :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H.gap h2 h1) (by positivity)) hP.le
      _ = _ := by field_simp

lemma nu_gap (a : ℕ) : |cutL j (nu q j) a| * |(a:ℝ) - j| ≤ 432 * (j:ℝ) ^ 3 := by
  have hj := H.r0
  unfold cutL nu
  split_ifs with h1 h2
  · simp
  · simp
  · have hP := H.phi_ne h2
    have ht : |tau q a| ≤ 6 * (j:ℝ) ^ 2 := (abs_tau_le H.hq a).trans (by linarith [H.q3])
    have hg := H.gap h2 h1
    have h3 : (j:ℝ) * |(a:ℝ) - j| ≤ 72 * |Phi q a| := by
      refine le_trans ?_ hg; gcongr; linarith [(a.cast_nonneg : (0:ℝ) ≤ a)]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ) ^ 2)]
    calc _ = (j:ℝ) * |tau q a| * (j * |(a:ℝ) - j|) / |Phi q a| := by ring
      _ ≤ (j:ℝ) * (6 * (j:ℝ) ^ 2) * (72 * |Phi q a|) / |Phi q a| := by gcongr
      _ = _ := by field_simp; ring

omit H in
lemma cutL_even {m : ℕ → ℝ} {a : ℕ} (e : Even a) : cutL j m a = m a := by
  rw [cutL, if_neg fun h => (Nat.not_odd_iff_even.2 e) h.1]

lemma mu_j : cutL j (mu q j) j = 0 := by simp [cutL, mu]
lemma nu_j : cutL j (nu q j) j = 0 := by simp [cutL, nu]

lemma mult_mu : IsMult (fun n => ((cutL j (mu q j) n.natAbs : ℝ) : ℂ)) (invA * (72 * j)) := by
  have hj := H.r0
  refine isMult_gap (j := j) (by positivity) (fun n hn => by rw [hn, H.mu_j]; simp) fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := H.mu_gap n.natAbs
  set X := |cutL j (mu q j) n.natAbs| * |(n.natAbs:ℝ) - j|
  have hX : 0 ≤ X := by positivity
  have : (j:ℝ) * X ≤ j * (72 * j) := by nlinarith [mul_nonneg (n.natAbs.cast_nonneg : (0:ℝ) ≤ n.natAbs) hX]
  exact le_of_mul_le_mul_left this hj

lemma mult_dmu : IsMult (fun n => ((n * cutL j (mu q j) n.natAbs : ℝ) : ℂ) * Complex.I) (invA * (72 * (j:ℝ) ^ 2)) := by
  have hj := H.r0
  refine isMult_gap (j := j) (by positivity) (fun n hn => by rw [hn, H.mu_j]; simp) fun n => ?_
  have hN : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← hN]
  have h := H.mu_gap n.natAbs
  set X := |cutL j (mu q j) n.natAbs| * |(n.natAbs:ℝ) - j|
  have hX : 0 ≤ X := by positivity
  rw [mul_assoc]
  nlinarith [mul_nonneg hj.le hX]

lemma mult_nu : IsMult (fun n => ((cutL j (nu q j) n.natAbs : ℝ) : ℂ)) (invA * (432 * (j:ℝ) ^ 3)) := by
  have hj := H.r0
  refine isMult_gap (j := j) (by positivity) (fun n hn => by rw [hn, H.nu_j]; simp) fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact H.nu_gap n.natAbs

omit H in
lemma isMult_split {m : ℕ → ℝ} {c : ℤ → ℂ} {A : ℝ}
    (h : IsMult (fun n => c n * ((cutL j m n.natAbs : ℝ) : ℂ)) A) :
    ∃ B, IsMult (fun n => c n * ((m n.natAbs : ℝ) : ℂ)) B := by
  obtain ⟨B, hB⟩ := isMult_fin (l := fun n => c n * (((if Lo j n.natAbs then m n.natAbs else 0 : ℝ)) : ℂ)) j
    fun n hn => by rw [if_neg fun h => by have := h.2; omega]; simp
  refine ⟨2 * (A + B), ?_⟩
  convert h.add hB using 2 with n
  unfold cutL; split_ifs <;> simp

lemma ex_mu : ∃ A, IsMult (fun n => ((mu q j n.natAbs : ℝ) : ℂ)) A := by
  have := isMult_split (j := j) (c := fun _ => 1) (m := mu q j) (by simpa using H.mult_mu)
  simpa using this
lemma ex_nu : ∃ A, IsMult (fun n => ((nu q j n.natAbs : ℝ) : ℂ)) A := by
  have := isMult_split (j := j) (c := fun _ => 1) (m := nu q j) (by simpa using H.mult_nu)
  simpa using this
lemma ex_dmu : ∃ A, IsMult (fun n => ((n * mu q j n.natAbs : ℝ) : ℂ) * Complex.I) A := by
  have h := H.mult_dmu
  have := isMult_split (j := j) (c := fun n => (n:ℂ) * Complex.I) (m := mu q j) (A := invA * (72 * (j:ℝ) ^ 2)) (by
    convert h using 2 with n; push_cast; ring)
  obtain ⟨B, hB⟩ := this
  exact ⟨B, by convert hB using 2 with n; push_cast; ring⟩

omit H in
lemma IsMult.evn {m : ℕ → ℝ} {c : ℤ → ℂ} {A : ℝ}
    (h : IsMult (fun n => c n * ((cutL j m n.natAbs : ℝ) : ℂ)) A) :
    IsMult (fun n => c n * ((FixedWidths.evn m n.natAbs : ℝ) : ℂ)) A where
  nonneg := h.nonneg
  le u := by
    refine (Finset.sum_le_sum fun n _ => ?_).trans (h.le u)
    unfold FixedWidths.evn
    split_ifs with e
    · rw [cutL_even e]
    · simp only [Complex.ofReal_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

lemma mult_mue : IsMult (fun n => ((evn (mu q j) n.natAbs : ℝ) : ℂ)) (invA * (72 * j)) := by
  have := IsMult.evn (j := j) (c := fun _ => 1) (m := mu q j) (by simpa using H.mult_mu)
  simpa using this
lemma mult_dmue : IsMult (fun n => ((n * evn (mu q j) n.natAbs : ℝ) : ℂ) * Complex.I) (invA * (72 * (j:ℝ) ^ 2)) := by
  have h := H.mult_dmu
  have := IsMult.evn (j := j) (c := fun n => (n:ℂ) * Complex.I) (m := mu q j) (A := invA * (72 * (j:ℝ) ^ 2)) (by
    convert h using 2 with n; push_cast; ring)
  convert this using 2 with n; push_cast; ring_nf

/-- The weighted size of the symbol on the low odd frequencies. -/
lemma nu_low {a : ℕ} (hl : Lo j a) : |nu q j a| * (a:ℝ) ^ 2 ≤ 40 * (j:ℝ) ^ 4 := by
  have hj := H.r0
  unfold nu
  split_ifs with h2
  · simp
  · have ha : a ≠ 1 := fun h => h2 (Or.inl h)
    obtain ⟨hP, hg⟩ := H.odd_ge hl.1 ha
    have hP' : Phi q a ≠ 0 := abs_pos.1 hP
    have ha1 : (1:ℝ) ≤ (a:ℝ) ^ 2 := by
      have : 1 ≤ a := hl.1.pos
      have : (1:ℝ) ≤ a := by exact_mod_cast this
      nlinarith
    have haj : (a:ℝ) ^ 2 ≤ (j:ℝ) ^ 2 := by have : (a:ℝ) ≤ j := by exact_mod_cast hl.2
                                           gcongr
    have e : (j:ℝ) ^ 2 * tau q a / Phi q a = (j:ℝ) ^ 2 * (1 + ((a:ℝ) ^ 2 - 1) / Phi q a) := by
      have := Phi_eq_tau (q := q) (by linarith [H.hq]) a
      field_simp; linarith
    have b : |((a:ℝ) ^ 2 - 1) / Phi q a| * (a:ℝ) ^ 2 ≤ 9 * (q + (a:ℝ) ^ 2) := by
      rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ (a:ℝ) ^ 2 - 1), div_mul_eq_mul_div, div_le_iff₀ hP]
      linarith
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ) ^ 2)]
    have b2 : |1 + ((a:ℝ) ^ 2 - 1) / Phi q a| * (a:ℝ) ^ 2 ≤ 40 * (j:ℝ) ^ 2 := by
      calc _ ≤ (1 + |((a:ℝ) ^ 2 - 1) / Phi q a|) * (a:ℝ) ^ 2 := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_one])
        _ ≤ _ := by nlinarith [H.q3]
    calc _ = (j:ℝ) ^ 2 * (|1 + ((a:ℝ) ^ 2 - 1) / Phi q a| * (a:ℝ) ^ 2) := by ring
      _ ≤ (j:ℝ) ^ 2 * (40 * (j:ℝ) ^ 2) := by gcongr
      _ = _ := by ring

end Amp
end FixedWidths
