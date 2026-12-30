module

public import FixedWidths.Near

@[expose] public section

/-!
# Mixed coefficients near a resonant exponent

The estimates of `Mixed.lean` under `NearRes j q` in place of the resonance equation.
-/

open Real

namespace FixedWidths.NearRes
variable {q : ℝ}

/-- `T_0 - T_{2j} ≥ 3 j²/16`. -/
lemma defect_two_ge {j : ℕ} (hj : Even j) (h2 : 4 ≤ j) (h : NearRes j q) :
    3 * (j:ℝ) ^ 2 / 16 ≤ T q 0 - T q (2 * j) := by
  have h1 := h.ge hj (by omega)
  have h3 := abs_le.1 h.2.2
  have h4 := half_le_T_zero h.two_lt
  have h5 := (le_abs_self _).trans (abs_T_mono h.two_lt (by omega : j ≤ 2 * j))
  have hj2 : (4:ℝ) ≤ j := by exact_mod_cast h2
  unfold Phi at h3
  rcases abs_cases (T q j) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h5 <;> nlinarith [h3.1, h3.2]

/-- The mixed coefficient is uniformly negative: `M(2j, -j) ≤ -j⁴ / 4` for large `j`. -/
theorem mixed_two_le {j : ℕ} (hj : Even j) (h2 : 32 ≤ j) (h : NearRes j q) :
    mixed q (2 * j) (-j) ≤ -((j:ℝ) ^ 4 / 4) := by
  have hj2 : (32:ℝ) ≤ j := by exact_mod_cast h2
  have h1 := h.le
  have g := h.ge hj (by omega)
  have h3 := defect_two_ge hj (by omega) h
  have h4 : 0 < (q - 1) / 2 := by linarith [h.1]
  have h5 : (13 / 8 * (j:ℝ) ^ 2 - 1 / 2) * (3 * j ^ 2 / 16) ≤ ((q - 1) / 2 + j ^ 2) * (T q 0 - T q (2 * j)) :=
    mul_le_mul (by linarith) h3 (by positivity) (by positivity)
  have h6 : 2 * (j:ℝ) ^ 2 * (q + 1 - 2 * j ^ 2) ≤ 2 * (j:ℝ) ^ 2 * 1 := by gcongr; linarith
  have h7 : (q - 1 - 4 * (j:ℝ) ^ 2) * Phi q j ≤ 4 * (j:ℝ) ^ 2 * (j / 4) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul ?_ h.2.2 (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> linarith [h.1]
  rw [mixed_two h.two_lt]
  have j3 : 32 * (j:ℝ) ^ 3 ≤ (j:ℝ) ^ 4 := by
    rw [pow_succ (j:ℝ) 3, mul_comm]; gcongr
  have j2 : 32 * 32 * (j:ℝ) ^ 2 ≤ (j:ℝ) ^ 4 := by
    calc _ ≤ (j:ℝ) * j * j ^ 2 := by gcongr
      _ = _ := by ring
  nlinarith

/-- `-Φ_{j+2r}` is between two multiples of `j` for `1 ≤ r ≤ k`. -/
lemma Phi_near {j r : ℕ} (hj : Even j) (hr : 1 ≤ r) (h : NearRes j q)
    (hs : 2 * ((j:ℝ) + 2 * r) ≤ q - 1) :
    3 * (j:ℝ) ≤ -Phi q (j + 2 * r) ∧ -Phi q (j + 2 * r) ≤ 8 * r * (j + 2 * r) + j := by
  have step : ∀ n : ℕ, n + 1 ≤ r → 4 * ((j:ℝ) + 2 * n + 1) ≤
      Phi q (j + 2 * n) - Phi q (j + 2 * n + 2) ∧
      Phi q (j + 2 * n) - Phi q (j + 2 * n + 2) ≤ 8 * ((j:ℝ) + 2 * n + 1) := fun n hn => by
    have hn' : (n:ℝ) + 1 ≤ r := by exact_mod_cast hn
    have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have g := Phi_gap h.two_lt (j + 2 * n)
    have s0 := step_nonneg h.two_lt (l := j + 2 * n) (hj.add (even_two_mul n))
      (by push_cast; linarith)
    have s1 := (abs_le.mp (abs_step_le h.two_lt (j + 2 * n))).2
    rw [g]
    push_cast
    have hd : 0 < q + 1 + 2 * ((j:ℝ) + 2 * n) := by linarith [h.two_lt]
    have a : 0 ≤ (T q (j + 2 * n) - T q (j + 2 * n + 1)) / (q + 1 + 2 * ((j:ℝ) + 2 * n)) :=
      div_nonneg s0 hd.le
    have b : (T q (j + 2 * n) - T q (j + 2 * n + 1)) / (q + 1 + 2 * ((j:ℝ) + 2 * n)) ≤ 1 := by
      rw [div_le_one hd]; linarith
    constructor <;> nlinarith
  have key : ∀ n : ℕ, n ≤ r → 4 * (n:ℝ) * j - j / 4 ≤ -Phi q (j + 2 * n) ∧
      -Phi q (j + 2 * n) ≤ 8 * n * (j + 2 * n) + j / 4 := by
    intro n
    induction n with
    | zero =>
      intro _
      have := abs_le.1 h.2.2
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul, zero_sub, zero_add]
      constructor <;> linarith
    | succ n ih =>
      intro hn
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨c, d⟩ := step n hn
      have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
      have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
      rw [show j + 2 * (n + 1) = j + 2 * n + 2 by ring]
      push_cast
      constructor <;> nlinarith
  obtain ⟨a, b⟩ := key r le_rfl
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  have : (0:ℝ) ≤ j := j.cast_nonneg
  exact ⟨by nlinarith, by linarith⟩

/-- `Φ_l ≤ -7 j²` for `l ≥ 3 j`. -/
lemma Phi_far {j l : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hl : 3 * j ≤ l) (h : NearRes j q) :
    Phi q l ≤ -(7 * (j:ℝ) ^ 2) := by
  have h1 := h.le
  have h3 := T_lt h.two_lt (by omega : l ≠ 0)
  have h4 : 3 * (j:ℝ) ≤ l := by exact_mod_cast hl
  have h5 : (0:ℝ) ≤ j := j.cast_nonneg
  unfold Phi; nlinarith

/-- All mixed coefficients with `|p| ≤ B j`, `|s| ≤ B j` are `O(j⁴)`. -/
lemma abs_mixed_le {j : ℕ} (hj : Even j) (h2 : 2 ≤ j) (h : NearRes j q) {B : ℝ} (hB : 1 ≤ B)
    {p s : ℤ} (hp : |(p:ℝ)| ≤ B * j) (hs : |(s:ℝ)| ≤ B * j) :
    |mixed q p s| ≤ 24 * B ^ 2 * (j:ℝ) ^ 4 := by
  have hq := h.two_lt
  have h1 := h.le
  have h7 := h.1
  have hjR : (2:ℝ) ≤ j := by exact_mod_cast h2
  have hT : ∀ l : ℕ, |T q l| ≤ 2 * (j:ℝ) ^ 2 := fun l =>
    (abs_T_le hq l).trans ((T_zero_le h7).trans (by linarith))
  have hTz : ∀ l : ℤ, |Tz q l| ≤ 2 * (j:ℝ) ^ 2 := fun l => hT _
  set J := (j:ℝ) ^ 2 with hJ
  have hJ1 : 4 ≤ J := by nlinarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hBJ : J ≤ B ^ 2 * J := by nlinarith
  have pp : (p:ℝ) ^ 2 ≤ B ^ 2 * J := by
    rw [← sq_abs, hJ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have ss : (s:ℝ) ^ 2 ≤ B ^ 2 * J := by
    rw [← sq_abs, hJ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ps : |(p:ℝ) * s| ≤ B ^ 2 * J := by
    rw [abs_mul]
    calc _ ≤ (B * j) * (B * j) := mul_le_mul hp hs (abs_nonneg _) (by positivity)
      _ = _ := by rw [hJ]; ring
  obtain ⟨ps1, ps2⟩ := abs_le.mp ps
  have p0 := sq_nonneg (p:ℝ)
  have s0 := sq_nonneg (s:ℝ)
  have m : ∀ {c t : ℝ}, |c| ≤ 3 * (B ^ 2 * J) → |t| ≤ 2 * J → |c * t| ≤ 6 * (B ^ 2 * J) * J :=
    fun hc ht => by
      rw [abs_mul]
      calc _ ≤ 3 * (B ^ 2 * J) * (2 * J) := mul_le_mul hc ht (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have a1 := m (c := (q - 1) / 2 - p ^ 2 - p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz s)
  have a2 := m (c := (q - 1) / 2 - s ^ 2 - p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz p)
  have a3 := m (c := (q - 1) / 2 + p * s) (by rw [abs_le]; constructor <;> linarith)
    (hTz (p + s))
  have a4 := m (c := p ^ 2 + s ^ 2 + p * s - 1 - (q - 1) / 2)
    (by rw [abs_le]; constructor <;> linarith) (hT 1)
  have e : 24 * B ^ 2 * (j:ℝ) ^ 4 = 24 * (B ^ 2 * J) * J := by rw [hJ]; ring
  rw [e]
  unfold mixed
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- `M(2j + 2r, -j) = M(2j, -j) + O_k(j³)`. -/
lemma mixed_shift {j r : ℕ} (hj : Even j) (h2 : 2 ≤ j) (hrj : 2 * r ≤ j) (h : NearRes j q) :
    |mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) - mixed q (2 * j) (-j)| ≤ 128 * r * (j:ℝ) ^ 3 := by
  have hq := h.two_lt
  have h1 := h.le
  have h7 := h.1
  have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
  have hrR : 2 * (r:ℝ) ≤ j := by exact_mod_cast hrj
  have hr0 : (0:ℝ) ≤ r := r.cast_nonneg
  have hT : ∀ l : ℕ, |T q l| ≤ 2 * (j:ℝ) ^ 2 := fun l =>
    (abs_T_le hq l).trans ((T_zero_le h7).trans (by linarith))
  have d1 := T_shift hq (2 * j) r
  have d2 := T_shift hq j r
  push_cast at d1
  have hrj2 : (r:ℝ) * r * 2 ≤ r * j := by nlinarith
  have hrj0 : 0 ≤ (r:ℝ) * j := by positivity
  have d1' : |T q (2 * j) - T q (2 * j + 2 * r)| ≤ 12 * ((r:ℝ) * (j:ℝ)) := d1.trans (by linarith)
  have d2' : |T q j - T q (j + 2 * r)| ≤ 12 * ((r:ℝ) * (j:ℝ)) := d2.trans (by linarith)
  have c1 : |6 * (r:ℝ) * (j:ℝ) + 4 * (r:ℝ) ^ 2| ≤ 8 * ((r:ℝ) * (j:ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have c1' : |-(6 * (r:ℝ) * (j:ℝ) + 4 * (r:ℝ) ^ 2)| ≤ 8 * ((r:ℝ) * (j:ℝ)) := by rwa [abs_neg]
  have c2 : |2 * (r:ℝ) * (j:ℝ)| ≤ 2 * ((r:ℝ) * (j:ℝ)) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have a1 := abs_mul_le' c1' (hT j)
  have a2 := abs_mul_le' c2 (hT (2 * j + 2 * r))
  have a3 := abs_mul_le' c2 (hT (j + 2 * r))
  have a4 := abs_mul_le' c1 (hT 1)
  have hJ : 0 ≤ (j:ℝ) ^ 2 := by positivity
  have a5 := abs_mul_le' (c := (q - 1) / 2 + (j:ℝ) ^ 2) (C := 2 * (j:ℝ) ^ 2)
    (by rw [abs_le]; constructor <;> linarith) d1'
  have a6 := abs_mul_le' (c := (q - 1) / 2 - 2 * (j:ℝ) ^ 2) (C := 2 * (j:ℝ) ^ 2)
    (by rw [abs_le]; constructor <;> linarith) d2'
  rw [mixed_shift_eq]
  have e : 128 * r * (j:ℝ) ^ 3 = 8 * (r * j) * (2 * j ^ 2) + 2 * (r * j) * (2 * j ^ 2) +
      2 * (r * j) * (2 * j ^ 2) + 8 * (r * j) * (2 * j ^ 2) + 2 * j ^ 2 * (12 * (r * j)) +
      2 * j ^ 2 * (12 * (r * j)) + 40 * (r * j ^ 3) := by ring
  have : 0 ≤ (r:ℝ) * j ^ 3 := by positivity
  rw [e]
  rw [abs_le] at a1 a2 a3 a4 a5 a6 ⊢
  constructor <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

/-- Bounds for the linear responses. -/
theorem response_bounds (k : ℕ) : ∃ c > 0, ∃ C > 0, ∃ j₀ : ℕ, ∀ j : ℕ, Even j → j₀ ≤ j →
    ∀ q, NearRes j q → ∀ r : ℕ, 1 ≤ r → r ≤ k →
      c ≤ respMinus q j r / j ∧ respMinus q j r / j ≤ C ∧ |respPlus q j r| ≤ C := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (1024 * ((k:ℝ) + 1))
  refine ⟨1 / (256 * (k + 1)), by positivity, 64, by norm_num, j₀,
    fun j hj hj0 q h r hr hrk => ?_⟩
  have hkj : 1024 * ((k:ℝ) + 1) ≤ j := hj₀.trans (by exact_mod_cast hj0)
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h2 : 2 ≤ j := by
    have : (2:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have h32 : 32 ≤ j := by
    have : (32:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hrj : 2 * r ≤ j := by
    have h1 : (r:ℝ) ≤ k := by exact_mod_cast hrk
    have : 2 * (r:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hrkR : (r:ℝ) ≤ k := by exact_mod_cast hrk
  have hrR : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrjR : 2 * (r:ℝ) ≤ j := by exact_mod_cast hrj
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have hjp : (0:ℝ) < j := by linarith
  have hj3 : (0:ℝ) < (j:ℝ) ^ 3 := by positivity
  have hj2 : (0:ℝ) < (j:ℝ) ^ 2 := by positivity
  have hsq := h.sq_lt hj h2
  obtain ⟨p1, p2⟩ := Phi_near hj hr h (by nlinarith)
  have p3 := Phi_far hj h2 (by omega : 3 * j ≤ 3 * j + 2 * r) h
  have m1 := mixed_two_le hj (by omega) h
  have m2 := (abs_le.mp (mixed_shift hj h2 hrj h)).2
  have m3 : mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j) ≤ -((j:ℝ) ^ 4 / 8) := by
    have : 128 * (r:ℝ) * (j:ℝ) ^ 3 ≤ (j:ℝ) ^ 4 / 8 := by
      have : 128 * (r:ℝ) ≤ j / 8 := by linarith
      calc _ ≤ (j:ℝ) / 8 * (j:ℝ) ^ 3 := mul_le_mul_of_nonneg_right this hj3.le
        _ = _ := by ring
    linarith
  have hB : |(((2 * j + 2 * r : ℕ) : ℤ) : ℝ)| ≤ 3 * j := by
    rw [abs_of_nonneg (by positivity)]; push_cast; linarith
  have m4 := abs_mixed_le hj h2 h (B := 3) (by norm_num) hB (s := -(j:ℤ))
    (by push_cast; rw [abs_neg, abs_of_pos hjp]; linarith)
  have m5 := abs_mixed_le hj h2 h (B := 3) (by norm_num) hB (s := (j:ℤ))
    (by push_cast; rw [abs_of_pos hjp]; linarith)
  set M := mixed q ((2 * j + 2 * r : ℕ) : ℤ) (-j)
  set M' := mixed q ((2 * j + 2 * r : ℕ) : ℤ) j
  set P := Phi q (j + 2 * r)
  set P' := Phi q (3 * j + 2 * r)
  have hP : 0 < -P := by linarith
  have hP' : 0 < -P' := by nlinarith
  have e1 : respMinus q j r / j = -M / (2 * j ^ 3 * (-P)) := by
    have : P ≠ 0 := by linarith
    simp only [respMinus, M, P] at *; field_simp
  have e2 : respPlus q j r = -M' / (2 * j ^ 2 * (-P')) := by
    have : P' ≠ 0 := by linarith
    simp only [respPlus, M', P'] at *; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : -P ≤ 16 * (k + 1) * j := p2.trans (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * j ^ 3)
    have h4 := mul_le_mul_of_nonneg_right m3 (by positivity : (0:ℝ) ≤ 256 * ((k:ℝ) + 1))
    nlinarith
  · rw [e1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ 2 * j ^ 3)
    have h4 := (abs_le.mp m4).1
    nlinarith
  · rw [e2, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * (j:ℝ) ^ 2 * (-P')),
      div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (by linarith : 7 * (j:ℝ) ^ 2 ≤ -P')
      (by positivity : (0:ℝ) ≤ 2 * j ^ 2)
    nlinarith

end FixedWidths.NearRes
