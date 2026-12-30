module

public import FixedWidths.LoopMain

@[expose] public section

/-! # The factor `1 / r_j` in the error estimate for the widths is necessary

At every even root there are pairs of bodies with the same chord measure for which the difference of
the widths in the given directions is at most `9 ρ` times the difference in another direction, for
every `ρ ≥ r_j`, `0 < ρ ≤ 1`. -/

open Real Set

namespace FixedWidths

lemma abs_sin_int_pi_le (y : ℝ) : |sin (π * y)| ≤ 4 * distInt y := by
  have e : π * y = (y - round y) * π + (round y : ℤ) * π := by push_cast; ring
  rw [e, sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, distInt]
  calc _ ≤ |(y - round y) * π| := abs_sin_le_abs
    _ = |y - round y| * π := by rw [abs_mul, abs_of_pos pi_pos]
    _ ≤ |y - round y| * 4 := by gcongr; exact pi_le_four
    _ = _ := mul_comm _ _

lemma distInt_le_resonance {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ) (i : Fin k) :
    distInt (j * ((θ i - θ 0) / π)) ≤ resonance θ j :=
  le_ciSup (f := fun i => distInt (j * ((θ i - θ 0) / π))) (Set.finite_range _).bddAbove i

/-- **Amplification of width errors with the same measure.** The constants `a`, `c'` depend on
nothing. For `ρ = r_j > 0` the widths in the given directions differ by at most `9 r_j` times the
difference of the widths in the direction `x`. -/
theorem width_amplification : ∃ a > 0, ∃ c' > 0, ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ),
    Even j → 2 ≤ j → ∀ q, IsResonant j q → ∀ ρ, 0 < ρ → ρ ≤ 1 → resonance θ j ≤ ρ →
    ∀ δ, 0 < δ → δ ≤ a * ρ / (j:ℝ) ^ 3 →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧ FarPair (c' * δ) K L ∧
        ∃ x, δ / 6 ≤ |width K x - width L x| ∧
          ∀ i, |width K (θ i) - width L (θ i)| ≤ 9 * ρ * |width K x - width L x| := by
  obtain ⟨a, ha, c', hc', X⟩ := exists_loopFam
  have C0 : 0 < loopC := by linarith [loopC_ge.1]
  refine ⟨min a (1 / (2 * loopC)), by positivity, c', hc',
    fun {k} _ θ n hn hn2 q hq ρ ρ0 ρ1 hρ δ δ0 hδ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ' : δ * (n:ℝ) ^ 3 ≤ min a (1 / (2 * loopC)) * ρ := (le_div_iff₀ (by positivity)).mp hδ
  have h1 : δ * (n:ℝ) ^ 3 ≤ a * ρ :=
    hδ'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ρ0.le)
  have h2 : loopC * ((n:ℝ) ^ 3 * δ) ≤ ρ / 2 := by
    calc _ = loopC * (δ * (n:ℝ) ^ 3) := by ring
      _ ≤ loopC * (1 / (2 * loopC) * ρ) := by
        exact mul_le_mul_of_nonneg_left
          (hδ'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ρ0.le)) C0.le
      _ = _ := by field_simp
  obtain ⟨r, h, v₁, v₂, hnh, rfl, H, Y⟩ := X n hn hn2 q hq δ δ0
    ((le_div_iff₀ (by positivity)).mpr (h1.trans (by nlinarith)))
  set j : ℝ := (n:ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef, hnh]; push_cast; ring
  set β : ℝ := -θ 0 + π / (2 * j) with hβ
  have P := Y.pair H β 0 (k := 0) (fun i => i.elim0) (fun i => i.elim0)
  set K := wulff (jh j (sh β (v₁ 0)))
  set L := wulff (jh j (sh β (v₂ 0)))
  set s := δ * j ^ 2 / 6 with hs
  have s0 : 0 < s := by positivity
  -- the difference of the widths
  have key : ∀ x : ℝ, ∃ e : ℝ, |e| ≤ ρ / 2 ∧
      width K x - width L x = δ / 3 * (cos (j * (x + β)) + e) := fun x => by
    set D := v₁ 0 - v₂ 0 - s • mode j (h : ℤ) 0 with hD
    refine ⟨(D ((x + β : ℝ) : Circ)).1 / s, ?_, ?_⟩
    · rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]
      calc _ ≤ ‖D‖ := abs_fst_le _ _
        _ ≤ s * (loopC * (j ^ 3 * δ)) := Y.df 0
        _ ≤ s * (ρ / 2) := by gcongr
        _ = _ := mul_comm _ _
    · have e1 : (D ((x + β : ℝ) : Circ)).1 = (v₁ 0 ((x + β : ℝ) : Circ)).1 -
          (v₂ 0 ((x + β : ℝ) : Circ)).1 - s * cos (j * (x + β)) := by
        have := congrArg Prod.fst (mode_coe j (h:ℤ) 0 (x + β))
        simp only at this
        rw [hD]
        change _ - _ - s * (mode j (h:ℤ) 0 ((x + β : ℝ) : Circ)).1 = _
        rw [this, hj]; push_cast; ring_nf
      have w1 : width K x = 2 * (1 + (v₁ 0 ((x + β : ℝ) : Circ)).1 / j ^ 2) := by
        unfold width; rw [P.2.1, P.2.1, jh_per, jh_sh]; rw [jh]; ring
      have w2 : width L x = 2 * (1 + (v₂ 0 ((x + β : ℝ) : Circ)).1 / j ^ 2) := by
        unfold width; rw [P.2.2.1, P.2.2.1, jh_per, jh_sh]; rw [jh]; ring
      rw [w1, w2, e1, hs]; field_simp; ring
  refine ⟨K, L, P.1.1, P.1.2.1, P.1.2.2.1, P.2.2.2, -β, ?_⟩
  obtain ⟨e, he, E⟩ := key (-β)
  have low : δ / 6 ≤ |width K (-β) - width L (-β)| := by
    rw [E, neg_add_cancel, mul_zero, cos_zero, abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
    have : 1 / 2 ≤ |1 + e| := by
      have := (abs_le.mp he).1
      exact le_trans (by linarith) (le_abs_self _)
    nlinarith
  refine ⟨low, fun i => ?_⟩
  obtain ⟨e', he', E'⟩ := key (θ i)
  have c1 : |cos (j * (θ i + β))| ≤ 4 * ρ := by
    have : j * (θ i + β) = π * (j * ((θ i - θ 0) / π)) + π / 2 := by
      have := pi_pos.ne'; rw [hβ]; field_simp; ring
    rw [this, cos_add_pi_div_two, abs_neg]
    exact (abs_sin_int_pi_le _).trans (by linarith [distInt_le_resonance θ n i])
  rw [E', abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
  calc δ / 3 * |cos (j * (θ i + β)) + e'| ≤ δ / 3 * (4 * ρ + ρ / 2) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add c1 he')
    _ = 9 * ρ * (δ / 6) := by ring
    _ ≤ _ := by gcongr

end FixedWidths
