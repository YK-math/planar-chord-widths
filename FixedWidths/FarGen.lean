module

public import FixedWidths.Far

@[expose] public section

/-!
# Separation through an odd multiple of the resonant frequency
-/

open Real Set

namespace FixedWidths

/-- Near `-1` on the circle the `m`-th power has a nonpositive real part. -/
def FlipsAt (m : ℕ) : Prop :=
  ∀ ψ : ℝ, cos ψ < 0 → |sin ψ| ≤ 1 / 10 → cos (m * ψ) ≤ 0

lemma flipsAt_five : FlipsAt 5 := fun _ h1 h2 => by exact_mod_cast cos_five_neg h1 h2

lemma flipsAt_three : FlipsAt 3 := fun ψ hc hs => by
  have h := sin_sq_add_cos_sq ψ
  have h1 : sin ψ ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    calc _ ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      _ = _ := by norm_num
  have e : cos ((3 : ℕ) * ψ) = cos ψ * (4 * cos ψ ^ 2 - 3) := by
    push_cast; rw [cos_three_mul]; ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg hc.le (by linarith)

/-- The four coefficient relations are incompatible. -/
lemma phase_contra_gen {m : ℕ} (hm : FlipsAt m) {t ρ E b c : ℝ} (hτ1 : |t| ≤ 1 / 25)
    (hρ : 1 / 2 ≤ ρ) (hE : 4 * E < |t|) (h1 : |cos b + ρ * cos c| ≤ E)
    (h2 : |sin b + ρ * sin c| ≤ E) (h3 : |t * cos (m * b) - ρ * t * cos (m * c)| ≤ E)
    (h4 : |t * sin (m * b) - ρ * t * sin (m * c)| ≤ E) : False := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  have ht : 0 < |t| := by linarith
  have key : ∀ x y z w : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ E → |w| ≤ E → |x * z + y * w| ≤ 2 * E :=
    fun x y z w hx hy hz hw => by
      calc _ ≤ |x * z| + |y * w| := abs_add_le _ _
        _ ≤ 1 * E + 1 * E := by rw [abs_mul, abs_mul]; gcongr
        _ = _ := by ring
  have a1 := key (cos b) (sin b) _ _ (abs_cos_le_one _) (abs_sin_le_one _) h1 h2
  have a2 := key (cos b) (-sin b) _ _ (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)
    h2 h1
  have a3 := key (cos (m * b)) (sin (m * b)) _ _ (abs_cos_le_one _) (abs_sin_le_one _) h3 h4
  have e1 : cos b * (cos b + ρ * cos c) + sin b * (sin b + ρ * sin c) = 1 + ρ * cos (c - b) := by
    rw [cos_sub]; linear_combination sin_sq_add_cos_sq b
  have e2 : cos b * (sin b + ρ * sin c) + -sin b * (cos b + ρ * cos c) = ρ * sin (c - b) := by
    rw [sin_sub]; ring
  have e3 : cos (m * b) * (t * cos (m * b) - ρ * t * cos (m * c)) +
      sin (m * b) * (t * sin (m * b) - ρ * t * sin (m * c)) =
      t * (1 - ρ * cos (m * (c - b))) := by
    rw [mul_sub (m:ℝ), cos_sub]; linear_combination t * sin_sq_add_cos_sq (m * b)
  rw [e1] at a1
  rw [e2, abs_mul, abs_of_pos (by linarith)] at a2
  rw [e3, abs_mul] at a3
  have b1 : cos (c - b) < 0 := by
    have := (abs_le.mp a1).2
    by_contra hcon
    push Not at hcon
    have : 0 ≤ ρ * cos (c - b) := mul_nonneg (by linarith) hcon
    linarith
  have b2 : |sin (c - b)| ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right hρ (abs_nonneg (sin (c - b)))
    linarith
  have b3 := hm _ b1 b2
  have b4 : ρ * cos (m * (c - b)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) b3
  have b5 : 1 ≤ |1 - ρ * cos (m * (c - b))| := le_trans (by linarith) (le_abs_self _)
  have := mul_le_mul_of_nonneg_left b5 ht.le
  linarith

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ}

include H in
/-- **Separation** through the frequency `m j`. -/
theorem far_of_jets_gen {m : ℕ} (hm : FlipsAt m) (m2 : 2 ≤ m) (hh : 1 ≤ h) {t η ζ b : ℝ}
    {u w ω ur : JS}
    (hu : u = t • mode j ((m * h : ℕ) : ℤ) (m * b) + ur) (hw : w = mode j (h : ℤ) b + η • ω)
    (hω : ‖ω‖ ≤ 1) (a1 : prP h (c1 ur) = 0) (a5 : prP (m * h) (c1 ur) = 0)
    (τ0 : 0 < |t|) (τ1 : |t| ≤ 1 / 25) (η0 : 0 ≤ η) (hη : η ≤ |t| / 100) (ζ0 : 0 < ζ)
    (ζ1 : ζ ≤ 1 / 256) (n1 : ‖ζ • u + ζ • w‖ ≤ 3 * ζ) (n2 : ‖ζ • u - ζ • w‖ ≤ 3 * ζ)
    (ρ s α : ℝ) (hρ : 0 < ρ) (hs : s = 1 ∨ s = -1) :
    ∃ x, ζ * |t| / (16 * j ^ 2) ≤
      |jh j (ζ • u + ζ • w) x - ρ * jh j (ζ • u - ζ • w) (s * x + α)| := by
  by_contra hcon
  push Not at hcon
  have j0 := H.j0
  have j2 : 4 ≤ j ^ 2 := by nlinarith [H.hj]
  obtain ⟨s, rfl, hσ⟩ : ∃ s' : ℤ, (s' : ℝ) = s ∧ (s' = 1 ∨ s' = -1) := by
    rcases hs with h | h
    · exact ⟨1, by rw [h]; norm_num, Or.inl rfl⟩
    · exact ⟨-1, by rw [h]; norm_num, Or.inr rfl⟩
  -- the scaling factor
  have near : ∀ (v : JS) (x : ℝ), ‖v‖ ≤ 3 * ζ → |jh j v x - 1| ≤ 1 / 100 := fun v x hv => by
    refine (abs_jh_sub_one_le H v x).trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have hκ : ζ * |t| / (16 * j ^ 2) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : ζ * |t| ≤ 1 / 256 * (1 / 25) := by gcongr
    linarith
  have c0 := abs_lt.mp (hcon 0)
  have d1 := abs_le.mp (near _ 0 n1)
  have d2 := abs_le.mp (near _ (s * 0 + α) n2)
  have hρ1 : 1 / 2 ≤ ρ := by
    by_contra hc
    push Not at hc
    have : ρ * jh j (ζ • u - ζ • w) (s * 0 + α) ≤ 1 / 2 * (1 + 1 / 100) := by
      gcongr
      · linarith
      · linarith
    linarith
  have hρ2 : ρ ≤ 3 / 2 := by
    by_contra hc
    push Not at hc
    have : 3 / 2 * (1 - 1 / 100) ≤ ρ * jh j (ζ • u - ζ • w) (s * 0 + α) := by
      gcongr
      linarith
    linarith
  -- the difference
  set G : YS := c1 u + c1 w - ρ • turn s α (c1 u - c1 w) + (j ^ 2 * (1 - ρ) / ζ) • cosY 0 0 with hG
  have nG : ‖G‖ ≤ |t| / 16 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    have e1 : G (x : Circ) = (u (x : Circ)).1 + (w (x : Circ)).1 -
        ρ * turn s α (c1 u - c1 w) (x : Circ) + j ^ 2 * (1 - ρ) / ζ * cosY 0 0 (x : Circ) := rfl
    have e2 : (c1 u - c1 w) ((s * x + α : ℝ) : Circ) =
        (u ((s * x + α : ℝ) : Circ)).1 - (w ((s * x + α : ℝ) : Circ)).1 := rfl
    have e3 : G (x : Circ) = j ^ 2 / ζ * (jh j (ζ • u + ζ • w) x -
        ρ * jh j (ζ • u - ζ • w) (s * x + α)) := by
      rw [e1, turn_coe, e2, cosY_coe]
      have f1 : jh j (ζ • u + ζ • w) x =
          1 + (ζ * (u (x : Circ)).1 + ζ * (w (x : Circ)).1) / j ^ 2 := rfl
      have f2 : jh j (ζ • u - ζ • w) (s * x + α) = 1 + (ζ * (u ((s * x + α : ℝ) : Circ)).1 -
        ζ * (w ((s * x + α : ℝ) : Circ)).1) / j ^ 2 := rfl
      rw [f1, f2]
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, cos_zero]
      field_simp; ring
    change |G (x : Circ)| ≤ _
    rw [e3, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ j ^ 2 / ζ * (ζ * |t| / (16 * j ^ 2)) := by gcongr; exact (hcon x).le
      _ = _ := by field_simp
  -- a coefficient functional
  have main : ∀ p : YS →L[ℝ] ℝ, (∀ f, |p f| ≤ 2 * ‖f‖) → p (cosY 0 0) = 0 → p (c1 ur) = 0 →
      p (turn s α (c1 ur)) = 0 →
      |(t * p (cosY ((m * h : ℕ) : ℤ) (m * b)) -
          ρ * t * p (turn s α (cosY ((m * h : ℕ) : ℤ) (m * b)))) +
        (p (cosY h b) + ρ * p (turn s α (cosY h b)))| ≤ |t| / 8 + 5 * η := by
    intro p hp p0 p3 p4
    have e : (t * p (cosY ((m * h : ℕ) : ℤ) (m * b)) -
          ρ * t * p (turn s α (cosY ((m * h : ℕ) : ℤ) (m * b)))) +
        (p (cosY h b) + ρ * p (turn s α (cosY h b))) =
        p G - η * p (c1 ω) - ρ * η * p (turn s α (c1 ω)) := by
      rw [hG, hu, hw]
      simp only [map_add, map_sub, map_smul, c1_mode, smul_eq_mul, p0, p3, p4]
      ring
    have o1 : |p (c1 ω)| ≤ 2 := (hp _).trans (by linarith [norm_c1_le ω])
    have o2 : |p (turn s α (c1 ω))| ≤ 2 :=
      (hp _).trans (by linarith [norm_c1_le ω, norm_turn_le s α (c1 ω)])
    rw [e]
    calc _ ≤ |p G| + |η * p (c1 ω)| + |ρ * η * p (turn s α (c1 ω))| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ 2 * (|t| / 16) + η * 2 + 3 / 2 * η * 2 := by
          have o3 : |p G| ≤ 2 * (|t| / 16) := (hp G).trans (by linarith)
          rw [abs_mul, abs_mul, abs_of_nonneg η0, abs_of_nonneg (mul_nonneg hρ.le η0)]
          gcongr
      _ = _ := by ring
  have t1 := (prP_turn hσ α h (c1 ur)).trans (by rw [a1, map_zero])
  have t5 := (prP_turn hσ α (m * h) (c1 ur)).trans (by rw [a5, map_zero])
  have hmh : 2 * h ≤ m * h := Nat.mul_le_mul_right h m2
  generalize hN : m * h = N at *
  have z0 : ∀ {m : ℕ}, 1 ≤ m → prP m (cosY 0 0) = 0 := fun hm => by
    rw [prP_cosY, ite_eq_right (by simp; omega)]
  have zf : ∀ (m : ℕ) (n : ℤ) (a : ℝ), n.natAbs ≠ m → prP m (cosY n a) = 0 := fun m n a hn => by
    rw [prP_cosY, ite_eq_right hn]
  have zt : ∀ (m : ℕ) (n : ℤ) (a : ℝ), n.natAbs ≠ m → prP m (turn s α (cosY n a)) = 0 :=
    fun m n a hn => by rw [prP_turn hσ, zf m n a hn, map_zero]
  have h5 : 1 ≤ N := by omega
  have n51 : ((N : ℕ) : ℤ).natAbs ≠ h := by omega
  have n15 : ((h : ℕ) : ℤ).natAbs ≠ N := by omega
  have m1 := main (p1 h) (abs_p1_le h) (p1_of_prP (z0 hh)) (p1_of_prP a1) (p1_of_prP t1)
  have m2 := main (p2 h) (abs_p2_le h) (p2_of_prP (z0 hh)) (p2_of_prP a1) (p2_of_prP t1)
  have m3 := main (p1 N) (abs_p1_le _) (p1_of_prP (z0 h5)) (p1_of_prP a5) (p1_of_prP t5)
  have m4 := main (p2 N) (abs_p2_le _) (p2_of_prP (z0 h5)) (p2_of_prP a5) (p2_of_prP t5)
  rw [p1_of_prP (zf _ _ _ n51), p1_of_prP (zt _ _ _ n51), p1_turn hσ, p1_cosY,
    ite_eq_left (by simp), mul_zero, mul_zero, sub_zero, zero_add] at m1
  rw [p2_of_prP (zf _ _ _ n51), p2_of_prP (zt _ _ _ n51), p2_turn hσ _ _ hh, p2_cosY hh,
    ite_eq_left rfl, mul_zero, mul_zero, sub_zero, zero_add] at m2
  rw [p1_of_prP (zf _ _ _ n15), p1_of_prP (zt _ _ _ n15), p1_turn hσ, p1_cosY,
    ite_eq_left (Int.natAbs_natCast _), mul_zero, add_zero, add_zero] at m3
  rw [p2_of_prP (zf _ _ _ n15), p2_of_prP (zt _ _ _ n15), p2_turn hσ _ _ h5, p2_cosY h5,
    ite_eq_left rfl, mul_zero, add_zero, add_zero] at m4
  set c := (s : ℝ) * (2 * h * α + b) with hc
  have ec : (s : ℝ) * (2 * (N : ℝ) * α + m * b) = m * c := by
    rw [hc, ← hN]; push_cast; ring
  rw [ec] at m3 m4
  refine phase_contra_gen hm (b := b) (c := c) τ1 hρ1 (E := |t| / 8 + 5 * η) (by linarith) m1 ?_
    m3 ?_
  · rw [← abs_neg]; refine le_of_eq_of_le ?_ m2; congr 1; ring
  · rw [← abs_neg]; refine le_of_eq_of_le ?_ m4; congr 1; ring

end

end FixedWidths
