module

public import FixedWidths.Construct
public import FixedWidths.Similar

@[expose] public section

/-!
# Separation of the two bodies under all similarities

The two solutions have opposite coefficients at the resonant frequency and almost equal
coefficients at five times that frequency; no rotation or reflection matches both.
-/

open Real Set

namespace FixedWidths

/-- Composition with `x ↦ s x + α`. -/
noncomputable def turn (s : ℤ) (α : ℝ) : YS →L[ℝ] YS :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp ⟨fun x : Circ => s • x + (α : Circ), by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _)

lemma turn_coe (s : ℤ) (α : ℝ) (f : YS) (x : ℝ) :
    turn s α f (x : Circ) = f ((s * x + α : ℝ) : Circ) := by
  change f (s • (x : Circ) + (α : Circ)) = _
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]

lemma norm_turn_le (s : ℤ) (α : ℝ) (f : YS) : ‖turn s α f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm _

lemma turn_cosY (s : ℤ) (α : ℝ) (n : ℤ) (a : ℝ) :
    turn s α (cosY n a) = cosY (n * s) (2 * n * α + a) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  refine (turn_coe s α _ x).trans ?_
  change _ = cos (2 * ((n * s : ℤ) : ℝ) * x + (2 * n * α + a))
  rw [cosY_coe]; congr 1; push_cast; ring

lemma prP_turn {s : ℤ} (hs : s = 1 ∨ s = -1) (α : ℝ) (m : ℕ) (f : YS) :
    prP m (turn s α f) = turn s α (prP m f) := by
  have : (prP m).comp (turn s α) = (turn s α).comp (prP m) := by
    refine ext_cosY fun n a => ?_
    change prP m (turn s α (cosY n a)) = turn s α (prP m (cosY n a))
    rw [turn_cosY, prP_cosY, prP_cosY]
    have : (n * s).natAbs = n.natAbs := by rcases hs with h | h <;> simp [h]
    rw [this]
    split_ifs
    · rw [turn_cosY]
    · rw [map_zero]
  exact congrArg (fun g : YS →L[ℝ] YS => g f) this

lemma p1_of_prP {m : ℕ} {f : YS} (h : prP m f = 0) : p1 m f = 0 := by
  change prP m f _ = 0; rw [h]; rfl
lemma p2_of_prP {m : ℕ} {f : YS} (h : prP m f = 0) : p2 m f = 0 := by
  change prP m f _ = 0; rw [h]; rfl

lemma p1_turn {s : ℤ} (hs : s = 1 ∨ s = -1) (α a : ℝ) (m : ℕ) :
    p1 m (turn s α (cosY m a)) = cos (s * (2 * m * α + a)) := by
  rw [turn_cosY, p1_cosY, ite_eq_left (by rcases hs with h | h <;> simp [h])]
  rcases hs with h | h <;> rw [h] <;> push_cast
  · rw [one_mul]
  · rw [neg_one_mul, cos_neg]

lemma p2_turn {s : ℤ} (hs : s = 1 ∨ s = -1) (α a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    p2 m (turn s α (cosY m a)) = -sin (s * (2 * m * α + a)) := by
  rw [turn_cosY, p2_cosY hm]
  rcases hs with h | h <;> rw [h] <;> push_cast
  · rw [ite_eq_left (by ring), one_mul]
  · rw [ite_eq_right (by omega), ite_eq_left (by ring), neg_one_mul, sin_neg, neg_neg]

lemma c1_mode (j : ℝ) (n : ℤ) (a : ℝ) : c1 (mode j n a) = cosY n a := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => rfl

lemma norm_c1_le (v : JS) : ‖c1 v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun x =>
    (norm_fst_le (v x)).trans (v.norm_coe_le_norm x)

/-- Near `-1` on the circle the fifth power is near `-1`. -/
lemma cos_five_neg {ψ : ℝ} (hc : cos ψ < 0) (hs : |sin ψ| ≤ 1 / 10) : cos (5 * ψ) ≤ 0 := by
  have e : cos (5 * ψ) = cos ψ * (16 * cos ψ ^ 4 - 20 * cos ψ ^ 2 + 5) := by
    rw [show 5 * ψ = 2 * ψ + 3 * ψ by ring, cos_add, cos_two_mul, cos_three_mul, sin_two_mul,
      sin_three_mul]
    have h := sin_sq_add_cos_sq ψ
    have h2 : sin ψ ^ 2 = 1 - cos ψ ^ 2 := by linarith
    have h4 : sin ψ ^ 4 = (1 - cos ψ ^ 2) ^ 2 := by rw [← h2]; ring
    linear_combination (-6 * cos ψ) * h2 + 8 * cos ψ * h4
  have h := sin_sq_add_cos_sq ψ
  have h1 : sin ψ ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    calc _ ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      _ = _ := by norm_num
  rw [e]
  refine mul_nonpos_of_nonpos_of_nonneg hc.le ?_
  nlinarith [sq_nonneg (cos ψ), sq_nonneg (sin ψ)]

/-- The four coefficient relations are incompatible. -/
lemma phase_contra {τ ρ E b c : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 25) (hρ : 1 / 2 ≤ ρ)
    (hE : 4 * E < τ) (h1 : |cos b + ρ * cos c| ≤ E) (h2 : |sin b + ρ * sin c| ≤ E)
    (h3 : |τ * cos (5 * b) - ρ * τ * cos (5 * c)| ≤ E)
    (h4 : |τ * sin (5 * b) - ρ * τ * sin (5 * c)| ≤ E) : False := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  have key : ∀ x y z w : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ E → |w| ≤ E → |x * z + y * w| ≤ 2 * E :=
    fun x y z w hx hy hz hw => by
      calc _ ≤ |x * z| + |y * w| := abs_add_le _ _
        _ ≤ 1 * E + 1 * E := by rw [abs_mul, abs_mul]; gcongr
        _ = _ := by ring
  have a1 := key (cos b) (sin b) _ _ (abs_cos_le_one _) (abs_sin_le_one _) h1 h2
  have a2 := key (cos b) (-sin b) _ _ (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)
    h2 h1
  have a3 := key (cos (5 * b)) (sin (5 * b)) _ _ (abs_cos_le_one _) (abs_sin_le_one _) h3 h4
  have e1 : cos b * (cos b + ρ * cos c) + sin b * (sin b + ρ * sin c) = 1 + ρ * cos (c - b) := by
    rw [cos_sub]; linear_combination sin_sq_add_cos_sq b
  have e2 : cos b * (sin b + ρ * sin c) + -sin b * (cos b + ρ * cos c) = ρ * sin (c - b) := by
    rw [sin_sub]; ring
  have e3 : cos (5 * b) * (τ * cos (5 * b) - ρ * τ * cos (5 * c)) +
      sin (5 * b) * (τ * sin (5 * b) - ρ * τ * sin (5 * c)) =
      τ - ρ * τ * cos (5 * (c - b)) := by
    rw [mul_sub 5, cos_sub]; linear_combination τ * sin_sq_add_cos_sq (5 * b)
  rw [e1] at a1
  rw [e2, abs_mul, abs_of_pos (by linarith)] at a2
  rw [e3] at a3
  have b1 : cos (c - b) < 0 := by
    have := (abs_le.mp a1).2
    by_contra hcon
    push Not at hcon
    have : 0 ≤ ρ * cos (c - b) := mul_nonneg (by linarith) hcon
    linarith
  have b2 : |sin (c - b)| ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right hρ (abs_nonneg (sin (c - b)))
    linarith
  have b3 := cos_five_neg b1 b2
  have b4 : ρ * τ * cos (5 * (c - b)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith) b3
  linarith [(abs_le.mp a3).2]

section
variable {j r : ℝ} (H : Reg j r) {h : ℕ}

include H in
/-- **Separation.** -/
theorem far_of_jets (hh : 1 ≤ h) {τ η ζ b : ℝ} {u w ω ur : JS}
    (hu : u = τ • mode j ((5 * h : ℕ) : ℤ) (5 * b) + ur) (hw : w = mode j (h : ℤ) b + η • ω)
    (hω : ‖ω‖ ≤ 1) (a1 : prP h (c1 ur) = 0) (a5 : prP (5 * h) (c1 ur) = 0)
    (τ0 : 0 < τ) (τ1 : τ ≤ 1 / 25) (η0 : 0 ≤ η) (hη : η ≤ τ / 100) (ζ0 : 0 < ζ)
    (ζ1 : ζ ≤ 1 / 256) (n1 : ‖ζ • u + ζ • w‖ ≤ 3 * ζ) (n2 : ‖ζ • u - ζ • w‖ ≤ 3 * ζ)
    (ρ s α : ℝ) (hρ : 0 < ρ) (hs : s = 1 ∨ s = -1) :
    ∃ x, ζ * τ / (16 * j ^ 2) ≤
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
  have hκ : ζ * τ / (16 * j ^ 2) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have : ζ * τ ≤ 1 / 256 * (1 / 25) := by gcongr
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
  have nG : ‖G‖ ≤ τ / 16 := by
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
    calc _ ≤ j ^ 2 / ζ * (ζ * τ / (16 * j ^ 2)) := by gcongr; exact (hcon x).le
      _ = _ := by field_simp
  -- a coefficient functional
  have main : ∀ p : YS →L[ℝ] ℝ, (∀ f, |p f| ≤ 2 * ‖f‖) → p (cosY 0 0) = 0 → p (c1 ur) = 0 →
      p (turn s α (c1 ur)) = 0 →
      |(τ * p (cosY ((5 * h : ℕ) : ℤ) (5 * b)) -
          ρ * τ * p (turn s α (cosY ((5 * h : ℕ) : ℤ) (5 * b)))) +
        (p (cosY h b) + ρ * p (turn s α (cosY h b)))| ≤ τ / 8 + 5 * η := by
    intro p hp p0 p3 p4
    have e : (τ * p (cosY ((5 * h : ℕ) : ℤ) (5 * b)) -
          ρ * τ * p (turn s α (cosY ((5 * h : ℕ) : ℤ) (5 * b)))) +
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
      _ ≤ 2 * (τ / 16) + η * 2 + 3 / 2 * η * 2 := by
          have o3 : |p G| ≤ 2 * (τ / 16) := (hp G).trans (by linarith)
          rw [abs_mul, abs_mul, abs_of_nonneg η0, abs_of_nonneg (mul_nonneg hρ.le η0)]
          gcongr
      _ = _ := by ring
  have t1 := (prP_turn hσ α h (c1 ur)).trans (by rw [a1, map_zero])
  have t5 := (prP_turn hσ α (5 * h) (c1 ur)).trans (by rw [a5, map_zero])
  have z0 : ∀ {m : ℕ}, 1 ≤ m → prP m (cosY 0 0) = 0 := fun hm => by
    rw [prP_cosY, ite_eq_right (by simp; omega)]
  have zf : ∀ (m : ℕ) (n : ℤ) (a : ℝ), n.natAbs ≠ m → prP m (cosY n a) = 0 := fun m n a hn => by
    rw [prP_cosY, ite_eq_right hn]
  have zt : ∀ (m : ℕ) (n : ℤ) (a : ℝ), n.natAbs ≠ m → prP m (turn s α (cosY n a)) = 0 :=
    fun m n a hn => by rw [prP_turn hσ, zf m n a hn, map_zero]
  have h5 : 1 ≤ 5 * h := by omega
  have n51 : ((5 * h : ℕ) : ℤ).natAbs ≠ h := by omega
  have n15 : ((h : ℕ) : ℤ).natAbs ≠ 5 * h := by omega
  have m1 := main (p1 h) (abs_p1_le h) (p1_of_prP (z0 hh)) (p1_of_prP a1) (p1_of_prP t1)
  have m2 := main (p2 h) (abs_p2_le h) (p2_of_prP (z0 hh)) (p2_of_prP a1) (p2_of_prP t1)
  have m3 := main (p1 (5 * h)) (abs_p1_le _) (p1_of_prP (z0 h5)) (p1_of_prP a5) (p1_of_prP t5)
  have m4 := main (p2 (5 * h)) (abs_p2_le _) (p2_of_prP (z0 h5)) (p2_of_prP a5) (p2_of_prP t5)
  rw [p1_of_prP (zf _ _ _ n51), p1_of_prP (zt _ _ _ n51), p1_turn hσ, p1_cosY,
    ite_eq_left (by simp), mul_zero, mul_zero, sub_zero, zero_add] at m1
  rw [p2_of_prP (zf _ _ _ n51), p2_of_prP (zt _ _ _ n51), p2_turn hσ _ _ hh, p2_cosY hh,
    ite_eq_left rfl, mul_zero, mul_zero, sub_zero, zero_add] at m2
  rw [p1_of_prP (zf _ _ _ n15), p1_of_prP (zt _ _ _ n15), p1_turn hσ, p1_cosY,
    ite_eq_left (Int.natAbs_natCast _), mul_zero, add_zero, add_zero] at m3
  rw [p2_of_prP (zf _ _ _ n15), p2_of_prP (zt _ _ _ n15), p2_turn hσ _ _ h5, p2_cosY h5,
    ite_eq_left rfl, mul_zero, add_zero, add_zero] at m4
  set c := (s : ℝ) * (2 * h * α + b) with hc
  have ec : (s : ℝ) * (2 * ((5 * h : ℕ) : ℝ) * α + 5 * b) = 5 * c := by rw [hc]; push_cast; ring
  rw [ec] at m3 m4
  refine phase_contra (b := b) (c := c) τ0 τ1 hρ1 (E := τ / 8 + 5 * η) (by linarith) m1 ?_ m3 ?_
  · rw [← abs_neg]; refine le_of_eq_of_le ?_ m2; congr 1; ring
  · rw [← abs_neg]; refine le_of_eq_of_le ?_ m4; congr 1; ring

end

end FixedWidths
