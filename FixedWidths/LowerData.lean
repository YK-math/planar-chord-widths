module

public import FixedWidths.Remainder
public import FixedWidths.Mixed
public import FixedWidths.Approx

@[expose] public section

/-!
# The concrete data of the correction system

Finite combinations of modes, the evaluation at the directions, and the coefficients at the
resonant frequency.
-/

open Real Set

namespace FixedWidths

section comb
variable {k : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `a ↦ ∑ r, a_r.1 m_r + a_r.2 n_r`. -/
noncomputable def comb (m n : Fin k → V) : (Fin k → ℝ × ℝ) →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ∑ r, ((a r).1 • m r + (a r).2 • n r)
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c a => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul,
          RingHom.id_apply] }

lemma comb_apply (m n : Fin k → V) (a : Fin k → ℝ × ℝ) :
    comb m n a = ∑ r, ((a r).1 • m r + (a r).2 • n r) := rfl

lemma map_comb (T : V →L[ℝ] W) (m n : Fin k → V) (a : Fin k → ℝ × ℝ) :
    T (comb m n a) = comb (fun r => T (m r)) (fun r => T (n r)) a := by
  simp only [comb_apply, map_sum, map_add, map_smul]

lemma comb_sub (m n m' n' : Fin k → V) (a : Fin k → ℝ × ℝ) :
    comb m n a - comb m' n' a = comb (fun r => m r - m' r) (fun r => n r - n' r) a := by
  simp only [comb_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_sub, smul_sub]; abel

lemma norm_comb_le {m n : Fin k → V} {K : ℝ} (hK : 0 ≤ K) (hm : ∀ r, ‖m r‖ ≤ K)
    (hn : ∀ r, ‖n r‖ ≤ K) (a : Fin k → ℝ × ℝ) : ‖comb m n a‖ ≤ 2 * k * K * ‖a‖ := by
  have h : ∀ r ∈ Finset.univ, ‖(a r).1 • m r + (a r).2 • n r‖ ≤ 2 * K * ‖a‖ := fun r _ => by
    have h0 := norm_le_pi_norm a r
    have h1 := (norm_fst_le (a r)).trans h0
    have h2 := (norm_snd_le (a r)).trans h0
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc _ ≤ ‖a‖ * K + ‖a‖ * K := by gcongr; exacts [hm r, hn r]
      _ = _ := by ring
  rw [comb_apply]
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end comb

/-- The values at the directions. -/
noncomputable def ev {k : ℕ} (θ : Fin k → ℝ) : JS →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousMap.evalCLM ℝ ((θ i : ℝ) : Circ))

@[simp] lemma ev_apply {k : ℕ} (θ : Fin k → ℝ) (v : JS) (i : Fin k) :
    ev θ v i = (v (θ i : Circ)).1 := rfl

lemma norm_ev_le {k : ℕ} (θ : Fin k → ℝ) (v : JS) : ‖ev θ v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun _ =>
    (norm_fst_le _).trans (v.norm_coe_le_norm _)

lemma norm_mode_le {j M : ℝ} (n : ℤ) (a : ℝ) (hM : 1 ≤ M) (h : |2 * n / j| ≤ M) :
    ‖mode j n a‖ ≤ M ^ 2 := by
  have hM2 : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  change ‖mode j n a (x : Circ)‖ ≤ _
  rw [mode_coe, Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_) <;> simp only [Real.norm_eq_abs]
  · exact (abs_cos_le_one _).trans (hM.trans hM2)
  · rw [abs_mul, abs_neg]
    calc _ ≤ M * 1 := by gcongr; exact abs_sin_le_one _
      _ ≤ _ := by linarith
  · rw [abs_mul, abs_neg, ← div_pow, abs_pow]
    calc _ ≤ M ^ 2 * 1 := by gcongr; exact abs_cos_le_one _
      _ = _ := by ring

section
variable {j r : ℝ} (H : Reg j r)

lemma opB_modeY (n n' : ℤ) (a b : ℝ) : opB H (mode j n a) (mode j n' b) =
    (mixed (2 * r + 3) (2 * n) (2 * n') / (2 * j ^ 4)) • cosY (n + n') (a + b) +
      (mixed (2 * r + 3) (2 * n) (-(2 * n')) / (2 * j ^ 4)) • cosY (n - n') (a - b) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  refine (opB_mode H n n' a b x (Zk_ne H)).trans ?_
  change _ = _ * cos (2 * ((n + n' : ℤ) : ℝ) * x + (a + b)) +
    _ * cos (2 * ((n - n' : ℤ) : ℝ) * x + (a - b))
  rw [Int.cast_add, Int.cast_sub]
  rw [show 2 * ((n:ℝ) + n') * x + (a + b) = 2 * n * x + a + (2 * n' * x + b) by ring,
    show 2 * ((n:ℝ) - n') * x + (a - b) = 2 * n * x + a - (2 * n' * x + b) by ring]
  ring

lemma opN_modeY (n : ℤ) (a : ℝ) : opN H 0 (mode j n a) =
    (Phi (2 * r + 3) (2 * n).natAbs / j ^ 2) • cosY n a := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  exact opN_mode H n a x (Zk_ne H)

/-- The response of the correction at the shift `s`. -/
noncomputable def om (j r : ℝ) (h s : ℕ) (b a : ℝ) : JS :=
  -((respPlus (2 * r + 3) (2 * h) s / j) • mode j ((3 * h + s : ℕ) : ℤ) (a + b) +
    (respMinus (2 * r + 3) (2 * h) s / j) • mode j ((h + s : ℕ) : ℤ) (a - b))

lemma opN_om {h s : ℕ} (hj : j = 2 * h) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hr : IsResonant (2 * h) (2 * r + 3)) (b a : ℝ) :
    opN H 0 (om j r h s b a) =
      (-j⁻¹) • opB H (mode j ((2 * h + s : ℕ) : ℤ) a) (mode j h b) := by
  have h0 := H.j0
  have hP : Phi (2 * r + 3) (3 * (2 * h) + 2 * s) ≠ 0 :=
    Phi_ne_zero (even_two_mul h) ⟨3 * h + s, by ring⟩ (by omega) hr
  have hM : Phi (2 * r + 3) (2 * h + 2 * s) ≠ 0 :=
    Phi_ne_zero (even_two_mul h) ⟨h + s, by ring⟩ (by omega) hr
  have e1 : (2 * ((3 * h + s : ℕ) : ℤ)).natAbs = 3 * (2 * h) + 2 * s := by omega
  have e2 : (2 * ((h + s : ℕ) : ℤ)).natAbs = 2 * h + 2 * s := by omega
  have e3 : ((2 * h + s : ℕ) : ℤ) + (h : ℤ) = ((3 * h + s : ℕ) : ℤ) := by push_cast; ring
  have e4 : ((2 * h + s : ℕ) : ℤ) - (h : ℤ) = ((h + s : ℕ) : ℤ) := by push_cast; ring
  have e5 : 2 * ((2 * h + s : ℕ) : ℤ) = ((2 * (2 * h) + 2 * s : ℕ) : ℤ) := by push_cast; ring
  have e6 : 2 * (h : ℤ) = ((2 * h : ℕ) : ℤ) := by push_cast; ring
  have hjn : ((2 * h : ℕ) : ℝ) = j := by rw [hj]; push_cast; ring
  rw [om, opB_modeY, e3, e4, e5, e6, ← opL_apply, map_neg, map_add, map_smul, map_smul, opL_apply,
    opL_apply, opN_modeY, opN_modeY, e1, e2, respPlus, respMinus, hjn, smul_smul, smul_smul,
    neg_smul, smul_add, smul_smul, smul_smul]
  congr 3 <;> field_simp

/-- The coefficients at the resonant frequency. -/
lemma p_B {h : ℕ} (hh : 1 ≤ h) (a b : ℝ) :
    p1 h (opB H (mode j ((2 * h : ℕ) : ℤ) a) (mode j h b)) =
      mixed (2 * r + 3) (2 * (2 * h : ℕ)) (-(2 * h : ℕ)) / (2 * j ^ 4) * cos (a - b) ∧
    p2 h (opB H (mode j ((2 * h : ℕ) : ℤ) a) (mode j h b)) =
      mixed (2 * r + 3) (2 * (2 * h : ℕ)) (-(2 * h : ℕ)) / (2 * j ^ 4) * (-sin (a - b)) := by
  have e4 : ((2 * h : ℕ) : ℤ) - (h : ℤ) = h := by push_cast; ring
  have e6 : 2 * (h : ℤ) = ((2 * h : ℕ) : ℤ) := by push_cast; ring
  rw [opB_modeY, e4, e6]
  constructor
  · rw [map_add, map_smul, map_smul, p1_cosY, p1_cosY, ite_eq_right (by omega),
      ite_eq_left (by omega), smul_zero, zero_add, smul_eq_mul]
  · rw [map_add, map_smul, map_smul, p2_cosY hh, p2_cosY hh, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul]

end

/-- A cosine near a multiple of `π`. -/
lemma abs_cos_sub_sign_le (x e : ℝ) (n : ℤ) :
    |cos (x + e + n * π) - cos (n * π) * cos x| ≤ |e| := by
  have h1 : cos (x + e + n * π) = cos (n * π) * cos (x + e) := by
    rw [cos_add, sin_int_mul_pi]; ring
  rw [h1, ← mul_sub, abs_mul]
  have h2 : |cos (n * π)| ≤ 1 := abs_cos_le_one _
  have h3 : |cos (x + e) - cos x| ≤ |e| := by
    have := Real.abs_cos_sub_cos_le (x + e) x
    rwa [add_sub_cancel_left] at this
  calc _ ≤ 1 * |e| := by gcongr
    _ = _ := one_mul _

lemma cos_int_sq (n : ℤ) : cos (n * π) * cos (n * π) = 1 := by
  have h := sin_sq_add_cos_sq (n * π)
  rw [sin_int_mul_pi] at h; nlinarith

end FixedWidths
