module

public import FixedWidths.LowerData
public import FixedWidths.Solve
public import FixedWidths.Geometry

@[expose] public section

/-!
# From a solution of the correction system to two different bodies

A solution of the abstract system gives two different smooth convex bodies with the same chord
measure and the same widths in all the directions.
-/

open Real Set

namespace FixedWidths

lemma isJet_comb {k : ℕ} {j : ℝ} {m n : Fin k → JS} (hm : ∀ t, IsJet j (m t))
    (hn : ∀ t, IsJet j (n t)) (a : Fin k → ℝ × ℝ) : IsJet j (comb m n a) := by
  rw [comb_apply]
  exact Finset.sum_induction _ (IsJet j) (fun _ _ h h' => h.add h') IsJet.zero
    fun t _ => ((hm t).smul _).add ((hn t).smul _)

section
variable {j r : ℝ} (H : Reg j r) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CompleteSpace A] {C ε η ζ : ℝ} {u₀ : JS} {Ψ : A →L[ℝ] JS} {c : (ℝ × ℝ) →L[ℝ] JS} {Om : A →L[ℝ] JS}
  {L : YS →L[ℝ] JS} {φ : JS} {p : YS →L[ℝ] (ℝ × ℝ)} {k : ℕ} {θ : Fin k → ℝ}
  {R : (Fin k → ℝ) →L[ℝ] A} {D M0 : A →L[ℝ] (Fin k → ℝ)} {d : Fin k → ℝ} {h : ℕ}

/-- The equation at a solution. -/
lemma equation_of_solution (hη : η = j * ζ) (hη0 : η ≠ 0)
    (hpB : ∀ σ, p (opB H (c σ) φ) = σ) (hp0 : p (opB H u₀ φ) = 0)
    (hpe : ∀ e, p e = 0 → prP h e = 0)
    (hOm : ∀ a, opN H 0 (Om a) = (-j⁻¹) • opB H (Ψ a) φ)
    (hL : ∀ e, opN H 0 (L e) = j⁻¹ • (e - prP h e)) (hφ0 : opN H 0 φ = 0)
    {a : A} {σ : ℝ × ℝ} {e S : YS} {u ω : JS} (hu : u = u₀ + (Ψ a + η • c σ)) (hω : ω = Om a + L e)
    (hσ : σ = -p (opB H u ω + η⁻¹ • S))
    (he : e = -(opB H u₀ φ + η • opB H (c σ) φ + η • opB H u ω + S)) :
    opN H 0 (φ + η • ω) + ζ • opB H u (φ + η • ω) + ζ • S = 0 := by
  have h0 := H.j0.ne'
  have hpe0 : p e = 0 := by
    have e1 : p e = -(η • σ + η • p (opB H u ω) + p S) := by
      conv_lhs => rw [he]
      rw [map_neg, map_add, map_add, map_add, map_smul, map_smul, hpB, hp0, zero_add]
    have e2 : η • σ = -(η • p (opB H u ω) + p S) := by
      conv_lhs => rw [hσ]
      rw [map_add, map_smul, smul_neg, smul_add, smul_inv_smul₀ hη0]
    rw [e1, e2]; abel
  have hP := hpe e hpe0
  have e3 : opN H 0 ω = (-j⁻¹) • opB H (Ψ a) φ + j⁻¹ • e := by
    rw [hω, opN_add, hOm, hL, hP, sub_zero]
  have e4 : opB H u φ = opB H u₀ φ + (opB H (Ψ a) φ + η • opB H (c σ) φ) := by
    rw [hu, opB_add_left, opB_add_left, opB_smul_left]
  have e5 : η * j⁻¹ = ζ := by rw [hη]; field_simp
  rw [opN_add, hφ0, zero_add, opN_smul, e3, opB_add, opB_smul, e4, smul_add, smul_smul, smul_smul,
    mul_neg, e5]
  have e6 : ζ • e = -(ζ • (opB H u₀ φ + η • opB H (c σ) φ + η • opB H u ω + S)) := by
    conv_lhs => rw [he]
    rw [smul_neg]
  rw [e6]
  simp only [smul_add, neg_smul]
  abel

/-- The values at a solution. -/
lemma values_of_solution (hη0 : η ≠ 0) (hD : ∀ a, ev θ (Om a) = M0 a + D a)
    (hM : ∀ y, M0 (R y) = y) (hd : ev θ φ = η • d) {a : A} {e : YS}
    (ha : a = -R (d + ev θ (L e) + D a)) : ev θ (φ + η • (Om a + L e)) = 0 := by
  have h1 : M0 a = -(d + ev θ (L e) + D a) := by
    conv_lhs => rw [ha]
    rw [map_neg, hM]
  rw [map_add, map_smul, map_add, hD, h1, hd, ← smul_add]
  have : d + (-(d + ev θ (L e) + D a) + D a + ev θ (L e)) = 0 := by abel
  rw [this, smul_zero]

/-- Two bodies from a solution. -/
theorem exists_jets_of_sys
    (hS : Sys C ε η ζ u₀ Ψ c Om L (opBL H) (rem H ζ) φ p R (ev θ) D d)
    (hη : η = j * ζ) (hη1 : η ≤ 1 / 2) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 12)
    (hpB : ∀ σ, p (opB H (c σ) φ) = σ) (hp0 : p (opB H u₀ φ) = 0)
    (hpe : ∀ e, p e = 0 → prP h e = 0)
    (hOm : ∀ a, opN H 0 (Om a) = (-j⁻¹) • opB H (Ψ a) φ)
    (hL : ∀ e, opN H 0 (L e) = j⁻¹ • (e - prP h e)) (hφ0 : opN H 0 φ = 0)
    (hD : ∀ a, ev θ (Om a) = M0 a + D a) (hM : ∀ y, M0 (R y) = y) (hd : ev θ φ = η • d)
    (ju₀ : IsJet j u₀)
    (jΨ : ∀ a, IsJet j (Ψ a)) (jc : ∀ σ, IsJet j (c σ)) (jOm : ∀ a, IsJet j (Om a))
    (jL : ∀ e, IsJet j (L e)) (jφ : IsJet j φ) {δ : ℝ} (hδ : 12 * ζ / j ^ 2 ≤ δ) :
    ∃ (a : A) (σ : ℝ × ℝ) (ω u w : JS), u = u₀ + (Ψ a + η • c σ) ∧ w = φ + η • ω ∧ ‖ω‖ ≤ 1 ∧
      IsJet j (ζ • u + ζ • w) ∧ IsJet j (ζ • u - ζ • w) ∧
      ‖ζ • u + ζ • w‖ ≤ 3 * ζ ∧ ‖ζ • u - ζ • w‖ ≤ 3 * ζ ∧
      Admissible δ (wulff (jh j (ζ • u + ζ • w))) ∧ Admissible δ (wulff (jh j (ζ • u - ζ • w))) ∧
      SameChord (2 * r + 3) (wulff (jh j (ζ • u + ζ • w))) (wulff (jh j (ζ • u - ζ • w))) ∧
      ∀ i, width (wulff (jh j (ζ • u + ζ • w))) (θ i) =
        width (wulff (jh j (ζ • u - ζ • w))) (θ i) := by
  obtain ⟨a, σ, e, hu, hω, ha, hσ, he⟩ := hS.exists_solution
  have hη0 := hS.hη
  have j0 := H.j0
  set u := u₀ + (Ψ a + η • c σ) with hudef
  set ω := Om a + L e with hωdef
  have eqn := equation_of_solution H hη hη0.ne' hpB hp0 hpe hOm hL hφ0 hudef hωdef hσ he
  have val := values_of_solution hη0.ne' hD hM hd ha
  rw [← hωdef] at val
  set w := φ + η • ω with hwdef
  have hηω : ‖η • ω‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη0.le]
    calc _ ≤ 1 / 2 * 1 := mul_le_mul hη1 hω (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hw : ‖w‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [hS.hφ])
  have ju : IsJet j u := ju₀.add ((jΨ a).add ((jc σ).smul η))
  have jw : IsJet j w := jφ.add (((jOm a).add (jL e)).smul η)
  have nu : ‖ζ • u‖ ≤ ζ := by
    rw [norm_smul, Real.norm_of_nonneg hζ0.le]
    calc _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left hu hζ0.le
      _ = _ := mul_one _
  have nw : ‖ζ • w‖ ≤ 2 * ζ := by
    rw [norm_smul, Real.norm_of_nonneg hζ0.le]
    calc _ ≤ ζ * 2 := mul_le_mul_of_nonneg_left hw hζ0.le
      _ = _ := mul_comm _ _
  have n1 : ‖ζ • u + ζ • w‖ ≤ 3 * ζ := (norm_add_le _ _).trans (by linarith)
  have n2 : ‖ζ • u - ζ • w‖ ≤ 3 * ζ := (norm_sub_le _ _).trans (by linarith)
  have dl : ∀ v : JS, ‖v‖ ≤ 3 * ζ → 4 * ‖v‖ / j ^ 2 ≤ δ := fun v hv => by
    refine le_trans ?_ hδ
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have jp := (ju.smul ζ).add (jw.smul ζ)
  have jm := (ju.smul ζ).sub (jw.smul ζ)
  refine ⟨a, σ, ω, u, w, rfl, rfl, hω, jp, jm, n1, n2, pair_of_jets H jp jm
    (n1.trans (by linarith)) (n2.trans (by linarith)) (dl _ n1) (dl _ n2) (fun y => ?_)
    (fun i => ?_)⟩
  · have := opF_seg H hζ0 (by linarith) (hu.trans (by norm_num)) hw ju jw y
    rw [eqn] at this
    have h0 : (0 : YS) (y : Circ) = 0 := rfl
    rw [h0, mul_zero] at this
    linarith
  · have h1 : (w (θ i : Circ)).1 = 0 := congrFun val i
    change ζ * (u (θ i : Circ)).1 + ζ * (w (θ i : Circ)).1 =
      ζ * (u (θ i : Circ)).1 - ζ * (w (θ i : Circ)).1
    rw [h1]; ring

end

end FixedWidths
