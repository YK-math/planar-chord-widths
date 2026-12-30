module

public import FixedWidths.AmpSolve

@[expose] public section

/-!
# The choice of the second harmonic

The coefficient of the quotient at the resonant frequency depends continuously on the coefficient
`b` of the second harmonic and changes sign. At a zero the quotient vanishes identically.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

namespace Amp
variable {p : ℝ} {j : ℕ} {H : Amp (2 * p + 3) j} {t e B : ℝ} (P : Pm p j H t e B)
include P

/-- Lipschitz dependence of the quotient on `b`. -/
lemma Pm.TY_lip {b b' : ℝ} (hb : |b| ≤ t) (hb' : |b'| ≤ t) {g : YS} (hg : ‖g‖ ≤ 1) :
    ‖TY P.R (vB j b t) (H.wJ g) e - TY P.R (vB j b' t) (H.wJ g) e‖ ≤ 8 * nnC / e * |b - b'| := by
  have he := P.e0
  have hnn := nnC_pos
  have hj := P.j0.le
  have hB := P.B0
  have hw := (P.ok hb).wJ_SJ P.R hg
  have m : MB (j:ℝ) (8 * |b - b'|) ((const 0).lin (b - b') (cosJ (2 * j) 0)) := by
    have := ((zero_SJ (j:ℝ)).lin (cos2_SJ P.R) (b - b')).mb P.R.j1
    rwa [show 2 * (0 + |b - b'| * 4) = 8 * |b - b'| by ring] at this
  have s : ∀ e' : ℝ, |e'| = e → ∀ {b : ℝ}, |b| ≤ t → SJ (j:ℝ) 1 ((vB j b t).lin e' (H.wJ g)) := fun e' h b hb =>
    ((vB_SJ P.R P.j4 hb).lin hw e').mono (by
      rw [h]; have := P.eB; have := P.t1; nlinarith [mul_pos he hB]) hj
  have k : ∀ e' : ℝ, |e'| = e → ∀ θ, |FN p j ((vB j b t).lin e' (H.wJ g)) θ - FN p j ((vB j b' t).lin e' (H.wJ g)) θ| ≤
      nnC * (8 * |b - b'|) := fun e' h θ => by
    have e1 : (vB j b t).lin e' (H.wJ g) = ((vB j b' t).lin e' (H.wJ g)).lin 1 ((const 0).lin (b - b') (cosJ (2 * j) 0)) :=
      ext' fun θ => by simp [vB]; ring
    have h1 := s e' h hb
    rw [e1] at h1 ⊢
    exact FN_sub_le (H := P.R) (θ := θ) (hu := h1) (hu' := s e' h hb') (hz := m)
  refine ys_norm_le (by positivity) fun θ => ?_
  change |TY P.R (vB j b t) (H.wJ g) e ((θ / 2 : ℝ) : Circ) - TY P.R (vB j b' t) (H.wJ g) e ((θ / 2 : ℝ) : Circ)| ≤ _
  rw [TY_half, TY_half, Tq, Tq, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * e), div_le_iff₀ (by positivity)]
  have a1 := abs_le.1 (k e (abs_of_pos he) θ)
  have a2 := abs_le.1 (k (-e) (by rw [abs_neg, abs_of_pos he]) θ)
  have : 8 * nnC / e * |b - b'| * (2 * e) = 2 * (nnC * (8 * |b - b'|)) := by field_simp
  rw [this, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **The solution at a suitable second harmonic.** -/
theorem Pm.exists_zero (hs : 8 * ampS * j * t ≤ 1) : ∃ b g, |b| ≤ t ∧ SB j (24 * eeK * (8 * t)) g ∧
    TY P.R (vB j b t) (H.wJ g) e = 0 := by
  have hj := P.j0
  have ht := P.t0
  have j1 : 1 ≤ j := by have := P.j4; omega
  have hnn := nnC_pos
  have hK := lamK_pos
  have hE := eeK_pos
  have he := P.e0
  have hS : 0 < ampS := by unfold ampS; positivity
  have ab : ∀ {b : ℝ}, b ∈ Icc (-t) t → |b| ≤ t := fun h => abs_le.2 h
  have X : ∀ b : ℝ, ∃ g, b ∈ Icc (-t) t → SB j (24 * eeK * (8 * t)) g ∧ H.PsiE P.R (vB j b t) e g = g := fun b => by
    by_cases hb : b ∈ Icc (-t) t
    · obtain ⟨g, hg⟩ := (P.ok (ab hb)).exists_fix P.R
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose G hG using X
  let T : ℝ → YS := fun b => TY P.R (vB j b t) (H.wJ (G b)) e
  -- Lipschitz bounds
  set L := 8 * nnC / e with hL
  have L0 : 0 < L := by positivity
  set A := 2 * (2 * π * (j:ℝ) ^ 2 * (3 * L)) with hA
  have A0 : 0 < A := by positivity
  have gl : ∀ b ∈ Icc (-t) t, ∀ b' ∈ Icc (-t) t, ‖G b - G b'‖ ≤ A * |b - b'| := fun b hb b' hb' => by
    have O := P.ok (ab hb)
    have h1 := fix_close (Ψ := H.PsiE P.R (vB j b t) e) (Ψ' := H.PsiE P.R (vB j b' t) e) j1
      (fun g g' s hg hg' hs => O.contr P.R hg hg' hs) (hG b hb).1 (hG b' hb').1 (hG b hb).2 (hG b' hb').2
    have h2 := P.TY_lip (ab hb) (ab hb') (P.g1 (hG b' hb').1)
    have h3 : ‖H.PsiE P.R (vB j b t) e (G b') - H.PsiE P.R (vB j b' t) e (G b')‖ ≤ 3 * (L * |b - b'|) := by
      set D := TY P.R (vB j b t) (H.wJ (G b')) e - TY P.R (vB j b' t) (H.wJ (G b')) e with hD
      have : H.PsiE P.R (vB j b t) e (G b') - H.PsiE P.R (vB j b' t) e (G b') = -(D - Pr j D) := by
        rw [hD]; simp only [PsiE, EE, map_sub]; abel
      rw [this, norm_neg]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_Pr_le j D]
    refine h1.trans ?_
    calc _ ≤ 2 * (2 * π * (j:ℝ) ^ 2 * (3 * (L * |b - b'|))) := by gcongr
      _ = _ := by rw [hA]; ring
  set C := eeK * (2 * (8 * t)) * (lamK * j * (2 * π * (j:ℝ) ^ 2)) with hC
  have C0 : 0 < C := by positivity
  have tl : ∀ b ∈ Icc (-t) t, ∀ b' ∈ Icc (-t) t, ‖T b - T b'‖ ≤ (C * A + 3 * A + L) * |b - b'| := fun b hb b' hb' => by
    have O := P.ok (ab hb)
    have h1 := (O.EE_sub P.R (P.g1 (hG b hb).1) (P.g1 (hG b' hb').1) (SB.triv j1 (G b - G b'))).b
    have h2 := P.TY_lip (ab hb) (ab hb') (P.g1 (hG b' hb').1)
    have h3 := gl b hb b' hb'
    have e1 : T b - T b' = (H.EE P.R (vB j b t) e (G b) - H.EE P.R (vB j b t) e (G b')) +
        ((G b - G b') - Pr j (G b - G b')) +
        (TY P.R (vB j b t) (H.wJ (G b')) e - TY P.R (vB j b' t) (H.wJ (G b')) e) := by
      simp only [T, EE, map_sub]; abel
    rw [e1]
    have h4 : ‖(G b - G b') - Pr j (G b - G b')‖ ≤ 3 * ‖G b - G b'‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_Pr_le j (G b - G b')])
    have h5 : ‖H.EE P.R (vB j b t) e (G b) - H.EE P.R (vB j b t) e (G b')‖ ≤ C * ‖G b - G b'‖ :=
      h1.trans (le_of_eq (by rw [hC]; ring))
    refine (norm_add₃_le).trans ?_
    calc _ ≤ C * (A * |b - b'|) + 3 * (A * |b - b'|) + L * |b - b'| := by
          refine add_le_add (add_le_add (h5.trans ?_) (h4.trans ?_)) h2 <;> gcongr
      _ = _ := by ring
  have cT : ContinuousOn T (Icc (-t) t) := by
    refine LipschitzOnWith.continuousOn (K := ⟨C * A + 3 * A + L, by positivity⟩) ?_
    refine LipschitzOnWith.of_dist_le_mul fun b hb b' hb' => ?_
    rw [dist_eq_norm, Real.dist_eq]; exact tl b hb b' hb'
  -- the sign change
  set β := 8 * ampS * j * t ^ 2 with hβ
  have β0 : 0 < β := by positivity
  have βt : β ≤ t := by nlinarith
  have hmix : mixed (2 * p + 3) (2 * j) (-j) / (2 * (j:ℝ) ^ 4) ≤ -(1 / 8) := by
    have := mixed_two_le H.ev H.j2 ⟨by linarith [H.hq], H.root⟩
    rw [div_le_iff₀ (by positivity)]; linarith
  have cs : ContinuousOn (fun b => CF j 0 (T b)) (Icc (-β) β) :=
    (CF j 0).continuous.comp_continuousOn (cT.mono (Icc_subset_Icc (by linarith) βt))
  have ev : ∀ b, b ∈ Icc (-t) t → _ := fun b hb => abs_le.1 (P.coef_j (ab hb) (hG b hb).1)
  have m1 : β ∈ Icc (-t) t := ⟨by linarith, βt⟩
  have m2 : -β ∈ Icc (-t) t := ⟨by linarith, by linarith⟩
  have q1 : β * (mixed (2 * p + 3) (2 * j) (-j) / (2 * (j:ℝ) ^ 4) * π) ≤ -(π * ampS * j * t ^ 2) := by
    calc _ ≤ β * (-(1 / 8) * π) := by have := pi_pos; gcongr
      _ = _ := by rw [hβ]; ring
  have v1 : CF j 0 (T β) ≤ 0 := by linarith [(ev β m1).2]
  have v2 : 0 ≤ CF j 0 (T (-β)) := by linarith [(ev (-β) m2).1]
  obtain ⟨b, hb, h0⟩ := intermediate_value_Icc' (by linarith : -β ≤ β) cs ⟨v1, v2⟩
  have hb : b ∈ Icc (-t) t := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨b, G b, ab hb, (hG b hb).1, ?_⟩
  change CF j 0 (T b) = 0 at h0
  have O := P.ok (ab hb)
  have s1 : ∀ n, CF n (π / 2) (T b) = 0 := fun n => O.sine H P.R (vB_nj b t) (hG b hb).1 (hG b hb).2 n
  obtain ⟨i1, i2⟩ := O.fix_eq P.R (hG b hb).2
  -- the first frequency
  have w1 : CF 1 0 (T b) = 0 := by
    have hc : ∀ θ, Tq p j e (vB j b t) ((const 0).lin 1 (H.wJ (G b))) θ - Tq p j e (vB j b t) (const 0) θ -
        NN j p (const 0) (H.wJ (G b)) θ = Tq p j e (vB j b t) (H.wJ (G b)) θ - G b ((θ / 2 : ℝ) : Circ) := fun θ => by
      have n0 : NN j p (const 0) (cosJ j 0) θ = 0 := by
        have := NN_zero_cosJ P.R (j:ℤ) 0 θ
        rwa [Int.natAbs_natCast, H.root, zero_div, zero_mul] at this
      rw [Tq_zero, show (const 0).lin 1 (H.wJ (G b)) = H.wJ (G b) from ext' fun t => by simp]
      nth_rewrite 2 [wJ]
      rw [NN_lin P.R, n0, H.NN_LamJ P.R, i1]; simp
    have hB := P.B0
    have cl : Cl (j:ℝ) e (2 * (8 * t)) (vB j b t) (const 0) (const 0) (H.wJ (G b)) := O.cl fun x hx =>
      ((zero_SJ _).lin (O.wJ_SJ P.R (P.g1 (hG b hb).1)) x).mono (by
        rw [abs_of_nonneg hx.1]; nlinarith [hx.1, hx.2]) hj.le
    have := Tq_odd P.R he.ne' cl (P.w_MB (hG b hb).1) (n := 1) (by decide) 0
    simp only [hc] at this
    norm_num at this
    have c1 := P.cw (b := b) (G b)
    have c2 : Continuous fun θ : ℝ => G b ((θ / 2 : ℝ) : Circ) :=
      (G b).continuous.comp ((AddCircle.continuous_mk' π).comp (by fun_prop : Continuous fun θ : ℝ => θ / 2))
    have z : CF 1 0 (G b) = 0 := by
      have := CF_Pr j 1 0 (G b)
      rw [i1, map_zero] at this
      simpa using this.symm
    have e1 : CF 1 0 (T b) - CF 1 0 (G b) =
        ∫ θ in (0:ℝ)..2 * π, cos θ * (Tq p j e (vB j b t) (H.wJ (G b)) θ - G b ((θ / 2 : ℝ) : Circ)) := by
      rw [CF_apply, CF_apply]
      have : ∀ θ : ℝ, T b ((θ / 2 : ℝ) : Circ) = Tq p j e (vB j b t) (H.wJ (G b)) θ := fun θ => TY_half _ _ _ _ _
      simp only [this]
      rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      beta_reduce
      rw [Int.cast_one, one_mul, add_zero]; ring
    rw [z, sub_zero] at e1
    rw [e1]; exact this
  -- the projection vanishes
  have ph : ∀ n : ℤ, CF n 0 (T b) = 0 → ∀ a, CF n a (T b) = 0 := fun n h a => by
    have c0 : Continuous fun θ : ℝ => T b ((θ / 2 : ℝ) : Circ) :=
      (T b).continuous.comp ((AddCircle.continuous_mk' π).comp (by fun_prop : Continuous fun θ : ℝ => θ / 2))
    have : CF n a (T b) = cos a * CF n 0 (T b) + sin a * CF n (π / 2) (T b) := by
      rw [CF_apply, CF_apply, CF_apply, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      beta_reduce
      rw [cos_add_pi_div_two, cos_add, add_zero]; ring
    rw [this, h, s1]; ring
  have pr : ∀ x : ℝ, π * Pr j (T b) (x : Circ) = CF 1 (-(2 * x)) (T b) + CF j (-(2 * j * x)) (T b) := fun x => by
    let ev : YS →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x : Circ)
    have : π • ev.comp (Pr j) = CF 1 (-(2 * x)) + CF j (-(2 * j * x)) := ext_cosY fun n a => by
      change π * Pr j (cosY n a) (x : Circ) = CF 1 (-(2 * x)) (cosY n a) + CF j (-(2 * j * x)) (cosY n a)
      have j2 := P.j4
      rw [Pr_cosY, CF_cosY, CF_cosY]
      change π * (_ * cos (2 * n * x + a)) = _
      have d1 : cos (2 * n * x + a) = cos (-(2 * n * x) - a) := by rw [← cos_neg]; congr 1; ring
      rcases Int.natAbs_eq n with h | h
      · by_cases h1 : n.natAbs = 1
        · have : n = 1 := by omega
          subst this
          rw [if_pos (by simp), if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), d1]; push_cast; ring_nf
        · by_cases h2 : n.natAbs = j
          · have : n = j := by omega
            subst this
            rw [if_pos (by simp), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), d1]; push_cast; ring_nf
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · by_cases h1 : n.natAbs = 1
        · have : n = -1 := by omega
          subst this
          rw [if_pos (by simp), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring_nf
        · by_cases h2 : n.natAbs = j
          · have : n = -j := by omega
            subst this
            rw [if_pos (by simp), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring_nf
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    exact congrArg (fun f : YS →L[ℝ] ℝ => f (T b)) this
  change T b = 0
  have i2 : T b = Pr j (T b) := i2
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  have h := pr x
  rw [ph 1 w1, ph j h0, add_zero] at h
  have := (mul_eq_zero.1 h).resolve_left pi_pos.ne'
  rw [i2]; exact this

end Amp
end FixedWidths
