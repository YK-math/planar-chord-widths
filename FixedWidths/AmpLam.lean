module

public import FixedWidths.AmpInv
public import FixedWidths.AmpPair
public import FixedWidths.Shift
public import FixedWidths.Trig

@[expose] public section

/-!
# The inverse of the linearised operator with odd frequencies

`LamJ g` is a jet with `N₀ (LamJ g) = g - P g`, where `P` is the projection to the frequencies `1`
and `j`. The bounds use the size `SB s g`: the function is at most `s` and its odd coefficients of
order `n` are at most `n² s / j²`.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

/-- The integral of `g` against `cos (n θ + b)` over a period. -/
noncomputable def CF (n : ℤ) (b : ℝ) : YS →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ θ in (0:ℝ)..2 * π, cos (n * θ + b) * g ((θ / 2 : ℝ) : Circ)
      map_add' := fun f g => by
        have cf : ∀ f : YS, Continuous fun θ : ℝ => cos (n * θ + b) * f ((θ / 2 : ℝ) : Circ) := fun f =>
          (by fun_prop : Continuous fun θ : ℝ => cos (n * θ + b)).mul
            (f.continuous.comp ((AddCircle.continuous_mk' π).comp (by fun_prop : Continuous fun θ : ℝ => θ / 2)))
        rw [← intervalIntegral.integral_add ((cf f).intervalIntegrable _ _) ((cf g).intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun θ _ => by simp; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by simp; ring } (2 * π)
    (fun g => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := ‖g‖)
        (f := fun θ : ℝ => cos (n * θ + b) * g ((θ / 2 : ℝ) : Circ)) (fun θ _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans
            (g.norm_coe_le_norm _))
      rw [sub_zero, abs_of_pos two_pi_pos, mul_comm ‖g‖] at this
      exact this)

lemma CF_apply (n : ℤ) (b : ℝ) (g : YS) :
    CF n b g = ∫ θ in (0:ℝ)..2 * π, cos (n * θ + b) * g ((θ / 2 : ℝ) : Circ) := rfl

lemma abs_CF_le (n : ℤ) (b : ℝ) (g : YS) : |CF n b g| ≤ 2 * π * ‖g‖ :=
  (CF n b).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ two_pi_pos.le _) g

lemma int_cos_add {k : ℤ} (hk : k ≠ 0) (c : ℝ) : ∫ s in (0:ℝ)..2 * π, cos (k * s + c) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_add (fun x => cos x) hk', integral_cos, mul_zero, zero_add,
    show (k:ℝ) * (2 * π) + c = c + k * (2 * π) by ring, sin_add_int_mul_two_pi, sub_self, smul_zero]

/-- Orthogonality with phases. -/
lemma int_cos_cos_phase (n m : ℤ) (b a : ℝ) : ∫ s in (0:ℝ)..2 * π, cos (n * s + b) * cos (m * s + a) =
    (if n = m then π * cos (b - a) else 0) + if n = -m then π * cos (b + a) else 0 := by
  have e : ∀ s : ℝ, cos (n * s + b) * cos (m * s + a) =
      (1 / 2) * cos (((n - m : ℤ):ℝ) * s + (b - a)) + (1 / 2) * cos (((n + m : ℤ):ℝ) * s + (b + a)) := by
    intro s; push_cast
    rw [show ((n:ℝ) - m) * s + (b - a) = (n * s + b) - (m * s + a) by ring,
      show ((n:ℝ) + m) * s + (b + a) = (n * s + b) + (m * s + a) by ring, cos_sub (n * s + b), cos_add (n * s + b)]; ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  congr 1
  · split_ifs with h
    · subst h; simp; ring
    · rw [int_cos_add (sub_ne_zero.2 h), mul_zero]
  · split_ifs with h
    · subst h; simp; ring
    · rw [int_cos_add (fun h' => h (by omega)), mul_zero]

lemma CF_cosY (n m : ℤ) (b a : ℝ) : CF n b (cosY m a) =
    (if n = m then π * cos (b - a) else 0) + if n = -m then π * cos (b + a) else 0 := by
  rw [← int_cos_cos_phase, CF_apply]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce
  rw [cosY_coe]; congr 2; ring

lemma CF_cosY_zero {n m : ℤ} (h : n.natAbs ≠ m.natAbs) (b a : ℝ) : CF n b (cosY m a) = 0 := by
  rw [CF_cosY, if_neg (by omega), if_neg (by omega), add_zero]

/-- A multiplier acts on the coefficients. -/
lemma CF_RM {m : ℕ → ℝ} (h : ∃ A, IsMult (fun n => (m n.natAbs : ℂ)) A) (n : ℤ) (b : ℝ) (g : YS) :
    CF n b (RM m g) = m n.natAbs * CF n b g := by
  have : (CF n b).comp (RM m) = m n.natAbs • CF n b := ext_cosY fun k a => by
    change CF n b (RM m (cosY k a)) = m n.natAbs • CF n b (cosY k a)
    rw [RM_cosY h, map_smul]
    by_cases e : n.natAbs = k.natAbs
    · rw [e]
    · rw [CF_cosY_zero e]; simp
  exact congrArg (fun f : YS →L[ℝ] ℝ => f g) this

section deriv

/-- The defect in `f(x) - f(0) = c ∫_0^x g`. -/
noncomputable def dY (c x : ℝ) (A B : YS →L[ℝ] YS) : YS →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ (x : Circ) : YS →L[ℝ] ℝ) -
    (ContinuousMap.evalCLM ℝ ((0:ℝ) : Circ) : YS →L[ℝ] ℝ)).comp A - c • (iF x).comp B

lemma dY_apply (c x : ℝ) (A B : YS →L[ℝ] YS) (g : YS) : dY c x A B g =
    A g (x : Circ) - A g ((0:ℝ) : Circ) - c * ∫ t in (0:ℝ)..x, B g (t : Circ) := rfl

/-- A differential relation holds if it holds on the modes. -/
lemma hasDeriv_ext {A B : YS →L[ℝ] YS} {c : ℝ}
    (h : ∀ n a (t : ℝ), HasDerivAt (fun t : ℝ => A (cosY n a) (t : Circ)) (c * B (cosY n a) (t : Circ)) t)
    (g : YS) (t : ℝ) : HasDerivAt (fun t : ℝ => A g (t : Circ)) (c * B g (t : Circ)) t := by
  have hc : ∀ g, Continuous fun t : ℝ => B g (t : Circ) := fun g =>
    (B g).continuous.comp (AddCircle.continuous_mk' π)
  have z : ∀ x, dY c x A B = 0 := fun x => ext_cosY fun n a => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => h n a t)
      (((hc _).const_mul c).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at this
    rw [dY_apply, this]; simp
  have e : (fun t : ℝ => A g (t : Circ)) =
      fun x => A g ((0:ℝ) : Circ) + c * ∫ t in (0:ℝ)..x, B g (t : Circ) := by
    ext x
    have := congrArg (fun f : YS →L[ℝ] ℝ => f g) (z x)
    simp only [dY_apply, zero_apply] at this; linarith
  rw [e]
  exact (((hc g).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul c).const_add _

end deriv

/-- The projection to the frequencies `1` and `j`. -/
noncomputable def Pr (j : ℕ) : YS →L[ℝ] YS := RM fun a => if a = 1 ∨ a = j then 1 else 0

lemma mult_Pr (j : ℕ) : IsMult (fun n : ℤ => (((if n.natAbs = 1 ∨ n.natAbs = j then 1 else 0 : ℝ)) : ℂ)) 2 where
  nonneg := by norm_num
  le u := by
    have e : ∀ n : ℤ, ‖(((if n.natAbs = 1 ∨ n.natAbs = j then 1 else 0 : ℝ)) : ℂ)‖ ^ 2 =
        if n.natAbs = 1 ∨ n.natAbs = j then (1:ℝ) else 0 := fun n => by split_ifs <;> simp
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (u.filter fun n => n.natAbs = 1 ∨ n.natAbs = j) ⊆ {(1:ℤ), -1, (j:ℤ), -(j:ℤ)} := fun n hn => by
      have := (Finset.mem_filter.mp hn).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have := (Finset.card_le_card this).trans Finset.card_le_four
    have : ((u.filter fun n => n.natAbs = 1 ∨ n.natAbs = j).card : ℝ) ≤ 4 := by exact_mod_cast this
    linarith

lemma Pr_cosY (j : ℕ) (n : ℤ) (a : ℝ) :
    Pr j (cosY n a) = (if n.natAbs = 1 ∨ n.natAbs = j then 1 else 0 : ℝ) • cosY n a :=
  RM_cosY ⟨2, mult_Pr j⟩ n a

lemma norm_Pr_le (j : ℕ) (g : YS) : ‖Pr j g‖ ≤ 2 * ‖g‖ := norm_Mul_le (mult_Pr j) g

lemma CF_Pr (j : ℕ) (n : ℤ) (b : ℝ) (g : YS) :
    CF n b (Pr j g) = (if n.natAbs = 1 ∨ n.natAbs = j then 1 else 0 : ℝ) * CF n b g :=
  CF_RM ⟨2, mult_Pr j⟩ n b g

/-- The size of a function: sup norm and weighted odd coefficients. -/
structure SB (j : ℕ) (s : ℝ) (g : YS) : Prop where
  b : ‖g‖ ≤ s
  c : ∀ n : ℤ, Odd n → ∀ b, (j:ℝ) ^ 2 * |CF n b g| ≤ (n:ℝ) ^ 2 * s

namespace Amp
variable {q : ℝ} {j : ℕ} (H : Amp q j)
include H

/-- Splitting of `RM nu` into the bounded part and the low odd part. -/
lemma nu_split (g : YS) (x : ℝ) : RM (nu q j) g (x : Circ) = RM (cutL j (nu q j)) g (x : Circ) +
    ∑ a ∈ (Finset.range (j + 1)).filter (Lo j), nu q j a / π * CF a (-(2 * a * x)) g := by
  let S : YS →L[ℝ] ℝ := ∑ a ∈ (Finset.range (j + 1)).filter (Lo j), (nu q j a / π) • CF a (-(2 * a * x))
  let ev : YS →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (x : Circ)
  have eS : ∀ g, S g = ∑ k ∈ (Finset.range (j + 1)).filter (Lo j), (nu q j k / π) * CF k (-(2 * k * x)) g := by
    intro g; simp [S]
  have : ev.comp (RM (nu q j)) = ev.comp (RM (cutL j (nu q j))) + S := ext_cosY fun n a => by
    change RM (nu q j) (cosY n a) (x : Circ) = RM (cutL j (nu q j)) (cosY n a) (x : Circ) + S (cosY n a)
    rw [RM_cosY H.ex_nu, RM_cosY ⟨_, H.mult_nu⟩]
    rw [eS]
    change nu q j n.natAbs * cos (2 * n * x + a) = cutL j (nu q j) n.natAbs * cos (2 * n * x + a) + _
    by_cases hl : Lo j n.natAbs
    · rw [Finset.sum_eq_single n.natAbs]
      · have hn0 : n ≠ 0 := fun h => by simp [h, Lo] at hl
        have h2 : CF (n.natAbs : ℤ) (-(2 * ((n.natAbs:ℕ):ℝ) * x)) (cosY n a) = π * cos (2 * n * x + a) := by
          rw [CF_cosY]
          rcases Int.natAbs_eq n with h | h
          · have hN : ((n.natAbs : ℕ) : ℝ) = n := by
              rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ n))]
            rw [if_pos h.symm, if_neg (by omega), add_zero, hN, ← cos_neg]; congr 2; ring
          · have hN : ((n.natAbs : ℕ) : ℝ) = -n := by
              rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast (by omega : n ≤ 0))]
            rw [if_neg (by omega), if_pos (by omega), zero_add, hN]; congr 2; ring
        rw [h2, cutL, if_pos hl]
        have := pi_pos.ne'; field_simp; ring
      · intro k _ hk
        rw [CF_cosY_zero (by simpa using hk), mul_zero]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hl.2; omega), hl⟩) h
    · rw [Finset.sum_eq_zero, add_zero, cutL, if_neg hl]
      intro k hk
      have hk := (Finset.mem_filter.1 hk).2
      rw [CF_cosY_zero (by rintro h; apply hl; simpa [← h] using hk), mul_zero]
  have h := congrArg (fun f : YS →L[ℝ] ℝ => f g) this
  change RM (nu q j) g (x : Circ) = RM (cutL j (nu q j)) g (x : Circ) + S g at h
  rw [h, eS]

omit H in
lemma half_deriv {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (2 * f' t) t) (θ : ℝ) :
    HasDerivAt (fun θ => f (θ / 2)) (f' (θ / 2)) θ := by
  have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  exact ((h (θ / 2)).comp θ h2).congr_deriv (by ring)

/-- The second derivative of the inverse. -/
noncomputable def CJ (q : ℝ) (j : ℕ) : YS →L[ℝ] YS :=
  (j:ℝ) ^ 2 • (ContinuousLinearMap.id ℝ YS - Pr j) - RM (nu q j) - RM (mu q j)

omit H in
lemma CJ_apply (g : YS) (x : Circ) :
    CJ q j g x = (j:ℝ) ^ 2 * (g x - Pr j g x) - RM (nu q j) g x - RM (mu q j) g x := rfl

/-- The inverse as a jet. -/
noncomputable def LamJ (g : YS) : Jet where
  f0 θ := RM (mu q j) g ((θ / 2 : ℝ) : Circ)
  f1 θ := DM (mu q j) g ((θ / 2 : ℝ) : Circ)
  f2 θ := CJ q j g ((θ / 2 : ℝ) : Circ)
  d1 θ := by
    have := hasDeriv_ext (A := RM (mu q j)) (B := DM (mu q j)) (c := 2) (fun n a (t : ℝ) => by
      rw [RM_cosY H.ex_mu, DM_cosY H.ex_dmu]
      change HasDerivAt (fun t : ℝ => mu q j n.natAbs * cos (2 * n * t + a)) _ t
      have d := (((hasDerivAt_id t).const_mul (2 * (n:ℝ))).add_const a).cos.const_mul (mu q j n.natAbs)
      exact d.congr_deriv (by simp only [id]; ring)) g
    exact half_deriv this θ
  d2 θ := by
    have := hasDeriv_ext (A := DM (mu q j)) (B := CJ q j) (c := 2) (fun n a (t : ℝ) => by
      have e : (fun t : ℝ => DM (mu q j) (cosY n a) (t : Circ)) =
          fun t : ℝ => -(n * mu q j n.natAbs) * sin (2 * n * t + a) := by
        funext t; rw [DM_cosY H.ex_dmu]; ring
      rw [e, CJ_apply, RM_cosY H.ex_mu, RM_cosY H.ex_nu, Pr_cosY]
      have d := (((hasDerivAt_id t).const_mul (2 * (n:ℝ))).add_const a).sin.const_mul (-(n * mu q j n.natAbs))
      refine d.congr_deriv ?_
      change _ = 2 * ((j:ℝ) ^ 2 * (cos (2 * n * t + a) - _ * cos (2 * n * t + a)) -
        nu q j n.natAbs * cos (2 * n * t + a) - mu q j n.natAbs * cos (2 * n * t + a))
      simp only [id]
      unfold mu nu
      split_ifs with h
      · ring
      · have hP := abs_pos.1 (H.phi_ne h)
        have h1 := Phi_eq_tau (q := q) (by linarith [H.hq]) n.natAbs
        have h2 : ((n.natAbs : ℕ) : ℝ) ^ 2 = n ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        rw [h2] at h1
        have h3 : tau q n.natAbs = Phi q n.natAbs - 1 + n ^ 2 := by linarith
        rw [h3]; field_simp; ring) g
    exact half_deriv this θ
  c2 := (CJ q j g).continuous.comp ((AddCircle.continuous_mk' π).comp (by fun_prop : Continuous fun θ : ℝ => θ / 2))
  per θ := by
    rw [show (θ + 2 * π) / 2 = θ / 2 + π by ring]
    congr 1
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The constant of the inverse. -/
noncomputable def lamK : ℝ := 432 * invA + 70

omit H in
lemma lamK_pos : 0 < lamK := by have := invA_pos; unfold lamK; positivity

lemma LamJ_G (g : YS) (θ : ℝ) : (H.LamJ g).G θ = 2 * RM (evn (mu q j)) g ((θ / 2 : ℝ) : Circ) := by
  have : RM (mu q j) + (shY (π / 2)).comp (RM (mu q j)) = (2:ℝ) • RM (evn (mu q j)) := ext_cosY fun n a => by
    change RM (mu q j) (cosY n a) + shY (π / 2) (RM (mu q j) (cosY n a)) = (2:ℝ) • RM (evn (mu q j)) (cosY n a)
    rw [RM_cosY H.ex_mu, RM_cosY ⟨_, H.mult_mue⟩, map_smul, shY_cosY]
    ext x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    change mu q j n.natAbs * cos (2 * n * x + a) + mu q j n.natAbs * cos (2 * n * x + (2 * n * (π / 2) + a)) =
      2 * (evn (mu q j) n.natAbs * cos (2 * n * x + a))
    rw [show 2 * n * x + (2 * n * (π / 2) + a) = 2 * n * x + a + n * π by ring, cos_add_int_mul_pi]
    unfold evn
    split_ifs with e
    · rw [(Int.natAbs_even.1 e).neg_one_zpow]; ring
    · rw [(Int.not_even_iff_odd.1 fun h => e (Int.natAbs_even.2 h)).neg_one_zpow]; ring
  have h := congrArg (fun f : YS →L[ℝ] YS => f g ((θ / 2 : ℝ) : Circ)) this
  have e : ((((θ + π) / 2 : ℝ)) : Circ) = ((θ / 2 : ℝ) : Circ) + ((π / 2 : ℝ) : Circ) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  change RM (mu q j) g _ + RM (mu q j) g _ = _
  rw [e]; exact h

lemma LamJ_G1 (g : YS) (θ : ℝ) : (H.LamJ g).G1 θ = 2 * DM (evn (mu q j)) g ((θ / 2 : ℝ) : Circ) := by
  have : DM (mu q j) + (shY (π / 2)).comp (DM (mu q j)) = (2:ℝ) • DM (evn (mu q j)) := ext_cosY fun n a => by
    ext x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    change DM (mu q j) (cosY n a) (x : Circ) + DM (mu q j) (cosY n a) ((x : Circ) + ((π / 2 : ℝ) : Circ)) =
      2 * DM (evn (mu q j)) (cosY n a) (x : Circ)
    rw [← AddCircle.coe_add]
    change DM (mu q j) (cosY n a) (x : Circ) + DM (mu q j) (cosY n a) ((x + π / 2 : ℝ) : Circ) =
      2 * DM (evn (mu q j)) (cosY n a) (x : Circ)
    rw [DM_cosY H.ex_dmu, DM_cosY H.ex_dmu, DM_cosY ⟨_, H.mult_dmue⟩,
      show 2 * n * (x + π / 2) + a = 2 * n * x + a + n * π by ring, sin_add_int_mul_pi]
    unfold evn
    split_ifs with e
    · rw [(Int.natAbs_even.1 e).neg_one_zpow]; ring
    · rw [(Int.not_even_iff_odd.1 fun h => e (Int.natAbs_even.2 h)).neg_one_zpow]; ring
  have h := congrArg (fun f : YS →L[ℝ] YS => f g ((θ / 2 : ℝ) : Circ)) this
  have e : ((((θ + π) / 2 : ℝ)) : Circ) = ((θ / 2 : ℝ) : Circ) + ((π / 2 : ℝ) : Circ) := by
    rw [← AddCircle.coe_add]; congr 1; ring
  change DM (mu q j) g _ + DM (mu q j) g _ = _
  rw [e]; exact h

/-- **Bound for the inverse.** -/
theorem LamJ_MB {s : ℝ} {g : YS} (hg : SB j s g) : MB j (lamK * j * s) (H.LamJ g) := by
  have hj := H.r0
  have hj2 := H.r2
  have hA := invA_pos
  have hs : 0 ≤ s := (norm_nonneg _).trans hg.b
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [H.LamJ_G, abs_mul, abs_two]
    have h1 := ((RM (evn (mu q j)) g).norm_coe_le_norm ((t / 2 : ℝ) : Circ)).trans (norm_Mul_le H.mult_mue g)
    rw [Real.norm_eq_abs] at h1
    calc _ ≤ 2 * (invA * (72 * j) * s) := by gcongr; exact h1.trans (by gcongr; exact hg.b)
      _ = 144 * invA * j * s := by ring
      _ ≤ _ := by unfold lamK; gcongr; linarith
  · rw [H.LamJ_G1, abs_mul, abs_two]
    have h1 := ((DM (evn (mu q j)) g).norm_coe_le_norm ((t / 2 : ℝ) : Circ)).trans (norm_Mul_le H.mult_dmue g)
    rw [Real.norm_eq_abs] at h1
    calc _ ≤ 2 * (invA * (72 * (j:ℝ) ^ 2) * s) := by gcongr; exact h1.trans (by gcongr; exact hg.b)
      _ = j * (144 * invA * j * s) := by ring
      _ ≤ _ := by unfold lamK; gcongr; linarith
  · have e : (H.LamJ g).rho t = (j:ℝ) ^ 2 * (g ((t / 2 : ℝ) : Circ) - Pr j g ((t / 2 : ℝ) : Circ)) -
        RM (nu q j) g ((t / 2 : ℝ) : Circ) := by
      simp only [rho, LamJ, CJ_apply]; ring
    have a1 : |g ((t / 2 : ℝ) : Circ)| ≤ s := (g.norm_coe_le_norm _).trans hg.b
    have a2 : |Pr j g ((t / 2 : ℝ) : Circ)| ≤ 2 * s :=
      ((Pr j g).norm_coe_le_norm _).trans ((norm_Pr_le j g).trans (by linarith [hg.b]))
    have a3 : |RM (cutL j (nu q j)) g ((t / 2 : ℝ) : Circ)| ≤ invA * (432 * (j:ℝ) ^ 3) * s :=
      ((RM (cutL j (nu q j)) g).norm_coe_le_norm _).trans ((norm_Mul_le H.mult_nu g).trans (by
        gcongr; exact hg.b))
    have a4 : |∑ a ∈ (Finset.range (j + 1)).filter (Lo j), nu q j a / π * CF a (-(2 * a * (t / 2))) g| ≤
        (j + 1) * (40 * (j:ℝ) ^ 2 * s) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ a ∈ (Finset.range (j + 1)).filter (Lo j),
          |nu q j a / π * CF a (-(2 * a * (t / 2))) g| ≤ 40 * (j:ℝ) ^ 2 * s := fun a ha => by
        have hl := (Finset.mem_filter.1 ha).2
        have c := hg.c a (by exact_mod_cast hl.1) (-(2 * a * (t / 2)))
        have n := H.nu_low hl
        rw [abs_mul, abs_div, abs_of_pos pi_pos]
        have b1 : |nu q j a| / π ≤ |nu q j a| := div_le_self (abs_nonneg _) (by linarith [pi_gt_three])
        set X := |CF a (-(2 * a * (t / 2))) g|
        have hX : 0 ≤ X := abs_nonneg _
        push_cast at c
        have : (j:ℝ) ^ 2 * (|nu q j a| * X) ≤ (j:ℝ) ^ 2 * (40 * (j:ℝ) ^ 2 * s) := by
          calc _ = |nu q j a| * ((j:ℝ) ^ 2 * X) := by ring
            _ ≤ |nu q j a| * ((a:ℝ) ^ 2 * s) := by gcongr
            _ = (|nu q j a| * (a:ℝ) ^ 2) * s := by ring
            _ ≤ 40 * (j:ℝ) ^ 4 * s := by gcongr
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_right b1 hX).trans (le_of_mul_le_mul_left this (by positivity))
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      have := (Finset.card_filter_le (Finset.range (j + 1)) (Lo j)).trans (Finset.card_range _).le
      exact_mod_cast this
    rw [e, H.nu_split]
    have a5 : |g ((t / 2 : ℝ) : Circ) - Pr j g ((t / 2 : ℝ) : Circ)| ≤ 3 * s := by
      refine (abs_sub _ _).trans ?_; linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ) ^ 2)]
    have a6 := (abs_add_le _ _).trans (add_le_add a3 a4)
    refine (add_le_add (mul_le_mul_of_nonneg_left a5 (by positivity)) a6).trans ?_
    unfold lamK
    have k1 : (j:ℝ) ^ 2 * s * 2 ≤ (j:ℝ) ^ 2 * s * j := by gcongr
    nlinarith

lemma lin_LamJ (g g' : YS) (x : ℝ) : H.LamJ (g + x • g') = (H.LamJ g).lin x (H.LamJ g') :=
  ext' fun t => by simp [LamJ]

/-- A crude bound for all derivatives. -/
theorem LamJ_crude : ∃ B > 0, ∀ g, SJ j (B * ‖g‖) (H.LamJ g) := by
  have h1 : (1:ℝ) ≤ j := by linarith [H.r2]
  refine ⟨‖RM (mu q j)‖ + ‖DM (mu q j)‖ + ‖CJ q j‖ + 1, by positivity, fun g => ?_⟩
  set B := ‖RM (mu q j)‖ + ‖DM (mu q j)‖ + ‖CJ q j‖ + 1 with hB
  have k : ∀ A : YS →L[ℝ] YS, ‖A‖ ≤ B → ∀ x, |A g x| ≤ B * ‖g‖ := fun A hA x =>
    ((A g).norm_coe_le_norm x).trans ((A.le_opNorm g).trans (by gcongr))
  have b1 : 0 ≤ ‖RM (mu q j)‖ := norm_nonneg (RM (mu q j))
  have b2 : 0 ≤ ‖DM (mu q j)‖ := norm_nonneg (DM (mu q j))
  have b3 : 0 ≤ ‖CJ q j‖ := norm_nonneg (CJ q j)
  have hBg : 0 ≤ B * ‖g‖ := by positivity
  exact ⟨fun t => k _ (by rw [hB]; linarith) _,
    fun t => (k (DM (mu q j)) (by rw [hB]; linarith) _).trans (le_mul_of_one_le_left hBg h1),
    fun t => (k (CJ q j) (by rw [hB]; linarith) _).trans (le_mul_of_one_le_left hBg (by nlinarith))⟩

/-- The coefficients of the inverse. -/
lemma int_LamJ (n : ℤ) (b : ℝ) (g : YS) :
    ∫ θ in (0:ℝ)..2 * π, cos (n * θ + b) * (H.LamJ g).f0 θ = mu q j n.natAbs * CF n b g :=
  CF_RM H.ex_mu n b g

end Amp
end FixedWidths
