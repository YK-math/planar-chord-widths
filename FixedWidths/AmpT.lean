module

public import FixedWidths.AmpPair

@[expose] public section

/-!
# The symmetric difference quotient of the chord density

`Tq e v w = (F (v + e w) - F (v - e w)) / (2 e)` in the disc normalisation. It is compared with
the linearised operator `NN v₀ w`, both in the sup norm and against odd harmonics.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

variable {j p : ℝ} (v w u z v₀ : Jet) (e θ : ℝ)

/-- The normalised chord density. -/
noncomputable def FN (p j : ℝ) (v : Jet) (θ : ℝ) : ℝ := (2 * p + 2) / Zk p * F p (pert j v) θ

/-- The symmetric difference quotient. -/
noncomputable def Tq (p j e : ℝ) (v w : Jet) (θ : ℝ) : ℝ := (FN p j (v.lin e w) θ - FN p j (v.lin (-e) w) θ) / (2 * e)

lemma F_per_all (p : ℝ) (h : Jet) (θ : ℝ) : F p h (θ + 2 * π) = F p h θ := by
  simp only [F, W, h.rho_per, B_per', R_per']

lemma FN_per : FN p j v (θ + 2 * π) = FN p j v θ := by rw [FN, FN, F_per_all]
lemma Tq_per : Tq p j e v w (θ + 2 * π) = Tq p j e v w θ := by rw [Tq, Tq, FN_per, FN_per]

lemma NN_per : NN j p v w (θ + 2 * π) = NN j p v w θ := by
  have : ∀ s, ∀ v : Jet, ptJ j v (θ + 2 * π) s = ptJ j v θ s := fun s v => by
    simp only [ptJ, v.per, v.per1, v.per2, show θ + 2 * π + π + s = θ + π + s + 2 * π by ring]
  simp only [NN, this]

lemma pert_lin (x : ℝ) : pert j (u.lin x z) = (pert j u).lin (x / j ^ 2) z := ext' fun t => by simp [pert]; ring

section
variable (H : Reg j p)
include H

lemma cont_FN {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous fun z => FN p j v (f z) := continuous_const.mul (cont_F H.r2 _ hf)

lemma cont_Tq : Continuous fun θ => Tq p j e v w θ :=
  ((cont_FN _ H continuous_id).sub (cont_FN _ H continuous_id)).div_const _

lemma cont_NN_lin {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => NN j p (u.lin (f y) z) w (g y) := by
  simp only [NN_eq_DF H, pert_lin]
  exact continuous_const.mul (cont_DF_lin H.r2 (pert j u) w z (hf.div_const _) hg)

lemma hasDerivAt_FN (x : ℝ) : HasDerivAt (fun x => FN p j (u.lin x z) θ) (NN j p (u.lin x z) z θ) x := by
  have h := hasDerivAt_F H.r2 (pert j u) z (x / j ^ 2) θ
  have h2 := (h.comp x ((hasDerivAt_id x).div_const (j ^ 2))).const_mul ((2 * p + 2) / Zk p)
  have e1 : (fun x => FN p j (u.lin x z) θ) =
      fun x => (2 * p + 2) / Zk p * ((fun x => F p ((pert j u).lin x z) θ) ∘ fun x => id x / j ^ 2) x := by
    funext x; rw [FN, pert_lin]; rfl
  rw [e1]
  refine h2.congr_deriv ?_
  rw [NN_eq_DF H, pert_lin]
  have := H.j0.ne'; have := (Zk_pos H.r2).ne'
  field_simp

omit H in
lemma lin_lin3 (x : ℝ) : v.lin e (w.lin x z) = (v.lin e w).lin (e * x) z := ext' fun t => by simp; ring

lemma hasDerivAt_Tq (he : e ≠ 0) (x : ℝ) : HasDerivAt (fun x => Tq p j e v (w.lin x z) θ)
    ((NN j p (v.lin e (w.lin x z)) z θ + NN j p (v.lin (-e) (w.lin x z)) z θ) / 2) x := by
  have k : ∀ e : ℝ, HasDerivAt (fun x => FN p j (v.lin e (w.lin x z)) θ) (NN j p (v.lin e (w.lin x z)) z θ * e) x := fun e => by
    simp only [lin_lin3]
    exact (hasDerivAt_FN (v.lin e w) z θ H (e * x)).comp x (((hasDerivAt_id x).const_mul e).congr_deriv (mul_one e))
  exact (((k e).fun_sub (k (-e))).div_const (2 * e)).congr_deriv (by field_simp; ring)

omit H in
/-- The two bases stay close to `v₀` along the segment. -/
structure Cl (j e D : ℝ) (v v₀ w z : Jet) : Prop where
  s0 : SJ j (1 / 3) v₀
  s1 : ∀ x ∈ Icc (0:ℝ) 1, SJ j (1 / 3) (v.lin e (w.lin x z))
  s2 : ∀ x ∈ Icc (0:ℝ) 1, SJ j (1 / 3) (v.lin (-e) (w.lin x z))
  d1 : ∀ x ∈ Icc (0:ℝ) 1, SJ j D ((v.lin e (w.lin x z)).lin (-1) v₀)
  d2 : ∀ x ∈ Icc (0:ℝ) 1, SJ j D ((v.lin (-e) (w.lin x z)).lin (-1) v₀)

variable {v w z v₀ e}

/-- Comparison in the sup norm. -/
theorem Tq_sup {D a : ℝ} (he : e ≠ 0) (h : Cl j e D v v₀ w z) (hz : MB j a z) :
    |Tq p j e v (w.lin 1 z) θ - Tq p j e v w θ - NN j p v₀ z θ| ≤ nnC * D * a := by
  have hj := H.j0
  have k := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => Tq p j e v (w.lin x z) θ - x * NN j p v₀ z θ) (C := nnC * D * a)
    (fun x _ => ((hasDerivAt_Tq v w z e θ H he x).fun_sub ((hasDerivAt_id x).mul_const (NN j p v₀ z θ))).hasDerivWithinAt)
    (fun x hx => by
      have m : ∀ {u : Jet}, SJ j (1 / 3) u → SJ j 1 u := fun hu => hu.mono (by norm_num) hj.le
      have a1 := abs_le.1 (NN_sub_le H (m (h.s1 x hx)) (m h.s0) (h.d1 x hx) (hz.bb hj) θ)
      have a2 := abs_le.1 (NN_sub_le H (m (h.s2 x hx)) (m h.s0) (h.d2 x hx) (hz.bb hj) θ)
      rw [Real.norm_eq_abs, one_mul, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, lin_zero, zero_mul, sub_zero, one_mul, abs_one, mul_one] at k
  rwa [show ∀ a b c : ℝ, a - b - c = a - c - b by intros; ring]

omit H in
lemma int_avg_le {c f g h : ℝ → ℝ} {A : ℝ} (hc : Continuous c) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (a1 : |∫ θ in (0:ℝ)..2 * π, c θ * (f θ - h θ)| ≤ A) (a2 : |∫ θ in (0:ℝ)..2 * π, c θ * (g θ - h θ)| ≤ A) :
    |∫ θ in (0:ℝ)..2 * π, c θ * ((f θ + g θ) / 2 - h θ)| ≤ A := by
  have e1 : ∫ θ in (0:ℝ)..2 * π, c θ * ((f θ + g θ) / 2 - h θ) =
      1 / 2 * (∫ θ in (0:ℝ)..2 * π, c θ * (f θ - h θ)) + 1 / 2 * ∫ θ in (0:ℝ)..2 * π, c θ * (g θ - h θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [abs_le] at a1 a2 ⊢
  rw [e1]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

omit H in
lemma int_seg_le {c : ℝ → ℝ} {G G' : ℝ → ℝ → ℝ} {A : ℝ} (hc : Continuous c) (hG : ∀ x, Continuous (G x))
    (hd : ∀ x θ, HasDerivAt (fun x => G x θ) (G' x θ) x) (hG' : Continuous (Function.uncurry G'))
    (hA : ∀ x ∈ Icc (0:ℝ) 1, |∫ θ in (0:ℝ)..2 * π, c θ * G' x θ| ≤ A) :
    |∫ θ in (0:ℝ)..2 * π, c θ * (G 1 θ - G 0 θ)| ≤ A := by
  have hd := fun x => hasDerivAt_param (F := fun x θ => c θ * G x θ) (F' := fun x θ => c θ * G' x θ)
    (fun x => hc.mul (hG x)) (fun x θ => (hd x θ).const_mul _)
    ((hc.comp continuous_snd).mul hG') 0 (2 * π) x
  have k := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := A)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hA x hx)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at k
  have e : ∫ θ in (0:ℝ)..2 * π, c θ * (G 1 θ - G 0 θ) =
      (∫ θ in (0:ℝ)..2 * π, c θ * G 1 θ) - ∫ θ in (0:ℝ)..2 * π, c θ * G 0 θ := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub ((hc.mul (hG 1)).intervalIntegrable _ _)
      ((hc.mul (hG 0)).intervalIntegrable _ _)
  rw [e]; exact k

/-- Comparison against odd harmonics. -/
theorem Tq_odd {D a : ℝ} (he : e ≠ 0) (h : Cl j e D v v₀ w z) (hz : MB j a z) {n : ℤ} (hn : Odd n) (b : ℝ) :
    |∫ θ in (0:ℝ)..2 * π, cos (n * θ + b) * (Tq p j e v (w.lin 1 z) θ - Tq p j e v w θ - NN j p v₀ z θ)| ≤
      adC * D * a * (2 * π * ((n:ℝ) ^ 2 - 1) / j ^ 2) := by
  have hc : Continuous fun θ : ℝ => cos (n * θ + b) := by fun_prop
  have cN : ∀ e : ℝ, Continuous fun y : ℝ × ℝ => NN j p (v.lin e (w.lin y.1 z)) z y.2 := fun e => by
    simp only [lin_lin3]
    exact cont_NN_lin z (v.lin e w) z H (continuous_const.mul continuous_fst) continuous_snd
  have c3 : Continuous fun θ => NN j p v₀ z θ := cont_NN H v₀ z
  have k := int_seg_le (G := fun x θ => Tq p j e v (w.lin x z) θ - x * NN j p v₀ z θ)
    (G' := fun x θ => (NN j p (v.lin e (w.lin x z)) z θ + NN j p (v.lin (-e) (w.lin x z)) z θ) / 2 - NN j p v₀ z θ)
    hc (fun x => (cont_Tq v (w.lin x z) e H).sub (continuous_const.mul c3))
    (fun x θ => ((hasDerivAt_Tq v w z e θ H he x).fun_sub ((hasDerivAt_id x).mul_const (NN j p v₀ z θ))).congr_deriv
      (by rw [one_mul]))
    ((((cN e).add (cN (-e))).div_const 2).sub (c3.comp continuous_snd))
    (fun x hx => int_avg_le hc (cont_NN H _ _) (cont_NN H _ _) c3
      (NN_odd_le H (h.s1 x hx) h.s0 (h.d1 x hx) hz hn b) (NN_odd_le H (h.s2 x hx) h.s0 (h.d2 x hx) hz hn b))
  refine le_trans (le_of_eq ?_) k
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [lin_zero, zero_mul, sub_zero, one_mul]
  ring

/-- Lipschitz bound for the density. -/
theorem FN_sub_le {a : ℝ} (hu : SJ j 1 (u.lin 1 z)) (hu' : SJ j 1 u) (hz : MB j a z) :
    |FN p j (u.lin 1 z) θ - FN p j u θ| ≤ nnC * a := by
  have k := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := nnC * a)
    (fun x _ => (hasDerivAt_FN u z θ H x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      refine NN_le H ?_ (hz.bb H.j0) θ
      have := hu.seg hu' hx.1 hx.2
      have e : u.lin x ((u.lin 1 z).lin (-1) u) = u.lin x z := ext' fun t => by simp
      rwa [e] at this)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [Real.norm_eq_abs, lin_zero, sub_zero, abs_one, mul_one] using k

omit H in
lemma Tq_zero : Tq p j e v (const 0) θ = 0 := by
  have : ∀ e, v.lin e (const 0) = v := fun e => ext' fun t => by simp
  rw [Tq, this, this, sub_self, zero_div]

end
end Jet
end FixedWidths
