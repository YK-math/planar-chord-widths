module

public import FixedWidths.AmpEven
public import FixedWidths.AmpCoef

@[expose] public section

/-!
# Expansion of the quotient at the resonant frequency and at the third harmonic
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

lemma int_cos_le {f : ℝ → ℝ} {C : ℝ} (n : ℤ) (b : ℝ) (h : ∀ θ, |f θ| ≤ C) :
    |∫ θ in (0:ℝ)..2 * π, cos (n * θ + b) * f θ| ≤ 2 * π * C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := C)
    (f := fun θ : ℝ => cos (n * θ + b) * f θ) (fun θ _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans (h θ))
  rw [sub_zero, abs_of_pos two_pi_pos, mul_comm C] at this
  exact this

namespace Jet
variable {j p : ℝ} (H : Reg j p)
include H

lemma dNN_lin (v z w : Jet) (x θ : ℝ) : dNN j p (v.lin x z) w θ = dNN j p v w θ + x * dNN j p z w θ := by
  have c := fun v => (cont_dgI_ptJ H v w θ).intervalIntegrable (μ := volume) (-π) π
  have e : ∀ s, dgI j p s (ptJ j (v.lin x z) θ s) (ptJ j w θ s) =
      dgI j p s (ptJ j v θ s) (ptJ j w θ s) + x * dgI j p s (ptJ j z θ s) (ptJ j w θ s) := fun s => by
    simp only [ptJ_lin, dgI, map_add, map_smul, smul_eq_mul]; ring
  simp only [dNN, e]
  rw [intervalIntegral.integral_add (c v) ((c z).const_mul x), intervalIntegral.integral_const_mul]
  ring

omit H in
lemma dNN_const_zero (w : Jet) (θ : ℝ) : dNN j p (const 0) w θ = 0 := by
  have : ∀ s, ptJ j (const 0) θ s = 0 := fun s => by ext <;> simp [ptJ]
  simp [dNN, this, dgI]

lemma cont_dNN_mode (n n' : ℤ) (a b : ℝ) : Continuous fun θ => dNN j p (cosJ n a) (cosJ n' b) θ := by
  simp only [dNN_mode n n' a b _ H (Zk_pos H.r2).ne']
  fun_prop

/-- Integrals of the second variation on modes. -/
lemma int_dNN (n n' m : ℤ) : ∫ θ in (0:ℝ)..2 * π, cos (m * θ + 0) * dNN j p (cosJ n 0) (cosJ n' 0) θ =
    1 / (2 * j ^ 4) * (mixed (2 * p + 3) n n' * ((if m = n + n' then π else 0) + if m = -(n + n') then π else 0) +
      mixed (2 * p + 3) n (-n') * ((if m = n - n' then π else 0) + if m = -(n - n') then π else 0)) := by
  have k : ∀ l : ℤ, ∫ θ in (0:ℝ)..2 * π, cos (m * θ + 0) * cos (l * θ + 0) =
      (if m = l then π else 0) + if m = -l then π else 0 := fun l => by
    rw [int_cos_cos_phase]; simp
  rw [← k, ← k, ← intervalIntegral.integral_const_mul (mixed _ _ _), ← intervalIntegral.integral_const_mul (mixed _ _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce
  rw [dNN_mode n n' 0 0 θ H (Zk_pos H.r2).ne',
    show (n:ℝ) * θ + 0 + (n' * θ + 0) = ((n + n' : ℤ):ℝ) * θ + 0 by push_cast; ring,
    show (n:ℝ) * θ + 0 - (n' * θ + 0) = ((n - n' : ℤ):ℝ) * θ + 0 by push_cast; ring]
  ring

end Jet

namespace Amp
variable {p : ℝ} {j : ℕ}

/-- The base: `b cos 2jθ + t cos (j+3)θ`. -/
noncomputable def vB (j : ℕ) (b t : ℝ) : Jet := ((const 0).lin b (cosJ (2 * j) 0)).lin t (cosJ (j + 3) 0)

lemma vB_nj (b t : ℝ) : (vB j b t).nj = vB j b t := by
  rw [vB, nj_lin, nj_lin, nj_const, cosJ_nj, cosJ_nj]

lemma vB_shift (b b' t : ℝ) : vB j b t = (vB j b' t).lin 1 ((const 0).lin (b - b') (cosJ (2 * j) 0)) :=
  ext' fun θ => by simp [vB]; ring

lemma zero_SJ (j : ℝ) : SJ j 0 (const 0) := ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

lemma cos2_SJ (R : Reg (j:ℝ) p) : SJ j 4 (cosJ (2 * j) 0) := by
  have := cosJ_SJ (n := 2 * (j:ℤ)) (C := 2) R.j0 (by norm_num) (by push_cast; rw [abs_of_pos (by linarith [R.j0])]) 0
  norm_num at this; exact this

lemma vB_SJ (R : Reg (j:ℝ) p) (hj : 4 ≤ j) {b t : ℝ} (hb : |b| ≤ t) : SJ j (8 * t) (vB j b t) := by
  have h4 : (4:ℝ) ≤ j := by exact_mod_cast hj
  have ht := (abs_nonneg b).trans hb
  have h1 := cosJ_SJ (n := (j:ℤ) + 3) (C := 2) R.j0 (by norm_num)
    (by push_cast; rw [abs_of_pos (by linarith)]; linarith) 0
  norm_num at h1
  exact (((zero_SJ _).lin (cos2_SJ R) b).lin h1 t).mono (by rw [abs_of_nonneg ht]; linarith) R.j0.le

/-- The parameters of the construction. -/
structure Pm (p : ℝ) (j : ℕ) (H : Amp (2 * p + 3) j) (t e B : ℝ) : Prop where
  R : Reg (j:ℝ) p
  j4 : 4 ≤ j
  t0 : 0 < t
  t1 : 48 * t ≤ 1
  e0 : 0 < e
  B0 : 0 < B
  eB : e * (1 + 3 * B) ≤ 8 * t
  hB : ∀ g, SJ j (B * ‖g‖) (H.LamJ g)
  sm : 96 * eeK * t * lamK * j ≤ 1
  ee : 4 * nnC * (e * (1 + B)) ≤ t ^ 2 / (j:ℝ) ^ 2

variable {H : Amp (2 * p + 3) j} {t e B : ℝ} (P : Pm p j H t e B)
include P

lemma Pm.ok {b : ℝ} (hb : |b| ≤ t) : H.Ok (vB j b t) e (8 * t) B where
  sv := vB_SJ P.R P.j4 hb
  D1 := by linarith [P.t1]
  e0 := P.e0
  B0 := P.B0
  eB := P.eB
  hB := P.hB
  sm := by linarith [P.sm]

/-- The size of the correction. -/
lemma Pm.y_MB {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) : MB j (192 * lamK * eeK * j * t) (H.LamJ g) := by
  have := H.LamJ_MB hg
  rwa [show lamK * j * (24 * eeK * (8 * t)) = 192 * lamK * eeK * j * t by ring] at this

lemma Pm.g1 {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) : ‖g‖ ≤ 1 :=
  hg.b.trans (P.ok (b := 0) (by rw [abs_zero]; exact P.t0.le)).r1

lemma Pm.w_MB {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) : MB j 4 (H.wJ g) := by
  have h1 := (cosJ_one P.R 0).mb P.R.j1
  have h2 := P.y_MB hg
  have h3 : 192 * lamK * eeK * j * t ≤ 2 := by linarith [P.sm]
  have hj := P.R.j0.le
  have k : ∀ a b A B' : ℝ, |a| ≤ A * (2 * 1) → |b| ≤ A * B' → B' ≤ 2 → 0 ≤ A → |a + 1 * b| ≤ A * 4 := fun a b A B' ha hb h hA => by
    rw [one_mul]; refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
    nlinarith
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · have := k _ _ 1 _ (by simpa using h1.g0 θ) (by simpa using h2.g0 θ) h3 zero_le_one
    simp only [one_mul] at this
    refine le_trans (le_of_eq ?_) this
    simp only [wJ, G, lin_f0]; congr 1; ring
  · refine le_trans (le_of_eq ?_) (k _ _ _ _ (h1.g1 θ) (h2.g1 θ) h3 hj)
    simp only [wJ, G1, lin_f1]; congr 1; ring
  · refine le_trans (le_of_eq ?_) (k _ _ _ _ (h1.rho θ) (h2.rho θ) h3 (by positivity))
    simp only [wJ, rho_lin]

/-- The quotient is the derivative up to a small error. -/
lemma Pm.Tq_NN {b : ℝ} (hb : |b| ≤ t) {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) (θ : ℝ) :
    |Tq p j e (vB j b t) (H.wJ g) θ - NN j p (vB j b t) (H.wJ g) θ| ≤ t ^ 2 / (j:ℝ) ^ 2 := by
  have O := P.ok hb
  have hB := P.B0
  have he := P.e0
  have hj := P.R.j0.le
  have ht := P.t1
  have hw := O.wJ_SJ P.R (P.g1 hg)
  have k : ∀ e' : ℝ, |e'| = e → ∀ x ∈ Icc (0:ℝ) 1, SJ (j:ℝ) (e * (1 + B)) ((const 0).lin (e' * x) (H.wJ g)) := fun e' h x hx =>
    ((zero_SJ _).lin hw (e' * x)).mono (by
      rw [abs_mul, h, abs_of_nonneg hx.1, zero_add]
      have : e * x * (1 + B) ≤ e * 1 * (1 + B) := by gcongr; exact hx.2
      linarith) hj
  have eb : e * (1 + B) ≤ 8 * t := by have := P.eB; nlinarith [mul_pos he hB]
  have k1 : ∀ e' : ℝ, |e'| = e → ∀ x ∈ Icc (0:ℝ) 1, SJ (j:ℝ) (1 / 3) ((vB j b t).lin e' ((const 0).lin x (H.wJ g))) :=
    fun e' h x hx => by
      have := (O.sv.lin (k e' h x hx) 1).mono (D' := 1 / 3) (by rw [abs_one, one_mul]; linarith) hj
      refine Eq.mp (congrArg _ (ext' fun s => ?_)) this
      simp; ring
  have k2 : ∀ e' : ℝ, |e'| = e → ∀ x ∈ Icc (0:ℝ) 1, SJ (j:ℝ) (e * (1 + B))
      (((vB j b t).lin e' ((const 0).lin x (H.wJ g))).lin (-1) (vB j b t)) :=
    fun e' h x hx => by
      refine Eq.mp (congrArg _ (ext' fun s => ?_)) (k e' h x hx)
      simp; ring
  have a1 := abs_of_pos he
  have a2 : |(-e)| = e := by rw [abs_neg, a1]
  have := Tq_sup θ P.R he.ne' (⟨O.sv.mono (by linarith) hj, k1 e a1, k1 (-e) a2, k2 e a1, k2 (-e) a2⟩ :
    Cl (j:ℝ) e (e * (1 + B)) (vB j b t) (vB j b t) (const 0) (H.wJ g)) (P.w_MB hg)
  rw [Tq_zero, sub_zero, show (const 0).lin 1 (H.wJ g) = H.wJ g from ext' fun t => by simp] at this
  exact this.trans (by linarith [P.ee])

lemma Pm.cw {b : ℝ} (g : YS) : Continuous fun θ => Tq p j e (vB j b t) (H.wJ g) θ := cont_Tq _ _ e P.R

lemma Pm.j0 : (0:ℝ) < j := P.R.j0

/-- Splitting of the first variation. -/
lemma Pm.split (n : ℤ) {b : ℝ} (g : YS) : ∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (vB j b t) (H.wJ g) θ =
    (∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (vB j b t) (cosJ j 0) θ) +
    ((∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * (NN j p (vB j b t) (H.LamJ g) θ - NN j p (const 0) (H.LamJ g) θ)) +
      CF n 0 (g - Pr j g)) := by
  have c1 := cont_NN P.R (vB j b t) (cosJ j 0)
  have c2 := cont_NN P.R (vB j b t) (H.LamJ g)
  have c3 := cont_NN P.R (const 0) (H.LamJ g)
  have e1 : CF n 0 (g - Pr j g) = ∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (const 0) (H.LamJ g) θ := by
    rw [CF_apply]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    beta_reduce
    rw [H.NN_LamJ P.R]; rfl
  rw [e1, ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce
  rw [wJ, NN_lin P.R]; ring

/-- The replacement of the quotient by the derivative, integrated. -/
lemma Pm.int_Tq (n : ℤ) {b : ℝ} (hb : |b| ≤ t) {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) :
    |(∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * Tq p j e (vB j b t) (H.wJ g) θ) -
      ∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (vB j b t) (H.wJ g) θ| ≤ 2 * π * (t ^ 2 / (j:ℝ) ^ 2) := by
  have c1 := P.cw (b := b) g
  have c2 := cont_NN P.R (vB j b t) (H.wJ g)
  rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have := int_cos_le n 0 (fun θ => P.Tq_NN hb hg θ)
  refine le_trans (le_of_eq ?_) this
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => by ring

/-- The second-order expansion of `NN` on a mode, integrated against a mode. -/
lemma Pm.int_taylor (n m : ℤ) {b M : ℝ} (hb : |b| ≤ t) (hm : BB (j:ℝ) M (cosJ m 0)) :
    |(∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (vB j b t) (cosJ m 0) θ) -
      ((∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * NN j p (const 0) (cosJ m 0) θ) +
        (b * (∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * dNN j p (cosJ (2 * j) 0) (cosJ m 0) θ) +
          t * ∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * dNN j p (cosJ (j + 3) 0) (cosJ m 0) θ))| ≤
      2 * π * (nnC * (8 * t) ^ 2 * M) := by
  have c1 := cont_NN P.R (vB j b t) (cosJ m 0)
  have c2 := cont_NN P.R (const 0) (cosJ m 0)
  have c3 := cont_dNN_mode P.R (2 * j) m 0 0
  have c4 := cont_dNN_mode P.R (j + 3) m 0 0
  have h := int_cos_le n 0 (fun θ => NN_taylor P.R (vB_SJ P.R P.j4 hb) (by linarith [P.t1]) hm θ)
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce
  rw [vB, dNN_lin P.R, dNN_lin P.R, dNN_const_zero]; ring

/-- The constant of the determining equation. -/
noncomputable def ampS : ℝ := 2 * (1 + 128 * nnC + 1536 * nnC * lamK * eeK)

/-- **The coefficient at the resonant frequency.** -/
theorem Pm.coef_j {b : ℝ} (hb : |b| ≤ t) {g : YS} (hg : SB j (24 * eeK * (8 * t)) g) :
    |CF j 0 (TY P.R (vB j b t) (H.wJ g) e) - b * (mixed (2 * p + 3) (2 * j) (-j) / (2 * (j:ℝ) ^ 4) * π)| ≤
      π * ampS * j * t ^ 2 := by
  have hj := P.j0
  have h1 : (1:ℝ) ≤ j := P.R.j1
  have hnn := nnC_pos
  have hK := lamK_pos
  have hE := eeK_pos
  have hpi := pi_pos
  have ev : ¬ Odd j := Nat.not_odd_iff_even.2 H.ev
  have j4 := P.j4
  have a1 := P.int_Tq j hb hg
  have a2 := P.split j (b := b) g
  have a3 := P.int_taylor j j hb ((cosJ_one P.R 0).mb P.R.j1 |>.bb hj)
  have z0 : CF j 0 (g - Pr j g) = 0 := by rw [map_sub, CF_Pr]; simp
  have z1 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * NN j p (const 0) (cosJ j 0) θ = 0 := by
    have : ∀ θ, NN j p (const 0) (cosJ j 0) θ = 0 := fun θ => by
      have := NN_zero_cosJ P.R (j:ℤ) 0 θ
      rwa [Int.natAbs_natCast, H.root, zero_div, zero_mul] at this
    simp [this]
  have z2 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * dNN j p (cosJ (2 * j) 0) (cosJ j 0) θ =
      mixed (2 * p + 3) (2 * j) (-j) / (2 * (j:ℝ) ^ 4) * π := by
    rw [int_dNN P.R, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
  have z3 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * dNN j p (cosJ (j + 3) 0) (cosJ j 0) θ = 0 := by
    have : j ≠ 3 := fun h => ev (by rw [h]; decide)
    rw [int_dNN P.R, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have a4 := int_cos_le (j:ℤ) 0 (fun θ => NN_sub_le P.R ((vB_SJ P.R P.j4 hb).mono (by linarith [P.t1]) hj.le)
    ((zero_SJ _).mono zero_le_one hj.le) (D := 8 * t) (by
      rw [show (vB j b t).lin (-1) (const 0) = vB j b t from ext' fun s => by simp]
      exact vB_SJ P.R P.j4 hb) ((P.y_MB hg).bb hj) θ)
  rw [z1, z2, z3] at a3
  rw [z0] at a2
  have e0 : CF j 0 (TY P.R (vB j b t) (H.wJ g) e) = ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * Tq p j e (vB j b t) (H.wJ g) θ := by
    rw [CF_apply]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    beta_reduce
    rw [TY_half]
  rw [e0]
  have t2 : t ^ 2 / (j:ℝ) ^ 2 ≤ j * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ j * (j:ℝ) ^ 2 := by nlinarith [one_le_pow₀ (n := 2) h1]
    nlinarith [sq_nonneg t]
  have t3 : t ^ 2 ≤ j * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h1
  have t4 : 128 * nnC * t ^ 2 ≤ 128 * nnC * (j * t ^ 2) := by gcongr
  have b0 : 2 * π * (t ^ 2 / (j:ℝ) ^ 2) + 2 * π * (nnC * (8 * t) ^ 2 * (2 * 1)) +
      2 * π * (nnC * (8 * t) * (192 * lamK * eeK * j * t)) ≤ π * ampS * j * t ^ 2 := by
    have : π * ampS * j * t ^ 2 = 2 * π * (j * t ^ 2 + 128 * nnC * (j * t ^ 2) + 1536 * nnC * lamK * eeK * j * t ^ 2) := by
      unfold ampS; ring
    rw [this, show 2 * π * (t ^ 2 / (j:ℝ) ^ 2) + 2 * π * (nnC * (8 * t) ^ 2 * (2 * 1)) +
      2 * π * (nnC * (8 * t) * (192 * lamK * eeK * j * t)) = 2 * π * (t ^ 2 / (j:ℝ) ^ 2 + 128 * nnC * t ^ 2 +
        1536 * nnC * lamK * eeK * j * t ^ 2) by ring]
    gcongr
  rw [a2] at a1
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2]

/-- The constant of the third coefficient. -/
noncomputable def ampT : ℝ := 1 + 512 * nnC + 12288 * adC * lamK * eeK

/-- **The third coefficient.** -/
theorem Pm.coef_three {b : ℝ} (hb : |b| ≤ t) {g : YS} (hg : SB j (24 * eeK * (8 * t)) g)
    (h : CF 3 0 (TY P.R (vB j b t) (H.wJ g) e) = 0) :
    |CF 3 0 g + t * (mixed (2 * p + 3) (j + 3) (-3) / (2 * (j:ℝ) ^ 4) * π)| ≤ 2 * π / (j:ℝ) ^ 2 * (ampT * j * t ^ 2) := by
  have hj := P.j0
  have h1 : (1:ℝ) ≤ j := P.R.j1
  have hnn := nnC_pos
  have hK := lamK_pos
  have hE := eeK_pos
  have hC : 0 < adC := by have := cE_pos; unfold adC; positivity
  have hpi := pi_pos
  have ev : ¬ Odd j := Nat.not_odd_iff_even.2 H.ev
  have j4 := P.j4
  have a1 := P.int_Tq 3 hb hg
  have a2 := P.split 3 (b := b) g
  have m3 : MB (j:ℝ) (8 / (j:ℝ) ^ 2) (cosJ 3 0) := by
    have c3 : ∀ x : ℝ, cos (3 * (x + π)) = -cos (3 * x) := fun x => by
      rw [show 3 * (x + π) = 3 * x + π + 2 * π by ring, cos_add_two_pi, cos_add_pi]
    have s3 : ∀ x : ℝ, sin (3 * (x + π)) = -sin (3 * x) := fun x => by
      rw [show 3 * (x + π) = 3 * x + π + 2 * π by ring, sin_add_two_pi, sin_add_pi]
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · simp [G, cosJ, c3]; positivity
    · simp [G1, cosJ, s3]; positivity
    · rw [cosJ_rho, abs_mul, mul_div_cancel₀ _ (by positivity)]
      calc _ ≤ |1 - ((3:ℤ):ℝ) ^ 2| * 1 := by gcongr; exact abs_cos_le_one _
        _ = 8 := by norm_num
  have a3 := P.int_taylor j 3 hb (m3.bb hj)
  have adj := NN_adj P.R (vB j b t) (cosJ 3 0) (cosJ j 0)
  have z0 : CF 3 0 (g - Pr j g) = CF 3 0 g := by
    rw [map_sub, CF_Pr, if_neg]
    · ring
    · rintro (h | h)
      · simp at h
      · exact ev (by rw [← h]; decide)
  have z1 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * NN j p (const 0) (cosJ 3 0) θ = 0 := by
    have hj3 : j ≠ 3 := fun h => ev (by rw [h]; decide)
    have e : ∀ θ : ℝ, cos ((j:ℤ) * θ + 0) * NN j p (const 0) (cosJ 3 0) θ =
        Phi (2 * p + 3) (3:ℤ).natAbs / (j:ℝ) ^ 2 * (cos ((j:ℤ) * θ + 0) * cos ((3:ℤ) * θ + 0)) := fun θ => by
      rw [NN_zero_cosJ P.R]; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_cos_cos_phase, if_neg (by omega), if_neg (by omega)]; ring
  have z2 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * dNN j p (cosJ (2 * j) 0) (cosJ 3 0) θ = 0 := by
    have : j ≠ 3 := fun h => ev (by rw [h]; decide)
    rw [int_dNN P.R, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have z3 : ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * dNN j p (cosJ (j + 3) 0) (cosJ 3 0) θ =
      mixed (2 * p + 3) (j + 3) (-3) / (2 * (j:ℝ) ^ 4) * π := by
    rw [int_dNN P.R, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
  have s8 : SJ (j:ℝ) (1 / 3) (vB j b t) := (vB_SJ P.R P.j4 hb).mono (by linarith [P.t1]) hj.le
  have a4 := NN_odd_le P.R s8 ((zero_SJ _).mono (by norm_num) hj.le) (D := 8 * t) (by
      rw [show (vB j b t).lin (-1) (const 0) = vB j b t from ext' fun s => by simp]
      exact vB_SJ P.R P.j4 hb) (P.y_MB hg) (n := 3) (by decide) 0
  rw [z1, z2, z3] at a3
  rw [z0] at a2
  have e0 : CF 3 0 (TY P.R (vB j b t) (H.wJ g) e) = ∫ θ in (0:ℝ)..2 * π, cos ((3:ℤ) * θ + 0) * Tq p j e (vB j b t) (H.wJ g) θ := by
    rw [CF_apply]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    beta_reduce
    rw [TY_half]
  rw [e0] at h
  change ∫ θ in (0:ℝ)..2 * π, cos ((3:ℤ) * θ + 0) * NN j p (vB j b t) (cosJ j 0) θ =
    ∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * NN j p (vB j b t) (cosJ 3 0) θ at adj
  rw [h, a2, adj] at a1
  have t3 : t ^ 2 ≤ j * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h1
  have t4 : 512 * nnC * t ^ 2 ≤ 512 * nnC * (j * t ^ 2) := by gcongr
  have b0 : 2 * π * (t ^ 2 / (j:ℝ) ^ 2) + 2 * π * (nnC * (8 * t) ^ 2 * (8 / (j:ℝ) ^ 2)) +
      adC * (8 * t) * (192 * lamK * eeK * j * t) * (2 * π * (((3:ℤ):ℝ) ^ 2 - 1) / (j:ℝ) ^ 2) ≤
        2 * π / (j:ℝ) ^ 2 * (ampT * j * t ^ 2) := by
    rw [show 2 * π * (t ^ 2 / (j:ℝ) ^ 2) + 2 * π * (nnC * (8 * t) ^ 2 * (8 / (j:ℝ) ^ 2)) +
      adC * (8 * t) * (192 * lamK * eeK * j * t) * (2 * π * (((3:ℤ):ℝ) ^ 2 - 1) / (j:ℝ) ^ 2) =
        2 * π / (j:ℝ) ^ 2 * (t ^ 2 + 512 * nnC * t ^ 2 + 12288 * adC * lamK * eeK * j * t ^ 2) by push_cast; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold ampT; linarith
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a3.1, a3.2, a4.1, a4.2]

end Amp
end FixedWidths
