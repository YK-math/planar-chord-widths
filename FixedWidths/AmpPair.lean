module

public import FixedWidths.AmpMode
public import FixedWidths.SelfAdj
public import FixedWidths.Trilin
public import FixedWidths.DiscMult

@[expose] public section

/-!
# Testing the linearised operator against odd harmonics

The change of the operator between two nearby bases, tested against `cos (l x + a)` with `l` odd,
carries the factor `l ^ 2 - 1`. This comes from the symmetric trilinear form of the second
variation.
-/

open Real MeasureTheory Set

namespace FixedWidths
namespace Jet

/-- Bounds by the even part and the radius of curvature. -/
structure MB (j a : ℝ) (w : Jet) : Prop where
  g0 : ∀ t, |w.G t| ≤ a
  g1 : ∀ t, |w.G1 t| ≤ j * a
  rho : ∀ t, |w.rho t| ≤ j ^ 2 * a

variable {j p : ℝ} {v w v' : Jet}

lemma MB.a0 {a : ℝ} (h : MB j a w) : 0 ≤ a := (abs_nonneg _).trans (h.g0 0)
lemma MB.bb {a : ℝ} (h : MB j a w) (hj : 0 < j) : BB j a w := BB.of hj h.a0 h.g0 h.g1 h.rho

lemma pert_f0 (t : ℝ) : (pert j v).f0 t = 1 + v.f0 t / j ^ 2 := by simp [pert]; ring
lemma pert_rho (t : ℝ) : (pert j v).rho t = 1 + v.rho t / j ^ 2 := by
  rw [pert, rho_lin]; simp [rho]; ring

lemma SJ.lin {D D' : ℝ} (hv : SJ j D v) (hv' : SJ j D' v') (x : ℝ) : SJ j (D + |x| * D') (v.lin x v') := by
  have k : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a + x * b| ≤ A + |x| * B := fun a b A B ha hb =>
    (abs_add_le _ _).trans (add_le_add ha (by rw [abs_mul]; gcongr))
  exact ⟨fun t => k _ _ _ _ (hv.b0 t) (hv'.b0 t),
    fun t => (k _ _ _ _ (hv.b1 t) (hv'.b1 t)).trans_eq (by ring),
    fun t => (k _ _ _ _ (hv.b2 t) (hv'.b2 t)).trans_eq (by ring)⟩

lemma SJ.mono {D D' : ℝ} (hv : SJ j D v) (h : D ≤ D') (hj : 0 ≤ j) : SJ j D' v :=
  ⟨fun t => (hv.b0 t).trans h, fun t => (hv.b1 t).trans (by gcongr), fun t => (hv.b2 t).trans (by gcongr)⟩

/-- The segment between two bounded perturbations. -/
lemma SJ.seg {D x : ℝ} (hv : SJ j D v) (hv' : SJ j D v') (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    SJ j D (v'.lin x (v.lin (-1) v')) := by
  have k : ∀ a b A : ℝ, |a| ≤ A → |b| ≤ A → |b + x * (a + -1 * b)| ≤ A := fun a b A ha hb => by
    rw [abs_le] at *; constructor <;> nlinarith
  exact ⟨fun t => k _ _ _ (hv.b0 t) (hv'.b0 t), fun t => k _ _ _ (hv.b1 t) (hv'.b1 t),
    fun t => k _ _ _ (hv.b2 t) (hv'.b2 t)⟩

section
variable (H : Reg j p)
include H

lemma SJ.nearQ (hv : SJ j (1 / 3) v) : NearQ (1 / (3 * j ^ 2)) √(2 * p + 3) (pert j v) := by
  have hj := H.hj
  have hJ : 4 ≤ j ^ 2 := by nlinarith
  have hJ0 : 0 < j ^ 2 := by linarith
  have h2 := H.hi
  have h3 := H.lo
  have hs : √(2 * p + 3) ^ 2 = 2 * p + 3 := sq_sqrt (by linarith)
  have a : ∀ t, |v.f0 t / j ^ 2| ≤ 1 / (3 * j ^ 2) := fun t => by
    rw [abs_div, abs_of_pos hJ0, div_le_iff₀ hJ0]
    refine (hv.b0 t).trans_eq (by field_simp)
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, ?_, ?_, ?_⟩
  · rw [pert_f0]; have := (abs_le.1 (a t)).1; linarith
  · rw [pert_f0]; have := (abs_le.1 (a t)).2; linarith
  · rw [pert_rho]
    have h : |v.rho t| ≤ j ^ 2 := by
      refine (abs_add_le _ _).trans ((add_le_add (hv.b0 t) (hv.b2 t)).trans ?_); linarith
    have : -1 ≤ v.rho t / j ^ 2 := by rw [le_div_iff₀ hJ0]; linarith [(abs_le.1 h).1]
    linarith
  · exact one_le_sqrt.2 (by linarith)
  · rw [hs]; linarith
  · rw [div_pow, one_pow, hs]; exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma SJ.rho_le (hv : SJ j (1 / 3) v) (t : ℝ) : (pert j v).rho t ≤ 2 := by
  have hj := H.hj
  have hJ0 : 0 < j ^ 2 := by nlinarith
  rw [pert_rho]
  have h : |v.rho t| ≤ j ^ 2 := by
    refine (abs_add_le _ _).trans ((add_le_add (hv.b0 t) (hv.b2 t)).trans ?_); nlinarith
  have : v.rho t / j ^ 2 ≤ 1 := by rw [div_le_iff₀ hJ0]; linarith [(abs_le.1 h).2]
  linarith

lemma mass_two : Mass √(2 * p + 3) (const 2) := by
  have h3 := H.lo; have := H.r2
  refine ⟨one_le_sqrt.2 (by linarith), fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp [rho]
  · simp
  · simp; norm_num
  · simp; positivity

lemma j_le_Q : j ≤ √(2 * p + 3) := le_sqrt_of_sq_le (by linarith [H.lo])

lemma SJ.tri {M : ℝ} (hv : SJ j (1 / 3) v) (hw : MB j M w) :
    Tri M p (1 / (3 * j ^ 2)) √(2 * p + 3) (const 2) (pert j v) w := by
  have hM := hw.a0
  have hQ := j_le_Q H
  have hj := H.j0
  have hs : √(2 * p + 3) ^ 2 = 2 * p + 3 := sq_sqrt (by linarith [H.r2])
  refine ⟨hv.nearQ H, mass_two H, hs, fun t => ?_, hw.g0, fun t => (hw.g1 t).trans (by gcongr), fun t => ?_⟩
  · refine (hv.rho_le H t).trans_eq (by simp [rho])
  · refine (hw.rho t).trans ?_
    have e : (const 2).rho t = 2 := by simp [rho]
    rw [e]
    have : j ^ 2 * M ≤ √(2 * p + 3) ^ 2 * M := by gcongr
    have : 0 ≤ √(2 * p + 3) ^ 2 * M := by positivity
    linarith

/-- The disc normalisation in terms of `Zk`. -/
lemma NN_eq_DF (v w : Jet) (θ : ℝ) :
    NN j p v w θ = (2 * p + 2) / (j ^ 2 * Zk p) * DF p (pert j v) w θ := by
  have hZ := (Zk_pos H.r2).ne'
  have hj := H.j0.ne'
  have : 2 * p + 2 ≠ 0 := by linarith [H.r0]
  rw [DF_eq_NN v w θ H.j0 H.r2 hZ, ← mul_assoc,
    show (2 * p + 2) / (j ^ 2 * Zk p) * (j ^ 2 * Zk p / (2 * p + 2)) = 1 by
      rw [div_mul_div_comm, mul_comm]; exact div_self (by positivity), one_mul]

lemma cont_NN (v w : Jet) : Continuous fun θ => NN j p v w θ := by
  simp only [NN_eq_DF H]
  exact continuous_const.mul (cont_DF H.r2 _ w continuous_id)

/-- `NN` is self-adjoint. -/
lemma NN_adj (v a b : Jet) : ∫ θ in (0:ℝ)..2 * π, a.f0 θ * NN j p v b θ =
    ∫ θ in (0:ℝ)..2 * π, b.f0 θ * NN j p v a θ := by
  simp only [NN_eq_DF H, mul_left_comm _ ((2 * p + 2) / (j ^ 2 * Zk p)), intervalIntegral.integral_const_mul]
  rw [DF_adj H.r2]

/-- The constant of the dual estimate. -/
noncomputable def adC : ℝ := 18 * cE

omit H in
lemma NYa_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (u : Jet) : 0 ≤ NY Q u := by
  unfold NY
  have a : ∀ f : ℝ → ℝ, 0 ≤ ∫ t in (0:ℝ)..2 * π, |f t| := fun f =>
    intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => abs_nonneg _
  have := a u.G; have := a u.G1; have := a u.rho
  positivity

/-- Change of the operator between two bases, tested against `u`. -/
theorem NN_pair_le {D M : ℝ} (hv : SJ j (1 / 3) v) (hv' : SJ j (1 / 3) v')
    (hd : SJ j D (v.lin (-1) v')) (hw : MB j M w) (u : Jet) :
    |∫ θ in (0:ℝ)..2 * π, u.f0 θ * (NN j p v w θ - NN j p v' w θ)| ≤
      adC * D * M * NY √(2 * p + 3) u := by
  have hj := H.j0
  have hJ : 4 ≤ j ^ 2 := by nlinarith [H.hj]
  have hJ0 : 0 < j ^ 2 := by linarith
  have p2 := H.r2
  have hZ := Zk_pos p2
  have hM := hw.a0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hd.b0 0)
  set Q := √(2 * p + 3) with hQ
  have hs : Q ^ 2 = 2 * p + 3 := sq_sqrt (by linarith)
  have hQ1 : 1 ≤ Q := one_le_sqrt.2 (by linarith)
  have hN := NYa_nonneg (by linarith : 0 ≤ Q) u
  have hcE := cE_pos
  let d : Jet := (const 0).lin (1 / j ^ 2) (v.lin (-1) v')
  have hseg : ∀ x, (pert j v').lin x d = pert j (v'.lin x (v.lin (-1) v')) := fun x =>
    ext' fun t => by simp [pert, d]; ring
  have h1 : (pert j v').lin 1 d = pert j v := ext' fun t => by simp [pert, d]; ring
  have key : ∀ x ∈ Icc (0:ℝ) 1, |∫ θ in (0:ℝ)..2 * π, d.f0 θ * D2F p ((pert j v').lin x d) w u θ| ≤
      3 * D * (cE * (2 * Zk p) * M * NY Q u) := fun x hx => by
    have T := (hv.seg hv' hx.1 hx.2).tri H hw
    rw [hseg]
    rcases hD0.eq_or_lt with h0 | h0
    · have z : ∀ t, d.f0 t = 0 := fun t => by
        have := hd.b0 t; rw [← h0] at this
        have := abs_nonpos_iff.1 this
        simp only [d, lin_f0, const_f0] at this ⊢; rw [this]; ring
      simp [z, ← h0]
    · let d' : Jet := (const 0).lin (1 / (3 * D)) d
      have e1 : ∀ t, d.f0 t = 3 * D * d'.f0 t := fun t => by
        simp only [d', lin_f0 (const 0), const_f0]; field_simp; ring
      have e2 : ∀ t, |d'.f0 t| ≤ 1 / (3 * j ^ 2) := fun t => by
        have a : d'.f0 t = (v.lin (-1) v').f0 t / (3 * D * j ^ 2) := by
          simp only [d', d, lin_f0 (const 0), const_f0]; field_simp; ring
        rw [a, abs_div, abs_of_pos (by positivity : 0 < 3 * D * j ^ 2), div_le_iff₀ (by positivity)]
        exact (hd.b0 t).trans_eq (by field_simp)
      have t := T.trilinear u d' e2
      have e3 : ∫ θ in (0:ℝ)..2 * π, d.f0 θ * D2F p (pert j (v'.lin x (v.lin (-1) v'))) w u θ =
          3 * D * ∫ θ in (0:ℝ)..2 * π, d'.f0 θ * D2F p (pert j (v'.lin x (v.lin (-1) v'))) w u θ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by beta_reduce; rw [e1]; ring
      rw [e3, abs_mul, abs_of_pos (by positivity : 0 < 3 * D)]
      refine mul_le_mul_of_nonneg_left (t.trans ?_) (by positivity)
      have a1 : 1 / (3 * j ^ 2) * Q ^ 2 ≤ 1 := by
        rw [hs, one_div_mul_eq_div, div_le_one (by positivity)]; linarith [H.hi]
      have a2 := pow_le_Zk p2 hQ1 hs
      calc _ ≤ cE * 1 * (2 * Zk p) * M * NY Q u := by gcongr
        _ = _ := by ring
  have b := abs_DF_sub_le p2 (pert j v') w u d key
  rw [h1, DF_adj p2, DF_adj p2 (pert j v')] at b
  have c1 := cont_DF p2 (pert j v) w continuous_id
  have c2 := cont_DF p2 (pert j v') w continuous_id
  simp only [id] at c1 c2
  have e : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * (NN j p v w θ - NN j p v' w θ) = (2 * p + 2) / (j ^ 2 * Zk p) *
      ((∫ θ in (0:ℝ)..2 * π, u.f0 θ * DF p (pert j v) w θ) - ∫ θ in (0:ℝ)..2 * π, u.f0 θ * DF p (pert j v') w θ) := by
    rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by beta_reduce; rw [NN_eq_DF H, NN_eq_DF H]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (2 * p + 2) / (j ^ 2 * Zk p))]
  have a3 : (2 * p + 2) / (j ^ 2 * Zk p) ≤ 3 / Zk p := by
    rw [div_le_div_iff₀ (by positivity) hZ]
    have : 2 * p + 2 ≤ 3 * j ^ 2 := by linarith [H.hi]
    calc _ ≤ 3 * j ^ 2 * Zk p := by gcongr
      _ = _ := by ring
  calc _ ≤ 3 / Zk p * (3 * D * (cE * (2 * Zk p) * M * NY Q u)) := by gcongr
    _ = _ := by unfold adC; field_simp; ring

/-- The weight of an odd harmonic. -/
lemma NY_cosJ_le {n : ℤ} (hn : Odd n) (a : ℝ) :
    NY √(2 * p + 3) (cosJ n a) ≤ 2 * π * ((n:ℝ) ^ 2 - 1) / j ^ 2 := by
  have hj := H.j0
  have hs : √(2 * p + 3) ^ 2 = 2 * p + 3 := sq_sqrt (by linarith [H.r2])
  have sn : sg n = -1 := hn.neg_one_zpow
  have g0 : ∀ t, (cosJ n a).G t = 0 := fun t => by
    have := cos_shift n a t 0
    rw [add_zero, sn, mul_zero, add_zero] at this
    simp only [G, cosJ, this]; ring
  have g1 : ∀ t, (cosJ n a).G1 t = 0 := fun t => by
    have := sin_shift n a t 0
    rw [add_zero, sn, mul_zero, add_zero] at this
    simp only [G1, cosJ, this]; ring
  have n1 : (1:ℝ) ≤ (n:ℝ) ^ 2 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast (sq_pos_of_ne_zero this : 0 < n ^ 2)
  have c : ∫ t in (0:ℝ)..2 * π, |(cosJ n a).rho t| ≤ 2 * π * ((n:ℝ) ^ 2 - 1) := by
    calc _ ≤ ∫ t in (0:ℝ)..2 * π, ((n:ℝ) ^ 2 - 1) := by
          refine intervalIntegral.integral_mono_on two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
            (by simp) fun t _ => ?_
          rw [cosJ_rho, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ (n:ℝ) ^ 2 - 1)]
          exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
      _ = _ := by simp; ring
  unfold NY
  simp only [g0, g1, abs_zero, intervalIntegral.integral_zero, zero_div, zero_add, hs]
  have : 0 ≤ (n:ℝ) ^ 2 - 1 := by linarith
  have := pi_pos
  exact div_le_div₀ (by positivity) c (by positivity) (by linarith [H.lo])

/-- Change of the operator between two bases, tested against an odd harmonic. -/
theorem NN_odd_le {D M : ℝ} (hv : SJ j (1 / 3) v) (hv' : SJ j (1 / 3) v')
    (hd : SJ j D (v.lin (-1) v')) (hw : MB j M w) {n : ℤ} (hn : Odd n) (a : ℝ) :
    |∫ θ in (0:ℝ)..2 * π, cos (n * θ + a) * (NN j p v w θ - NN j p v' w θ)| ≤
      adC * D * M * (2 * π * ((n:ℝ) ^ 2 - 1) / j ^ 2) := by
  have hM := hw.a0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hd.b0 0)
  have hcE := cE_pos
  refine (NN_pair_le H hv hv' hd hw (cosJ n a)).trans ?_
  have := NY_cosJ_le H hn a
  unfold adC; gcongr

/-- The operator at the disc on a mode. -/
theorem NN_zero_cosJ (n : ℤ) (a θ : ℝ) :
    NN j p (const 0) (cosJ n a) θ = Phi (2 * p + 3) n.natAbs / j ^ 2 * cos (n * θ + a) := by
  have hr0 := H.r0.le
  have hj := H.j0.ne'
  have hr := r1 H
  have hZ := (Zk_pos H.r2).ne'
  let od : C(ℝ, ℝ) := ⟨fun s => sg n * sin (n * s) + n * sin s, by fun_prop⟩
  have hod : Lk hr0 od = 0 := Lk_odd hr0 od fun s => by
    simp only [od, ContinuousMap.coe_mk, mul_neg, sin_neg]; ring
  have p0 : ∀ s, ptJ j (const 0) θ s = 0 := fun s => by simp [ptJ]
  have e : ∫ s in -π..π, gI j p s (ptJ j (const 0) θ s) (ptJ j (cosJ n a) θ s) =
      Lk hr0 (((1 - (n:ℝ) ^ 2) / j ^ 2 * cos (n * θ + a)) • (cn 0 + cn 1) +
        ((2 * p + 2) / j ^ 2 * cos (n * θ + a)) • (sg n • cn n + cn 1) +
        (-((2 * p + 2) / j ^ 2 * sin (n * θ + a))) • od) := by
    rw [Lk_apply]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [gI, p0, nI_zero, map_zero, add_zero, mul_one, beta_cosJ _ _ _ _ H, rhoT_cosJ _ _ _ _ H, od,
      add_apply, smul_apply, cn_apply, smul_eq_mul, ContinuousMap.coe_mk, Int.cast_zero, zero_mul,
      cos_zero, Int.cast_one, one_mul]
    ring
  have h1 := Lk_cn_int hr hZ n
  have h2 := Lk_cn_natCast hr hZ 1
  have h3 := T_zero_sub_one (q := 2 * p + 3) (by linarith)
  have h4 := Zk_eq hr0
  rw [NN, e]
  simp only [map_add, map_smul, smul_eq_mul, hod, mul_zero, add_zero, ← h4]
  simp only [pow_one, Nat.cast_one] at h2
  rw [inv_mul_eq_div, div_eq_iff hZ]
  have h5 : Phi (2 * p + 3) n.natAbs = 2 * p + 3 - n ^ 2 - (T (2 * p + 3) 0 - Tz (2 * p + 3) n) := by
    unfold Phi Tz
    have : ((n.natAbs : ℕ) : ℝ) ^ 2 = n ^ 2 := by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [this]
  rw [h5]
  linear_combination (cos (n * θ + a) / j ^ 2) * (h1 + h2 + Zk p * h3)

end
end Jet
end FixedWidths
