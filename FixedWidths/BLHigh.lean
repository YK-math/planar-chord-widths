module
public import FixedWidths.BLSplit
public import FixedWidths.Dual

/-!
# The high-frequency part
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet

section conv1
variable {p : ℝ} (hp : 2 ≤ p) {g : ℝ → ℝ} (cg : Continuous g)
include hp
lemma DF_one_conv (u : Jet) (θ : ℝ) : DF p (const 1) (conv g cg u) θ =
    ∫ t in (0:ℝ)..2 * π, g t * DF p (const 1) u (θ - t) := by
  have e : ∀ u : Jet, ∀ θ, DF p (const 1) u θ = Zk p / (2 * p + 2) * u.rho θ + wavg p u.f0 θ := fun u θ => by
    rw [DF_one, DV_one hp]; rfl
  have c1 := cont_wavg hp u.c0
  simp only [e]
  rw [wavg_conv hp cg, conv_rho, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun t _ => by beta_reduce; ring
end conv1

/-- The `L¹` size of a high-frequency kernel. -/
structure HK (Q : ℝ) (k : Jet) : Prop where
  i0 : ∫ t in (0:ℝ)..2 * π, |k.f0 t| ≤ 14 / Q ^ 2
  i1 : ∫ t in (0:ℝ)..2 * π, |k.f1 t| ≤ 28 / Q
  i2 : ∫ t in (0:ℝ)..2 * π, |k.f2 t| ≤ 14

lemma int_abs_add {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    ∫ t in (0:ℝ)..2 * π, |f t + g t| ≤ (∫ t in (0:ℝ)..2 * π, |f t|) + ∫ t in (0:ℝ)..2 * π, |g t| := by
  rw [← intervalIntegral.integral_add (cf.abs.intervalIntegrable _ _) (cg.abs.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on two_pi_pos.le ((cf.add cg).abs.intervalIntegrable _ _)
    ((cf.abs.add cg.abs).intervalIntegrable _ _) fun t _ => abs_add_le _ _

lemma int_abs_mul (c : ℝ) (f : ℝ → ℝ) : ∫ t in (0:ℝ)..2 * π, |c * f t| = |c| * ∫ t in (0:ℝ)..2 * π, |f t| := by
  simp only [abs_mul, intervalIntegral.integral_const_mul]

/-- The coefficients of the high-frequency kernel. -/
noncomputable def hk (p : ℝ) (c : ℕ → ℝ) (l : ℕ) : ℝ := -(1 / (2 * p + 2)) * (km p l * c l + km p l * (tm p l * c l))

lemma hk_mul {p : ℝ} (hp : 2 ≤ p) (c : ℕ → ℝ) (l : ℕ) : Phi (2 * p + 3) l * hk p c l = (1 - tm p l * tm p l) * c l := by
  have := one_sub_tm hp l
  have e : (1 - tm p l * tm p l) = (1 - tm p l) * (1 + tm p l) := by ring
  rw [e, this, hk]; ring

theorem hk_HK {p Q ν : ℝ} (hp : 2 ≤ p) (hQ : 0 < Q) (h : Q ^ 2 = 2 * p + 3) {c : ℕ → ℝ} {n : ℕ} (k : Ker ν (trig c n 0)) (y : ℝ) :
    HK Q (trig (hk p c) n y) := by
  have hm : 0 < 2 * p + 2 := by linarith
  have ha : 0 < √(2 * p + 2) := sqrt_pos.2 hm
  have m1 : ∫ t in (0:ℝ)..2 * π, |(trig c n y).f0 t| = 1 := by
    simp only [abs_of_nonneg (trig_nn k y _)]; exact trig_mass k y
  have T0 := TR_trig hp c n y
  have T1 := TR_trig hp (fun l => tm p l * c l) n y
  obtain ⟨a0, a1, a2⟩ := res_L1 ha (T0.res' hp) (trig c n y).c0
  obtain ⟨b0, b1, b2⟩ := res_L1 ha (T1.res' hp) (trig (fun l => tm p l * c l) n y).c0
  have w0 := (T0.L1 hp).1
  rw [m1] at a0 a1 a2 w0
  rw [sq_sqrt hm.le] at a2 b2
  set u0 := trig (fun l => km p l * c l) n y
  set u1 := trig (fun l => km p l * (tm p l * c l)) n y
  set W := ∫ t in (0:ℝ)..2 * π, |(trig (fun l => tm p l * c l) n y).f0 t|
  have e : trig (hk p c) n y = (const 0).lin (-(1 / (2 * p + 2))) (u0.lin 1 u1) := by
    refine ext' fun t => ?_
    simp only [u0, u1, lin_f0, const_f0, trig_f0]
    rw [zero_add, one_mul, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun l _ => by unfold hk; ring
  have am : |(-(1 / (2 * p + 2)))| = 1 / (2 * p + 2) := by rw [abs_neg, abs_of_pos (by positivity)]
  have mQ : 1 / (2 * p + 2) ≤ 2 / Q ^ 2 := by rw [h, div_le_div_iff₀ hm (by linarith)]; linarith
  have sQ : 1 / (2 * p + 2) * √(2 * p + 2) ≤ 2 / Q := by
    have h1 : Q ≤ 2 * √(2 * p + 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt hm.le, h]; linarith
    have h2 : 1 / (2 * p + 2) * √(2 * p + 2) = 1 / √(2 * p + 2) := by
      nth_rewrite 1 [← sq_sqrt hm.le]; field_simp
    rw [h2, div_le_div_iff₀ ha hQ]; linarith
  rw [e]
  constructor
  · simp only [lin_f0, const_f0, zero_add, one_mul]
    rw [int_abs_mul, am]
    calc _ ≤ 1 / (2 * p + 2) * (1 + 6 * 1) := by
          gcongr; exact (int_abs_add u0.c0 u1.c0).trans (add_le_add a0 (b0.trans w0))
      _ ≤ 2 / Q ^ 2 * (1 + 6 * 1) := by gcongr
      _ = _ := by ring
  · simp only [lin_f1, const_f1, zero_add, one_mul]
    rw [int_abs_mul, am]
    calc _ ≤ 1 / (2 * p + 2) * (2 * √(2 * p + 2) * 1 + 2 * √(2 * p + 2) * (6 * 1)) := by
          gcongr; exact (int_abs_add u0.c1 u1.c1).trans (add_le_add a1 (b1.trans (by gcongr)))
      _ = 14 * (1 / (2 * p + 2) * √(2 * p + 2)) := by ring
      _ ≤ 14 * (2 / Q) := by gcongr
      _ = _ := by ring
  · simp only [lin_f2, const_f2, zero_add, one_mul]
    rw [int_abs_mul, am]
    calc _ ≤ 1 / (2 * p + 2) * (2 * (2 * p + 2) * 1 + 2 * (2 * p + 2) * (6 * 1)) := by
          gcongr; exact (int_abs_add u0.c2 u1.c2).trans (add_le_add a2 (b2.trans (by gcongr)))
      _ = _ := by field_simp; ring

namespace HK
variable {Q : ℝ} {k : Jet} (H : HK Q k) (hQ : 1 ≤ Q)
include H hQ
lemma sup0 (t : ℝ) : |k.f0 t| ≤ 42 / Q := by
  have h := sup_le_L1 k.d1 k.c1 k.per t
  have : 14 / Q ^ 2 ≤ 14 / Q := by gcongr; exact le_self_pow₀ hQ (by norm_num)
  calc _ ≤ 14 / Q + 28 / Q := h.trans (add_le_add (H.i0.trans this) H.i1)
    _ = _ := by ring
lemma sup1 (t : ℝ) : |k.f1 t| ≤ Q * (42 / Q) := by
  have h := sup_le_L1 k.d2 k.c2 k.per1 t
  have : 28 / Q ≤ 28 := div_le_self (by norm_num) hQ
  have : Q * (42 / Q) = 42 := by field_simp
  linarith [H.i1, H.i2]
lemma NY_le : NY Q k ≤ 112 / Q ^ 2 := by
  have h0 : 0 < Q := by linarith
  have c1 : Continuous fun t => k.f0 (t + π) := by fun_prop
  have c2 : Continuous fun t => k.f1 (t + π) := by fun_prop
  have a0 : ∫ t in (0:ℝ)..2 * π, |k.G t| ≤ 14 / Q ^ 2 + 14 / Q ^ 2 := by
    refine (int_abs_add k.c0 c1).trans (add_le_add H.i0 ?_)
    rw [shift_per (g := fun t => |k.f0 t|) (fun t => by beta_reduce; rw [k.per]) π]; exact H.i0
  have a1 : ∫ t in (0:ℝ)..2 * π, |k.G1 t| ≤ 28 / Q + 28 / Q := by
    refine (int_abs_add k.c1 c2).trans (add_le_add H.i1 ?_)
    rw [shift_per (g := fun t => |k.f1 t|) (fun t => by beta_reduce; rw [k.per1]) π]; exact H.i1
  have a2 : ∫ t in (0:ℝ)..2 * π, |k.rho t| ≤ 14 / Q ^ 2 + 14 := (int_abs_add k.c0 k.c2).trans (add_le_add H.i0 H.i2)
  have a3 : 14 / Q ^ 2 ≤ 14 := div_le_self (by norm_num) (one_le_pow₀ hQ)
  unfold NY
  calc _ ≤ 14 / Q ^ 2 + 14 / Q ^ 2 + (28 / Q + 28 / Q) / Q + (14 + 14) / Q ^ 2 := by gcongr; linarith
    _ = _ := by field_simp; ring
end HK

lemma abs_conv_le {g u : ℝ → ℝ} (cg : Continuous g) (cu : Continuous u) (pu : Function.Periodic u (2 * π))
    (hg : ∀ t, |g t| ≤ 1) (x : ℝ) : |∫ t in (0:ℝ)..2 * π, g t * u (x - t)| ≤ ∫ t in (0:ℝ)..2 * π, |u t| := by
  have h := refl_int x (F := fun t => |u t|) (fun t => by beta_reduce; rw [pu])
  rw [← h]
  refine abs_int_mono two_pi_pos.le (by fun_prop) (by fun_prop) fun s _ => ?_
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hg s)

lemma conv_parts {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (cg' : Continuous g') (pg : Function.Periodic g (2 * π))
    {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (cu' : Continuous u') (pu : Function.Periodic u (2 * π)) (x : ℝ) :
    ∫ t in (0:ℝ)..2 * π, g' t * u (x - t) = ∫ t in (0:ℝ)..2 * π, g t * u' (x - t) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have h1 : ∀ t, HasDerivAt (fun t => u (x - t)) (-u' (x - t)) t := fun t => by
    simpa using (hu (x - t)).comp_const_sub x t
  have key := integral_deriv_per (fun t => (hg t).fun_mul (h1 t)) (by fun_prop) (by
    have a := pg 0; have b := pu (x - 2 * π)
    rw [zero_add] at a; rw [show x - 2 * π + 2 * π = x by ring] at b
    beta_reduce; rw [a, ← b, sub_zero])
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at key
  simp only [mul_neg, intervalIntegral.integral_neg] at key
  linarith

namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)

lemma Dl_hk (N : ℕ) (y : ℝ) : Y.Dl (trig (hk p (cc N)) (nn N) y) = (Y.rN cc nn N).f0 y := by
  rw [Dl_trig, rN, conv_trig]
  exact sum_congr rfl fun l _ => by rw [hk_mul Y.p2]

/-- Averages of the functional. -/
lemma Dl_conv {g : ℝ → ℝ} (cg : Continuous g) (a : ℕ → ℝ) (n : ℕ) : Y.Dl (conv g cg (trig a n 0)) =
    ∫ y in (0:ℝ)..2 * π, g y * Y.Dl (trig a n y) := by
  have hp := Y.p2
  have cf := Y.cf'
  have cD : Continuous fun z : ℝ × ℝ => DF p (const 1) (trig a n 0) (z.1 - z.2) := cont_DF hp _ _ (by fun_prop)
  have e : ∀ θ t, DF p (const 1) (trig a n 0) (θ - t) = DF p (const 1) (trig a n t) θ := fun θ t => by
    rw [DF_trig hp, DF_trig hp, sub_zero]
  have h1 := swap_cont (f := fun θ t => Y.f θ * (g t * DF p (const 1) (trig a n 0) (θ - t))) (a := 0) (b := 2 * π)
    (c := 0) (d := 2 * π) (by unfold Function.uncurry; fun_prop) two_pi_pos.le
  simp only [intervalIntegral.integral_const_mul] at h1
  unfold Dl
  simp only [DF_one_conv hp cg]
  rw [h1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  beta_reduce
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul (g t)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  beta_reduce; rw [e]; ring

variable {M B : ℝ} (Z : Y.Boot cc nn M B)
include Z hφ

omit Z in
include Y in
lemma ker_trig (N : ℕ) : Ker (ν N) (trig (cc N) (nn N) 0) := hφ N ▸ Y.k N

/-- The high-frequency part at a point. -/
theorem Boot.r_sup (N : ℕ) (y : ℝ) : |(Y.rN cc nn N).f0 y| ≤
    224 * cE * (e * Q ^ 2) * M + 42 * cS * (√e * Q) * Q * B + 84 * E := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have H := hk_HK Y.p2 Q0 Y.hp (Y.ker_trig hφ N) y
  have h := Z.high2 Y hφ (trig (hk p (cc N)) (nn N) y) (H.sup0 hQ) (H.sup1 hQ)
  rw [Dl_hk] at h
  have := Z.M0 Y; have := Z.B0 Y; have := cE_pos; have := cS_pos; have := Y.e0; have := Y.sig_pos; have := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have h2 := H.NY_le hQ
  have : 42 / Q ≤ 42 := div_le_self (by norm_num) hQ
  calc _ ≤ Q ^ 2 * (2 * cE * (e * Q ^ 2) * M * (112 / Q ^ 2) + cS * (√e * Q) * (42 / Q) * B) + E * (42 + Q * (42 / Q)) := by
        have := NY_nonneg (Q := Q) (trig (hk p (cc N)) (nn N) y) Q0
        have := hQ
        refine h.trans ?_; gcongr
    _ = _ := by field_simp; ring

/-- The high-frequency part in the mean, with one derivative. -/
theorem Boot.r_B1 (N : ℕ) : B1 Q (Y.rN cc nn N) ≤
    cS * (√e * Q) * (168 * π * M + 56 * B) + 112 * E / Q := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have hM := Z.M0 Y; have hB := Z.B0 Y; have := cS_pos; have := Y.sig_pos; have hE := Y.E0
  have hm : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have hm0 : 0 < 2 * p + 2 := by linarith [Y.p2]
  have H := hk_HK Y.p2 Q0 Y.hp (Y.ker_trig hφ N) 0
  set k := trig (hk p (cc N)) (nn N) 0 with hk0
  set r := Y.rN cc nn N
  have eq : ∀ (g : ℝ → ℝ) (cg : Continuous g), Y.Dl (conv g cg k) = ∫ y in (0:ℝ)..2 * π, g y * r.f0 y := fun g cg => by
    rw [hk0, Dl_conv]; simp only [Dl_hk]; rfl
  have b1 : ∀ (v : Jet) (a a' : ℝ), (∀ t, |v.f0 t| ≤ a) → (∀ t, |v.f1 t| ≤ a') → B1 Q v ≤ 2 * π * (a + a' / Q) := fun v a a' ha ha' => by
    have h1 := intervalIntegral.integral_mono_on two_pi_pos.le (v.c0.abs.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable _ _) fun t _ => ha t
    have h2 := intervalIntegral.integral_mono_on two_pi_pos.le (v.c1.abs.intervalIntegrable (μ := volume) _ _)
      (continuous_const.intervalIntegrable _ _) fun t _ => ha' t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
    unfold B1
    calc _ ≤ 2 * π * a + 2 * π * a' / Q := by gcongr
      _ = _ := by ring
  have g28 : (28:ℝ) / Q ≤ 28 := div_le_self (by norm_num) hQ
  have q28 : (28:ℝ) / Q ^ 2 ≤ 28 / Q := by gcongr; exact le_self_pow₀ hQ (by norm_num)
  have i0 : ∫ t in (0:ℝ)..2 * π, |r.f0 t| ≤ cS * (√e * Q) * (84 * π * M + 28 * B) + 56 * E / Q := by
    refine dual0 r.c0 r.per fun g cg _ hg => ?_
    rw [← eq g cg]
    have a0 : ∀ t, |(conv g cg k).f0 t| ≤ 14 / Q ^ 2 := fun t => (abs_conv_le cg k.c0 k.per hg t).trans H.i0
    have a1 : ∀ t, |(conv g cg k).f1 t| ≤ 28 / Q := fun t => (abs_conv_le cg k.c1 k.per1 hg t).trans H.i1
    have h := Z.high1 Y hφ (conv g cg k) (β := 28 / Q ^ 2) (fun t => (a0 t).trans (by gcongr; norm_num))
      (fun t => (a1 t).trans (le_of_eq (by field_simp)))
    calc _ ≤ Q ^ 2 * (cS * (√e * Q) * M * (2 * π * (14 / Q ^ 2 + 28 / Q / Q)) + cS * (√e * Q) * (28 / Q ^ 2) * B) +
          E * (28 / Q + 28 / Q) := by
          refine h.trans ?_
          have e1 : Q * (28 / Q ^ 2) = 28 / Q := by field_simp
          rw [e1]
          have := b1 _ _ _ a0 a1
          have := B1_nonneg Q0 (conv g cg k)
          gcongr
      _ = _ := by field_simp; ring
  have i1 : ∫ t in (0:ℝ)..2 * π, |r.f1 t| ≤ (cS * (√e * Q) * (84 * π * M + 28 * B)) * Q + 56 * E := by
    refine dual1 r fun g g' dg cg' pg pg' hg => ?_
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
    rw [← eq g' cg']
    have a0 : ∀ t, |(conv g' cg' k).f0 t| ≤ 28 / Q := fun t => by
      refine le_trans (le_of_eq ?_) ((abs_conv_le cg k.c1 k.per1 hg t).trans H.i1)
      rw [conv_f0, conv_parts dg cg' pg k.d1 k.c1 k.per]
    have a1 : ∀ t, |(conv g' cg' k).f1 t| ≤ 14 := fun t => by
      refine le_trans (le_of_eq ?_) ((abs_conv_le cg k.c2 k.per2 hg t).trans H.i2)
      rw [← conv_parts dg cg' pg k.d2 k.c2 k.per1]; rfl
    have h := Z.high1 Y hφ (conv g' cg' k) (β := 28 / Q) a0
      (fun t => (a1 t).trans (by rw [mul_div_cancel₀ _ Q0.ne']; norm_num))
    calc _ ≤ Q ^ 2 * (cS * (√e * Q) * M * (2 * π * (28 / Q + 14 / Q)) + cS * (√e * Q) * (28 / Q) * B) +
          E * (28 + 28) := by
          refine h.trans ?_
          rw [mul_div_cancel₀ _ Q0.ne']
          have := b1 _ _ _ a0 a1
          have := B1_nonneg Q0 (conv g' cg' k)
          gcongr
      _ = _ := by field_simp; ring
  unfold B1
  calc _ ≤ cS * (√e * Q) * (84 * π * M + 28 * B) + 56 * E / Q +
        ((cS * (√e * Q) * (84 * π * M + 28 * B)) * Q + 56 * E) / Q := by gcongr
    _ = _ := by field_simp; ring

end BPair
end FixedWidths
