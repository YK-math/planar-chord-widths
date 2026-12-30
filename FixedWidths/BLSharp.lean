module

public import FixedWidths.DiscPair
public import FixedWidths.BLGeom
public import FixedWidths.PhiDiff
public import FixedWidths.Vandermonde
public import FixedWidths.WidthSharp

@[expose] public section

/-! # The factor `1 / r_j` is necessary for errors in the measure

Finite cosine sums and their first variation, the chord measure of a smooth body as an integral over
the angle, and the bounded-Lipschitz size of a cosine. -/

open Real Set MeasureTheory
open scoped NNReal

namespace FixedWidths
namespace Jet

variable {p : ℝ} (hp : 2 ≤ p)
include hp

lemma DF_one_lin (u v : Jet) (x θ : ℝ) :
    DF p (const 1) (u.lin x v) θ = DF p (const 1) u θ + x * DF p (const 1) v θ := by
  have cw := cont_w hp
  rw [DF_one, DF_one, DF_one, DV_one hp, DV_one hp, DV_one hp, rho_lin]
  have e : ∀ s, (2 + 2 * cos s) ^ p * ((u.lin x v).f0 (θ + π + s) + (u.lin x v).f0 θ * cos s) =
      (2 + 2 * cos s) ^ p * (u.f0 (θ + π + s) + u.f0 θ * cos s) +
      x * ((2 + 2 * cos s) ^ p * (v.f0 (θ + π + s) + v.f0 θ * cos s)) := fun s => by
    rw [lin_f0, lin_f0]; ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  ring

/-- Second order expansion of the density at the disc. -/
lemma F_pair_expand (u : Jet) {e : ℝ} (he : 0 < e) : ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∀ θ,
    |F p ((const 1).lin t u) θ - F p ((const 1).lin (-t) u) θ - 2 * t * DF p (const 1) u θ| ≤ t * e ∧
    Zk p / (2 * p + 2) / 2 ≤ F p ((const 1).lin t u) θ ∧ Zk p / (2 * p + 2) / 2 ≤ F p ((const 1).lin (-t) u) θ := by
  set A := Zk p / (2 * p + 2) with hA
  have A0 : 0 < A := div_pos (Zk_pos hp) (by linarith)
  obtain ⟨M, M0, hM⟩ := exists_bound_D2F hp u
  obtain ⟨D, D0, hD⟩ : ∃ D ≥ 0, ∀ θ, |DF p (const 1) u θ| ≤ D := by
    obtain ⟨D, D0, h⟩ := exists_bound_param (f := fun z : ℝ × ℝ => Zk p / (2 * p + 2) * u.rho z.2 +
      ∫ s in -π..π, (2 + 2 * cos s) ^ p * (u.f0 (z.2 + π + s) + u.f0 z.2 * cos s)) (by
        have cw := cont_w hp
        refine (by fun_prop : Continuous _).add ?_
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
      (fun _ θ => by
        have e1 : ∀ s, u.f0 (θ + 2 * π + π + s) = u.f0 (θ + π + s) := fun s => by
          rw [show θ + 2 * π + π + s = θ + π + s + 2 * π by ring, u.per]
        simp only [u.rho_per, u.per, e1])
    exact ⟨D, D0, fun θ => by rw [DF_one, DV_one hp]; exact h 0 (by constructor <;> norm_num) θ⟩
  have hd : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, |DF p ((const 1).lin x u) u θ - DF p (const 1) u θ| ≤ M * |x| := by
    intro x hx θ
    have h1 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_DF hp (const 1) u u y θ).hasDerivWithinAt)
      (fun y hy => hM y hy θ) (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hx
    rwa [lin_zero, sub_zero, norm_eq_abs, norm_eq_abs] at h1
  refine ⟨min (min 1 (e / (2 * (M + 1)))) (A / (2 * (D + M + 1))), by positivity, fun t t0 ht θ => ?_⟩
  have t1 : t ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : t ≤ e / (2 * (M + 1)) := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : t ≤ A / (2 * (D + M + 1)) := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at t2 t3
  have hb : ∀ x ∈ Icc (-t) t, |DF p ((const 1).lin x u) u θ - DF p (const 1) u θ| ≤ M * t := fun x hx =>
    (hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ θ).trans (mul_le_mul_of_nonneg_left (abs_le.2 hx) M0)
  have key := fun a (ha : a ∈ Icc (-t) t) b (hb' : b ∈ Icc (-t) t) =>
    (convex_Icc (-t) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => F p ((const 1).lin x u) θ - x * DF p (const 1) u θ)
      (fun y _ => ((hasDerivAt_F hp (const 1) u y θ).sub ((hasDerivAt_id y).mul_const _)).hasDerivWithinAt)
      (fun y hy => by simpa using hb y hy) ha hb'
  have m1 : t ∈ Icc (-t) t := by constructor <;> linarith
  have m2 : -t ∈ Icc (-t) t := by constructor <;> linarith
  have m0 : (0:ℝ) ∈ Icc (-t) t := by constructor <;> linarith
  have Mt : M * t ≤ M := mul_le_of_le_one_right M0 t1
  have low : ∀ x ∈ Icc (-t) t, |x| = t → A / 2 ≤ F p ((const 1).lin x u) θ := fun x hx hxt => by
    have h1 := key 0 m0 x hx
    rw [lin_zero, F_one hp, ← hA, sub_zero, zero_mul, sub_zero, norm_eq_abs, norm_eq_abs, hxt] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : |x * DF p (const 1) u θ| ≤ t * D := by rw [abs_mul, hxt]; exact mul_le_mul_of_nonneg_left (hD θ) t0.le
    have h4 := (abs_le.1 h3).1
    have h5 : M * t * t ≤ M * t := mul_le_of_le_one_right (by positivity) t1
    linarith
  refine ⟨?_, low t m1 (abs_of_pos t0), low (-t) m2 (by rw [abs_neg, abs_of_pos t0])⟩
  have h1 := key (-t) m2 t m1
  rw [norm_eq_abs, norm_eq_abs, show t - -t = 2 * t by ring, abs_of_pos (by positivity : 0 < 2 * t)] at h1
  calc _ = |F p ((const 1).lin t u) θ - t * DF p (const 1) u θ -
        (F p ((const 1).lin (-t) u) θ - -t * DF p (const 1) u θ)| := by congr 1; ring
    _ ≤ M * t * (2 * t) := h1
    _ = t * (t * (2 * M)) := by ring
    _ ≤ t * e := mul_le_mul_of_nonneg_left (by linarith) t0.le

/-- Finite sums of cosines with arbitrary phases. -/
lemma exists_cos_sum {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (l : ι → ℕ) : ∃ u : Jet,
    (∀ θ, u.f0 θ = ∑ i ∈ s, c i * cos (l i * (θ - a i))) ∧
    ∀ θ, DF p (const 1) u θ = Zk p / (2 * p + 2) *
      ∑ i ∈ s, Phi (2 * p + 3) (l i) * c i * cos (l i * (θ - a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨trig (fun _ => 0) 0 0, fun θ => by simp [trig_f0], fun θ => by rw [DF_trig hp]; simp⟩
  | insert i s hi ih =>
    obtain ⟨u, h1, h2⟩ := ih
    refine ⟨u.lin 1 (trig (fun m => if m = l i then c i else 0) (l i + 1) (a i)), fun θ => ?_, fun θ => ?_⟩
    · rw [lin_f0, h1, trig_f0, Finset.sum_insert hi]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]
      ring
    · rw [DF_one_lin hp, h2, DF_trig hp, Finset.sum_insert hi]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]
      ring

end Jet

open Jet

/-- The chord measure as an integral over the angle. -/
lemma exists_chord_density {q : ℝ} {K : Set Plane} {g : ℝ → ℝ} (cg : Continuous g) (g0 : ∀ θ, 0 ≤ g θ)
    (h : ∀ η, MeasurableSet η → chordMeasure q K η = ∫ θ in Ico 0 (2 * π) ∩ dir ⁻¹' η, g θ) :
    ∃ μ, IsChordMeas q K μ ∧ ∀ ψ : Plane → ℝ, Continuous ψ →
      ∫ u, ψ u ∂μ = ∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * g θ := by
  have cd : Continuous dir := by unfold dir; fun_prop
  have ig : IntegrableOn g (Ico 0 (2 * π)) :=
    (cg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  set m := (volume.restrict (Ico 0 (2 * π))).withDensity fun θ => ENNReal.ofReal (g θ) with hm
  haveI fm : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal ig.2
  refine ⟨m.map dir, ⟨inferInstance, fun η hη => ?_⟩, fun ψ hψ => ?_⟩
  · rw [measureReal_def, Measure.map_apply cd.measurable hη, h η hη, hm,
      withDensity_apply _ (cd.measurable hη), Measure.restrict_restrict (cd.measurable hη), inter_comm,
      ← ofReal_integral_eq_lintegral_ofReal (ig.mono_set inter_subset_left) (ae_of_all _ g0),
      ENNReal.toReal_ofReal (integral_nonneg g0)]
  · rw [integral_map cd.measurable.aemeasurable hψ.aestronglyMeasurable, hm,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le two_pi_pos.le, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [ENNReal.toReal_ofReal (g0 θ), smul_eq_mul]; ring

/-- A cosine of frequency `l` tested with a Lipschitz function. -/
lemma cos_test_le {ψ : Plane → ℝ} {b : ℝ≥0} (hψ : LipschitzWith b ψ) {l : ℕ} (hl : 1 ≤ l) (x : ℝ) :
    |∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * cos (l * (θ - x))| ≤ 10 * b / l := by
  have cd : Continuous dir := by unfold dir; fun_prop
  have cψ := hψ.continuous
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  set g : ℝ → ℝ := fun θ => ψ (dir θ) * cos (l * (θ - x)) with hg
  have cg : Continuous g := by fun_prop
  have gp : Function.Periodic g (2 * π) := fun θ => by
    simp only [hg, dir_add_two_pi]
    rw [show (l:ℝ) * (θ + 2 * π - x) = l * (θ - x) + l * (2 * π) by ring, cos_add_nat_mul_two_pi]
  have e1 : ∫ θ in (0:ℝ)..2 * π, g θ = ∫ θ in (0:ℝ)..2 * π, g (θ + π / l) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => g θ)]
    have := gp.intervalIntegral_add_eq 0 (0 + π / l)
    rw [zero_add] at this
    rw [this]; congr 1; ring
  have e2 : 2 * ∫ θ in (0:ℝ)..2 * π, g θ =
      ∫ θ in (0:ℝ)..2 * π, (ψ (dir θ) - ψ (dir (θ + π / l))) * cos (l * (θ - x)) := by
    have : ∀ θ, (ψ (dir θ) - ψ (dir (θ + π / l))) * cos (l * (θ - x)) = g θ + g (θ + π / l) := fun θ => by
      simp only [hg]
      rw [show (l:ℝ) * (θ + π / l - x) = l * (θ - x) + π by field_simp; ring, cos_add_pi]; ring
    simp only [this]
    rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← e1]
    ring
  have e3 : |2 * ∫ θ in (0:ℝ)..2 * π, g θ| ≤ b * (π / l) * |2 * π - 0| := by
    rw [e2, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    have h1 : |ψ (dir θ) - ψ (dir (θ + π / l))| ≤ b * (π / l) := by
      have := hψ.dist_le_mul (dir θ) (dir (θ + π / l))
      rw [dist_eq, dist_eq_norm, norm_dir_sub] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ b.2)
      rw [show (θ - (θ + π / l)) / 2 = -(π / l / 2) by ring, sin_neg, abs_neg]
      have h2 := abs_sin_le_abs (x := π / l / 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ π / l / 2)] at h2
      linarith
    calc _ ≤ b * (π / l) * 1 := mul_le_mul h1 (abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  rw [abs_mul, abs_two, sub_zero, abs_of_pos two_pi_pos] at e3
  have pp : π * π ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  calc |∫ θ in (0:ℝ)..2 * π, g θ| ≤ b * (π / l) * π := by linarith
    _ = b * (π * π) / l := by ring
    _ ≤ b * 10 / l := by gcongr
    _ = _ := by ring

lemma int_antiper {g : ℝ → ℝ} (cg : Continuous g) (h : ∀ θ, g (θ + π) = -g θ) :
    ∫ θ in (0:ℝ)..2 * π, g θ = 0 := by
  have gp : Function.Periodic g (2 * π) := fun θ => by
    rw [show θ + 2 * π = θ + π + π by ring, h, h, neg_neg]
  have e1 : ∫ θ in (0:ℝ)..2 * π, g (θ + π) = ∫ θ in (0:ℝ)..2 * π, g θ := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => g θ)]
    have := gp.intervalIntegral_add_eq 0 (0 + π)
    rw [zero_add] at this
    rw [this]; congr 1; ring
  simp only [h, intervalIntegral.integral_neg] at e1
  linarith

/-- **Pairs near the disc with a small bounded-Lipschitz difference of the chord measures.** -/
theorem exists_disc_pair_bl {q : ℝ} (hq : 7 ≤ q) (u : Jet)
    (hc : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * cos θ = 0) (hs : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * sin θ = 0)
    {G : ℝ → ℝ} (cG : Continuous G)
    (hG : ∀ θ, DF ((q - 3) / 2) (const 1) u θ = Zk ((q - 3) / 2) / (q - 1) * G θ)
    {E : ℝ} (hE : 0 < E)
    (h : ∀ (ψ : Plane → ℝ) (a : ℝ) (b : ℝ≥0), (∀ u, |ψ u| ≤ a) → LipschitzWith b ψ →
      |∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * G θ| ≤ E * (a + b)) {δ : ℝ} (d0 : 0 < δ) :
    ∃ t > 0, ∃ K L μ ν, Admissible δ K ∧ Admissible δ L ∧ (∀ θ, supp K θ = 1 + t * u.f0 θ) ∧
      (∀ θ, supp L θ = 1 - t * u.f0 θ) ∧ IsChordMeas q K μ ∧ IsChordMeas q L ν ∧
      BLClose μ ν (t * E * chordMeasure q K univ) := by
  set p := (q - 3) / 2 with hpd
  have hp : 2 ≤ p := by rw [hpd]; linarith
  have hqp : q = 2 * p + 3 := by rw [hpd]; ring
  have e1 : q - 1 = 2 * p + 2 := by rw [hqp]; ring
  set A := Zk p / (2 * p + 2) with hA
  have A0 : 0 < A := div_pos (Zk_pos hp) (by linarith)
  rw [e1, ← hA] at hG
  obtain ⟨t₀, ht₀, H⟩ := F_pair_expand hp u (e := A * E / 10) (by positivity)
  have bd : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g (2 * π) → ∃ M ≥ 0, ∀ θ, |g θ| ≤ M := by
    intro g hg hgp
    obtain ⟨M, M0, hM⟩ := exists_bound_param (f := fun z => g z.2) (hg.comp continuous_snd) fun _ => hgp
    exact ⟨M, M0, fun θ => hM 0 (by constructor <;> norm_num) θ⟩
  obtain ⟨M₀, m0, hM₀⟩ := bd u.f0 u.c0 u.per
  obtain ⟨M₁, m1, hM₁⟩ := bd u.rho (u.c0.add u.c2) (fun θ => u.rho_per θ)
  set M := M₀ + M₁ + 1 with hMd
  have M0 : 0 < M := by linarith
  set t := min t₀ (min (1 / (4 * M)) (δ / (4 * M))) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ t₀ := min_le_left _ _
  have t2 : t * M ≤ 1 / 4 := by
    have : t ≤ 1 / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t3 : 4 * (t * M) ≤ δ := by
    have : t ≤ δ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have small : ∀ x, |x| = t → ∀ θ, |x * u.f0 θ| ≤ t * M ∧ |x * u.rho θ| ≤ t * M := fun x hx θ => by
    rw [abs_mul, abs_mul, hx]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ t0.le
    · linarith [hM₀ θ]
    · linarith [hM₁ θ]
  have Sm : ∀ x, |x| = t → IsSmoothSupp ((const 1).lin x u).f0 ((const 1).lin x u).f1 ((const 1).lin x u).f2 :=
    fun x hx => Jet.isSmoothSupp
      (fun θ => by rw [lin_f0, const_f0]; linarith [(abs_le.1 (small x hx θ).1).1])
      (fun θ => by rw [rho_lin, rho_one]; linarith [(abs_le.1 (small x hx θ).2).1])
  have Ad : ∀ x, |x| = t → Admissible δ (wulff ((const 1).lin x u).f0) := fun x hx => by
    refine ⟨(Sm x hx).isBody_wulff, ?_, (deviation_wulff_le (Sm x hx) (by positivity) (by linarith)
      fun θ => ?_).trans t3⟩
    · unfold Centered
      simp only [(Sm x hx).supp_wulff, lin_f0, const_f0]
      have c1 : ∀ f : ℝ → ℝ, Continuous f → ∫ θ in (0:ℝ)..2 * π, f θ = 0 →
          ∫ θ in (0:ℝ)..2 * π, u.f0 θ * f θ = 0 → ∫ θ in (0:ℝ)..2 * π, (1 + x * u.f0 θ) * f θ = 0 := by
        intro f hf h1 h2
        have cu := u.c0
        have e : ∀ θ, (1 + x * u.f0 θ) * f θ = f θ + x * (u.f0 θ * f θ) := fun θ => by ring
        simp only [e]
        rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, h1, h2]
        ring
      exact ⟨c1 cos continuous_cos (by simp) hc, c1 sin continuous_sin (by simp) hs⟩
    · rw [lin_f0, const_f0, add_sub_cancel_left]; exact (small x hx θ).1
  have a1 : |t| = t := abs_of_pos t0
  have a2 : |-t| = t := by rw [abs_neg, a1]
  have ch : ∀ x, |x| = t → ∀ ξ, MeasurableSet ξ → chordMeasure q (wulff ((const 1).lin x u).f0) ξ =
      q * (q - 1) / π * ∫ θ in Ico 0 (2 * π) ∩ dir ⁻¹' ξ, F p ((const 1).lin x u) θ := fun x hx ξ hξ => by
    rw [(Sm x hx).chordMeasure_eq q hξ]
    simp only [Jet.density_eq (Sm x hx) hp hqp]
  have c0 : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  have ii : ∀ x, IntegrableOn (F p ((const 1).lin x u)) (Ico 0 (2 * π)) := fun x =>
    ((cont_F hp _ continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have HH := H t t0 t1
  set f₁ := F p ((const 1).lin t u) with hf₁
  set f₂ := F p ((const 1).lin (-t) u) with hf₂
  have cf₁ : Continuous f₁ := cont_F hp _ continuous_id
  have cf₂ : Continuous f₂ := cont_F hp _ continuous_id
  set c := q * (q - 1) / π with hcdef
  obtain ⟨μ, hμ, iμ⟩ := exists_chord_density (q := q) (K := wulff ((const 1).lin t u).f0) (g := fun θ => c * f₁ θ)
    (by fun_prop) (fun θ => mul_nonneg c0.le ((half_pos A0).le.trans (HH θ).2.1))
    (fun η hη => by rw [ch t a1 η hη, integral_const_mul])
  obtain ⟨ν, hν, iν⟩ := exists_chord_density (q := q) (K := wulff ((const 1).lin (-t) u).f0) (g := fun θ => c * f₂ θ)
    (by fun_prop) (fun θ => mul_nonneg c0.le ((half_pos A0).le.trans (HH θ).2.2))
    (fun η hη => by rw [ch (-t) a2 η hη, integral_const_mul])
  refine ⟨t, t0, _, _, μ, ν, Ad t a1, Ad (-t) a2, fun θ => by rw [(Sm t a1).supp_wulff, lin_f0, const_f0],
    fun θ => by rw [(Sm (-t) a2).supp_wulff, lin_f0, const_f0]; ring, hμ, hν, fun ψ a b ha hb => ?_⟩
  have aa : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have cd : Continuous dir := by unfold dir; fun_prop
  have cψ := hb.continuous
  -- the mass
  have mass : c * (A * π) ≤ chordMeasure q (wulff ((const 1).lin t u).f0) univ := by
    rw [ch t a1 univ MeasurableSet.univ, preimage_univ, inter_univ]
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    have vI : volume.real (Ico (0:ℝ) (2 * π)) = 2 * π := by
      rw [Real.volume_real_Ico_of_le (by positivity)]; ring
    have := setIntegral_mono_on (μ := volume) (integrableOn_const (C := A / 2) measure_Ico_lt_top.ne (by simp)) (ii t)
      measurableSet_Ico fun θ _ => (HH θ).2.1
    rw [setIntegral_const, vI, smul_eq_mul] at this
    linarith
  -- the difference
  have dec : ∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν = c * (2 * t * A * (∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * G θ) +
      ∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * (f₁ θ - f₂ θ - 2 * t * (A * G θ))) := by
    rw [iμ ψ cψ, iν ψ cψ, ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  have r1 : |∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * (f₁ θ - f₂ θ - 2 * t * (A * G θ))| ≤ a * (t * (A * E / 10)) * (2 * π) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := a * (t * (A * E / 10)))
      (f := fun θ => ψ (dir θ) * (f₁ θ - f₂ θ - 2 * t * (A * G θ))) fun θ _ => by
        rw [norm_mul, norm_eq_abs, norm_eq_abs, ← hG θ]
        exact mul_le_mul (ha _) (HH θ).1 (abs_nonneg _) aa
    rwa [sub_zero, abs_of_pos two_pi_pos] at this
  have r2 := h ψ a b ha hb
  have b0 : (0:ℝ) ≤ b := b.2
  have p1 := pi_gt_three
  have p2 := pi_lt_four
  rw [dec, abs_mul, abs_of_pos c0]
  calc c * |_| ≤ c * (2 * t * A * (E * (a + b)) + a * (t * (A * E / 10)) * (2 * π)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ r1)) c0.le
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t * A)]
        exact mul_le_mul_of_nonneg_left r2 (by positivity)
    _ ≤ c * (t * A * E * (a + b) * π) := by
        refine mul_le_mul_of_nonneg_left ?_ c0.le
        have h1 : 0 < t * A * E := by positivity
        have h2 : 2 * (a + b) + a * (2 * π) / 10 ≤ (a + b) * π := by nlinarith
        calc _ = t * A * E * (2 * (a + b) + a * (2 * π) / 10) := by ring
          _ ≤ t * A * E * ((a + b) * π) := by gcongr
          _ = _ := by ring
    _ = t * E * (a + b) * (c * (A * π)) := by ring
    _ ≤ t * E * (a + b) * chordMeasure q (wulff ((const 1).lin t u).f0) univ := by gcongr
    _ = _ := by ring

end FixedWidths
