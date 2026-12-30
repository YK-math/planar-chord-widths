module

public import FixedWidths.DiscMult
public import FixedWidths.WeakF
public import FixedWidths.Upper

@[expose] public section

/-! # Pairs near the disc and the size of the error in the chord measure

For a perturbation `u` of the disc without first harmonic, the bodies with support functions
`1 ± t u` have chord measures which differ by at most `8 t E / A` times the total mass, where `E`
bounds the first variation of the density and `A` is the density of the disc. With
`u = cos 3 θ` this shows that the factor `j²` in the bound for the support function cannot be
improved: `Φ_3 = -64 q / ((q + 1) (q + 3))`. -/

open Real Set MeasureTheory

namespace FixedWidths
namespace Jet

/-- A continuous periodic function of the angle and a parameter in `[-1, 1]` is bounded. -/
lemma exists_bound_param {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x, Function.Periodic (fun θ => f (x, θ)) (2 * π)) :
    ∃ M ≥ 0, ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, |f (x, θ)| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2 * π))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx θ => ?_⟩
  obtain ⟨θ', h1, h2⟩ := (hp x).exists_mem_Ico₀ two_pi_pos θ
  have h3 : f (x, θ) = f (x, θ') := h2
  rw [h3]
  exact (hM (x, θ') ⟨hx, h1.1, h1.2.le⟩).trans (le_max_left _ _)

variable {p : ℝ} (hp : 2 ≤ p)
include hp

omit hp in
lemma D2F_periodic (h' v w : Jet) : Function.Periodic (fun θ => D2F p h' v w θ) (2 * π) := by
  intro θ
  have e1 : ∀ (a : Jet) α, a.B (θ + 2 * π) α = a.B θ α := fun a α => by
    simp only [B, a.per θ, a.per1 θ, show α - (θ + 2 * π) = α - θ - 2 * π by ring, cos_sub_two_pi,
      sin_sub_two_pi]
  have e2 : ∀ (a : Jet) α, a.S (θ + 2 * π) α = a.S θ α := fun a α => by
    simp only [S, a.per θ, a.per1 θ, show α - (θ + 2 * π) = α - θ - 2 * π by ring, cos_sub_two_pi,
      sin_sub_two_pi]
  have e3 : ∀ (a : Jet) α, a.R (θ + 2 * π) α = a.R θ α := fun a α => by simp only [R, e1, e2]
  simp only [D2F, DV, D2V, e1, e2, e3, Jet.rho_per]

lemma exists_bound_D2F (u : Jet) :
    ∃ M ≥ 0, ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, |D2F p ((const 1).lin x u) u u θ| ≤ M := by
  have hc : Continuous fun z : ℝ × ℝ => D2F p ((const 1).lin z.1 u) u u z.2 :=
    cont_D2F_lin hp (const 1) u u u continuous_fst continuous_snd
  exact exists_bound_param hc fun x => D2F_periodic ((const 1).lin x u) u u

lemma F_one (θ : ℝ) : F p (const 1) θ = Zk p / (2 * p + 2) := by
  rw [F, W_one, rho_one, mul_one]

/-- First order expansion of the density at the disc. -/
lemma F_pair (u : Jet) {E : ℝ} (hE : 0 < E) (h : ∀ θ, |DF p (const 1) u θ| ≤ E) :
    ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∀ θ,
      |F p ((const 1).lin t u) θ - F p ((const 1).lin (-t) u) θ| ≤ 4 * t * E ∧
      Zk p / (2 * p + 2) / 2 ≤ F p ((const 1).lin t u) θ := by
  set A := Zk p / (2 * p + 2) with hA
  have A0 : 0 < A := div_pos (Zk_pos hp) (by linarith)
  obtain ⟨M, M0, hM⟩ := exists_bound_D2F hp u
  -- the derivative along the segment
  have hd : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, |DF p ((const 1).lin x u) u θ| ≤ E + M * |x| := by
    intro x hx θ
    have h1 := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_DF hp (const 1) u u y θ).hasDerivWithinAt)
      (fun y hy => hM y hy θ) (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hx
    rw [lin_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := abs_sub_abs_le_abs_sub (DF p ((const 1).lin x u) u θ) (DF p (const 1) u θ)
    linarith [h θ]
  refine ⟨min (min 1 (E / (M + 1))) (A / (4 * E)), by positivity, fun t t0 ht θ => ?_⟩
  have t1 : t ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : t ≤ E / (M + 1) := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : t ≤ A / (4 * E) := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at t2
  rw [le_div_iff₀ (by positivity)] at t3
  have hb : ∀ x ∈ Icc (-t) t, |DF p ((const 1).lin x u) u θ| ≤ 2 * E := fun x hx => by
    have h1 : |x| ≤ t := abs_le.2 hx
    have h2 := hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ θ
    have h3 : M * |x| ≤ M * t := mul_le_mul_of_nonneg_left h1 M0
    linarith
  have key := fun a (ha : a ∈ Icc (-t) t) => (convex_Icc (-t) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_F hp (const 1) u y θ).hasDerivWithinAt)
      (fun y hy => hb y hy) ha (show t ∈ Icc (-t) t by constructor <;> linarith)
  constructor
  · have h1 := key (-t) (by constructor <;> linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show t - -t = 2 * t by ring,
      abs_of_pos (show 0 < 2 * t by linarith)] at h1
    linarith
  · have h1 := key 0 (by constructor <;> linarith)
    rw [lin_zero, F_one hp, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos t0] at h1
    have h2 := (abs_le.1 h1).1
    linarith

end Jet

open Jet

lemma deviation_wulff_le {h : Jet} (H : IsSmoothSupp h.f0 h.f1 h.f2) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 2) (hb : ∀ θ, |h.f0 θ - 1| ≤ a) : deviation (wulff h.f0) ≤ 4 * a := by
  unfold deviation
  simp only [H.supp_wulff]
  have hb := fun θ => abs_le.mp (hb θ)
  have s1 : ⨆ θ, h.f0 θ ≤ 1 + a := ciSup_le fun θ => by linarith [(hb θ).2]
  have s2 : 1 - a ≤ ⨅ θ, h.f0 θ := le_ciInf fun θ => by linarith [(hb θ).1]
  have s3 : 0 < ⨆ θ, h.f0 θ := lt_of_lt_of_le (by linarith : 0 < 1 - a)
    ((by linarith [(hb 0).1] : 1 - a ≤ h.f0 0).trans
      (le_ciSup (f := h.f0) ⟨1 + a, by rintro _ ⟨θ, rfl⟩; linarith [(hb θ).2]⟩ 0))
  have s4 : 0 < ⨅ θ, h.f0 θ := by linarith
  calc _ ≤ (⨆ θ, h.f0 θ) / (⨅ θ, h.f0 θ) - 1 := log_le_sub_one_of_pos (div_pos s3 s4)
    _ ≤ 4 * a := by
        rw [sub_le_iff_le_add, div_le_iff₀ s4]; nlinarith

/-- **Pairs near the disc.** -/
theorem exists_disc_pair {q : ℝ} (hq : 7 ≤ q) (u : Jet)
    (hc : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * cos θ = 0) (hs : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * sin θ = 0)
    {E : ℝ} (hE : 0 < E)
    (h : ∀ θ, |DF ((q - 3) / 2) (const 1) u θ| ≤ Zk ((q - 3) / 2) / (q - 1) * E) {δ : ℝ} (d0 : 0 < δ) :
    ∃ t > 0, ∃ K L, Admissible δ K ∧ Admissible δ L ∧ (∀ θ, supp K θ = 1 + t * u.f0 θ) ∧
      (∀ θ, supp L θ = 1 - t * u.f0 θ) ∧
      ∀ η, MeasurableSet η →
        |chordMeasure q K η - chordMeasure q L η| ≤ 8 * t * E * chordMeasure q K univ := by
  set p := (q - 3) / 2 with hpd
  have hp : 2 ≤ p := by rw [hpd]; linarith
  have hqp : q = 2 * p + 3 := by rw [hpd]; ring
  have e1 : q - 1 = 2 * p + 2 := by rw [hqp]; ring
  rw [e1] at h
  set A := Zk p / (2 * p + 2) with hA
  have A0 : 0 < A := div_pos (Zk_pos hp) (by linarith)
  obtain ⟨t₀, ht₀, H⟩ := F_pair hp u (mul_pos A0 hE) h
  -- bounds for `u`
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
    fun x hx => isSmoothSupp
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
  refine ⟨t, t0, _, _, Ad t a1, Ad (-t) a2, fun θ => by rw [(Sm t a1).supp_wulff, lin_f0, const_f0],
    fun θ => by rw [(Sm (-t) a2).supp_wulff, lin_f0, const_f0]; ring, fun η hη => ?_⟩
  have ch : ∀ x, |x| = t → ∀ ξ, MeasurableSet ξ → chordMeasure q (wulff ((const 1).lin x u).f0) ξ =
      q * (q - 1) / π * ∫ θ in Ico 0 (2 * π) ∩ dir ⁻¹' ξ, F p ((const 1).lin x u) θ := fun x hx ξ hξ => by
    rw [(Sm x hx).chordMeasure_eq q hξ]
    simp only [density_eq (Sm x hx) hp hqp]
  have c0 : 0 < q * (q - 1) / π := div_pos (mul_pos (by linarith) (by linarith)) pi_pos
  have ii : ∀ x, IntegrableOn (F p ((const 1).lin x u)) (Ico 0 (2 * π)) := fun x =>
    ((cont_F hp _ continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have vI : volume.real (Ico (0:ℝ) (2 * π)) = 2 * π := by
    rw [Real.volume_real_Ico_of_le (by positivity)]; ring
  rw [ch t a1 η hη, ch (-t) a2 η hη, ch t a1 univ MeasurableSet.univ, preimage_univ, inter_univ, ← mul_sub,
    abs_mul, abs_of_pos c0, ← integral_sub ((ii t).mono_set inter_subset_left) ((ii (-t)).mono_set inter_subset_left)]
  have b1 : |∫ θ in Ico 0 (2 * π) ∩ dir ⁻¹' η, (F p ((const 1).lin t u) θ - F p ((const 1).lin (-t) u) θ)| ≤
      4 * t * (A * E) * (2 * π) := by
    have hfin : volume (Ico (0:ℝ) (2 * π) ∩ dir ⁻¹' η) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt measure_Ico_lt_top
    refine (norm_setIntegral_le_of_norm_le_const (C := 4 * t * (A * E)) hfin fun θ _ => by
      rw [Real.norm_eq_abs]; exact (H t t0 t1 θ).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (measureReal_mono inter_subset_left measure_Ico_lt_top.ne).trans vI.le
  have b2 : A / 2 * (2 * π) ≤ ∫ θ in Ico 0 (2 * π), F p ((const 1).lin t u) θ := by
    have := setIntegral_mono_on (μ := volume) (integrableOn_const (C := A / 2) measure_Ico_lt_top.ne (by simp)) (ii t)
      measurableSet_Ico fun θ _ => (H t t0 t1 θ).2
    rw [setIntegral_const, vI, smul_eq_mul] at this
    linarith
  calc _ ≤ q * (q - 1) / π * (4 * t * (A * E) * (2 * π)) := mul_le_mul_of_nonneg_left b1 c0.le
    _ = 8 * t * E * (q * (q - 1) / π * (A / 2 * (2 * π))) := by ring
    _ ≤ _ := by gcongr

lemma Phi_three {q : ℝ} (hq : 2 < q) : Phi q 3 = -(64 * q) / ((q + 1) * (q + 3)) := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q - 2 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  have h4 : q + 3 ≠ 0 := by linarith
  have e1 := T_succ hq 0
  have e2 := T_succ hq 1
  have e3 := T_succ hq 2
  norm_num at e1 e2 e3
  have f1 : T q 1 = (3 - q) * T q 0 / (q - 1) := by rw [eq_div_iff h1]; linarith
  have f2 : T q 2 = (5 - q) * T q 1 / (q + 1) := by rw [eq_div_iff h3]; linarith
  have f3 : T q 3 = (7 - q) * T q 2 / (q + 3) := by rw [eq_div_iff h4]; linarith
  have f0 : T q 0 = (q - 1) ^ 2 / (2 * (q - 2)) := rfl
  rw [Phi, f3, f2, f1, f0]
  push_cast
  field_simp
  ring

/-- **The factor `j²` in the bound for the support function is necessary.** For every `q ≥ 7` and
every `δ > 0` there are two admissible bodies with the same widths in all directions whose chord
measures differ by a relative error of at most `ε`, while the support functions differ by at least
`q (width · ε) / 512`. At an even root of degree `j` one has `j² < q`. -/
theorem exists_noise_supp_sharp {q : ℝ} (hq : 7 ≤ q) {δ : ℝ} (d0 : 0 < δ) :
    ∃ K L, ∃ ε > 0, Admissible δ K ∧ Admissible δ L ∧ (∀ θ, width K θ = width L θ) ∧
      (∀ η, MeasurableSet η →
        |chordMeasure q K η - chordMeasure q L η| ≤ ε * chordMeasure q K Set.univ) ∧
      q * (width K 0 * ε) / 512 ≤ |supp K 0 - supp L 0| := by
  set u := trig (fun l => if l = 3 then 1 else 0) 4 0 with hu
  have u0 : ∀ θ, u.f0 θ = cos (3 * θ) := fun θ => by
    rw [hu, trig_f0]; simp [Finset.sum_range_succ]
  have zero : ∀ n : ℤ, n ≠ 0 → ∫ s in (0:ℝ)..2 * π, cos (n * s) = 0 := fun n hn => int_cos_int hn
  have hc : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * cos θ = 0 := by
    have e : ∀ θ, u.f0 θ * cos θ = 1 / 2 * cos ((4:ℤ) * θ) + 1 / 2 * cos ((2:ℤ) * θ) := fun θ => by
      rw [u0]; push_cast
      rw [show (4:ℝ) * θ = 3 * θ + θ by ring, show (2:ℝ) * θ = 3 * θ - θ by ring, cos_add, cos_sub]; ring
    simp only [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, zero 4 (by norm_num), zero 2 (by norm_num)]
    ring
  have hs : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * sin θ = 0 := by
    have hd : ∀ θ ∈ uIcc (0:ℝ) (2 * π), HasDerivAt (fun θ => cos (2 * θ) / 4 - cos (4 * θ) / 8) (u.f0 θ * sin θ) θ := by
      intro θ _
      have h1 := (((hasDerivAt_id θ).const_mul 2).cos.div_const 4).sub (((hasDerivAt_id θ).const_mul 4).cos.div_const 8)
      refine h1.congr_deriv ?_
      simp only [id]
      rw [u0, show (4:ℝ) * θ = 3 * θ + θ by ring, show (2:ℝ) * θ = 3 * θ - θ by ring, sin_add, sin_sub]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((u.c0.mul continuous_sin)).intervalIntegrable _ _)]
    have a1 : cos (2 * (2 * π)) = 1 := by simpa using cos_nat_mul_two_pi 2
    have a2 : cos (4 * (2 * π)) = 1 := by simpa using cos_nat_mul_two_pi 4
    rw [a1, a2]; simp
  have q0 : 0 < q := by linarith
  have ha : ∀ θ, |DF ((q - 3) / 2) (const 1) u θ| ≤ Zk ((q - 3) / 2) / (q - 1) * (64 / q) := fun θ => by
    have hp : 2 ≤ (q - 3) / 2 := by linarith
    have A0 : 0 < Zk ((q - 3) / 2) / (q - 1) := div_pos (Zk_pos hp) (by linarith)
    rw [hu, DF_trig hp, show 2 * ((q - 3) / 2) + 2 = q - 1 by ring, show 2 * ((q - 3) / 2) + 3 = q by ring,
      abs_mul, abs_of_pos A0]
    refine mul_le_mul_of_nonneg_left ?_ A0.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    rw [Phi_three (by linarith), abs_div, abs_neg, abs_of_pos (by positivity : 0 < 64 * q),
      abs_of_pos (by positivity : 0 < (q + 1) * (q + 3))]
    calc _ ≤ 64 * q / ((q + 1) * (q + 3)) * 1 := by gcongr; exact abs_cos_le_one _
      _ ≤ _ := by rw [mul_one, div_le_div_iff₀ (by positivity) q0]; nlinarith
  obtain ⟨t, t0, K, L, hK, hL, sK, sL, H⟩ := exists_disc_pair hq u hc hs (E := 64 / q) (by positivity) ha d0
  have opp : ∀ θ, u.f0 (θ + π) = -u.f0 θ := fun θ => by
    rw [u0, u0, show 3 * (θ + π) = 3 * θ + π + 2 * π by ring, cos_add_two_pi, cos_add_pi]
  refine ⟨K, L, 8 * t * (64 / q), by positivity, hK, hL, fun θ => ?_, H, ?_⟩
  · unfold width; rw [sK, sK, sL, sL, opp]; ring
  · unfold width
    rw [sK, sK, sL, opp, u0, mul_zero, cos_zero, show 1 + t * 1 - (1 - t * 1) = 2 * t by ring,
      abs_of_pos (by positivity)]
    field_simp
    linarith

end FixedWidths
