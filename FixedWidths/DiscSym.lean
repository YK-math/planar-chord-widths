module

public import FixedWidths.DiscJet
public import FixedWidths.DiscCoef
public import FixedWidths.CubicMain
public import FixedWidths.Threshold

@[expose] public section

/-!
# Bodies near the disc with the chord measure of the disc

They are centrally symmetric, and they are given by the small jet fields with the product of the disc.
-/

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace FixedWidths

open IsSmoothSupp

local notation "𝔻" => Metric.closedBall (0 : Plane) 1

lemma tan_add_pi (θ : ℝ) : tan' (θ + π) = -tan' θ := by
  ext i; fin_cases i <;> simp [tan', cos_add_pi, sin_add_pi]

section
variable {h h1 h2 : ℝ → ℝ} (H : IsSmoothSupp h h1 h2)
include H

/-- The reflection in the origin. -/
lemma IsSmoothSupp.half : IsSmoothSupp (fun θ => h (θ + π)) (fun θ => h1 (θ + π)) (fun θ => h2 (θ + π)) where
  d1 θ := (H.d1 (θ + π)).comp_add_const θ π
  d2 θ := (H.d2 (θ + π)).comp_add_const θ π
  cont2 := H.cont2.comp (continuous_add_const π)
  per θ := by change h _ = h _; rw [add_right_comm, H.per]
  pos θ := H.pos _
  curv θ := H.curv _

omit H in
lemma bdry_half (θ : ℝ) :
    bdry (fun θ => h (θ + π)) (fun θ => h1 (θ + π)) θ = -bdry h h1 (θ + π) := by
  simp only [bdry, dir_add_pi, tan_add_pi]; module

lemma potential_half {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    potential q (wulff fun θ => h (θ + π)) (bdry (fun θ => h (θ + π)) (fun θ => h1 (θ + π)) θ) =
      potential q (wulff h) (bdry h h1 (θ + π)) := by
  rw [H.half.potential_eq hq, H.potential_eq hq]
  congr 1
  have sub := intervalIntegral.integral_comp_add_right (a := θ) (b := θ + 2 * π)
    (fun α => ‖bdry h h1 α - bdry h h1 (θ + π)‖ ^ (q - 3) *
      ((h α + h2 α) * ⟪dir α, bdry h h1 α - bdry h h1 (θ + π)⟫)) π
  rw [show θ + 2 * π + π = θ + π + 2 * π by ring] at sub
  rw [← sub]
  refine intervalIntegral.integral_congr fun α _ => ?_
  simp only [bdry_half]
  rw [show -bdry h h1 (α + π) - -bdry h h1 (θ + π) = -(bdry h h1 (α + π) - bdry h h1 (θ + π)) by abel,
    norm_neg, dir_add_pi, inner_neg_right, inner_neg_left]

end

lemma IsBody.eq_wulff {K : Set Plane} (hK : IsBody K) {h1 h2 : ℝ → ℝ}
    (H : IsSmoothSupp (supp K) h1 h2) : K = wulff (supp K) :=
  hK.eq_of_supp H.isBody_wulff fun θ => (H.supp_wulff θ).symm

/-- The reflected body is again admissible and has the same chord measure. -/
lemma half_admissible {K : Set Plane} {q δ c₀ : ℝ} (hq : 1 < q) (hK : Admissible δ K) {h1 h2 : ℝ → ℝ}
    (H : IsSmoothSupp (supp K) h1 h2)
    (hc : ∀ θ, (supp K θ + h2 θ) * potential q K (bdry (supp K) h1 θ) = c₀) :
    Admissible δ (wulff fun θ => supp K (θ + π)) ∧
      SameChord q (wulff fun θ => supp K (θ + π)) K := by
  have e := hK.body.eq_wulff H
  have s : ∀ θ, supp (wulff fun θ => supp K (θ + π)) θ = supp K (θ + π) := H.half.supp_wulff
  have cs : Continuous (supp K) := continuous_iff_continuousAt.2 fun θ => (H.d1 θ).continuousAt
  refine ⟨⟨H.half.isBody_wulff, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [s]
    have p : Function.Periodic (fun θ => supp K θ * cos θ) (2 * π) := fun θ => by
      simp only [H.per θ, cos_add_two_pi]
    have a := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun θ => supp K θ * cos θ) π
    rw [show 2 * π + π = 0 + π + 2 * π by ring, p.intervalIntegral_add_eq (0 + π) 0, zero_add,
      hK.centered.1] at a
    simp only [cos_add_pi, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] at a
    exact a
  · simp only [s]
    have p : Function.Periodic (fun θ => supp K θ * sin θ) (2 * π) := fun θ => by
      simp only [H.per θ, sin_add_two_pi]
    have a := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun θ => supp K θ * sin θ) π
    rw [show 2 * π + π = 0 + π + 2 * π by ring, p.intervalIntegral_add_eq (0 + π) 0, zero_add,
      hK.centered.2] at a
    simp only [sin_add_pi, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] at a
    exact a
  · refine le_of_eq_of_le ?_ hK.deviation_le
    unfold deviation
    simp only [s]
    have a := (Equiv.addRight π).iSup_comp (g := supp K)
    have b := (Equiv.addRight π).iInf_comp (g := supp K)
    simp only [Equiv.coe_addRight] at a b
    rw [a, b]
  · conv => arg 3; rw [e]
    refine sameChord_of_density H.half H fun θ => ?_
    rw [potential_half H hq, ← e]
    exact (hc (θ + π)).trans (hc θ).symm

/-- **Central symmetry.** -/
theorem exists_symm : ∃ κ > 0, ∀ (q δ c₀ : ℝ), 7 ≤ q → 0 < δ → (2 * q) * (2 * q) * δ ≤ κ →
    ∀ K, Admissible δ K → ∀ h1 h2 : ℝ → ℝ, IsSmoothSupp (supp K) h1 h2 →
      (∀ θ, (supp K θ + h2 θ) * potential q K (bdry (supp K) h1 θ) = c₀) →
      Function.Periodic (supp K) π := by
  obtain ⟨κ, k0, X⟩ := exists_determines_all
  refine ⟨κ / 2, by positivity, fun q δ c₀ hq d0 hd K hK h1 h2 H hc => ?_⟩
  obtain ⟨j, hj, hj2, N⟩ := exists_nearest hq
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj2
  set θ : Fin 2 → ℝ := ![0, π / (2 * j)] with hθ
  have res : 1 / 2 ≤ resonance θ j := by
    refine le_trans ?_ (le_resonance θ j 1)
    have : (j:ℝ) * ((θ 1 - θ 0) / π) = 1 / 2 := by
      simp only [hθ, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
      have := pi_pos; field_simp
    rw [this, distInt]
    have : ((round (1 / 2 : ℝ) : ℤ) : ℝ) = 1 := by norm_num [round_eq]
    rw [this]; norm_num
  have cub : (j:ℝ) ^ 3 ≤ (2 * q) * (2 * q) := by
    have a := N.sq_le
    have b : (j:ℝ) ≤ (j:ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc (j:ℝ) ^ 3 = (j:ℝ) ^ 2 * j := by ring
      _ ≤ _ := by gcongr; exact b.trans a
  obtain ⟨a1, a2⟩ := half_admissible (by linarith) hK H hc
  have D := X 2 θ j q δ hj hj2 N d0 (by
    calc _ ≤ (2 * q) * (2 * q) * δ := by gcongr
      _ ≤ κ * (1 / 2) := by linarith
      _ ≤ _ := by
        gcongr
        have : 0 ≤ |Phi q j| / j := by positivity
        linarith) _ K a1 hK a2 fun i _ => by
      rw [width, width, H.half.supp_wulff, H.half.supp_wulff]
      rw [add_assoc, ← two_mul, H.per]; ring
  intro θ
  have := congrArg (fun K => supp K θ) D
  simp only [H.half.supp_wulff] at this
  exact this

section
variable {j r : ℝ} (H : Reg j r)
include H

lemma density_disc : ∃ c₀, 0 < c₀ ∧ (∀ θ, potential (2 * r + 3) 𝔻 (dir θ) = c₀) ∧
    ∀ x : Circ, 1 / (2 * r + 2) * opF j r 0 x = c₀ := by
  have key : ∀ θ : ℝ, potential (2 * r + 3) 𝔻 (dir θ) = 1 / (2 * r + 2) * opF j r 0 (θ : Circ) := fun θ => by
    have := density_eq H (v := 0) IsJet.zero (by simp) θ
    rw [wulff_zero H] at this
    rw [← this]
    simp [jh, jh2, jh1, bdry]
  refine ⟨1 / (2 * r + 2) * opF j r 0 ((0:ℝ) : Circ), ?_, fun θ => ?_, fun x => ?_⟩
  · rw [← key]; exact potential_pos isBody_disc (by linarith [H.r2]) _
  · rw [key, opF_zero H _ ((0:ℝ) : Circ)]
  · rw [opF_zero H _ ((0:ℝ) : Circ)]

/-- The jet field of a smooth centrally symmetric body. -/
lemma exists_jet_of_body {K : Set Plane} (hK : IsBody K) {h1 h2 : ℝ → ℝ} {ε c₀ : ℝ}
    (S : IsSmoothSupp (supp K) h1 h2) (hp : Function.Periodic (supp K) π)
    (hε : j ^ 2 * ε ≤ 1 / 4) (hs : ∀ θ, |supp K θ - 1| ≤ ε ∧ |h1 θ| ≤ ε ∧ |h2 θ| ≤ ε)
    (hc : ∀ θ, (supp K θ + h2 θ) * potential (2 * r + 3) K (bdry (supp K) h1 θ) = c₀) :
    ∃ v : JS, IsJet j v ∧ ‖v‖ ≤ j ^ 2 * ε ∧ (∀ θ : ℝ, jh j v θ = supp K θ) ∧
      ∀ x : ℝ, 1 / (2 * r + 2) * opF j r v x = c₀ := by
  have j0 := H.j0
  have j1 := H.j1
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hs 0).1
  have hp1 : Function.Periodic h1 π := fun θ => by
    have a := (S.d1 (θ + π)).comp_add_const θ π
    rw [show (fun x => supp K (x + π)) = supp K from funext hp] at a
    exact a.unique (S.d1 θ)
  have hp2 : Function.Periodic h2 π := fun θ => by
    have a := (S.d2 (θ + π)).comp_add_const θ π
    rw [show (fun x => h1 (x + π)) = h1 from funext hp1] at a
    exact a.unique (S.d2 θ)
  have c0 : Continuous (supp K) := continuous_iff_continuousAt.2 fun θ => (S.d1 θ).continuousAt
  have c1 : Continuous h1 := continuous_iff_continuousAt.2 fun θ => (S.d2 θ).continuousAt
  have c2 := S.cont2
  set v : JS := ofPer (fun θ => (j ^ 2 * (supp K θ - 1), j * h1 θ, h2 θ)) (by fun_prop)
    (fun θ => by simp only [hp θ, hp1 θ, hp2 θ]) with hv
  have ev : ∀ θ : ℝ, v (θ : Circ) = (j ^ 2 * (supp K θ - 1), j * h1 θ, h2 θ) := fun θ => rfl
  have jv : IsJet j v := by
    constructor <;> intro t <;> simp only [ev]
    · exact (((S.d1 t).sub_const 1).const_mul (j ^ 2)).congr_deriv (by ring)
    · exact (S.d2 t).const_mul j
  have nv : ‖v‖ ≤ j ^ 2 * ε := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    change ‖v (x : Circ)‖ ≤ _
    obtain ⟨b0, b1, b2⟩ := hs x
    have q1 : j ≤ j ^ 2 := le_self_pow₀ j1 (by norm_num)
    have q2 : 1 ≤ j ^ 2 := one_le_pow₀ j1
    rw [ev, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_) <;> simp only [Real.norm_eq_abs]
    · rw [abs_mul, abs_of_pos (by positivity)]; gcongr
    · rw [abs_mul, abs_of_pos j0]; gcongr
    · nlinarith
  have e0 : jh j v = supp K := funext fun θ => by
    rw [jh, ev]; field_simp; ring
  have e1 : jh1 j v = h1 := funext fun θ => by
    rw [jh1, ev]; field_simp
  refine ⟨v, jv, nv, fun θ => congrFun e0 θ, fun x => ?_⟩
  rw [← density_eq H jv (nv.trans hε) x, e0, e1, ← hK.eq_wulff S, ← hc x]
  rfl

end

end FixedWidths
