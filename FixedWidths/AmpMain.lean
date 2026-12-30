module

public import FixedWidths.AmpRoot
public import FixedWidths.WidthSharp

@[expose] public section

/-!
# Amplification by an odd harmonic at equal chord measures

Near the disc there are pairs of bodies with the same chord measure whose difference contains the
third harmonic with the factor `j² t`. The error of the support function given a finite number of
widths is therefore at least `c (1 + j⁴ δ) / ρ` times the error of the widths.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet Amp

section shift
namespace Jet

/-- Rotation of a function on the circle. -/
def rt (β : ℝ) (u : Jet) : Jet where
  f0 x := u.f0 (x + β)
  f1 x := u.f1 (x + β)
  f2 x := u.f2 (x + β)
  d1 t := (u.d1 (t + β)).comp_add_const t β
  d2 t := (u.d2 (t + β)).comp_add_const t β
  c2 := u.c2.comp (by fun_prop)
  per t := by rw [show t + 2 * π + β = t + β + 2 * π by ring, u.per]

lemma F_rt (p β : ℝ) (u : Jet) (θ : ℝ) : F p (u.rt β) θ = F p u (θ + β) := by
  have e : ∀ α, (u.rt β).R θ α ^ p * ((u.rt β).rho α * (u.rt β).B θ α) =
      (fun α => u.R (θ + β) α ^ p * (u.rho α * u.B (θ + β) α)) (α + β) := fun α => by
    have c1 : α + β - (θ + β) = α - θ := by ring
    have b : (u.rt β).B θ α = u.B (θ + β) (α + β) := by simp only [B, rt, c1]
    have s : (u.rt β).S θ α = u.S (θ + β) (α + β) := by simp only [S, rt, c1]
    have r : (u.rt β).rho α = u.rho (α + β) := rfl
    beta_reduce
    rw [R, R, b, s, r]
  have per : Function.Periodic (fun α => u.R (θ + β) α ^ p * (u.rho α * u.B (θ + β) α)) (2 * π) := fun α => by
    simp only [u.rho_per, u.B_per, u.R_per]
  have w : W p (u.rt β) θ = W p u (θ + β) := by
    rw [W, W]
    simp only [e]
    rw [intervalIntegral.integral_comp_add_right (fun α => u.R (θ + β) α ^ p * (u.rho α * u.B (θ + β) α))]
    have := per.intervalIntegral_add_eq β 0
    simpa [add_comm] using this
  rw [F, F, w]; rfl

lemma int_rt (β a : ℝ) (u : Jet) : ∫ θ in (0:ℝ)..2 * π, cos (θ + a) * (u.rt β).f0 θ =
    ∫ θ in (0:ℝ)..2 * π, cos (θ + (a - β)) * u.f0 θ := by
  have per : Function.Periodic (fun θ => cos (θ + (a - β)) * u.f0 θ) (2 * π) := fun θ => by
    beta_reduce
    rw [u.per, show θ + 2 * π + (a - β) = θ + (a - β) + 2 * π by ring, cos_add_two_pi]
  have e : ∀ θ, cos (θ + a) * (u.rt β).f0 θ = (fun θ => cos (θ + (a - β)) * u.f0 θ) (θ + β) := fun θ => by
    change _ = cos (θ + β + (a - β)) * u.f0 (θ + β)
    rw [show θ + β + (a - β) = θ + a by ring]; rfl
  simp only [e]
  rw [intervalIntegral.integral_comp_add_right (fun θ => cos (θ + (a - β)) * u.f0 θ)]
  have := per.intervalIntegral_add_eq β 0
  simpa [add_comm] using this

end Jet
end shift

/-- **Pairs with the same density and a large third harmonic.** -/
theorem exists_third : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ (j : ℕ) (p : ℝ), Even j → 4 ≤ j → IsResonant j (2 * p + 3) →
    ∀ t : ℝ, 0 < t → j * t ≤ κ → ∀ ε > (0:ℝ), 32 * t ≤ 2 / 3 ∧ ∃ v w : Jet, ∃ e > 0,
      SJ j (16 * t) (v.lin e w) ∧ SJ j (16 * t) (v.lin (-e) w) ∧
      (∀ θ, F p (pert j (v.lin e w)) θ = F p (pert j (v.lin (-e) w)) θ) ∧
      (∀ a, ∫ θ in (0:ℝ)..2 * π, cos (θ + a) * v.f0 θ = 0) ∧
      (∀ a, ∫ θ in (0:ℝ)..2 * π, cos (θ + a) * w.f0 θ = 0) ∧
      (∃ x, (1 + j ^ 2 * t) / 512 ≤ |w.f0 x|) ∧ (∀ x, e * |w.f0 x| ≤ ε) ∧
      ∀ x, |w.G x - 2 * cos (j * x)| ≤ C * (j * t) := by
  have hnn := nnC_pos
  have hK := lamK_pos
  have hE := eeK_pos
  have hS : 0 < ampS := by unfold ampS; positivity
  have hA : 0 < adC := by have := cE_pos; unfold adC; positivity
  have hT : 0 < ampT := by unfold ampT; positivity
  set X := 48 + 96 * eeK * lamK + 8 * ampS + 4 * ampT with hX
  have X0 : 0 < X := by positivity
  refine ⟨1 / X, by positivity, 192 * lamK * eeK, by positivity, fun j p ev j4 hr t ht hjt ε ε0 => ?_⟩
  have R := Reg.of ev j4 hr
  have H := Amp.of ev j4 hr
  have hj := R.j0
  have j1 := R.j1
  have hjt' : X * (j * t) ≤ 1 := by rwa [le_div_iff₀ X0, mul_comm] at hjt
  have y0 : 0 ≤ (j:ℝ) * t := by positivity
  have tj : t ≤ j * t := le_mul_of_one_le_left ht.le j1
  have z1 : 0 ≤ 96 * eeK * lamK * (j * t) := by positivity
  have z2 : 0 ≤ 8 * ampS * (j * t) := by positivity
  have z3 : 0 ≤ 4 * ampT * (j * t) := by positivity
  have hsum : 48 * (j * t) + 96 * eeK * lamK * (j * t) + 8 * ampS * (j * t) + 4 * ampT * (j * t) ≤ 1 := by
    rw [hX] at hjt'; linarith
  obtain ⟨B, B0, hB⟩ := H.LamJ_crude
  set e := min (8 * t / (1 + 3 * B)) (min (t ^ 2 / (j:ℝ) ^ 2 / (4 * nnC * (1 + B))) (ε / (1 + B))) with he
  have e0 : 0 < e := by positivity
  have e1 : e * (1 + 3 * B) ≤ 8 * t := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
  have e2 : 4 * nnC * (e * (1 + B)) ≤ t ^ 2 / (j:ℝ) ^ 2 := by
    have : e ≤ t ^ 2 / (j:ℝ) ^ 2 / (4 * nnC * (1 + B)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have e3 : e * (1 + B) ≤ ε := by
    have : e ≤ ε / (1 + B) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have P : Amp.Pm p j H t e B := ⟨R, j4, ht, by linarith, e0, B0, e1, hB, by linarith, e2⟩
  obtain ⟨b, g, hb, hg, h0⟩ := P.exists_zero (by linarith)
  have g1 := P.g1 hg
  have hw := (P.ok hb).wJ_SJ R g1
  have sm : ∀ e' : ℝ, |e'| = e → SJ (j:ℝ) (16 * t) ((vB j b t).lin e' (H.wJ g)) := fun e' h =>
    ((vB_SJ R j4 hb).lin hw e').mono (by rw [h]; nlinarith [mul_pos e0 B0]) hj.le
  have wf : ∀ x, (H.wJ g).f0 x = cos (j * x) + (H.LamJ g).f0 x := fun x => by
    simp [wJ, cosJ]
  have cL := (H.LamJ g).c0
  have cw := (H.wJ g).c0
  -- integrals against modes
  have iw : ∀ (n : ℤ) a, ∫ θ in (0:ℝ)..2 * π, cos (n * θ + a) * (H.wJ g).f0 θ =
      ((if n = j then π * cos (a - 0) else 0) + if n = -j then π * cos (a + 0) else 0) +
        mu (2 * p + 3) j n.natAbs * CF n a g := fun n a => by
    rw [← H.int_LamJ, ← Int.cast_natCast (R := ℤ) j, Int.cast_natCast, ← int_cos_cos_phase,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    beta_reduce
    rw [wf, add_zero, Int.cast_natCast]; ring
  have low : ∀ (n : ℤ) (M : ℝ), (∀ x, |(H.wJ g).f0 x| ≤ M) →
      |∫ θ in (0:ℝ)..2 * π, cos (n * θ + 0) * (H.wJ g).f0 θ| ≤ 2 * π * M := fun n M h => int_cos_le n 0 h
  have hpi := pi_pos
  -- the third coefficient
  have third : π * (j ^ 2 * t) / 128 ≤ |∫ θ in (0:ℝ)..2 * π, cos ((3:ℤ) * θ + 0) * (H.wJ g).f0 θ| := by
    have j3 : j ≠ 3 := by omega
    rw [iw, if_neg (by omega), if_neg (by omega), add_zero, zero_add, show (3:ℤ).natAbs = 3 from rfl, mu,
      if_neg (by omega), abs_mul]
    have c3 := P.coef_three hb hg (by rw [h0, map_zero])
    have m3 := mixed_third_le ev j4 hr
    have p3 := abs_Phi_three_le (by omega : j ≠ 0) hr
    have p3' : 0 < |Phi (2 * p + 3) 3| := by
      have q0 : 0 < 2 * p + 3 := by linarith [H.hq]
      rw [Phi_three (by linarith [H.hq]), abs_pos]
      have : 0 < 64 * (2 * p + 3) / ((2 * p + 3 + 1) * (2 * p + 3 + 3)) := by positivity
      rw [neg_div]; linarith
    have r1 : t * (mixed (2 * p + 3) (j + 3) (-3) / (2 * (j:ℝ) ^ 4) * π) ≤ -(t * π / (j:ℝ) ^ 2) := by
      calc _ ≤ t * (-(2 * (j:ℝ) ^ 2) / (2 * (j:ℝ) ^ 4) * π) := by gcongr
        _ = _ := by field_simp
    have r2 : 2 * π / (j:ℝ) ^ 2 * (ampT * j * t ^ 2) ≤ t * π / (j:ℝ) ^ 2 / 2 := by
      calc _ = t * π / (j:ℝ) ^ 2 / 2 * (4 * ampT * (j * t)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
    have r3 : t * π / (j:ℝ) ^ 2 / 2 ≤ |CF 3 0 g| := by
      have := (abs_le.1 c3).1
      exact le_trans (by linarith) (le_abs_self _)
    have r4 : (j:ℝ) ^ 4 / 64 ≤ |(j:ℝ) ^ 2 / Phi (2 * p + 3) 3| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (j:ℝ) ^ 2), le_div_iff₀ p3']
      calc _ ≤ (j:ℝ) ^ 4 / 64 * (64 / (j:ℝ) ^ 2) := by gcongr
        _ = _ := by field_simp
    calc _ = (j:ℝ) ^ 4 / 64 * (t * π / (j:ℝ) ^ 2 / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have main : π ≤ |∫ θ in (0:ℝ)..2 * π, cos ((j:ℤ) * θ + 0) * (H.wJ g).f0 θ| := by
    rw [iw, if_pos rfl, if_neg (by omega), mu, if_pos (by right; simp)]
    simp [abs_of_pos hpi]
  refine ⟨by linarith, vB j b t, H.wJ g, e, e0, sm e (abs_of_pos e0), sm (-e) (by rw [abs_neg, abs_of_pos e0]), fun θ => ?_,
    fun a => ?_, fun a => ?_, ?_, fun x => ?_, fun x => ?_⟩
  · have h1 : Tq p j e (vB j b t) (H.wJ g) θ = 0 := by
      rw [← TY_half R, h0]; rfl
    rw [Tq, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, FN, FN] at h1
    refine mul_left_cancel₀ (div_ne_zero ?_ (Zk_pos R.r2).ne') h1
    linarith [R.r2]
  · have e : ∀ θ, cos (θ + a) * (vB j b t).f0 θ = b * (cos ((1:ℤ) * θ + a) * cos (((2 * j : ℤ):ℝ) * θ + 0)) +
        t * (cos ((1:ℤ) * θ + a) * cos (((j + 3 : ℤ):ℝ) * θ + 0)) := fun θ => by
      simp [vB, cosJ]; ring
    simp only [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_cos_cos_phase, int_cos_cos_phase, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    ring
  · have := iw 1 a
    rw [if_neg (by omega), if_neg (by omega), mu, if_pos (by left; rfl)] at this
    simpa using this
  · by_contra hc
    push Not at hc
    have l1 := low 3 _ fun x => (hc x).le
    have l2 := low j _ fun x => (hc x).le
    have : 0 ≤ (j:ℝ) ^ 2 * t := by positivity
    have s1 := third.trans l1
    have s2 := main.trans l2
    have : π * (j ^ 2 * t) / 128 + π ≤ 2 * (2 * π * ((1 + j ^ 2 * t) / 512)) := by linarith
    linarith [mul_nonneg hpi.le (by positivity : 0 ≤ (j:ℝ) ^ 2 * t)]
  · exact (mul_le_mul_of_nonneg_left (hw.b0 x) e0.le).trans e3
  · have := (P.y_MB hg).g0 x
    have e : (H.wJ g).G x - 2 * cos (j * x) = (H.LamJ g).G x := by
      have c : cos (j * (x + π)) = cos (j * x) := by
        obtain ⟨m, rfl⟩ := ev
        rw [show ((m + m : ℕ):ℝ) * (x + π) = ((m + m : ℕ):ℝ) * x + m * (2 * π) by push_cast; ring,
          cos_add_nat_mul_two_pi]
      rw [G, G, wf, wf, c]; ring
    rw [e]; exact this.trans (le_of_eq (by ring))

/-- **Amplification at equal chord measures.** For the even resonant roots of degree `j ≥ 4` and any
finite set of directions with resonance at most `ρ`, there are, for `j³ δ ≤ κ ρ`, pairs of bodies with
`Δ ≤ δ`, with the same unnormalised chord measure, arbitrarily close to each other, for which the
difference of the support functions is at least `c (1 + j⁴ δ) / ρ` times the difference of the
prescribed widths. -/
theorem supp_amplification_four : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ),
    Even j → 4 ≤ j → ∀ q, IsResonant j q → ∀ ρ, 0 < ρ → ρ ≤ 1 → resonance θ j ≤ ρ →
    ∀ δ, 0 < δ → δ ≤ κ * ρ / (j:ℝ) ^ 3 → ∀ ε > 0,
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        (∀ x, |supp K x - supp L x| ≤ ε) ∧
        ∃ x, 0 < |supp K x - supp L x| ∧
          ∀ i, (1 + (j:ℝ) ^ 4 * δ) * |width K (θ i) - width L (θ i)| ≤ C * ρ * |supp K x - supp L x| := by
  obtain ⟨κ, κ0, C, C0, X⟩ := exists_third
  refine ⟨min (64 * κ) (64 / C), by positivity, 2 ^ 15 * 9, by norm_num,
    fun {k} _ φ j ev j4 q hr ρ ρ0 ρ1 hρ δ δ0 hδ ε ε0 => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 3 := ⟨(q - 3) / 2, by ring⟩
  have R := Reg.of ev j4 hr
  have hp := R.r2
  have hj := R.j0
  have j1 := R.j1
  set t := (j:ℝ) ^ 2 * δ / 64 with ht
  have t0 : 0 < t := by positivity
  have hd : δ * (j:ℝ) ^ 3 ≤ min (64 * κ) (64 / C) * ρ := (le_div_iff₀ (by positivity)).mp hδ
  have jt : (j:ℝ) * t = δ * (j:ℝ) ^ 3 / 64 := by rw [ht]; ring
  have d1 : (j:ℝ) * t ≤ κ := by
    have : min (64 * κ) (64 / C) * ρ ≤ 64 * κ * 1 := by gcongr; exact min_le_left _ _
    linarith
  have d2 : C * (j * t) ≤ ρ := by
    have : min (64 * κ) (64 / C) * ρ ≤ 64 / C * ρ := by gcongr; exact min_le_right _ _
    calc _ ≤ C * (64 / C * ρ / 64) := by
          rw [jt]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hd.trans this) (by norm_num)) C0.le
      _ = _ := by field_simp
  obtain ⟨t1, v, w, e, e0, s1, s2, hF, iv, iw, ⟨x₀, hx₀⟩, he, hG⟩ := X j p ev j4 hr t t0 d1 ε ε0
  set β : ℝ := -φ 0 + π / (2 * j) with hβ
  have t2 : 16 * t / (j:ℝ) ^ 2 = δ / 4 := by rw [ht]; field_simp; ring
  -- the bodies
  let J : ℝ → Jet := fun x => (pert j (v.lin x w)).rt β
  have J0 : ∀ x θ, (J x).f0 θ = 1 + (v.lin x w).f0 (θ + β) / j ^ 2 := fun x θ => pert_f0 (θ + β)
  have Jr : ∀ x θ, (J x).rho θ = 1 + (v.lin x w).rho (θ + β) / j ^ 2 := fun x θ => pert_rho (θ + β)
  have j2 : (1:ℝ) ≤ (j:ℝ) ^ 2 := one_le_pow₀ j1
  have small : ∀ x, SJ (j:ℝ) (16 * t) (v.lin x w) → ∀ θ, |(v.lin x w).f0 θ / (j:ℝ) ^ 2| ≤ δ / 4 ∧
      |(v.lin x w).rho θ / (j:ℝ) ^ 2| ≤ 2 / 3 := fun x hx θ => by
    rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < (j:ℝ) ^ 2)]
    refine ⟨?_, ?_⟩
    · rw [← t2]; gcongr; exact hx.b0 θ
    · rw [div_le_iff₀ (by positivity)]
      calc _ ≤ 16 * t + (j:ℝ) ^ 2 * (16 * t) := (abs_add_le _ _).trans (add_le_add (hx.b0 θ) (hx.b2 θ))
        _ ≤ (j:ℝ) ^ 2 * (16 * t) + (j:ℝ) ^ 2 * (16 * t) := add_le_add (le_mul_of_one_le_left (by positivity) j2) le_rfl
        _ = 32 * t * (j:ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
  have δ1 : δ / 4 ≤ 1 / 3 := by
    rw [← t2]
    exact (div_le_self (by positivity) j2).trans (by linarith)
  have Sm : ∀ x, SJ (j:ℝ) (16 * t) (v.lin x w) → IsSmoothSupp (J x).f0 (J x).f1 (J x).f2 := fun x hx => Jet.isSmoothSupp (h := J x)
    (fun θ => by rw [J0]; linarith [(abs_le.1 (small x hx (θ + β)).1).1])
    (fun θ => by rw [Jr]; linarith [(abs_le.1 (small x hx (θ + β)).2).1])
  have Ad : ∀ x, SJ (j:ℝ) (16 * t) (v.lin x w) → Admissible δ (wulff (J x).f0) := fun x hx => by
    have ce : ∀ a, ∫ θ in (0:ℝ)..2 * π, cos (θ + a) * (J x).f0 θ = 0 := fun a => by
      rw [int_rt]
      have cv := v.c0
      have cw := w.c0
      have : ∀ θ, cos (θ + (a - β)) * (pert j (v.lin x w)).f0 θ = cos (θ + (a - β)) +
          (1 / (j:ℝ) ^ 2 * (cos (θ + (a - β)) * v.f0 θ) + x / (j:ℝ) ^ 2 * (cos (θ + (a - β)) * w.f0 θ)) := fun θ => by
        rw [pert_f0, lin_f0]; ring
      simp only [this]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, iv, iw, intervalIntegral.integral_comp_add_right (fun x => cos x), integral_cos,
        show 2 * π + (a - β) = 0 + (a - β) + 2 * π by ring, sin_add_two_pi]
      ring
    refine ⟨(Sm x hx).isBody_wulff, ⟨?_, ?_⟩, (deviation_wulff_le (Sm x hx) (a := δ / 4) (by positivity) (by linarith)
      fun θ => ?_).trans (by linarith)⟩
    · simp only [(Sm x hx).supp_wulff]
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans (ce 0)
      beta_reduce; rw [add_zero, mul_comm]
    · simp only [(Sm x hx).supp_wulff]
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans (ce (-(π / 2)))
      beta_reduce; rw [← sub_eq_add_neg, cos_sub_pi_div_two, mul_comm]
    · rw [J0, add_sub_cancel_left]; exact (small x hx (θ + β)).1
  have S1 := Sm e s1
  have S2 := Sm (-e) s2
  have df : ∀ x, supp (wulff (J e).f0) x - supp (wulff (J (-e)).f0) x = 2 * e / (j:ℝ) ^ 2 * w.f0 (x + β) := fun x => by
    rw [S1.supp_wulff, S2.supp_wulff, J0, J0, lin_f0, lin_f0]; ring
  have j22 : 2 / (j:ℝ) ^ 2 ≤ 1 := by
    have : (4:ℝ) ≤ j := by exact_mod_cast j4
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨_, _, Ad e s1, Ad (-e) s2, fun η hη => ?_, fun x => ?_, x₀ - β, ?_, fun i => ?_⟩
  · rw [S1.chordMeasure_eq _ hη, S2.chordMeasure_eq _ hη]
    simp only [Jet.density_eq S1 hp rfl, Jet.density_eq S2 hp rfl]
    have : ∀ θ, F p (J e) θ = F p (J (-e)) θ := fun θ => (F_rt _ _ _ _).trans ((hF _).trans (F_rt _ _ _ _).symm)
    simp only [this]
  · rw [df, abs_mul, abs_of_pos (by positivity)]
    calc _ = 2 / (j:ℝ) ^ 2 * (e * |w.f0 (x + β)|) := by ring
      _ ≤ 1 * ε := by gcongr; exact he _
      _ = ε := one_mul _
  · rw [df, sub_add_cancel]
    refine abs_pos.2 (mul_ne_zero (by positivity) (abs_pos.1 (lt_of_lt_of_le (by positivity) hx₀)))
  · have c1 : |cos (j * (φ i + β))| ≤ 4 * ρ := by
      have : j * (φ i + β) = π * (j * ((φ i - φ 0) / π)) + π / 2 := by
        have := pi_pos.ne'; rw [hβ]; field_simp; ring
      rw [this, cos_add_pi_div_two, abs_neg]
      exact (abs_sin_int_pi_le _).trans (by linarith [distInt_le_resonance φ j i])
    have c2 : |w.G (φ i + β)| ≤ 9 * ρ := by
      have h1 := abs_le.1 ((hG (φ i + β)).trans d2)
      have h2 := abs_le.1 c1
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have wd : width (wulff (J e).f0) (φ i) - width (wulff (J (-e)).f0) (φ i) = 2 * e / (j:ℝ) ^ 2 * w.G (φ i + β) := by
      have a := df (φ i)
      have b := df (φ i + π)
      rw [show φ i + π + β = φ i + β + π by ring] at b
      unfold width; rw [G]; linarith
    have c3 : 1 + (j:ℝ) ^ 4 * δ ≤ 2 ^ 15 * |w.f0 x₀| := by
      have : (j:ℝ) ^ 2 * t = (j:ℝ) ^ 4 * δ / 64 := by rw [ht]; ring
      rw [this] at hx₀
      have : 0 ≤ (j:ℝ) ^ 4 * δ := by positivity
      linarith
    rw [wd, df, sub_add_cancel, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * e / (j:ℝ) ^ 2)]
    calc _ ≤ 2 ^ 15 * |w.f0 x₀| * (2 * e / (j:ℝ) ^ 2 * (9 * ρ)) := by gcongr
      _ = _ := by ring

/-- **Amplification at equal chord measures**, for all even degrees `j ≥ 2`. For
`j³ δ ≤ κ ρ` the factor `(1 + j⁴ δ) / ρ` which multiplies the error of the widths in the bound for the support
function is necessary up to a constant, even if the chord measures agree exactly. -/
theorem supp_amplification : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ),
    Even j → 2 ≤ j → ∀ q, IsResonant j q → ∀ ρ, 0 < ρ → ρ ≤ 1 → resonance θ j ≤ ρ →
    ∀ δ, 0 < δ → δ ≤ κ * ρ / (j:ℝ) ^ 3 →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧
        ∃ x, 0 < |supp K x - supp L x| ∧
          ∀ i, (1 + (j:ℝ) ^ 4 * δ) * |width K (θ i) - width L (θ i)| ≤ C * ρ * |supp K x - supp L x| := by
  obtain ⟨κ, κ0, C, C0, X⟩ := supp_amplification_four
  obtain ⟨a, a0, c', -, Y⟩ := width_amplification
  refine ⟨min κ a, by positivity, C + (1 + 16 * a) * 18, by positivity,
    fun {k} _ θ j ev j2 q hr ρ ρ0 ρ1 hρ δ δ0 hδ => ?_⟩
  have hj : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have k1 : δ ≤ κ * ρ / (j:ℝ) ^ 3 := hδ.trans (by gcongr; exact min_le_left _ _)
  have k2 : δ ≤ a * ρ / (j:ℝ) ^ 3 := hδ.trans (by gcongr; exact min_le_right _ _)
  by_cases h4 : 4 ≤ j
  · obtain ⟨K, L, hK, hL, hS, -, x, hx, H⟩ := X θ j ev h4 q hr ρ ρ0 ρ1 hρ δ δ0 k1 1 one_pos
    refine ⟨K, L, hK, hL, hS, x, hx, fun i => (H i).trans ?_⟩
    gcongr
    linarith [mul_pos (by linarith : 0 < 1 + 16 * a) (by norm_num : (0:ℝ) < 18)]
  · obtain rfl : j = 2 := by
      obtain ⟨m, rfl⟩ := ev; omega
    obtain ⟨K, L, hK, hL, hS, -, x, hx, H⟩ := Y θ 2 ev le_rfl q hr ρ ρ0 ρ1 hρ δ δ0 k2
    have tw : ∃ y, |width K x - width L x| ≤ 2 * |supp K y - supp L y| := by
      have : |width K x - width L x| ≤ |supp K x - supp L x| + |supp K (x + π) - supp L (x + π)| := by
        unfold width
        rw [show supp K x + supp K (x + π) - (supp L x + supp L (x + π)) =
          (supp K x - supp L x) + (supp K (x + π) - supp L (x + π)) by ring]
        exact abs_add_le _ _
      rcases le_total |supp K x - supp L x| |supp K (x + π) - supp L (x + π)| with h | h
      · exact ⟨x + π, by linarith⟩
      · exact ⟨x, by linarith⟩
    obtain ⟨y, hy⟩ := tw
    refine ⟨K, L, hK, hL, hS, y, by linarith, fun i => ?_⟩
    have d1 : ((2:ℕ):ℝ) ^ 4 * δ ≤ 16 * a := by
      have : a * ρ / ((2:ℕ):ℝ) ^ 3 ≤ a := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith
      push_cast at this ⊢
      push_cast at k2
      linarith
    calc _ ≤ (1 + 16 * a) * (9 * ρ * (2 * |supp K y - supp L y|)) := by
          refine mul_le_mul (by linarith) ((H i).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = (1 + 16 * a) * 18 * ρ * |supp K y - supp L y| := by ring
      _ ≤ _ := by gcongr; linarith

end FixedWidths
