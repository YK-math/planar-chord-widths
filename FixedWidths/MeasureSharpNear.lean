module

public import FixedWidths.MeasureSharp
public import FixedWidths.Nearest

@[expose] public section

/-! # Amplification of errors in the measure at every exponent

The factor `1 / (r_j + |Φ_j(q)| / j)` in the error estimates is necessary at every exponent `q ≥ 7`,
even when all prescribed widths agree. -/

open Real Set MeasureTheory
open scoped NNReal

namespace FixedWidths
open Jet

lemma Phi_shift_abs' {q : ℝ} (hq : 7 ≤ q) (j m : ℕ) :
    |Phi q (j + 2 * m)| ≤ |Phi q j| + 8 * m * ((j:ℝ) + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Phi_step_abs hq (j + 2 * m)
    rw [show j + 2 * m + 2 = j + 2 * (m + 1) by ring] at h1
    have h2 := abs_sub_abs_le_abs_sub (Phi q (j + 2 * (m + 1))) (Phi q (j + 2 * m))
    rw [abs_sub_comm] at h2
    push_cast at h1 ⊢
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- **Amplification of errors in the measure, at every exponent `q ≥ 7`.** The constant `c` depends
only on the directions. The observation has the strength `r_j + |Φ_j(q)| / j`. -/
theorem measure_amplification_all {k : ℕ} [NeZero k] {φ : Fin k → ℝ} (hφ : DistinctDirections φ) :
    ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, Nearest j q → ∀ ρ, 0 < ρ →
      resonance φ j + |Phi q j| / j ≤ ρ →
      ∀ δ, 0 < δ → ∃ K L μ ν, ∃ ε > 0, Admissible δ K ∧ Admissible δ L ∧
        IsChordMeas q K μ ∧ IsChordMeas q L ν ∧ BLClose μ ν (ε * chordMeasure q K Set.univ) ∧
        (∀ i, width K (φ i) = width L (φ i)) ∧
        ∃ x, c * (width K (φ 0) * ε) / ρ ≤ |width K x - width L x| := by
  obtain ⟨C, C0, hC⟩ := exists_wave_correction hφ
  have k0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set CE : ℝ := k * (140 * k * (C * 4)) + 10 with hCE
  have CE0 : 0 < CE := by positivity
  refine ⟨1 / (2 * CE), by positivity, fun j hj hj2 q hr ρ ρ0 hρ δ d0 => ?_⟩
  have q7 := hr.seven
  have hp : 2 ≤ (q - 3) / 2 := by linarith
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hρ1 : resonance φ j ≤ ρ := by linarith [show 0 ≤ |Phi q j| / j by positivity]
  have hρ2 : |Phi q j| / j ≤ ρ := by linarith [resonance_nonneg φ j]
  set x₀ : ℝ := φ 0 + π / (2 * j) with hx₀
  have hcos : ∀ i, |cos (j * (φ i - x₀))| ≤ 4 * ρ := fun i => by
    have : j * (φ i - x₀) = π * (j * ((φ i - φ 0) / π)) - π / 2 := by
      have := pi_pos.ne'; rw [hx₀]; field_simp; ring
    rw [this, cos_sub_pi_div_two]
    exact (abs_sin_int_pi_le _).trans (by linarith [distInt_le_resonance φ j i])
  obtain ⟨c, a, hc, hz⟩ := hC j x₀ (4 * ρ) (by omega) hcos
  -- the perturbation
  obtain ⟨u, hu, hD⟩ := exists_cos_sum hp (Finset.univ : Finset (Option (Fin k))) (fun o => o.elim 1 c) (fun o => o.elim x₀ a)
    (fun o => o.elim j fun r => j + 2 * ((r:ℕ) + 1))
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul, mul_one] at hu hD
  rw [show 2 * ((q - 3) / 2) + 2 = q - 1 by ring, show 2 * ((q - 3) / 2) + 3 = q by ring] at hD
  have upi : ∀ θ, u.f0 (θ + π) = u.f0 θ := fun θ => by
    have ev : ∀ (l : ℕ) (b : ℝ), Even l → cos (l * (θ + π - b)) = cos (l * (θ - b)) := fun l b hl => by
      obtain ⟨m, rfl⟩ := hl
      rw [show ((m + m : ℕ):ℝ) * (θ + π - b) = ((m + m : ℕ):ℝ) * (θ - b) + m * (2 * π) by push_cast; ring,
        cos_add_nat_mul_two_pi]
    rw [hu, hu, ev j _ hj]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [ev _ _ (hj.add (even_two_mul _))]
  have cu := u.c0
  obtain ⟨t, t0, K, L, μ, ν, hK, hL, sK, sL, hμ, hν, hB⟩ := exists_disc_pair_bl q7 u
    (int_antiper (by fun_prop) fun θ => by rw [upi, cos_add_pi]; ring)
    (int_antiper (by fun_prop) fun θ => by rw [upi, sin_add_pi]; ring)
    (G := fun θ => Phi q j * cos (j * (θ - x₀)) + ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r)))
    (by fun_prop) hD (E := CE * ρ) (by positivity) (fun ψ A b hA hb => by
      have cψ := hb.continuous
      have cd : Continuous dir := by unfold dir; fun_prop
      have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
      have b0 : (0:ℝ) ≤ b := b.2
      have e : ∀ θ, ψ (dir θ) * (Phi q j * cos (j * (θ - x₀)) + ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r))) =
          Phi q j * (ψ (dir θ) * cos (j * (θ - x₀))) + ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * (ψ (dir θ) * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r))) := fun θ => by
        rw [mul_add, Finset.mul_sum]; congr 1; · ring
        exact Finset.sum_congr rfl fun r _ => by ring
      simp only [e]
      have first : |Phi q j * ∫ θ in (0:ℝ)..2 * π, ψ (dir θ) * cos (j * (θ - x₀))| ≤ 10 * ρ * b := by
        rw [abs_mul]
        calc _ ≤ |Phi q j| * (10 * b / j) := by gcongr; exact cos_test_le hb (l := j) (by omega) x₀
          _ = 10 * (|Phi q j| / j) * b := by ring
          _ ≤ _ := by gcongr
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ 10 * ρ * b + ∑ r : Fin k, 140 * k * (C * 4) * ρ * b := by
            refine add_le_add first ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [intervalIntegral.integral_const_mul, abs_mul, abs_mul]
            have l0 : (0:ℝ) < ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) := by positivity
            have h1 := Phi_shift_abs' q7 j ((r:ℕ) + 1)
            have h2 := cos_test_le hb (l := j + 2 * ((r:ℕ) + 1)) (by omega) (a r)
            have h3 : (((r:ℕ) + 1 : ℕ):ℝ) ≤ k := by exact_mod_cast r.2
            have h4 : |Phi q (j + 2 * ((r:ℕ) + 1))| ≤ 14 * k * ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) := by
              refine h1.trans ?_
              rw [show ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) = (j:ℝ) + 2 * (((r:ℕ) + 1 : ℕ):ℝ) by push_cast; ring]
              have k1 : (1:ℝ) ≤ k := by exact_mod_cast NeZero.one_le
              have m0 : (0:ℝ) ≤ (((r:ℕ) + 1 : ℕ):ℝ) := by positivity
              have h5 := hr.small
              have h6 := mul_le_mul_of_nonneg_right k1 (by linarith : (0:ℝ) ≤ (j:ℝ) + 2 * (((r:ℕ) + 1 : ℕ):ℝ))
              have h7 := mul_le_mul_of_nonneg_right h3 (by linarith : (0:ℝ) ≤ (j:ℝ) + 2 * (((r:ℕ) + 1 : ℕ):ℝ))
              linarith
            calc _ ≤ 14 * k * ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) * (C * (4 * ρ)) * (10 * b / ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ)) := by
                  gcongr; exact hc r
              _ = _ := by field_simp; ring
        _ = CE * ρ * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCE]; ring
        _ ≤ _ := by gcongr; linarith) d0
  have wd : ∀ x, width K x - width L x = 4 * t * u.f0 x := fun x => by
    unfold width; rw [sK, sK, sL, sL, upi]; ring
  refine ⟨K, L, μ, ν, t * (CE * ρ), by positivity, hK, hL, hμ, hν, hB, fun i => ?_, ?_⟩
  · have := wd (φ i)
    rw [hu, hz, mul_zero] at this
    exact sub_eq_zero.1 this
  -- the size of the wave
  obtain ⟨x, hx⟩ : ∃ x, 1 / 4 ≤ |u.f0 x| := by
    by_contra hcon
    push Not at hcon
    have h1 : ∫ θ in (0:ℝ)..2 * π, u.f0 θ * cos (j * (θ - x₀)) = π := by
      have e : ∀ θ, u.f0 θ * cos (j * (θ - x₀)) = cos (j * (θ - x₀)) * cos (j * (θ - x₀)) +
          ∑ r : Fin k, c r * (cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r)) * cos (j * (θ - x₀))) := fun θ => by
        rw [hu, add_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun r _ => by ring
      simp only [e]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), int_cos_self (by omega),
        intervalIntegral.integral_finsetSum fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _,
        Finset.sum_eq_zero fun r _ => by
          rw [intervalIntegral.integral_const_mul, int_cos_phase_cos (by omega) (by omega), mul_zero], add_zero]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 1 / 4)
      (f := fun θ => u.f0 θ * cos (j * (θ - x₀))) fun θ _ => by
        rw [norm_mul, norm_eq_abs, norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hcon θ).le
    rw [h1, sub_zero, abs_of_pos two_pi_pos, norm_eq_abs, abs_of_pos pi_pos] at h2
    linarith [pi_pos]
  have w0 : width K (φ 0) = 2 := by
    unfold width; rw [sK, sK, upi, hu, hz]; ring
  refine ⟨x, ?_⟩
  rw [w0, wd, abs_mul, abs_of_pos (by positivity : 0 < 4 * t)]
  calc 1 / (2 * CE) * (2 * (t * (CE * ρ))) / ρ = 4 * t * (1 / 4) := by field_simp
    _ ≤ _ := by gcongr

end FixedWidths
