module

public import FixedWidths.BLSharp

@[expose] public section

/-! # Amplification of errors in the measure

For distinct directions and an even root of degree `j` there are pairs near the disc whose widths in
the given directions agree, whose chord measures differ by `ε` in the bounded-Lipschitz norm, and
whose widths in some direction differ by at least `c ε / r_j`. -/

open Real Set MeasureTheory
open scoped NNReal

namespace FixedWidths
open Jet

lemma Phi_shift_abs {q : ℝ} (hq : 7 ≤ q) {j : ℕ} (h0 : Phi q j = 0) (m : ℕ) :
    |Phi q (j + 2 * m)| ≤ 8 * m * ((j:ℝ) + 2 * m) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have h1 := Phi_step_abs hq (j + 2 * m)
    rw [show j + 2 * m + 2 = j + 2 * (m + 1) by ring] at h1
    have h2 := abs_sub_abs_le_abs_sub (Phi q (j + 2 * (m + 1))) (Phi q (j + 2 * m))
    rw [abs_sub_comm] at h2
    push_cast at h1 ⊢
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma int_cos_phase {n : ℕ} (hn : 1 ≤ n) (c : ℝ) : ∫ θ in (0:ℝ)..2 * π, cos (n * θ + c) = 0 := by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_add (fun x => cos x) n0 c, integral_cos]
  rw [show (n:ℝ) * (2 * π) + c = c + n * (2 * π) by ring, sin_add_nat_mul_two_pi]
  simp

lemma int_cos_phase_cos {l j : ℕ} (hj : 1 ≤ j) (hl : j < l) (a b : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, cos (l * (θ - a)) * cos (j * (θ - b)) = 0 := by
  have e : ∀ θ : ℝ, cos (l * (θ - a)) * cos (j * (θ - b)) =
      1 / 2 * cos (((l - j : ℕ):ℝ) * θ + (j * b - l * a)) + 1 / 2 * cos (((l + j : ℕ):ℝ) * θ + -(j * b + l * a)) := fun θ => by
    rw [show ((l - j : ℕ):ℝ) * θ + (j * b - l * a) = l * (θ - a) - j * (θ - b) by
        rw [Nat.cast_sub hl.le]; ring,
      show ((l + j : ℕ):ℝ) * θ + -(j * b + l * a) = l * (θ - a) + j * (θ - b) by push_cast; ring, cos_sub, cos_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_phase (by omega), int_cos_phase (by omega)]
  ring

lemma int_cos_self {j : ℕ} (hj : 1 ≤ j) (b : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, cos (j * (θ - b)) * cos (j * (θ - b)) = π := by
  have e : ∀ θ : ℝ, cos (j * (θ - b)) * cos (j * (θ - b)) =
      1 / 2 + 1 / 2 * cos (((2 * j : ℕ):ℝ) * θ + -(2 * j * b)) := fun θ => by
    rw [show ((2 * j : ℕ):ℝ) * θ + -(2 * j * b) = 2 * (j * (θ - b)) by push_cast; ring, cos_two_mul]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    int_cos_phase (by omega)]
  simp; ring

/-- A correction by the frequencies `j + 2 m`, `1 ≤ m ≤ k`, which cancels the wave of degree `j` at
the given directions. -/
lemma exists_wave_correction {k : ℕ} [NeZero k] {φ : Fin k → ℝ} (hφ : DistinctDirections φ) :
    ∃ C > 0, ∀ (j : ℕ) (x₀ ρ : ℝ), 1 ≤ j → (∀ i, |cos (j * (φ i - x₀))| ≤ ρ) →
      ∃ c a : Fin k → ℝ, (∀ r, |c r| ≤ C * ρ) ∧ ∀ i,
        cos (j * (φ i - x₀)) + ∑ r : Fin k, c r * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (φ i - a r)) = 0 := by
  obtain ⟨L, hL⟩ := exists_complex_solution hφ
  refine ⟨2 * ‖L‖ + 1, by positivity, fun j x₀ ρ hj hρ => ?_⟩
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ 0)
  set α : Fin k → ℝ := fun i => j * (φ i - x₀) with hα
  set y₁ : Fin k → ℝ := fun i => -(cos (α i) * cos (α i)) with hy₁
  set y₂ : Fin k → ℝ := fun i => cos (α i) * sin (α i) with hy₂
  set w : Fin k → ℂ := fun r => L y₁ r + Complex.I * L y₂ r with hw
  have n1 : ‖y₁‖ ≤ ρ := (pi_norm_le_iff_of_nonneg ρ0).2 fun i => by
    rw [norm_eq_abs, hy₁, abs_neg, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hρ i)
  have n2 : ‖y₂‖ ≤ ρ := (pi_norm_le_iff_of_nonneg ρ0).2 fun i => by
    rw [norm_eq_abs, hy₂, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hρ i)
  have nw : ∀ r, ‖w r‖ ≤ (2 * ‖L‖ + 1) * ρ := fun r => by
    have h1 := (norm_le_pi_norm (L y₁) r).trans (L.le_opNorm_of_le n1)
    have h2 := (norm_le_pi_norm (L y₂) r).trans (L.le_opNorm_of_le n2)
    calc _ ≤ ‖L y₁ r‖ + ‖Complex.I * L y₂ r‖ := norm_add_le _ _
      _ ≤ ‖L‖ * ρ + ‖L‖ * ρ := by rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add h1 h2
      _ ≤ _ := by linarith
  refine ⟨fun r => ‖w r‖, fun r => (j * x₀ - (w r).arg) / (j + 2 * ((r:ℕ) + 1) : ℕ),
    fun r => by rw [abs_of_nonneg (norm_nonneg _)]; exact nw r, fun i => ?_⟩
  have term : ∀ r : Fin k, ‖w r‖ * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) *
      (φ i - (j * x₀ - (w r).arg) / (j + 2 * ((r:ℕ) + 1) : ℕ))) =
      (Complex.exp (α i * Complex.I) * (w r * node (φ i) ^ ((r:ℕ) + 1))).re := fun r => by
    have l0 : ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) ≠ 0 := by positivity
    have e1 : ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) * (φ i - (j * x₀ - (w r).arg) / (j + 2 * ((r:ℕ) + 1) : ℕ)) =
        (w r).arg + (α i + 2 * ((r:ℕ) + 1 : ℕ) * φ i) := by
      rw [mul_sub, mul_div_cancel₀ _ l0, hα]; push_cast; ring
    rw [e1]
    have e2 : Complex.exp (α i * Complex.I) * (w r * node (φ i) ^ ((r:ℕ) + 1)) =
        (‖w r‖ : ℂ) * Complex.exp (((w r).arg + (α i + 2 * ((r:ℕ) + 1 : ℕ) * φ i) : ℝ) * Complex.I) := by
      unfold node
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w r)]
      rw [← Complex.exp_natCast_mul, mul_assoc, mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [e2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [term]
  rw [← Complex.re_sum, ← Finset.mul_sum]
  have s : ∑ r : Fin k, w r * node (φ i) ^ ((r:ℕ) + 1) = y₁ i + Complex.I * y₂ i := by
    rw [← hL y₁ i, ← hL y₂ i, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [hw]; ring
  have s1 : ((y₁ i : ℂ) + Complex.I * y₂ i).re = y₁ i := by simp
  have s2 : ((y₁ i : ℂ) + Complex.I * y₂ i).im = y₂ i := by simp
  rw [s, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, s1, s2]
  change cos (α i) + (cos (α i) * -(cos (α i) * cos (α i)) - sin (α i) * (cos (α i) * sin (α i))) = 0
  linear_combination (-cos (α i)) * sin_sq_add_cos_sq (α i)

/-- **Amplification of errors in the measure.** The constant `c` depends only on the directions. -/
theorem measure_amplification {k : ℕ} [NeZero k] {φ : Fin k → ℝ} (hφ : DistinctDirections φ) :
    ∃ c > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q → ∀ ρ, 0 < ρ → resonance φ j ≤ ρ →
      ∀ δ, 0 < δ → ∃ K L μ ν, ∃ ε > 0, Admissible δ K ∧ Admissible δ L ∧
        IsChordMeas q K μ ∧ IsChordMeas q L ν ∧ BLClose μ ν (ε * chordMeasure q K univ) ∧
        (∀ i, width K (φ i) = width L (φ i)) ∧ ∃ x, c * (width K (φ 0) * ε) / ρ ≤ |width K x - width L x| := by
  obtain ⟨C, C0, hC⟩ := exists_wave_correction hφ
  have k0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set CE : ℝ := k * (80 * k * (C * 4)) with hCE
  have CE0 : 0 < CE := by positivity
  refine ⟨1 / (2 * CE), by positivity, fun j hj hj2 q hr ρ ρ0 hρ δ d0 => ?_⟩
  have q7 := seven_le_resonant hj2 hr
  have hp : 2 ≤ (q - 3) / 2 := by linarith
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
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
  simp only [hr.2, zero_mul, zero_add] at hD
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
    (G := fun θ => ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r)))
    (by fun_prop) hD (E := CE * ρ) (by positivity) (fun ψ A b hA hb => by
      have cψ := hb.continuous
      have cd : Continuous dir := by unfold dir; fun_prop
      have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
      have b0 : (0:ℝ) ≤ b := b.2
      have e : ∀ θ, ψ (dir θ) * ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r)) =
          ∑ r : Fin k, Phi q (j + 2 * ((r:ℕ) + 1)) * c r * (ψ (dir θ) * cos ((j + 2 * ((r:ℕ) + 1) : ℕ) * (θ - a r))) := fun θ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      simp only [e]
      rw [intervalIntegral.integral_finsetSum fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      calc _ ≤ ∑ r : Fin k, 80 * k * (C * 4) * ρ * b := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [intervalIntegral.integral_const_mul, abs_mul, abs_mul]
            have l0 : (0:ℝ) < ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) := by positivity
            have h1 := Phi_shift_abs q7 hr.2 ((r:ℕ) + 1)
            have h2 := cos_test_le hb (l := j + 2 * ((r:ℕ) + 1)) (by omega) (a r)
            have h3 : (((r:ℕ) + 1 : ℕ):ℝ) ≤ k := by exact_mod_cast r.2
            have h4 : |Phi q (j + 2 * ((r:ℕ) + 1))| ≤ 8 * k * ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) := by
              refine h1.trans ?_
              rw [show ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) = (j:ℝ) + 2 * (((r:ℕ) + 1 : ℕ):ℝ) by push_cast; ring]
              gcongr
            calc _ ≤ 8 * k * ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ) * (C * (4 * ρ)) * (10 * b / ((j + 2 * ((r:ℕ) + 1) : ℕ):ℝ)) := by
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
