module

public import FixedWidths.NoiseRobust
public import FixedWidths.BLNormal

@[expose] public section

/-! # Missing and false readings together with normalised errors

The version of `NoiseRobust` for the bounded-Lipschitz distance of the chord measures normalised to
probability measures, and for the widths after division by the chord radii. -/

open Real Set Finset MeasureTheory

namespace FixedWidths

variable {k : ℕ}

lemma robust_const₁ {C c P x : ℝ} (hC : 0 < C) (hc : 0 < c) (hP : 0 < P) (hx : 0 ≤ x) :
    C * x / (c * P⁻¹) ≤ C * (1 + 1 / c) * P * x := by
  calc _ = C * (1 / c) * P * x := by field_simp
    _ ≤ _ := by gcongr; linarith

lemma robust_const₂ {C c P J M x ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hP : 0 < P) (hPJ : P ≤ J)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    C * (M * (x / (c * P⁻¹)) + (J + 1 / (c * P⁻¹)) * ε) ≤
      C * (1 + 1 / c) * (M * P * x + J * ε) := by
  have h1 : M * (x / (c * P⁻¹)) = 1 / c * (M * P * x) := by field_simp
  have h2 : (J + 1 / (c * P⁻¹)) * ε = J * ε + 1 / c * (P * ε) := by field_simp
  rw [h1, h2, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h3 : 1 / c * (P * ε) ≤ 1 / c * (J * ε) := by gcongr
  have h4 : 0 ≤ M * P * x := by positivity
  linarith

lemma rpow_inv_le_sq {j h : ℕ} (hj : 2 ≤ j) (hh : 2 ≤ h) :
    (j:ℝ) ^ (1 / ((h:ℝ) - 1)) ≤ (j:ℝ) ^ 2 := by
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have h1 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le j1 ?_
  rw [div_le_iff₀ (by linarith)]
  push_cast; linarith

/-- **Missing and false readings with normalised errors.** -/
theorem exists_normal_robust : ∃ κ > 0, ∃ C > 0, ∀ (k a b h : ℕ) [NeZero h], k - a - 2 * b = h →
    ∀ (θ : Fin k → ℝ) (j : ℕ) (q δ w ε ρ : ℝ) (K L : Set Plane) (μ ν : Measure Plane),
      Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * ρ →
      (∀ e : Fin h ↪o Fin k, ρ ≤ resonance (θ ∘ e) j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      CommonRecordTol (fun i => width K (θ i) / chordRadius q K)
        (fun i => width L (θ i) / chordRadius q L) w a b → ∀ φ,
        |width K φ / chordRadius q K - width L φ / chordRadius q L| ≤ C * (2 * w + ε) / ρ ∧
        |supp K φ / chordRadius q K - supp L φ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (2 * w / ρ) + ((j:ℝ) ^ 2 + 1 / ρ) * ε) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_error
  refine ⟨κ, k0, C, C0, fun k a b h _ hh θ j q δ w ε ρ K L μ ν hj hj2 hr d0 hd hρ hK hL hμ hν hε hs hw φ => ?_⟩
  obtain ⟨S, hS, h1⟩ := hw.exists_good
  obtain ⟨e, he⟩ := exists_orderEmb S (hS.trans hh)
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have r0 : 0 < ρ := by
    have h2 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    exact pos_of_mul_pos_right (h2.trans_le hd) k0.le
  have h3 := hρ e
  have h4 : ∀ i, |width K ((θ ∘ e) i) / chordRadius q K - width L ((θ ∘ e) i) / chordRadius q L| ≤ 2 * w :=
    fun i => h1 _ ((he _).2 ⟨i, rfl⟩)
  have hw0 : 0 ≤ 2 * w := (abs_nonneg _).trans (h4 0)
  have h8 : 0 ≤ 2 * w + ε := add_nonneg hw0 hε
  have h9 : 0 ≤ C * (2 * w + ε) := mul_nonneg C0.le h8
  obtain ⟨p, r⟩ := H h (θ ∘ e) j q δ (2 * w) ε K L μ ν hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hμ hν hε hs h4 φ
  exact ⟨p.trans (by gcongr), r.trans (by gcongr)⟩

/-- **One configuration for all numbers of missing and false readings, with errors.** There are
`k` distinct directions and constants `c`, `C` such that for all `a`, `b` with
`h = k - a - 2 b ≥ 2`, at every even root `q` of degree `j` and for `δ ≤ c q ^ (-γ_h)`, two bodies
whose normalised widths are compatible with the same record and whose normalised chord measures have
bounded-Lipschitz distance at most `ε` have normalised widths which differ by at most
`C j ^ (1/(h-1)) (2 w + ε)` and normalised support functions which differ by at most
`C ((1 + j⁴ δ) j ^ (1/(h-1)) (2 w) + j² ε)`. -/
theorem exists_robust_all_normal (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧
    ∃ c > 0, ∃ C > 0, ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j →
      ∀ q δ w ε : ℝ, IsResonant j q → 0 < δ → δ ≤ c * q ^ (-gammaExp (k - a - 2 * b)) →
      ∀ K L μ ν, Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      CommonRecordTol (fun i => width K (θ i) / chordRadius q K) (fun i => width L (θ i) / chordRadius q L) w a b → ∀ φ,
        |width K φ / chordRadius q K - width L φ / chordRadius q L| ≤
          C * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w + ε) ∧
        |supp K φ / chordRadius q K - supp L φ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w) + (j:ℝ) ^ 2 * ε) := by
  obtain ⟨θ, hθ, B⟩ := exists_all_badlyApproximable k
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_robust
  -- one constant for all sub-configurations
  have key : ∀ h : Fin (k + 1), ∃ c > 0, ∀ _ : NeZero (h:ℕ), 2 ≤ (h:ℕ) →
      ∀ e : Fin (h:ℕ) ↪o Fin k, ∀ j : ℕ, Even j → 2 ≤ j →
        c ≤ (j:ℝ) ^ (1 / (((h:ℕ):ℝ) - 1)) * resonance (θ ∘ e) j := by
    intro h
    by_cases h2 : 2 ≤ (h:ℕ)
    · have : NeZero (h:ℕ) := ⟨by omega⟩
      choose c hc Hc using fun e : Fin (h:ℕ) ↪o Fin k => B h h2 e e.injective
      have : Nonempty (Fin (h:ℕ) ↪o Fin k) := ⟨Fin.castLEOrderEmb (by omega)⟩
      obtain ⟨e₀, he₀⟩ := Finite.exists_min c
      exact ⟨c e₀, hc e₀, fun _ _ e j hj hj2 => (he₀ e).trans (Hc e j hj hj2)⟩
    · exact ⟨1, one_pos, fun _ h => (h2 h).elim⟩
  choose c hc Hc using key
  obtain ⟨h₀, hh₀⟩ := Finite.exists_min c
  have m0 := hc h₀
  refine ⟨θ, hθ, κ * c h₀, by positivity, C * (1 + 1 / c h₀), by positivity,
    fun a b h2 j hj hj2 q δ w ε hr d0 hd K L μ ν hK hL hμ hν hε hs hw φ => ?_⟩
  set h := k - a - 2 * b with hh
  have : NeZero h := ⟨by omega⟩
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set P := (j:ℝ) ^ (1 / ((h:ℝ) - 1)) with hP
  have P0 : 0 < P := by positivity
  have eP : (j:ℝ) ^ (-(1 / ((h:ℝ) - 1))) = P⁻¹ := rpow_neg jr.le _
  have h3 := rpow_gammaExp_le hj2 h2 hr
  rw [eP] at h3
  have h4 : ∀ e : Fin h ↪o Fin k, c h₀ * P⁻¹ ≤ resonance (θ ∘ e) j := by
    intro e
    have h5 := (hh₀ ⟨h, by omega⟩).trans (Hc ⟨h, by omega⟩ this h2 e j hj hj2)
    rw [mul_inv_le_iff₀ P0, mul_comm]
    exact h5
  have h6 : (j:ℝ) ^ 3 * δ ≤ κ * (c h₀ * P⁻¹) := by
    calc (j:ℝ) ^ 3 * δ ≤ (j:ℝ) ^ 3 * (κ * c h₀ * q ^ (-gammaExp h)) := by gcongr
      _ = κ * c h₀ * ((j:ℝ) ^ 3 * q ^ (-gammaExp h)) := by ring
      _ ≤ κ * c h₀ * P⁻¹ := by gcongr
      _ = _ := by ring
  obtain ⟨p, r⟩ := H k a b h rfl θ j q δ w ε (c h₀ * P⁻¹) K L μ ν hj hj2 hr d0 h6 h4 hK hL hμ hν hε hs hw φ
  have w0 : 0 ≤ 2 * w := by
    obtain ⟨S, hS, h1⟩ := hw.exists_good
    obtain ⟨e, he⟩ := exists_orderEmb S (hS.trans rfl)
    exact (abs_nonneg _).trans (h1 _ ((he _).2 ⟨0, rfl⟩))
  exact ⟨p.trans (robust_const₁ C0 m0 P0 (by positivity)), r.trans (robust_const₂ C0 m0 P0
    (rpow_inv_le_sq hj2 h2) (by positivity) w0 hε)⟩

/-- **Missing and false readings with normalised errors, for every exponent `q ≥ 7`.** -/
theorem exists_normal_robust_all : ∃ κ > 0, ∃ C > 0, ∀ (k a b h : ℕ) [NeZero h], k - a - 2 * b = h →
    ∀ (θ : Fin k → ℝ) (j : ℕ) (q δ w ε ρ : ℝ) (K L : Set Plane) (μ ν : Measure Plane),
      Even j → 2 ≤ j → Nearest j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ * ρ →
      (∀ e : Fin h ↪o Fin k, ρ ≤ resonance (θ ∘ e) j + |Phi q j| / j) →
      Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      CommonRecordTol (fun i => width K (θ i) / chordRadius q K)
        (fun i => width L (θ i) / chordRadius q L) w a b → ∀ φ,
        |width K φ / chordRadius q K - width L φ / chordRadius q L| ≤ C * (2 * w + ε) / ρ ∧
        |supp K φ / chordRadius q K - supp L φ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (2 * w / ρ) + ((j:ℝ) ^ 2 + 1 / ρ) * ε) := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_error_all
  refine ⟨κ, k0, C, C0, fun k a b h _ hh θ j q δ w ε ρ K L μ ν hj hj2 hr d0 hd hρ hK hL hμ hν hε hs hw φ => ?_⟩
  obtain ⟨S, hS, h1⟩ := hw.exists_good
  obtain ⟨e, he⟩ := exists_orderEmb S (hS.trans hh)
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have r0 : 0 < ρ := by
    have h2 : 0 < (j:ℝ) ^ 3 * δ := by positivity
    exact pos_of_mul_pos_right (h2.trans_le hd) k0.le
  have h3 := hρ e
  have h4 : ∀ i, |width K ((θ ∘ e) i) / chordRadius q K - width L ((θ ∘ e) i) / chordRadius q L| ≤ 2 * w :=
    fun i => h1 _ ((he _).2 ⟨i, rfl⟩)
  have hw0 : 0 ≤ 2 * w := (abs_nonneg _).trans (h4 0)
  have h8 : 0 ≤ 2 * w + ε := add_nonneg hw0 hε
  have h9 : 0 ≤ C * (2 * w + ε) := mul_nonneg C0.le h8
  obtain ⟨p, r⟩ := H h (θ ∘ e) j q δ (2 * w) ε K L μ ν hj hj2 hr d0 (hd.trans (by gcongr)) hK hL hμ hν hε hs h4 φ
  exact ⟨p.trans (by gcongr), r.trans (by gcongr)⟩

/-- **One configuration for all numbers of missing and false readings, with errors.** There are
`k` distinct directions and constants `c`, `C` such that for all `a`, `b` with
`h = k - a - 2 b ≥ 2`, for every exponent `q ≥ 7` with nearest even degree `j` and for
`δ ≤ c j ^ (-(3 + 1/(h-1)))`, two bodies
whose normalised widths are compatible with the same record and whose normalised chord measures have
bounded-Lipschitz distance at most `ε` have normalised widths which differ by at most
`C j ^ (1/(h-1)) (2 w + ε)` and normalised support functions which differ by at most
`C ((1 + j⁴ δ) j ^ (1/(h-1)) (2 w) + j² ε)`. -/
theorem exists_robust_all_exponents (k : ℕ) : ∃ θ : Fin k → ℝ, DistinctDirections θ ∧
    ∃ c > 0, ∃ C > 0, ∀ a b : ℕ, 2 ≤ k - a - 2 * b → ∀ j : ℕ, Even j → 2 ≤ j →
      ∀ q δ w ε : ℝ, Nearest j q → 0 < δ →
      δ ≤ c * ((j:ℝ) ^ 3 * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)))⁻¹ →
      ∀ K L μ ν, Admissible δ K → Admissible δ L → IsChordMeas q K μ → IsChordMeas q L ν → 0 ≤ ε →
      BLClose (probOf μ) (probOf ν) ε →
      CommonRecordTol (fun i => width K (θ i) / chordRadius q K)
        (fun i => width L (θ i) / chordRadius q L) w a b → ∀ φ,
        |width K φ / chordRadius q K - width L φ / chordRadius q L| ≤
          C * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w + ε) ∧
        |supp K φ / chordRadius q K - supp L φ / chordRadius q L| ≤
          C * ((1 + (j:ℝ) ^ 4 * δ) * (j:ℝ) ^ (1 / (((k - a - 2 * b : ℕ) : ℝ) - 1)) * (2 * w) +
            (j:ℝ) ^ 2 * ε) := by
  obtain ⟨θ, hθ, B⟩ := exists_all_badlyApproximable k
  obtain ⟨κ, k0, C, C0, H⟩ := exists_normal_robust_all
  -- one constant for all sub-configurations
  have key : ∀ h : Fin (k + 1), ∃ c > 0, ∀ _ : NeZero (h:ℕ), 2 ≤ (h:ℕ) →
      ∀ e : Fin (h:ℕ) ↪o Fin k, ∀ j : ℕ, Even j → 2 ≤ j →
        c ≤ (j:ℝ) ^ (1 / (((h:ℕ):ℝ) - 1)) * resonance (θ ∘ e) j := by
    intro h
    by_cases h2 : 2 ≤ (h:ℕ)
    · have : NeZero (h:ℕ) := ⟨by omega⟩
      choose c hc Hc using fun e : Fin (h:ℕ) ↪o Fin k => B h h2 e e.injective
      have : Nonempty (Fin (h:ℕ) ↪o Fin k) := ⟨Fin.castLEOrderEmb (by omega)⟩
      obtain ⟨e₀, he₀⟩ := Finite.exists_min c
      exact ⟨c e₀, hc e₀, fun _ _ e j hj hj2 => (he₀ e).trans (Hc e j hj hj2)⟩
    · exact ⟨1, one_pos, fun _ h => (h2 h).elim⟩
  choose c hc Hc using key
  obtain ⟨h₀, hh₀⟩ := Finite.exists_min c
  have m0 := hc h₀
  refine ⟨θ, hθ, κ * c h₀, by positivity, C * (1 + 1 / c h₀), by positivity,
    fun a b h2 j hj hj2 q δ w ε hr d0 hd K L μ ν hK hL hμ hν hε hs hw φ => ?_⟩
  set h := k - a - 2 * b with hh
  have : NeZero h := ⟨by omega⟩
  have jr : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set P := (j:ℝ) ^ (1 / ((h:ℝ) - 1)) with hP
  have P0 : 0 < P := by positivity
  have h4 : ∀ e : Fin h ↪o Fin k, c h₀ * P⁻¹ ≤ resonance (θ ∘ e) j := by
    intro e
    have h5 := (hh₀ ⟨h, by omega⟩).trans (Hc ⟨h, by omega⟩ this h2 e j hj hj2)
    rw [mul_inv_le_iff₀ P0, mul_comm]
    exact h5
  have h6 : (j:ℝ) ^ 3 * δ ≤ κ * (c h₀ * P⁻¹) := by
    calc (j:ℝ) ^ 3 * δ ≤ (j:ℝ) ^ 3 * (κ * c h₀ * ((j:ℝ) ^ 3 * P)⁻¹) := by gcongr
      _ = _ := by field_simp
  obtain ⟨p, r⟩ := H k a b h rfl θ j q δ w ε (c h₀ * P⁻¹) K L μ ν hj hj2 hr d0 h6
    (fun e => (h4 e).trans (le_add_of_nonneg_right (by positivity))) hK hL hμ hν hε hs hw φ
  have w0 : 0 ≤ 2 * w := by
    obtain ⟨S, hS, h1⟩ := hw.exists_good
    obtain ⟨e, he⟩ := exists_orderEmb S (hS.trans rfl)
    exact (abs_nonneg _).trans (h1 _ ((he _).2 ⟨0, rfl⟩))
  exact ⟨p.trans (robust_const₁ C0 m0 P0 (by positivity)), r.trans (robust_const₂ C0 m0 P0
    (rpow_inv_le_sq hj2 h2) (by positivity) w0 hε)⟩

end FixedWidths
