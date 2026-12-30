module
public import FixedWidths.BLPoint
public import FixedWidths.PairOf

/-!
# Closing the bootstrap
-/
@[expose] public section
open Real MeasureTheory Set Filter Topology Finset

namespace FixedWidths
open Jet
namespace BPair
variable {p e Q R E : ℝ} {h0 h1 : ℝ → ℝ} {Λ : (ℝ → ℝ) → ℝ} {φ : ℕ → Jet} {ν : ℕ → ℝ}
  (Y : BPair p e Q R E h0 h1 Λ φ ν) {cc : ℕ → ℕ → ℝ} {nn : ℕ → ℕ} (hφ : ∀ N, φ N = trig (cc N) (nn N) 0)
  {M B : ℝ} (Z : Y.Boot cc nn M B)

lemma fN_f0 (N : ℕ) (t : ℝ) : (Y.fN N).f0 t = (Y.H1 N).f0 t - (Y.H0 N).f0 t := by
  rw [H1_eq]; simp only [BPair.hx, lin_f0]; ring
lemma fN_f1 (N : ℕ) (t : ℝ) : (Y.fN N).f1 t = (Y.H1 N).f1 t - (Y.H0 N).f1 t := by
  rw [H1_eq]; simp only [BPair.hx, lin_f1]; ring

include hφ in
/-- The starting point of the bootstrap. -/
lemma boot_init : Y.Boot cc nn 144 952 := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  have h1 : √(2 * p + 2) ≤ Q := by rw [sqrt_le_left Y.Qp.le]; linarith [Y.hp]
  have q1 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have q2 : 2 * p + 2 ≤ Q ^ 2 := by linarith [Y.hp]
  have f0 : ∀ N t, |(Y.fN N).f0 t| ≤ 1 := fun N t => by
    have he := Y.e7
    have a := (Y.n0 N).lo t; have a' := (Y.n0 N).hi t
    have c := (Y.n1 N).lo t; have c' := (Y.n1 N).hi t
    rw [fN_f0, abs_le]; constructor <;> linarith
  have f1 : ∀ N t, |(Y.fN N).f1 t| ≤ 10 := fun N t => by
    have h1 : 0 < 1 / Q := by positivity
    have h2 : 1 / Q ≤ 1 := by rw [div_le_one (by linarith)]; exact hQ
    have a := abs_le.1 ((Y.n0 N).slope h1 h2 Y.he t)
    have c := abs_le.1 ((Y.n1 N).slope h1 h2 Y.he t)
    rw [fN_f1, abs_le]
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  have s : ∀ N t, |(Y.sN cc nn N).f0 t| ≤ 36 ∧ |(Y.sN cc nn N).f1 t| ≤ 72 * Q ∧ |(Y.sN cc nn N).f2 t| ≤ 72 * Q ^ 2 := fun N t => by
    have i0 : ∀ t, |(conv Y.f Y.cf' (trig (cc N) (nn N) 0)).f0 t| ≤ 1 := by rw [← hφ]; exact f0 N
    have i1 := fun x => (((TR_trig Y.p2 (cc N) (nn N) 0).conv Y.p2 Y.cf').sup Y.p2 i0 x).1
    obtain ⟨a, b, d⟩ := ((TR_trig Y.p2 (fun l => tm p l * cc N l) (nn N) 0).conv Y.p2 Y.cf').sup Y.p2 i1 t
    refine ⟨a.trans (by norm_num), b.trans ?_, d.trans ?_⟩ <;> linarith
  refine ⟨fun N => ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, fun N => ?_⟩
  · exact (abs_add_le _ _).trans (by linarith [(s N t).1, (s N (t + π)).1])
  · exact (abs_add_le _ _).trans (by linarith [(s N t).2.1, (s N (t + π)).2.1])
  · have : |(Y.sN cc nn N).rho t| ≤ Q ^ 2 * 144 := (abs_add_le _ _).trans (by linarith [(s N t).1, (s N t).2.2])
    exact this.trans (le_mul_of_one_le_right (by positivity) ((Y.win N (x := 0) (by simp)).U1 t))
  · have e := Y.fN_split N hφ
    have r0 : ∀ t, |(Y.rN cc nn N).f0 t| ≤ 37 := fun t => by
      have : (Y.rN cc nn N).f0 t = (Y.fN N).f0 t - (Y.sN cc nn N).f0 t := by rw [e, lin_f0]; ring
      rw [this]; exact (abs_sub _ _).trans (by linarith [f0 N t, (s N t).1])
    have r1 : ∀ t, |(Y.rN cc nn N).f1 t| ≤ 82 * Q := fun t => by
      have : (Y.rN cc nn N).f1 t = (Y.fN N).f1 t - (Y.sN cc nn N).f1 t := by rw [e, lin_f1]; ring
      rw [this]; exact (abs_sub _ _).trans (by linarith [f1 N t, (s N t).2.1])
    have i : ∀ {f : ℝ → ℝ} {A : ℝ}, Continuous f → (∀ t, |f t| ≤ A) → ∫ t in (0:ℝ)..2 * π, |f t| ≤ 2 * π * A := fun cf h => by
      have h1 := intervalIntegral.integral_mono_on two_pi_pos.le (cf.abs.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ => h t
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have a := i (Y.rN cc nn N).c0 r0
    have b := i (Y.rN cc nn N).c1 r1
    unfold B1
    calc _ ≤ 2 * π * 37 + 2 * π * (82 * Q) / Q := by gcongr
      _ = π * 238 := by field_simp; norm_num
      _ ≤ 952 := by linarith [pi_le_four]

variable {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) (hr : Nearest j (Q ^ 2))
variable {w s : ℝ} (O : Y.Obs cc nn j w s)
  (c1 : 2000 * cL * (1 + 40320 * cS) * ((j:ℝ) ^ 3 * e) ≤ 3 / 4 * s) (c2 : 112 * cS * (√e * Q) ≤ 1)

/-- The scaled error. -/
noncomputable def FF (cL w E s : ℝ) : ℝ := (216 * w + 898000 * cL * E) / s

include hφ hj hj2 hr O c1 c2 in
/-- One step decreases the potential up to the error. The part of the high frequencies is bounded separately. -/
lemma boot_pot (Z : Y.Boot cc nn M B) {T : ℝ} (h : M + 8000 * cL * (√e * Q * Q * B / s) ≤ T) :
    ∃ M' B', Y.Boot cc nn M' B' ∧ M' + 8000 * cL * (√e * Q * Q * B' / s) ≤ FF cL w E s + 3 / 4 * T ∧
      √e * Q * Q * B' ≤ 10080 * cS * ((j:ℝ) ^ 3 * e) * M + 1 / 2 * (√e * Q * Q * B) + 112 * E := by
  have hQ := Y.hQ; have Q0 := Y.Qp
  obtain ⟨q1, q2⟩ := Y.Qj hj hj2 hr
  obtain ⟨hw, hs, s1, -⟩ := id O
  have cl := cL_pos; have cs := cS_pos; have e0 := Y.e0; have sg := Y.sig_pos; have E0 := Y.E0
  have hM := Z.M0 Y; have hB := Z.B0 Y
  have k1 : √e * Q * Q * (cS * (√e * Q) * (168 * π * M + 56 * B) + 112 * E / Q) ≤
      10080 * cS * ((j:ℝ) ^ 3 * e) * M + 1 / 2 * (√e * Q * Q * B) + 112 * E := by
    have a1 : √e * √e = e := mul_self_sqrt e0.le
    have a2 : e * Q ^ 3 ≤ 15 * ((j:ℝ) ^ 3 * e) := by
      calc _ = e * (Q * Q ^ 2) := by ring
        _ ≤ e * (3 * (j:ℝ) * (5 * (j:ℝ) ^ 2)) := by gcongr
        _ = _ := by ring
    have a3 := Y.sig_le
    calc _ = 168 * π * cS * M * ((√e * √e) * Q ^ 3) + 1 / 2 * (112 * cS * (√e * Q)) * (√e * Q * Q * B) + 112 * (√e * Q) * E := by
          field_simp; ring
      _ ≤ 168 * 4 * cS * M * (15 * ((j:ℝ) ^ 3 * e)) + 1 / 2 * 1 * (√e * Q * Q * B) + 112 * 1 * E := by
          rw [a1]; have := pi_le_four; gcongr
      _ = _ := by ring
  refine ⟨_, _, Z.step Y hφ hj hj2 hr O, ?_, k1⟩
  set b := √e * Q * Q * B / s with hb
  have b0 : 0 ≤ b := by positivity
  have k2 : 8000 * cL * (√e * Q * Q * (cS * (√e * Q) * (168 * π * M + 56 * B) + 112 * E / Q) / s) ≤
      8000 * cL * ((10080 * cS * ((j:ℝ) ^ 3 * e) * M + 1 / 2 * (√e * Q * Q * B) + 112 * E) / s) := by gcongr
  have k3 : (216 * w + 2000 * (cL * Y.XX j M B)) / s +
      8000 * cL * ((10080 * cS * ((j:ℝ) ^ 3 * e) * M + 1 / 2 * (√e * Q * Q * B) + 112 * E) / s) =
      FF cL w E s + (2000 * cL * (1 + 40320 * cS) * ((j:ℝ) ^ 3 * e)) / s * M + 6000 * cL * b := by
    rw [hb]; unfold FF XX; ring
  have k4 : (2000 * cL * (1 + 40320 * cS) * ((j:ℝ) ^ 3 * e)) / s ≤ 3 / 4 := by rw [div_le_iff₀ hs]; exact c1
  have k5 := mul_le_mul_of_nonneg_right k4 hM
  linarith

include hφ hj hj2 hr O c1 c2 in
/-- The potential decreases geometrically up to the error. -/
lemma boot_iter (n : ℕ) : ∃ M B, Y.Boot cc nn M B ∧ M + 8000 * cL * (√e * Q * Q * B / s) ≤
    (3 / 4) ^ n * (144 + 8000 * cL * (√e * Q * Q * 952 / s)) + 4 * FF cL w E s := by
  obtain ⟨hw, hs, -, -⟩ := id O
  have cl := cL_pos; have E0 := Y.E0
  have F0 : 0 ≤ FF cL w E s := by unfold FF; positivity
  induction n with
  | zero => exact ⟨144, 952, Y.boot_init hφ, by rw [pow_zero, one_mul]; linarith⟩
  | succ n ih =>
    obtain ⟨M, B, Z, h⟩ := ih
    obtain ⟨M', B', Z', h', -⟩ := Y.boot_pot hφ hj hj2 hr O c1 c2 Z h
    exact ⟨M', B', Z', h'.trans (le_of_eq (by rw [pow_succ]; ring))⟩

include hφ hj hj2 hr O c1 c2 in
/-- The size of the difference is controlled by the error, and the high frequencies by the smaller quantity
`j ^ 3 e FF + E`. -/
theorem boot_final (hw : 0 < w) : ∃ M B, Y.Boot cc nn M B ∧ M ≤ 5 * FF cL w E s ∧ cL * Y.XX j M B ≤ FF cL w E s ∧
    √e * Q * Q * B ≤ 110880 * cS * ((j:ℝ) ^ 3 * e) * FF cL w E s + 224 * E := by
  obtain ⟨-, hs, s1, -⟩ := id O
  have cl := cL_pos; have cs := cS_pos; have e0 := Y.e0; have sg := Y.sig_pos; have E0 := Y.E0; have Q0 := Y.Qp
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have F0 : 0 < FF cL w E s := by unfold FF; positivity
  set P := 144 + 8000 * cL * (√e * Q * Q * 952 / s)
  have P0 : 0 < P := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos F0 P0) (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨M₀, B₀, Z₀, h₀⟩ := Y.boot_iter hφ hj hj2 hr O c1 c2 n
  rw [lt_div_iff₀ P0] at hn
  set β := √e * Q * Q * B₀ with hβ
  have hB₀ := Z₀.B0 Y
  have it : ∀ m : ℕ, ∃ M B, Y.Boot cc nn M B ∧ M + 8000 * cL * (√e * Q * Q * B / s) ≤ 5 * FF cL w E s ∧
      √e * Q * Q * B ≤ (1 / 2) ^ m * β + 2 * (10080 * cS * ((j:ℝ) ^ 3 * e) * (5 * FF cL w E s) + 112 * E) := fun m => by
    induction m with
    | zero => exact ⟨M₀, B₀, Z₀, by linarith, by rw [pow_zero, one_mul]; exact le_add_of_nonneg_right (by positivity)⟩
    | succ m ih =>
      obtain ⟨M, B, Z, h, hb⟩ := ih
      obtain ⟨M', B', Z', h', hb'⟩ := Y.boot_pot hφ hj hj2 hr O c1 c2 Z h
      have hB := Z.B0 Y
      have hM : M ≤ 5 * FF cL w E s := by
        have : 0 ≤ 8000 * cL * (√e * Q * Q * B / s) := by positivity
        linarith
      have h1 : 10080 * cS * ((j:ℝ) ^ 3 * e) * M ≤ 10080 * cS * ((j:ℝ) ^ 3 * e) * (5 * FF cL w E s) := by gcongr
      refine ⟨M', B', Z', by linarith, ?_⟩
      rw [pow_succ]; linarith
  have a0 : 0 < 10080 * cS * ((j:ℝ) ^ 3 * e) * FF cL w E s := by positivity
  have β0 : 0 ≤ β := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos a0 (by linarith : 0 < β + 1)) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ (by linarith)] at hm
  obtain ⟨M, B, Z, h, hb⟩ := it m
  have hM := Z.M0 Y; have hB := Z.B0 Y
  have b0 : 0 ≤ 8000 * cL * (√e * Q * Q * B / s) := by positivity
  refine ⟨M, B, Z, by linarith, ?_, ?_⟩
  · have k1 : √e * Q * Q * B ≤ √e * Q * Q * B / s := by rw [le_div_iff₀ hs]; exact mul_le_of_le_one_right (by positivity) s1
    have k2 : 898000 * cL * E ≤ FF cL w E s := by
      unfold FF; rw [le_div_iff₀ hs]
      refine (mul_le_of_le_one_right (by positivity) s1).trans (by linarith)
    have k3 : 2000 * cL * ((j:ℝ) ^ 3 * e) ≤ 1 := by
      have : 0 ≤ 2000 * cL * ((j:ℝ) ^ 3 * e) * (40320 * cS) := by positivity
      linarith
    have k4 := mul_le_mul_of_nonneg_right k3 hM
    have k5 : 0 ≤ cL * E := by positivity
    have k6 := mul_le_mul_of_nonneg_left k1 cl.le
    have e : cL * Y.XX j M B = 1 / 2000 * (2000 * cL * ((j:ℝ) ^ 3 * e) * M) + cL * (√e * Q * Q * B) + cL * E := by unfold XX; ring
    rw [e]
    linarith
  · have : 0 < (1 / 2 : ℝ) ^ m := by positivity
    linarith

include hφ hj hj2 hr O c1 c2 in
/-- The even part is controlled by the error. -/
theorem Gf_bound (hw : 0 < w) (y : ℝ) : |Y.Gf y| ≤ 7 * FF cL w E s := by
  obtain ⟨M, B, Z, h1, h2, -⟩ := Y.boot_final hφ hj hj2 hr O c1 c2 hw
  refine le_of_tendsto ((Y.tendsto_fN y).add (Y.tendsto_fN (y + π))).abs (Eventually.of_forall fun N => ?_)
  have e : (Y.fN N).f0 y + (Y.fN N).f0 (y + π) = (Y.sN cc nn N).G y + ((Y.rN cc nn N).f0 y + (Y.rN cc nn N).f0 (y + π)) := by
    rw [Y.fN_split N hφ]; simp only [G, lin_f0]; ring
  have a := abs_le.1 ((Z.s N).gM y)
  have b := abs_le.1 (Z.r_small Y hφ hj hj2 hr N y)
  have c := abs_le.1 (Z.r_small Y hφ hj hj2 hr N (y + π))
  rw [e, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The constant of the full difference. -/
noncomputable def cP : ℝ := cL * (110880 * cS + 230)
lemma cP_pos : 0 < cP := by have := cL_pos; have := cS_pos; unfold cP; positivity

include hφ hj hj2 hr O c1 c2 in
/-- The full difference is controlled by the error once both functions are centred. The even part has the size `FF`,
the odd part the size `j ^ 4 e FF + j ^ 2 E`. -/
theorem f_bound (hw : 0 < w) (hc : ∫ θ in (0:ℝ)..2 * π, Y.f θ * cos θ = 0)
    (hsn : ∫ θ in (0:ℝ)..2 * π, Y.f θ * sin θ = 0) (y : ℝ) :
    |Y.f y| ≤ 5 * FF cL w E s + cP * ((j:ℝ) ^ 4 * e * FF cL w E s + (j:ℝ) ^ 2 * E) := by
  obtain ⟨M, B, Z, h1, h2, h3⟩ := Y.boot_final hφ hj hj2 hr O c1 c2 hw
  obtain ⟨-, hs, -, -⟩ := id O
  have cl := cL_pos; have cs := cS_pos; have e0 := Y.e0; have E0 := Y.E0
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  set F := FF cL w E s
  have F0 : 0 ≤ F := by have := Z.M0 Y; linarith
  have hD : cL * ((j:ℝ) ^ 4 * e * M + j * (√e * Q * Q * B) + (j:ℝ) ^ 2 * E) ≤ cP * ((j:ℝ) ^ 4 * e * F + (j:ℝ) ^ 2 * E) := by
    have a1 : (j:ℝ) ^ 4 * e * M ≤ (j:ℝ) ^ 4 * e * (5 * F) := by gcongr
    have a2 : j * (√e * Q * Q * B) ≤ j * (110880 * cS * ((j:ℝ) ^ 3 * e) * F + 224 * E) := by gcongr
    have a3 : (j:ℝ) * E ≤ (j:ℝ) ^ 2 * E := by gcongr; nlinarith
    have a4 : 0 ≤ cS * ((j:ℝ) ^ 2 * E) := by positivity
    have a5 : 0 ≤ (j:ℝ) ^ 4 * e * F := by positivity
    have a6 : 0 ≤ (j:ℝ) ^ 2 * E := by positivity
    rw [cP, mul_assoc cL]
    gcongr
    linarith
  refine le_of_tendsto (Y.tendsto_fN y).abs (Eventually.of_forall fun N => ?_)
  have e : (Y.fN N).f0 y = 1 / 2 * (Y.sN cc nn N).G y +
      1 / 2 * ((Y.sN cc nn N).f0 y - (Y.sN cc nn N).f0 (y + π)) + (Y.rN cc nn N).f0 y := by
    rw [Y.fN_split N hφ]; simp only [G, lin_f0]; ring
  rw [Y.sN_odd hc hsn N y] at e
  have a := abs_le.1 ((Z.s N).gM y)
  have b := abs_le.1 (Z.r_small Y hφ hj hj2 hr N y)
  have d := abs_le.1 ((Z.pt_Dl Y hφ hj hj2 hr N y).trans hD)
  rw [e, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]
end BPair
end FixedWidths
