module

public import FixedWidths.PairOf
public import FixedWidths.BLFree
public import FixedWidths.WidthSharp

@[expose] public section

/-!
# The sharp constant of the amplification of widths

For bodies with the same chord measure at an even root, the ratio of the largest difference of all
widths to the largest difference of the prescribed widths is `1 / λ` up to a relative error
`C j³ δ / λ`, where `λ` is the smallest possible value of `max_i |cos (j θ_i - φ)|`.
-/

open Real MeasureTheory Set Filter Topology

namespace FixedWidths
open Jet

section
variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ)

lemma obsv_bdd (φ : ℝ) : BddAbove (range fun i => |cos (j * θ i - φ)|) := (finite_range _).bddAbove

lemma le_obsvAt (φ : ℝ) (i : Fin k) : |cos (j * θ i - φ)| ≤ ⨆ i, |cos (j * θ i - φ)| :=
  le_ciSup (obsv_bdd θ j φ) i

lemma obsvAt_nonneg (φ : ℝ) : 0 ≤ ⨆ i, |cos (j * θ i - φ)| := (abs_nonneg _).trans (le_obsvAt θ j φ 0)

lemma obsv_le (φ : ℝ) : obsv θ j ≤ ⨆ i, |cos (j * θ i - φ)| :=
  ciInf_le ⟨0, by rintro _ ⟨φ, rfl⟩; exact obsvAt_nonneg θ j φ⟩ φ

lemma obsv_nonneg : 0 ≤ obsv θ j := le_ciInf fun φ => obsvAt_nonneg θ j φ

lemma obsv_le_one : obsv θ j ≤ 1 := (obsv_le θ j 0).trans (ciSup_le fun _ => abs_cos_le_one _)

/-- For every phase, some direction observes at least `λ`. -/
lemma exists_obsv (φ : ℝ) : ∃ i, obsv θ j ≤ |cos (j * θ i - φ)| := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |cos (j * θ i - φ)|)
  exact ⟨i, by rw [hi]; exact obsv_le θ j φ⟩

/-- For every tolerance there is a phase at which all directions observe at most `λ + ε`. -/
lemma exists_phase {ε : ℝ} (hε : 0 < ε) : ∃ φ, ∀ i, |cos (j * θ i - φ)| ≤ obsv θ j + ε := by
  obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (obsv θ j) hε)
  exact ⟨φ, fun i => (le_obsvAt θ j φ i).trans hφ.le⟩

/-- `r_j ≤ λ_j`. -/
lemma resonance_le_obsv : resonance θ j ≤ obsv θ j := by
  refine le_ciInf fun φ => ciSup_le fun i => ?_
  have h := two_distInt_le (j * ((θ i - θ 0) / π))
  have e : π * (j * ((θ i - θ 0) / π)) = (j * θ i - φ) - (j * θ 0 - φ) := by
    have := pi_pos.ne'; field_simp; ring
  rw [e, sin_sub] at h
  have h1 := le_obsvAt θ j φ i
  have h2 := le_obsvAt θ j φ 0
  have h3 : |sin (j * θ i - φ) * cos (j * θ 0 - φ)| ≤ |cos (j * θ 0 - φ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have h4 : |cos (j * θ i - φ) * sin (j * θ 0 - φ)| ≤ |cos (j * θ i - φ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  linarith [abs_sub (sin (j * θ i - φ) * cos (j * θ 0 - φ)) (cos (j * θ i - φ) * sin (j * θ 0 - φ))]

/-- `λ_j ≤ π r_j`. -/
lemma obsv_le_resonance : obsv θ j ≤ π * resonance θ j := by
  refine (obsv_le θ j (j * θ 0 + π / 2)).trans (ciSup_le fun i => ?_)
  set y := (j:ℝ) * ((θ i - θ 0) / π) with hy
  have e : j * θ i - (j * θ 0 + π / 2) = (y - round y) * π + (round y : ℤ) * π - π / 2 := by
    have := pi_pos.ne'; rw [hy]; field_simp; ring
  rw [e, cos_sub_pi_div_two, sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  calc _ ≤ |(y - round y) * π| := abs_sin_le_abs
    _ = π * distInt y := by rw [abs_mul, abs_of_pos pi_pos, distInt, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (distInt_le_resonance θ j i) pi_pos.le

end

/-- A body near a disc has a chord measure in the sense of `IsChordMeas`. -/
lemma exists_isChordMeas' {q c C R : ℝ} {K : Set Plane} (hq : 3 ≤ q) (gK : Good c C R (supp K)) (hK : IsBody K) :
    ∃ μ, IsChordMeas q K μ := by
  have b := between_wulff gK.cpos gK.lo gK.hi
  rw [wulff_supp hK] at b
  exact ⟨_, isChordMeas_of_between b hq⟩

/-- **The difference of the widths is almost a pure wave.** -/
theorem exists_wave : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ (j : ℕ) (q δ s : ℝ) (K L : Set Plane), Even j → 2 ≤ j →
    IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ → Admissible δ K → Admissible δ L → SameChord q K L →
    (∀ θ, |width K θ - width L θ| ≤ s) → ∃ A φ : ℝ, 0 ≤ A ∧
      ∀ θ, |width K θ - width L θ - A * cos (j * θ - φ)| ≤ C * ((j:ℝ) ^ 3 * δ) * s := by
  obtain ⟨κ, k0, k1, k2, k3, k4⟩ := exists_upper_const
  obtain ⟨κ', k0', H⟩ := exists_size_of_measure
  have cI0 := Pair.cI_pos
  refine ⟨min (κ / 1026) κ', by positivity, Pair.cI * 1026 * 3000, by positivity,
    fun j q δ s K L hj hj2 hr d0 hd hK hL hs hg => ?_⟩
  obtain ⟨jr, j3, q7, q2, qj, Q2, Q0, Qj, Q3⟩ := root_facts hj hj2 hr
  have j0 : (0:ℝ) < j := by linarith
  have s0' : 0 ≤ s := (abs_nonneg _).trans (hg 0)
  rcases s0'.eq_or_lt with hs0 | s0
  · subst hs0
    refine ⟨0, 0, le_rfl, fun θ => ?_⟩
    rw [zero_mul, sub_zero, mul_zero]; exact hg θ
  have e1 : (j:ℝ) ^ 3 * (1026 * δ) ≤ κ := by linarith [hd.trans (min_le_left _ _)]
  have hd' := hd.trans (min_le_right _ _)
  have d1 : δ ≤ 1 / 48 := by nlinarith
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) 0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) 0
  obtain ⟨μ, hμ⟩ := exists_isChordMeas' (by linarith : 3 ≤ q) gK hK.body
  have hν : IsChordMeas q L μ := ⟨hμ.finite, fun η h => (hμ.real_eq η h).trans (hs η h)⟩
  have hrr := H q _ _ δ 0 R1 R2 K L μ μ q7 d0 d1 ((by rw [mul_comm]; gcongr : δ * q ≤ (j:ℝ) ^ 3 * δ).trans hd') r0 rL0
    hK.body hL.body gK gL hμ hν le_rfl (fun ψ a b _ _ => by simp)
  set r := width K 0 / 2 with hrdef
  set rL := width L 0 / 2 with hrLdef
  rw [mul_zero, add_zero] at hrr
  have e3 : 1026 * δ * √q ^ 3 ≤ 4 * κ := by
    calc _ ≤ 1026 * δ * (4 * (j:ℝ) ^ 3) := by gcongr
      _ ≤ 4 * κ := by linarith
  have e2 : 1026 * δ * √q ^ 2 ≤ κ := by
    rw [Q2]; calc _ ≤ 1026 * δ * (j:ℝ) ^ 3 := by gcongr
      _ ≤ κ := by linarith
  have e4 : 1026 * δ < 1 := by nlinarith
  have gK' := gK.rescale' (ρ := 512 * δ) (e := 1026 * δ) r0 d0 d1 (by rw [sub_self, abs_zero]; positivity) (by linarith) e4
  have gL' := gL.rescale' (ρ := 512 * δ) (e := 1026 * δ) r0 d0 d1 hrr (by linarith) e4
  obtain ⟨R, cc, nn, ν, Y⟩ := exists_pair hK.body hL.body r0 (by linarith) e4 q7
    (by rw [← Q2]; linarith) gK' gL' hs
  have ge : ∀ t, Y.Gf t = r⁻¹ * (width L t - width K t) := fun t => by simp only [Pair.Gf, Pair.f, width]; ring
  have z : ∀ t, |Y.Gf t| ≤ s / r := fun t => by
    rw [ge, abs_mul, abs_of_pos (inv_pos.2 r0), inv_mul_eq_div, abs_sub_comm]
    exact div_le_div_of_nonneg_right (hg t) r0.le
  have ck := Pair.cK_pos
  have s2 : 37828 * Pair.cK * (√(1026 * δ) * √q) ≤ 1 / 1000 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, mul_pow (√(1026 * δ)), sq_sqrt (by linarith)]
    exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans k3
  have s3 : 2 * cE * cO * (1026 * δ * √q ^ 3) ≤ 1 / 1000 := by
    have := cE_pos; have := cO_pos
    refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans ?_
    linarith
  have hsin : |sin ((j:ℝ) * (π / (2 * j) - 0))| = 1 := by
    rw [show (j:ℝ) * (π / (2 * j) - 0) = π / 2 by field_simp; ring, sin_pi_div_two, abs_one]
  have Z := Y.size_err (fun _ => rfl) hj hj2 (by rw [Q2]; exact hr) (z 0) (z (π / (2 * j))) k0.le
    (by rw [hsin, mul_one]; exact e1) k2 s2 s3 (by positivity)
  rw [hsin, div_one] at Z
  set a := width K 0 - width L 0 with ha
  set b := width K (π / (2 * j)) - width L (π / (2 * j)) with hb
  have ca : ‖(⟨a, b⟩ : ℂ)‖ * cos (Complex.arg ⟨a, b⟩) = a := Complex.norm_mul_cos_arg ⟨a, b⟩
  have cb : ‖(⟨a, b⟩ : ℂ)‖ * sin (Complex.arg ⟨a, b⟩) = b := Complex.norm_mul_sin_arg ⟨a, b⟩
  refine ⟨‖(⟨a, b⟩ : ℂ)‖, Complex.arg ⟨a, b⟩, norm_nonneg _, fun θ => ?_⟩
  have h1 := Z.interp Y (fun _ => rfl) hj hj2 (by rw [Q2]; exact hr) 0 θ
  rw [zero_add, zero_add, ge, ge, ge] at h1
  have e5 : width K θ - width L θ - ‖(⟨a, b⟩ : ℂ)‖ * cos (j * θ - Complex.arg ⟨a, b⟩) =
      -(r * (r⁻¹ * (width L θ - width K θ) - cos (j * θ) * (r⁻¹ * (width L 0 - width K 0)) -
        sin (j * θ) * (r⁻¹ * (width L (π / (2 * j)) - width K (π / (2 * j)))))) := by
    rw [cos_sub]
    have : ‖(⟨a, b⟩ : ℂ)‖ * (cos (j * θ) * cos (Complex.arg ⟨a, b⟩) + sin (j * θ) * sin (Complex.arg ⟨a, b⟩)) =
        cos (j * θ) * a + sin (j * θ) * b := by
      linear_combination cos (j * θ) * ca + sin (j * θ) * cb
    rw [this, ha, hb]; field_simp; ring
  rw [e5, abs_neg, abs_mul, abs_of_pos r0]
  refine (mul_le_mul_of_nonneg_left h1 r0.le).trans (le_of_eq ?_)
  field_simp

/-- **The upper bound for the amplification** at equal chord measures, `(λ - C j³ δ) ‖g‖ ≤ max_i |g (θ_i)|`, where
`g` is the difference of the widths and `λ = obsv θ j`. -/
theorem sharp_upper : ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ) (q δ w : ℝ)
    (K L : Set Plane), Even j → 2 ≤ j → IsResonant j q → 0 < δ → (j:ℝ) ^ 3 * δ ≤ κ →
    Admissible δ K → Admissible δ L → SameChord q K L → (∀ i, |width K (θ i) - width L (θ i)| ≤ w) →
    ∀ x, (obsv θ j - C * ((j:ℝ) ^ 3 * δ)) * |width K x - width L x| ≤ w := by
  obtain ⟨κ, k0, C, C0, H⟩ := exists_wave
  refine ⟨min κ (1 / 8), by positivity, 2 * C, by positivity,
    fun {k} _ θ j q δ w K L hj hj2 hr d0 hd hK hL hs hw x => ?_⟩
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj2
  have j3 : 8 ≤ (j:ℝ) ^ 3 := by nlinarith [sq_nonneg (j:ℝ)]
  have d1 : δ ≤ 1 / 48 := by nlinarith [hd.trans (min_le_right _ _)]
  obtain ⟨r0, R1, gK⟩ := hK.good d0 (by linarith) 0
  obtain ⟨rL0, R2, gL⟩ := hL.good d0 (by linarith) 0
  set g : ℝ → ℝ := fun t => |width K t - width L t| with hgdef
  have bdd : BddAbove (range g) := by
    refine ⟨2 * (width K 0 / 2 * (1 + 2 * δ)) + 2 * (width L 0 / 2 * (1 + 2 * δ)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have a1 := gK.hi t; have a2 := gK.hi (t + π); have a3 := gK.lo t; have a4 := gK.lo (t + π)
    have b1 := gL.hi t; have b2 := gL.hi (t + π); have b3 := gL.lo t; have b4 := gL.lo (t + π)
    have c1 := gK.cpos; have c2 := gL.cpos
    have e : ∀ M : Set Plane, width M t = supp M t + supp M (t + π) := fun _ => rfl
    simp only [hgdef]
    rw [e, e, abs_le]
    constructor <;> linarith
  set s := ⨆ t, g t with hsdef
  have gs : ∀ t, g t ≤ s := le_ciSup bdd
  have s0 : 0 ≤ s := (abs_nonneg _).trans (gs 0)
  obtain ⟨A, φ, A0, hA⟩ := H j q δ s K L hj hj2 hr d0 (hd.trans (min_le_left _ _)) hK hL hs gs
  set t := C * ((j:ℝ) ^ 3 * δ) with ht
  have t0 : 0 ≤ t := by positivity
  have sA : s ≤ A + t * s := ciSup_le fun y => by
    have h1 := abs_le.1 (hA y)
    have h2 : |A * cos (j * y - φ)| ≤ A := by
      rw [abs_mul, abs_of_nonneg A0]; exact mul_le_of_le_one_right A0 (abs_cos_le_one _)
    have h2 := abs_le.1 h2
    simp only [hgdef]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨i, hi⟩ := exists_obsv θ j φ
  have w1 : A * obsv θ j ≤ w + t * s := by
    calc _ ≤ A * |cos (j * θ i - φ)| := mul_le_mul_of_nonneg_left hi A0
      _ = |A * cos (j * θ i - φ)| := by rw [abs_mul, abs_of_nonneg A0]
      _ = |(width K (θ i) - width L (θ i)) - (width K (θ i) - width L (θ i) - A * cos (j * θ i - φ))| := by
        congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hw i) (hA _))
  have l0 := obsv_nonneg θ j
  have l1 := obsv_le_one θ j
  have w0 : 0 ≤ w := (abs_nonneg _).trans (hw 0)
  have h1 := mul_le_mul_of_nonneg_right sA l0
  have h2 : t * s * obsv θ j ≤ t * s := mul_le_of_le_one_right (mul_nonneg t0 s0) l1
  have h3 : (obsv θ j - 2 * t) * s ≤ w := by linarith
  have e : 2 * C * ((j:ℝ) ^ 3 * δ) = 2 * t := by rw [ht]; ring
  rw [e]
  rcases le_total 0 (obsv θ j - 2 * t) with h | h
  · exact (mul_le_mul_of_nonneg_left (gs x) h).trans h3
  · exact (mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg _)).trans w0

/-- **The lower bound**: there are pairs with `(1 - C j³ δ) max_i |g (θ_i)| ≤ (λ + C j³ δ) |g (x)|`. -/
theorem sharp_lower : ∃ a > (0:ℝ), ∃ C > (0:ℝ), ∃ c' > (0:ℝ), ∀ {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ),
    Even j → 2 ≤ j → ∀ q, IsResonant j q → ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 →
      ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧ FarPair (c' * δ) K L ∧
        ∃ x, δ / 6 ≤ |width K x - width L x| ∧
          ∀ i, (1 - C * ((j:ℝ) ^ 3 * δ)) * |width K (θ i) - width L (θ i)| ≤
            (obsv θ j + C * ((j:ℝ) ^ 3 * δ)) * |width K x - width L x| := by
  obtain ⟨a, ha, c', hc', X⟩ := exists_loopFam
  have C0 : 0 < loopC := by linarith [loopC_ge.1]
  refine ⟨min a (1 / (2 * loopC)), by positivity, 2 * loopC, by positivity, c', hc',
    fun {k} _ θ n hn hn2 q hq δ δ0 hδ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ' : δ * (n:ℝ) ^ 3 ≤ min a (1 / (2 * loopC)) := (le_div_iff₀ (by positivity)).mp hδ
  have h2 : loopC * ((n:ℝ) ^ 3 * δ) ≤ 1 / 2 := by
    calc _ = loopC * (δ * (n:ℝ) ^ 3) := by ring
      _ ≤ loopC * (1 / (2 * loopC)) := mul_le_mul_of_nonneg_left (hδ'.trans (min_le_right _ _)) C0.le
      _ = _ := by field_simp
  obtain ⟨r, h, v₁, v₂, hnh, rfl, H, Y⟩ := X n hn hn2 q hq δ δ0
    ((le_div_iff₀ (by positivity)).mpr (hδ'.trans (min_le_left _ _)))
  set j : ℝ := (n:ℝ) with hjdef
  have hj : j = 2 * h := by rw [hjdef, hnh]; push_cast; ring
  set t := loopC * (j ^ 3 * δ) with ht
  have t0 : 0 < t := by positivity
  obtain ⟨φ, hφ⟩ := exists_phase θ n t0
  set β : ℝ := -φ / j with hβ
  have P := Y.pair H β 0 (k := 0) (fun i => i.elim0) (fun i => i.elim0)
  set K := wulff (jh j (sh β (v₁ 0)))
  set L := wulff (jh j (sh β (v₂ 0)))
  set s := δ * j ^ 2 / 6 with hs
  have s0 : 0 < s := by positivity
  have key : ∀ x : ℝ, ∃ e : ℝ, |e| ≤ t ∧
      width K x - width L x = δ / 3 * (cos (j * (x + β)) + e) := fun x => by
    set D := v₁ 0 - v₂ 0 - s • mode j (h : ℤ) 0 with hD
    refine ⟨(D ((x + β : ℝ) : Circ)).1 / s, ?_, ?_⟩
    · rw [abs_div, abs_of_pos s0, div_le_iff₀ s0]
      calc _ ≤ ‖D‖ := abs_fst_le _ _
        _ ≤ s * (loopC * (j ^ 3 * δ)) := Y.df 0
        _ = _ := mul_comm _ _
    · have e1 : (D ((x + β : ℝ) : Circ)).1 = (v₁ 0 ((x + β : ℝ) : Circ)).1 -
          (v₂ 0 ((x + β : ℝ) : Circ)).1 - s * cos (j * (x + β)) := by
        have := congrArg Prod.fst (mode_coe j (h:ℤ) 0 (x + β))
        simp only at this
        rw [hD]
        change _ - _ - s * (mode j (h:ℤ) 0 ((x + β : ℝ) : Circ)).1 = _
        rw [this, hj]; push_cast; ring_nf
      have w1 : width K x = 2 * (1 + (v₁ 0 ((x + β : ℝ) : Circ)).1 / j ^ 2) := by
        unfold width; rw [P.2.1, P.2.1, jh_per, jh_sh]; rw [jh]; ring
      have w2 : width L x = 2 * (1 + (v₂ 0 ((x + β : ℝ) : Circ)).1 / j ^ 2) := by
        unfold width; rw [P.2.2.1, P.2.2.1, jh_per, jh_sh]; rw [jh]; ring
      rw [w1, w2, e1, hs]; field_simp; ring
  refine ⟨K, L, P.1.1, P.1.2.1, P.1.2.2.1, P.2.2.2, -β, ?_⟩
  obtain ⟨e, he, E⟩ := key (-β)
  have low : δ / 3 * (1 - t) ≤ |width K (-β) - width L (-β)| := by
    rw [E, neg_add_cancel, mul_zero, cos_zero, abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (by linarith [(abs_le.mp he).1]) (le_abs_self _)
  refine ⟨le_trans (by nlinarith) low, fun i => ?_⟩
  obtain ⟨e', he', E'⟩ := key (θ i)
  have c1 : |cos (j * (θ i + β))| ≤ obsv θ n + t := by
    have : j * (θ i + β) = j * θ i - φ := by rw [hβ]; field_simp; ring
    rw [this]; exact hφ i
  have l0 := obsv_nonneg θ n
  have up : |width K (θ i) - width L (θ i)| ≤ δ / 3 * (obsv θ n + 2 * t) := by
    rw [E', abs_mul, abs_of_pos (by positivity : 0 < δ / 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  have e2 : 2 * loopC * (j ^ 3 * δ) = 2 * t := by rw [ht]; ring
  rw [e2]
  calc (1 - 2 * t) * |width K (θ i) - width L (θ i)|
      ≤ (1 - t) * (δ / 3 * (obsv θ n + 2 * t)) :=
        mul_le_mul (by linarith) up (abs_nonneg _) (by linarith)
    _ = (obsv θ n + 2 * t) * (δ / 3 * (1 - t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by linarith)

/-- **The ratio `1 / λ` is reached in every neighbourhood of the disc**: at every even root, for
every `δ > 0` and every `ε > 0` there are two non-similar bodies in the class of radius `δ` with the
same chord measure whose widths in the prescribed directions differ by at most `(λ + ε) |g (x)|`, where `g` is
the difference of the widths and `λ = obsv θ j`. -/
theorem sharp_lower_lim {k : ℕ} [NeZero k] (θ : Fin k → ℝ) {j : ℕ} (hj : Even j) (hj2 : 2 ≤ j) {q : ℝ}
    (hq : IsResonant j q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K L, Admissible δ K ∧ Admissible δ L ∧ SameChord q K L ∧ ¬ Similar K L ∧
      ∃ x, 0 < |width K x - width L x| ∧
        ∀ i, |width K (θ i) - width L (θ i)| ≤ (obsv θ j + ε) * |width K x - width L x| := by
  obtain ⟨a, ha, C, hC, c', hc', H⟩ := sharp_lower
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have J0 : 0 < (j:ℝ) ^ 3 := by positivity
  set m := min (1 / 2) (ε / 4) with hm
  have m0 : 0 < m := by positivity
  set d := min δ (min (a / (j:ℝ) ^ 3) (m / (C * (j:ℝ) ^ 3))) with hd
  have d0 : 0 < d := by positivity
  obtain ⟨K, L, hK, hL, hs, hF, x, hx, h⟩ := H θ j hj hj2 q hq d d0
    ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨K, L, hK.mono (min_le_left _ _), hL.mono (min_le_left _ _), hs,
    hF.not_similar (by positivity) hK hL, x, lt_of_lt_of_le (by positivity) hx, fun i => ?_⟩
  have h1 := h i
  set t := C * ((j:ℝ) ^ 3 * d) with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ m := by
    have : d ≤ m / (C * (j:ℝ) ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [ht]; linarith
  have t2 : t ≤ 1 / 2 := t1.trans (min_le_left _ _)
  have t3 : t ≤ ε / 4 := t1.trans (min_le_right _ _)
  have l0 := obsv_nonneg θ j
  have l1 := obsv_le_one θ j
  have h2 : obsv θ j + t ≤ (1 - t) * (obsv θ j + ε) := by nlinarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  rw [mul_assoc] at h3
  exact le_of_mul_le_mul_left h3 (by linarith)

end FixedWidths
