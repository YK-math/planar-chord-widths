module

public import FixedWidths.Solve

@[expose] public section

/-!
# Continuous families of solutions

The correction system without evaluation constraints. All data are bounded by `C`; only the two
scales `η, ζ` are small. The solution in a fixed ball is unique and depends continuously on the
base point.
-/

open Set

namespace FixedWidths

/-- The threshold for the two scales. -/
noncomputable def famC (C : ℝ) : ℝ := 1 / (1024 * C ^ 6)

lemma famC_pos {C : ℝ} (hC : 1 ≤ C) : 0 < famC C := by
  have : 0 < C := by linarith
  unfold famC; positivity

section
variable {Z Y V : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bounds of the data. -/
structure FSys (C η ζ : ℝ) (c : Z →L[ℝ] V) (L : Y →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] Y) (S : V → V → Y) (φ : V) (p : Y →L[ℝ] Z) : Prop where
  hC : 1 ≤ C
  hη : 0 ≤ η
  hη1 : η ≤ famC C
  hζ : 0 ≤ ζ
  hζ1 : ζ ≤ famC C
  hc : ∀ a, ‖c a‖ ≤ C * ‖a‖
  hL : ∀ a, ‖L a‖ ≤ C * ‖a‖
  hB : ∀ v w, ‖B v w‖ ≤ C * (‖v‖ * ‖w‖)
  hS0 : ‖S 0 φ‖ ≤ C * ζ
  hS : ∀ u u' w w', ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 →
    ‖S u w - S u' w'‖ ≤ C * ζ * (‖u - u'‖ + ‖w - w'‖)
  hφ : ‖φ‖ ≤ 1
  hp : ∀ a, ‖p a‖ ≤ C * ‖a‖

/-- A solution in the ball. -/
structure FSol (C η : ℝ) (c : Z →L[ℝ] V) (L : Y →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] Y) (S : V → V → Y) (φ : V) (p : Y →L[ℝ] Z) (u₀ : V)
    (x : Z × Y) : Prop where
  ns : 8 * C ^ 2 * ‖x.1‖ ≤ 1
  ne : ‖x.2‖ ≤ 1
  es : x.1 = -p (η • B (u₀ + c x.1) (L x.2) + S (u₀ + c x.1) (φ + η • L x.2))
  ee : x.2 = -(B (u₀ + c x.1) (φ + η • L x.2) + S (u₀ + c x.1) (φ + η • L x.2))

variable {C η ζ : ℝ} {c : Z →L[ℝ] V} {L : Y →L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] Y} {S : V → V → Y} {φ : V} {p : Y →L[ℝ] Z}

/-- The right-hand side of the system. -/
noncomputable def famF (η : ℝ) (c : Z →L[ℝ] V) (L : Y →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] Y) (S : V → V → Y) (φ : V) (p : Y →L[ℝ] Z) (u₀ : V)
    (x : Z × Y) : Z × Y :=
  (-p (η • B (u₀ + c x.1) (L x.2) + S (u₀ + c x.1) (φ + η • L x.2)),
    -(B (u₀ + c x.1) (φ + η • L x.2) + S (u₀ + c x.1) (φ + η • L x.2)))

namespace FSys
variable (H : FSys C η ζ c L B S φ p)
include H

lemma C0 : 0 < C := by linarith [H.hC]

lemma small {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ famC C) {i : ℕ} (hi : i ≤ 6) :
    C ^ i * t ≤ 1 / 1024 := by
  have := H.C0
  calc _ ≤ C ^ 6 * famC C := mul_le_mul (pow_le_pow_right₀ H.hC hi) ht h0 (by positivity)
    _ = _ := by unfold famC; field_simp

/-- The base bounds on the ball. -/
lemma base {u₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) {x : Z × Y} (h1 : 8 * C ^ 2 * ‖x.1‖ ≤ 1)
    (h2 : ‖x.2‖ ≤ 1) : ‖u₀ + c x.1‖ ≤ 1 ∧ ‖φ + η • L x.2‖ ≤ 2 ∧ ‖L x.2‖ ≤ C := by
  have C0 := H.C0
  have hC := H.hC
  have a1 := H.hc x.1
  have a2 : ‖L x.2‖ ≤ C := (H.hL x.2).trans (mul_le_of_le_one_right C0.le h2)
  have a3 := H.small H.hη H.hη1 (i := 1) (by norm_num)
  have b1 : ‖u₀‖ ≤ C * ‖u₀‖ := le_mul_of_one_le_left (norm_nonneg _) hC
  have b2 : C * ‖x.1‖ ≤ C ^ 2 * ‖x.1‖ := by gcongr; exact le_self_pow₀ hC (by norm_num)
  refine ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans ?_, a2⟩
  rw [norm_smul_pos H.hη]
  have : η * ‖L x.2‖ ≤ η * C := by gcongr; exact H.hη
  have := H.hφ
  linarith

/-- The Lipschitz estimate of the first component. -/
lemma lip₁ {u₀ v₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) (h0' : 8 * C * ‖v₀‖ ≤ 1) {x y : Z × Y}
    (h1 : 8 * C ^ 2 * ‖x.1‖ ≤ 1) (h2 : ‖x.2‖ ≤ 1) (h1' : 8 * C ^ 2 * ‖y.1‖ ≤ 1)
    (h2' : ‖y.2‖ ≤ 1) {N : ℝ} (n1 : 8 * C ^ 2 * ‖x.1 - y.1‖ ≤ N) (n2 : ‖x.2 - y.2‖ ≤ N) :
    8 * C ^ 2 * ‖(famF η c L B S φ p u₀ x).1 - (famF η c L B S φ p v₀ y).1‖ ≤
        ‖u₀ - v₀‖ + 1 / 2 * N ∧
      ‖(famF η c L B S φ p u₀ x).2 - (famF η c L B S φ p v₀ y).2‖ ≤
        3 * C * ‖u₀ - v₀‖ + 1 / 2 * N := by
  have C0 := H.C0
  have hC := H.hC
  obtain ⟨u1, w1, l1⟩ := H.base h0 h1 h2
  obtain ⟨u1', w1', l1'⟩ := H.base h0' h1' h2'
  set u := u₀ + c x.1 with hu
  set u' := v₀ + c y.1 with hu'
  set w := φ + η • L x.2 with hw
  set w' := φ + η • L y.2 with hw'
  set D := ‖u₀ - v₀‖ with hD
  have D0 : 0 ≤ D := norm_nonneg _
  have N0 : 0 ≤ N := (norm_nonneg _).trans n2
  set M := C ^ 2 * ‖x.1 - y.1‖ with hM
  have M0 : 0 ≤ M := by positivity
  have du : C * ‖u - u'‖ ≤ C * D + M := by
    have : u - u' = (u₀ - v₀) + c (x.1 - y.1) := by rw [hu, hu', map_sub]; abel
    rw [this]
    have := (norm_add_le (u₀ - v₀) (c (x.1 - y.1))).trans (add_le_add_right (H.hc _) _)
    calc _ ≤ C * (D + C * ‖x.1 - y.1‖) := by gcongr
      _ = _ := by rw [hM]; ring
  have dl : ‖L x.2 - L y.2‖ ≤ C * N := by
    rw [← map_sub]; exact (H.hL _).trans (by gcongr)
  have dw : ‖w - w'‖ ≤ η * (C * N) := by
    have : w - w' = η • (L x.2 - L y.2) := by rw [hw, hw', smul_sub]; abel
    rw [this, norm_smul_pos H.hη]; exact mul_le_mul_of_nonneg_left dl H.hη
  have e1 := H.small H.hη H.hη1 (i := 1) (by norm_num)
  have e2 := H.small H.hη H.hη1 (i := 2) (by norm_num)
  have e3 := H.small H.hη H.hη1 (i := 5) (by norm_num)
  have z1 := H.small H.hζ H.hζ1 (i := 0) (by norm_num)
  have z2 := H.small H.hζ H.hζ1 (i := 3) (by norm_num)
  have z3 := H.small H.hζ H.hζ1 (i := 4) (by norm_num)
  have hη := H.hη
  have hζ := H.hζ
  have η1 : η ≤ 1 := by have := H.small H.hη H.hη1 (i := 0) (by norm_num); simp at this; linarith
  -- the remainder
  have S1 : ‖S u w - S u' w'‖ ≤ ζ * (C * D + M) + ζ * (C * (1 * (C * N))) := by
    refine (H.hS _ _ _ _ (u1.trans one_le_two) (u1'.trans one_le_two) w1 w1').trans ?_
    have : ‖w - w'‖ ≤ 1 * (C * N) := dw.trans (by gcongr)
    calc _ = ζ * (C * ‖u - u'‖) + ζ * (C * ‖w - w'‖) := by ring
      _ ≤ _ := by gcongr
  -- the two bilinear terms
  have B1 : ‖B u (L x.2) - B u' (L y.2)‖ ≤ (C * D + M) * C + C * (C * N) := by
    have : B u (L x.2) - B u' (L y.2) = B (u - u') (L x.2) + B u' (L x.2 - L y.2) := by
      rw [map_sub, map_sub, sub_apply]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((H.hB _ _).trans ?_) ((H.hB _ _).trans ?_))
    · rw [← mul_assoc]; gcongr
    · calc _ ≤ C * (1 * (C * N)) := by gcongr
        _ = _ := by ring
  have B2 : ‖B u w - B u' w'‖ ≤ (C * D + M) * 2 + C * (η * (C * N)) := by
    have : B u w - B u' w' = B (u - u') w + B u' (w - w') := by
      rw [map_sub, map_sub, sub_apply]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((H.hB _ _).trans ?_) ((H.hB _ _).trans ?_))
    · rw [← mul_assoc]; gcongr
    · calc _ ≤ C * (1 * (η * (C * N))) := by gcongr
        _ = _ := by ring
  have hMN : M ≤ N / 8 := by linarith
  constructor
  · have e : (famF η c L B S φ p u₀ x).1 - (famF η c L B S φ p v₀ y).1 =
        -p (η • (B u (L x.2) - B u' (L y.2)) + (S u w - S u' w')) := by
      simp only [famF, ← hu, ← hu', ← hw, ← hw']
      rw [neg_sub_neg, ← map_sub, ← map_neg]
      congr 1
      rw [smul_sub]; abel
    rw [e, norm_neg]
    calc _ ≤ 8 * C ^ 2 * (C * (η * ((C * D + M) * C + C * (C * N)) +
          (ζ * (C * D + M) + ζ * (C * (1 * (C * N)))))) := by
          gcongr
          refine (H.hp _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ?_ S1)
          rw [norm_smul_pos hη]; gcongr
      _ = 8 * (C ^ 5 * η) * D + 8 * (C ^ 4 * η) * M + 8 * (C ^ 5 * η) * N +
          8 * (C ^ 4 * ζ) * D + 8 * (C ^ 3 * ζ) * M + 8 * (C ^ 5 * ζ) * N := by ring
      _ ≤ 8 * (1 / 1024) * D + 8 * (1 / 1024) * (N / 8) + 8 * (1 / 1024) * N +
          8 * (1 / 1024) * D + 8 * (1 / 1024) * (N / 8) + 8 * (1 / 1024) * N := by
          have := H.small H.hη H.hη1 (i := 4) (by norm_num)
          have := H.small H.hζ H.hζ1 (i := 5) (by norm_num)
          gcongr
      _ ≤ _ := by linarith
  · have e : (famF η c L B S φ p u₀ x).2 - (famF η c L B S φ p v₀ y).2 =
        -((B u w - B u' w') + (S u w - S u' w')) := by
      simp only [famF, ← hu, ← hu', ← hw, ← hw']; abel
    rw [e, norm_neg]
    have z4 := H.small H.hζ H.hζ1 (i := 2) (by norm_num)
    have z5 := H.small H.hζ H.hζ1 (i := 0) (by norm_num)
    rw [pow_zero, one_mul] at z5
    calc _ ≤ ((C * D + M) * 2 + C * (η * (C * N))) +
          (ζ * (C * D + M) + ζ * (C * (1 * (C * N)))) :=
          (norm_add_le _ _).trans (add_le_add B2 S1)
      _ = 2 * C * D + 2 * M + C ^ 2 * η * N + ζ * (C * D) + ζ * M + C ^ 2 * ζ * N := by ring
      _ ≤ 2 * C * D + 2 * (N / 8) + 1 / 1024 * N + 1 / 1024 * (C * D) + 1 / 1024 * (N / 8) +
          1 / 1024 * N := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C * D := by positivity
          linarith

/-- The map preserves the ball. -/
lemma maps {u₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) {x : Z × Y}
    (h1 : 8 * C ^ 2 * ‖x.1‖ ≤ 1) (h2 : ‖x.2‖ ≤ 1) :
    8 * C ^ 2 * ‖(famF η c L B S φ p u₀ x).1‖ ≤ 1 ∧ ‖(famF η c L B S φ p u₀ x).2‖ ≤ 1 := by
  have C0 := H.C0
  have hC := H.hC
  obtain ⟨a, b⟩ := H.lip₁ h0 h0 h1 h2 (y := 0) (by simp) (by simp) (N := 1) (by simpa using h1)
    (by simpa using h2)
  rw [sub_self, norm_zero, mul_zero, zero_add] at b
  rw [sub_self, norm_zero, zero_add] at a
  have u1 : ‖u₀‖ ≤ 1 := by
    have : ‖u₀‖ ≤ C * ‖u₀‖ := le_mul_of_one_le_left (norm_nonneg _) hC
    linarith [norm_nonneg u₀]
  have S1 : ‖S u₀ φ‖ ≤ 2 * C * ζ := by
    have h1 := H.hS u₀ 0 φ φ (by linarith) (by simp) (by linarith [H.hφ]) (by linarith [H.hφ])
    rw [sub_self, norm_zero, add_zero, sub_zero] at h1
    have h2 := norm_sub_norm_le (S u₀ φ) (S 0 φ)
    have h3 : C * ζ * ‖u₀‖ ≤ C * ζ * 1 :=
      mul_le_mul_of_nonneg_left u1 (mul_nonneg C0.le H.hζ)
    linarith [H.hS0]
  have hζ := H.hζ
  constructor
  · have e : 8 * C ^ 2 * ‖(famF η c L B S φ p u₀ 0).1‖ ≤ 1 / 2 := by
      have : (famF η c L B S φ p u₀ 0).1 = -p (S u₀ φ) := by simp [famF]
      rw [this, norm_neg]
      calc _ ≤ 8 * C ^ 2 * (C * (2 * C * ζ)) := by
            gcongr; exact (H.hp _).trans (by gcongr)
        _ = 16 * (C ^ 4 * ζ) := by ring
        _ ≤ _ := by linarith [H.small H.hζ H.hζ1 (i := 4) (by norm_num)]
    have t := norm_sub_norm_le (famF η c L B S φ p u₀ x).1 (famF η c L B S φ p u₀ 0).1
    have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 8 * C ^ 2)
    linarith
  · have e : ‖(famF η c L B S φ p u₀ 0).2‖ ≤ 1 / 2 := by
      have : (famF η c L B S φ p u₀ 0).2 = -(B u₀ φ + S u₀ φ) := by simp [famF]
      rw [this, norm_neg]
      have b1 : ‖B u₀ φ‖ ≤ C * ‖u₀‖ := (H.hB _ _).trans (by
        gcongr; exact mul_le_of_le_one_right (norm_nonneg _) H.hφ)
      have := H.small H.hζ H.hζ1 (i := 1) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
    have t := norm_sub_norm_le (famF η c L B S φ p u₀ x).2 (famF η c L B S φ p u₀ 0).2
    linarith

/-- Lipschitz dependence, and hence uniqueness. -/
theorem sol_dist {u₀ v₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) (h0' : 8 * C * ‖v₀‖ ≤ 1) {x y : Z × Y}
    (hx : FSol C η c L B S φ p u₀ x) (hy : FSol C η c L B S φ p v₀ y) :
    ‖x.1 - y.1‖ ≤ 6 * C * ‖u₀ - v₀‖ ∧ ‖x.2 - y.2‖ ≤ 6 * C * ‖u₀ - v₀‖ := by
  have C0 := H.C0
  have hC := H.hC
  set N := max (8 * C ^ 2 * ‖x.1 - y.1‖) ‖x.2 - y.2‖ with hN
  obtain ⟨a, b⟩ := H.lip₁ h0 h0' hx.ns hx.ne hy.ns hy.ne (le_max_left _ _) (le_max_right _ _)
  have ex : famF η c L B S φ p u₀ x = x := Prod.ext hx.es.symm hx.ee.symm
  have ey : famF η c L B S φ p v₀ y = y := Prod.ext hy.es.symm hy.ee.symm
  rw [ex, ey, ← hN] at a b
  have D0 := norm_nonneg (u₀ - v₀)
  have : ‖u₀ - v₀‖ ≤ 3 * C * ‖u₀ - v₀‖ := le_mul_of_one_le_left D0 (by linarith)
  have hN2 : N ≤ 3 * C * ‖u₀ - v₀‖ + 1 / 2 * N := max_le (by linarith) b
  have hN3 : N ≤ 6 * C * ‖u₀ - v₀‖ := by linarith
  refine ⟨?_, (le_max_right _ _).trans hN3⟩
  have : ‖x.1 - y.1‖ ≤ 8 * C ^ 2 * ‖x.1 - y.1‖ := by
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    have := one_le_pow₀ (n := 2) hC
    linarith
  exact this.trans ((le_max_left _ _).trans hN3)

theorem sol_unique {u₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) {x y : Z × Y}
    (hx : FSol C η c L B S φ p u₀ x) (hy : FSol C η c L B S φ p u₀ y) : x = y := by
  obtain ⟨a, b⟩ := H.sol_dist h0 h0 hx hy
  rw [sub_self, norm_zero, mul_zero] at a b
  exact Prod.ext (sub_eq_zero.mp (norm_le_zero_iff.mp a)) (sub_eq_zero.mp (norm_le_zero_iff.mp b))

/-- Existence. -/
theorem exists_sol {u₀ : V} (h0 : 8 * C * ‖u₀‖ ≤ 1) : ∃ x, FSol C η c L B S φ p u₀ x := by
  have C0 := H.C0
  set k : ℝ := 8 * C ^ 2 with hk
  have k0 : 0 < k := by positivity
  let T : Z × Y → Z × Y := fun x => (k⁻¹ • x.1, x.2)
  let T' : Z × Y → Z × Y := fun x => (k • x.1, x.2)
  have TT : ∀ x, T (T' x) = x := fun x => Prod.ext (inv_smul_smul₀ k0.ne' _) rfl
  have n1 : ∀ z : Z, k * ‖k⁻¹ • z‖ = ‖z‖ := fun z => by
    rw [norm_smul_pos (by positivity)]; field_simp
  obtain ⟨x, hx, hfix⟩ : ∃ x : Z × Y, ‖x‖ ≤ 1 ∧ T' (famF η c L B S φ p u₀ (T x)) = x := by
    have hm : MapsTo (fun x => T' (famF η c L B S φ p u₀ (T x))) (Metric.closedBall 0 1)
        (Metric.closedBall 0 1) := fun x hx => by
      rw [mem_closedBall_zero_iff] at hx ⊢
      obtain ⟨a, b⟩ := H.maps h0 (x := T x) ((n1 _).trans_le ((norm_fst_le x).trans hx))
        ((norm_snd_le x).trans hx)
      refine max_le ?_ b
      simp only [T']; rw [norm_smul_pos k0.le]; exact a
    have hc : ContractingWith (1 / 2 : NNReal) (hm.restrict _ _ _) := by
      refine ⟨by
        rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      have hx := mem_closedBall_zero_iff.mp x.2
      have hy := mem_closedBall_zero_iff.mp y.2
      obtain ⟨a, b⟩ := H.lip₁ h0 h0 (x := T x) (y := T y) (N := ‖(x : Z × Y) - (y : Z × Y)‖)
        ((n1 _).trans_le ((norm_fst_le (x : Z × Y)).trans hx))
        ((norm_snd_le (x : Z × Y)).trans hx)
        ((n1 _).trans_le ((norm_fst_le (y : Z × Y)).trans hy))
        ((norm_snd_le (y : Z × Y)).trans hy)
        (by
          simp only [T]; rw [← smul_sub]
          exact (n1 _).trans_le (norm_fst_le ((x : Z × Y) - (y : Z × Y))))
        (norm_snd_le ((x : Z × Y) - (y : Z × Y)))
      rw [sub_self, norm_zero, mul_zero, zero_add] at b
      rw [sub_self, norm_zero, zero_add] at a
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      refine max_le ?_ b
      simp only [T', MapsTo.val_restrict_apply, Prod.fst_sub]
      rw [← smul_sub, norm_smul_pos k0.le]; exact a
    obtain ⟨y, hy, h, -⟩ := hc.exists_fixedPoint' (x := 0) Metric.isClosed_closedBall.isComplete
      hm (by simp) (edist_ne_top _ _)
    exact ⟨y, mem_closedBall_zero_iff.mp hy, h⟩
  have fx : famF η c L B S φ p u₀ (T x) = T x := by
    have := congrArg T hfix
    rwa [show T (T' (famF η c L B S φ p u₀ (T x))) = famF η c L B S φ p u₀ (T x) from TT _]
      at this
  exact ⟨T x, (n1 _).trans_le ((norm_fst_le x).trans hx), (norm_snd_le x).trans hx,
    (congrArg Prod.fst fx).symm, (congrArg Prod.snd fx).symm⟩

end FSys
end
end FixedWidths
