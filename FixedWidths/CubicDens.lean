module

public import FixedWidths.CubicPoint
public import FixedWidths.CubicInt
public import FixedWidths.Remainder

@[expose] public section

/-!
# The density of a disc perturbed in one even degree, to third order
-/

open Real MeasureTheory Set

namespace FixedWidths

open Cub

lemma abs_sin_two_mul_le (m : ℕ) (u : ℝ) : |sin (2 * m * u)| ≤ 2 * m * |cos u| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : sin (2 * ((m + 1 : ℕ):ℝ) * u) =
        sin (2 * m * u) * cos (2 * u) + cos (2 * m * u) * (2 * sin u * cos u) := by
      rw [← sin_two_mul, ← sin_add]; congr 1; push_cast; ring
    rw [e]
    calc _ ≤ |sin (2 * m * u)| * |cos (2 * u)| + |cos (2 * m * u)| * (2 * |sin u| * |cos u|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * m * |cos u| * 1 + 1 * (2 * 1 * |cos u|) := by
          have := abs_cos_le_one (2 * u); have := abs_cos_le_one (2 * m * u)
          have := abs_sin_le_one u
          gcongr
      _ = _ := by push_cast; ring

section
variable (j r C S k l c d : ℝ)
/-- The first order term. -/
noncomputable def q1 : ℝ := 4 * (2 * r * (C * X j C S k l c d) * (2 * C ^ 2) +
  C ^ 2 * (Be j C S k l c d + 2 * C ^ 2 * ((1 - j ^ 2) * (U k l c d + c))))
/-- The second order term. -/
noncomputable def q2 : ℝ := 4 * ((r * N2 j C S k l c d + 2 * r * (r - 1) * X j C S k l c d ^ 2) *
    (2 * C ^ 2) +
  2 * r * (C * X j C S k l c d) *
    (Be j C S k l c d + 2 * C ^ 2 * ((1 - j ^ 2) * (U k l c d + c))) +
  C ^ 2 * (Be j C S k l c d * ((1 - j ^ 2) * (U k l c d + c)) +
    2 * C ^ 2 * ((1 - j ^ 2) ^ 2 * (U k l c d * c))))

variable {j r C S k l c d} {x e : ℝ} (hX : X j C S k l c d = C * x) (hY : Y j C S k l c d = C * e)
include hX hY
lemma q1_eq : 4 * C ^ 2 * m1 r (1 - j ^ 2) x e C S (U k l c d) c = q1 j r C S k l c d := by
  simp only [q1, m1, Be, hX, hY]; ring
lemma q2_eq : 4 * C ^ 2 * m2 r (1 - j ^ 2) x e C S (U k l c d) c = q2 j r C S k l c d := by
  simp only [q2, m2, Be, N2, hX, hY]; ring
lemma q3_eq : 4 * C ^ 2 * m3 r (1 - j ^ 2) x e C S (U k l c d) c = q3 j r C S k l c d := by
  simp only [q3, m3, P1, P2, P3, P4, P5, P6, P7, P8, P9, Be, N2, hX, hY]; ring
end

lemma abs_XY_le {n h : ℕ} (hn : n = 2 * h) (h1 : 1 ≤ n) (s a : ℝ) :
    |X n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos a) (sin a)| ≤
      (1 + 3 * (n:ℝ) ^ 2) * |cos (s / 2)| ∧
    |Y n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos a) (sin a)| ≤
      (1 + 3 * (n:ℝ) ^ 2) * |cos (s / 2)| := by
  have hσ := abs_sin_two_mul_le h (s / 2)
  have e0 : 2 * (h:ℝ) = n := by rw [hn]; push_cast; ring
  rw [e0] at hσ
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have eU : U (cos (n * s)) (sin (n * s)) (cos a) (sin a) = cos (a + n * s) := by
    rw [U, cos_add]
  have e1 : sin a * cos (n * s) + cos a * sin (n * s) - sin a =
      2 * sin (n * (s / 2)) * cos (a + n * (s / 2)) := by
    rw [← sin_add, sin_sub_sin]; congr 2 <;> ring_nf
  have e2 : cos a - cos (a + n * s) = 2 * sin (n * (s / 2)) * sin (a + n * (s / 2)) := by
    have : cos a - cos (a + n * s) = -(cos (a + n * s) - cos a) := by ring
    rw [this, cos_sub_cos]; ring_nf
  have c0 := abs_nonneg (cos (s / 2))
  have o : ∀ u v w : ℝ, |2 * sin (n * (s / 2)) * u| ≤ 2 * (n * |cos (s / 2)|) * |u| := fun u _ _ => by
    rw [abs_mul, abs_mul, abs_two]; gcongr
  constructor
  · rw [X, eU, e1, abs_div, abs_two, div_le_iff₀ two_pos]
    calc _ ≤ |cos (a + n * s) + cos a| * |cos (s / 2)| +
          n * |2 * sin (n * (s / 2)) * cos (a + n * (s / 2))| * |sin (s / 2)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul (n:ℝ), Nat.abs_cast]
      _ ≤ (1 + 1) * |cos (s / 2)| + n * (2 * (n * |cos (s / 2)|) * 1) * 1 := by
          have a1 := (abs_add_le (cos (a + n * s)) (cos a)).trans
            (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))
          have a2 := (o (cos (a + n * (s / 2))) 0 0).trans
            (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity))
          have a3 := abs_sin_le_one (s / 2)
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) c0]
  · rw [Y, eU, e2, abs_div, abs_two, div_le_iff₀ two_pos]
    calc _ ≤ |2 * sin (n * (s / 2)) * sin (a + n * (s / 2))| * |sin (s / 2)| +
          n * |sin (a + n * s) + sin a| * |cos (s / 2)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul _ (sin (s / 2)), abs_mul _ (cos (s / 2)), abs_mul (n:ℝ), Nat.abs_cast,
            sin_add a (n * s)]
      _ ≤ 2 * (n * |cos (s / 2)|) * 1 * 1 + n * (1 + 1) * |cos (s / 2)| := by
          have a1 := (abs_add_le (sin (a + n * s)) (sin a)).trans
            (add_le_add (abs_sin_le_one _) (abs_sin_le_one _))
          have a2 := (o (sin (a + n * (s / 2))) 0 0).trans
            (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity))
          have a3 := abs_sin_le_one (s / 2)
          gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ n - 1)
            (by linarith : (0:ℝ) ≤ n)) c0, mul_nonneg (sq_nonneg (n:ℝ)) c0]

lemma reg_sq {n h : ℕ} (hn : n = 2 * h) (h1 : 1 ≤ n) : Reg (n:ℝ) ((n:ℝ) ^ 2) := by
  have : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  constructor <;> nlinarith

section
variable {n h : ℕ} (hn : n = 2 * h) (h1 : 1 ≤ n) (x s t : ℝ)
include hn h1

lemma dens_n : nI n s (t • pt (mode n h 0) x s) =
    4 * ((cos (s / 2) + t / (n:ℝ) ^ 2 * X n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s))
        (cos (n * x)) (sin (n * x))) ^ 2 +
      (t / (n:ℝ) ^ 2 * Y n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s))
        (cos (n * x)) (sin (n * x))) ^ 2) ∧
    bI n s (t • pt (mode n h 0) x s) = 2 * cos (s / 2) ^ 2 + t / (n:ℝ) ^ 2 *
      Be n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x)) := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e0 : 2 * ((h:ℤ):ℝ) = n := by rw [hn]; push_cast; ring
  have h2 := cos_sq_add_sin_sq (s / 2)
  have h3 := cos_sq_add_sin_sq ((n:ℝ) * s)
  have e1 : cos s = cos (s / 2) ^ 2 - sin (s / 2) ^ 2 := by
    rw [← cos_two_mul']; congr 1; ring
  have e2 : sin s = 2 * sin (s / 2) * cos (s / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have b1 := beta_mode (j := n) (reg_sq hn h1) h (0:ℝ) x s
  have b2 := beta'_mode (j := n) (reg_sq hn h1) h (0:ℝ) x s
  simp only [e0, add_zero] at b1 b2
  have hb : bI n s (t • pt (mode n h 0) x s) = 2 * cos (s / 2) ^ 2 + t / (n:ℝ) ^ 2 *
      Be n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x)) := by
    rw [bI, map_smul, smul_eq_mul, b1, e1, e2]
    simp only [Be, X, Y, U]
    generalize cos (s / 2) = C at *
    generalize sin (s / 2) = S at *
    generalize cos ((n:ℝ) * s) = k at *
    generalize sin ((n:ℝ) * s) = l at *
    generalize cos ((n:ℝ) * x) = c at *
    generalize sin ((n:ℝ) * x) = d at *
    field_simp
    linear_combination (-(n:ℝ) ^ 2 - t * (c * k - d * l)) * h2
  refine ⟨?_, hb⟩
  have hb' : bI' n s (t • pt (mode n h 0) x s) = -(2 * sin (s / 2) * cos (s / 2)) -
      t / (n:ℝ) ^ 2 * (2 * (sin (s / 2) * X n (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s))
        (cos (n * x)) (sin (n * x)) + cos (s / 2) * Y n (cos (s / 2)) (sin (s / 2)) (cos (n * s))
          (sin (n * s)) (cos (n * x)) (sin (n * x)))) := by
    rw [bI', map_smul, smul_eq_mul, b2, e1, e2]
    simp only [X, Y, U]
    generalize cos (s / 2) = C at *
    generalize sin (s / 2) = S at *
    generalize cos ((n:ℝ) * s) = k at *
    generalize sin ((n:ℝ) * s) = l at *
    generalize cos ((n:ℝ) * x) = c at *
    generalize sin ((n:ℝ) * x) = d at *
    field_simp
    linear_combination (t * n * (d * k + c * l)) * h2
  rw [nI, hb, hb']
  simp only [Be]
  generalize X _ _ _ _ _ _ _ = X at *
  generalize Y _ _ _ _ _ _ _ = Y at *
  generalize t / (n:ℝ) ^ 2 = e at *
  linear_combination 4 * ((cos (s / 2) + e * X) ^ 2 + (e * Y) ^ 2) * h2

lemma dens_r : rhoA n (t • pt (mode n h 0) x s) = t / (n:ℝ) ^ 2 * ((1 - (n:ℝ) ^ 2) *
      U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))) ∧
    rhoT n (t • pt (mode n h 0) x s) = t / (n:ℝ) ^ 2 * ((1 - (n:ℝ) ^ 2) * cos (n * x)) := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e0 : 2 * ((h:ℤ):ℝ) = n := by rw [hn]; push_cast; ring
  constructor
  · rw [map_smul, smul_eq_mul, rhoA_apply]
    have : (pt (mode n h 0) x s).2 = mode n h 0 ((x + s : ℝ) : Circ) := rfl
    rw [this, mode_coe]
    simp only [e0, add_zero, U]
    rw [show (n:ℝ) * (x + s) = n * x + n * s by ring, cos_add]; field_simp; ring
  · rw [map_smul, smul_eq_mul, rhoT_mode (reg_sq hn h1)]
    simp only [e0, add_zero]; field_simp
end

/-- The polynomial terms along the direction `x`. -/
noncomputable def qx (n : ℕ) (q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  q (cos (s / 2)) (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))

/-- The expansion of the density at one pair of directions. -/
theorem dens_taylor {n : ℕ} (hn : Even n) (h1 : 1 ≤ n) (R : ℝ) (hR : 0 ≤ R) :
    ∃ A, 0 ≤ A ∧ ∃ t₀ > 0, ∀ r, 1 < r → r ≤ R → ∀ h : ℕ, n = 2 * h → ∀ x s t : ℝ, |t| ≤ t₀ →
      |fI n r s (t • pt (mode n h 0) x s) - (2 + 2 * cos s) ^ (r - 1) *
        (8 * cos (s / 2) ^ 4 + t / (n:ℝ) ^ 2 * qx n (q1 n r) x s +
          (t / (n:ℝ) ^ 2) ^ 2 * qx n (q2 n r) x s + (t / (n:ℝ) ^ 2) ^ 3 * qx n (q3 n r) x s)| ≤
      A * 4 ^ r * t ^ 4 := by
  set K : ℝ := 1 + 3 * (n:ℝ) ^ 2 with hK
  have K1 : 1 ≤ K := by rw [hK]; nlinarith [sq_nonneg (n:ℝ)]
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have n2 : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ n1
  obtain ⟨A, A0, t₀, ht₀, H⟩ := point_taylor R K hR K1
  refine ⟨A, A0, t₀, ht₀, fun r hr hrR h hnh x s t ht => ?_⟩
  obtain ⟨hX, hY⟩ := abs_XY_le hnh h1 s (n * x)
  obtain ⟨d1, d2⟩ := dens_n hnh h1 x s t
  obtain ⟨d3, d4⟩ := dens_r hnh h1 x s t
  have bs : 2 + 2 * cos s = 4 * cos (s / 2) ^ 2 := by
    rw [show cos s = cos (2 * (s / 2)) by ring_nf, cos_two_mul]; ring
  have C1 := abs_cos_le_one (s / 2)
  have S1 := abs_sin_le_one (s / 2)
  have hUe : U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x)) = cos (n * x + n * s) := by
    rw [U, cos_add]
  have U1 : |U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))| ≤ 1 := by
    rw [hUe]; exact abs_cos_le_one _
  have t2 : |t / (n:ℝ) ^ 2| ≤ |t| := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) ^ 2)]
    exact div_le_self (abs_nonneg _) n2
  have t4 : (t / (n:ℝ) ^ 2) ^ 4 ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) t2 4
    rwa [← abs_pow, ← abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this
  unfold fI qx
  rw [d1, d2, d3, d4, bs]
  generalize t / (n:ℝ) ^ 2 = e at *
  by_cases hC : cos (s / 2) = 0
  · rw [hC] at hX hY ⊢
    simp only [abs_zero, mul_zero, abs_nonpos_iff] at hX hY
    rw [hX, hY]
    have z1 : (0:ℝ) ^ r = 0 := zero_rpow (by linarith)
    have z2 : (0:ℝ) ^ (r - 1) = 0 := zero_rpow (by linarith)
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, z1, z2,
      zero_mul, sub_zero, abs_zero]
    positivity
  set C := cos (s / 2) with hCd
  have C0 : 0 < |C| := abs_pos.2 hC
  obtain ⟨X', eX⟩ : ∃ y, X n C (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos (n * x))
      (sin (n * x)) = C * y := ⟨_, (mul_div_cancel₀ _ hC).symm⟩
  obtain ⟨Y', eY⟩ : ∃ y, Y n C (sin (s / 2)) (cos (n * s)) (sin (n * s)) (cos (n * x))
      (sin (n * x)) = C * y := ⟨_, (mul_div_cancel₀ _ hC).symm⟩
  rw [eX, abs_mul, mul_comm] at hX
  rw [eY, abs_mul, mul_comm] at hY
  have hX' := le_of_mul_le_mul_right hX C0
  have hY' := le_of_mul_le_mul_right hY C0
  have B0 : 0 < 4 * C ^ 2 := by positivity
  have ha : |1 - (n:ℝ) ^ 2| ≤ K := by rw [abs_le]; constructor <;> nlinarith
  have M := H r ⟨by linarith, hrR⟩ (1 - (n:ℝ) ^ 2) X' Y' C (sin (s / 2)) _ (cos (n * x)) e ha hX' hY'
    C1 S1 U1 (abs_cos_le_one _) (t2.trans ht)
  have hy : 0 ≤ 1 + fy X' Y' e := by
    have : 1 + fy X' Y' e = (1 + e * X') ^ 2 + (e * Y') ^ 2 := by unfold fy; ring
    rw [this]; positivity
  have en : 4 * ((C + e * (C * X')) ^ 2 + (e * (C * Y')) ^ 2) = 4 * C ^ 2 * (1 + fy X' Y' e) := by
    unfold fy; ring
  have eB : (4 * C ^ 2) ^ r = (4 * C ^ 2) ^ (r - 1) * (4 * C ^ 2) := by
    rw [← rpow_add_one B0.ne']; simp
  rw [← q1_eq eX eY, ← q2_eq eX eY, ← q3_eq eX eY, Be, eX, eY, en, mul_rpow B0.le hy]

  calc _ = |(4 * C ^ 2) ^ r * ((1 + fy X' Y' e) ^ r * fB (1 - (n:ℝ) ^ 2) X' Y' C (sin (s / 2))
        (U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))) (cos (n * x)) e -
        (2 * C ^ 2 + e * m1 r (1 - (n:ℝ) ^ 2) X' Y' C (sin (s / 2))
          (U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))) (cos (n * x)) +
        e ^ 2 * m2 r (1 - (n:ℝ) ^ 2) X' Y' C (sin (s / 2))
          (U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))) (cos (n * x)) +
        e ^ 3 * m3 r (1 - (n:ℝ) ^ 2) X' Y' C (sin (s / 2))
          (U (cos (n * s)) (sin (n * s)) (cos (n * x)) (sin (n * x))) (cos (n * x))))| := by
        congr 1
        rw [eB]
        generalize (4 * C ^ 2) ^ (r - 1) = W
        generalize (1 + fy X' Y' e) ^ r = V
        unfold fB; ring
    _ ≤ 4 ^ r * (A * t ^ 4) := by
        rw [abs_mul, abs_of_nonneg (rpow_nonneg B0.le _)]
        have b4 : 4 * C ^ 2 ≤ 4 := by
          have : C ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) C1
          linarith
        have := rpow_le_rpow B0.le b4 (by linarith : 0 ≤ r)
        exact mul_le_mul this (M.trans (by gcongr)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end FixedWidths
