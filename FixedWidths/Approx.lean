module

public import FixedWidths.Defs

@[expose] public section

/-!
# Simultaneous approximation with even denominators

The error `r_j = max_i dist (j (θ_i - θ_0) / π, ℤ)` of a finite set of directions, a set of
directions which is badly approximable, and the pigeonhole bound along infinitely many even `j`.
-/

open Real Finset

namespace FixedWidths

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le (x : ℝ) (n : ℤ) : distInt x ≤ |x - n| := round_le x n

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

@[simp] lemma distInt_zero : distInt 0 = 0 := by simp [distInt]

lemma distInt_eq_zero {x : ℝ} : distInt x = 0 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro h; exact ⟨round x, by have := abs_eq_zero.mp h; linarith⟩
  · rintro ⟨n, rfl⟩; simp [distInt]

lemma distInt_sub_int (x : ℝ) (n : ℤ) : distInt (x - n) = distInt x := by
  simp [distInt, round_sub_intCast]

section resonance

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ) (j : ℕ)

lemma le_resonance (i : Fin k) : distInt (j * ((θ i - θ 0) / π)) ≤ resonance θ j :=
  le_ciSup (f := fun i => distInt (j * ((θ i - θ 0) / π))) (Set.finite_range _).bddAbove i

lemma resonance_le {M : ℝ} (h : ∀ i, distInt (j * ((θ i - θ 0) / π)) ≤ M) : resonance θ j ≤ M :=
  ciSup_le h

lemma resonance_nonneg : 0 ≤ resonance θ j := (distInt_nonneg _).trans (le_resonance θ j 0)

lemma resonance_le_half : resonance θ j ≤ 1 / 2 := resonance_le θ j fun _ => distInt_le_half _

lemma exists_eq_resonance : ∃ i, distInt (j * ((θ i - θ 0) / π)) = resonance θ j :=
  exists_eq_ciSup_of_finite (f := fun i => distInt (j * ((θ i - θ 0) / π)))

lemma resonance_eq_zero : resonance θ j = 0 ↔ ∀ i, ∃ n : ℤ, j * ((θ i - θ 0) / π) = n := by
  constructor
  · intro h i
    exact distInt_eq_zero.mp (le_antisymm (h ▸ le_resonance θ j i) (distInt_nonneg _))
  · intro h
    exact le_antisymm (resonance_le θ j fun i => (distInt_eq_zero.mpr (h i)).le)
      (resonance_nonneg θ j)

lemma resonance_mul_eq_zero (h : resonance θ j = 0) (m : ℕ) : resonance θ (m * j) = 0 := by
  rw [resonance_eq_zero] at h ⊢
  intro i
  obtain ⟨n, hn⟩ := h i
  exact ⟨m * n, by push_cast; rw [mul_assoc, hn]⟩

end resonance

/-! ### A badly approximable set of directions -/

lemma irreducible_X_pow_sub_two {k : ℕ} (hk : k ≠ 0) :
    Irreducible (Polynomial.X ^ k - Polynomial.C (2:ℚ)) := by
  have hm : (Polynomial.X ^ k - Polynomial.C (2:ℤ)).Monic := Polynomial.monic_X_pow_sub_C _ hk
  have hZ : Irreducible (Polynomial.X ^ k - Polynomial.C (2:ℤ)) := by
    have hdeg : (Polynomial.X ^ k - Polynomial.C (2:ℤ)).natDegree = k :=
      Polynomial.natDegree_X_pow_sub_C _
    refine Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {(2:ℤ)}) ⟨?_, ?_, ?_⟩
      ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two) hm.isPrimitive
      (by rw [hdeg]; omega)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by omega), Polynomial.coeff_C]
      split <;> norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, ite_eq_right (by omega), Polynomial.coeff_C]
      norm_num
  have := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ
  rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at this

/-- The shift on sequences. -/
def shift : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun P n := P (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_pow (i : ℕ) (P : ℕ → ℚ) (n : ℕ) : (shift ^ i) P n = P (n + i) := by
  induction i generalizing P n with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_apply_eq_comp, ih]; simp [shift, add_assoc]

/-- The Hankel matrix of a nonzero sequence with `P (n + k) = 2 P n` is nonsingular. -/
lemma hankel_det_ne_zero {k : ℕ} (hk : k ≠ 0) (P : ℕ → ℤ) (hP : ∀ n, P (n + k) = 2 * P n)
    (h0 : P 0 ≠ 0) : (Matrix.of fun m i : Fin k => P (m + i)).det ≠ 0 := by
  intro hdet
  have hdetQ : (Matrix.of fun m i : Fin k => (P (m + i) : ℚ)).det = 0 := by
    have := congrArg (Int.castRingHom ℚ) hdet
    rw [RingHom.map_det] at this
    simpa [Matrix.map, RingHom.mapMatrix_apply] using this
  obtain ⟨c, hc, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  let Q : ℕ → ℚ := fun n => P n
  let f : Polynomial ℚ := ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hQk : ∀ n, Q (n + k) = 2 * Q n := fun n => by simp [Q, hP]
  have hf : Polynomial.aeval shift f Q = 0 := by
    have e : ∀ n, Polynomial.aeval shift f Q n = ∑ i : Fin k, c i * Q (n + i) := fun n => by
      simp [f, map_sum, LinearMap.sum_apply, Finset.sum_apply, shift_pow]
    have small : ∀ n, n < k → Polynomial.aeval shift f Q n = 0 := fun n hn => by
      rw [e]
      have := congrFun hv ⟨n, hn⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by simp [Q, mul_comm]
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < k
      · exact small n hn
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
        have h1 := ih m (by omega)
        rw [e] at h1 ⊢
        have : ∀ i : Fin k, c i * Q (k + m + i) = 2 * (c i * Q (m + i)) := fun i => by
          rw [show k + m + (i:ℕ) = m + i + k by ring, hQk]; ring
        simp_rw [this, ← Finset.mul_sum]
        simp only [Pi.zero_apply] at h1 ⊢
        rw [h1, mul_zero]
  have hg : Polynomial.aeval shift (Polynomial.X ^ k - Polynomial.C (2:ℚ)) Q = 0 := by
    funext n
    simp [shift_pow, hQk]
  have hf0 : f ≠ 0 := by
    intro h
    apply hc
    funext i
    have := congrArg (fun p : Polynomial ℚ => p.coeff (i:ℕ)) h
    simpa [f, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using this
  have hdeg : f.degree < k := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by
      exact WithBot.bot_lt_coe _)).mpr fun i _ => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.2)
  have hcop : IsCoprime (Polynomial.X ^ k - Polynomial.C (2:ℚ)) f := by
    refine ((irreducible_X_pow_sub_two hk).coprime_iff_not_dvd).mpr fun hd => ?_
    have := Polynomial.degree_le_of_dvd hd hf0
    rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hk)] at this
    exact absurd hdeg (not_lt.mpr this)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 := congrArg (fun p => Polynomial.aeval shift p Q) huv
  simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hf, hg, map_zero,
    add_zero, map_one, one_apply_eq_self] at h1
  have := congrFun h1 0
  simp only [Pi.zero_apply, Q] at this
  exact h0 (by exact_mod_cast this.symm)

/-- `j r^d` is bounded below for the numbers `β^i`, `β = 2^(1/(d+1))`. -/
lemma beta_bad (d : ℕ) {β : ℝ} (h1 : 1 ≤ β) (hβ : β ^ (d + 1) = 2) :
    ∃ c > 0, ∀ j : ℕ, 1 ≤ j → ∀ r : ℝ, 0 ≤ r →
      (∀ i ≤ d, distInt (j * β ^ i) ≤ r) → c ≤ j * r ^ d := by
  let k := d + 1
  refine ⟨(((d + 1).factorial : ℝ) * 4 * 6 ^ d)⁻¹, by positivity, fun j hj r hr hi => ?_⟩
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  let P : ℕ → ℤ := fun n => 2 ^ (n / k) * round (j * β ^ (n % k))
  have hk0 : 0 < k := Nat.succ_pos d
  have hP : ∀ n, P (n + k) = 2 * P n := fun n => by
    simp only [P, Nat.add_mod_right, Nat.add_div_right n hk0]; ring
  have hβn : ∀ n, β ^ n = 2 ^ (n / k) * β ^ (n % k) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [pow_add, pow_mul, hβ]
  have hβ0 : 0 ≤ β := by linarith
  have he : ∀ n < 2 * k, |(P n : ℝ) - j * β ^ n| ≤ 2 * r := fun n hn => by
    have a := hi (n % k) (Nat.lt_succ_iff.mp (Nat.mod_lt n hk0))
    have b : n / k ≤ 1 := by
      have := (Nat.div_lt_iff_lt_mul hk0).mpr hn; omega
    rw [hβn n]
    have : (P n : ℝ) - j * (2 ^ (n / k) * β ^ (n % k)) =
        -(2 ^ (n / k) * (j * β ^ (n % k) - round (j * β ^ (n % k)))) := by
      simp only [P]; push_cast; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (n / k))]
    have c : (2:ℝ) ^ (n / k) ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) b
    unfold distInt at a
    nlinarith [abs_nonneg (j * β ^ (n % k) - round (j * β ^ (n % k)) : ℝ)]
  have hP0 : P 0 ≠ 0 := by
    simp [P]; omega
  have hdet := hankel_det_ne_zero (Nat.succ_ne_zero d) P hP hP0
  have hdet1 : (1:ℝ) ≤ |(Matrix.of fun m i : Fin (d + 1) => (P (m + i) : ℝ)).det| := by
    have e : (Matrix.of fun m i : Fin (d + 1) => (P (m + i) : ℝ)).det =
        (((Matrix.of fun m i : Fin (d + 1) => P (m + i)).det : ℤ) : ℝ) := by
      have := RingHom.map_det (Int.castRingHom ℝ) (Matrix.of fun m i : Fin (d + 1) => P (m + i))
      rw [eq_intCast] at this
      rw [this]; rfl
    rw [e, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hdet
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun m i =>
    (P (m + i) : ℝ) - (if m = 0 then 0 else β ^ (m : ℕ)) * P i
  have hB : (Matrix.of fun m i : Fin (d + 1) => (P (m + i) : ℝ)).det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun m => if m = 0 then 0 else β ^ (m : ℕ)) 0 (by simp) fun m i => ?_
    simp [B]
  have hβ2 : ∀ n ≤ d + 1, β ^ n ≤ 2 := fun n hn => hβ ▸ pow_le_pow_right₀ h1 hn
  have hr2 : (r ⊓ (1/2)) ≤ 1/2 := inf_le_right
  -- entries of the first row
  have hrow0 : ∀ i, |B 0 i| ≤ 4 * j := fun i => by
    have a : (P i : ℝ) = round (j * β ^ (i:ℕ)) := by
      have : (i:ℕ) < k := i.2
      simp [P, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    have b := abs_sub_round (j * β ^ (i:ℕ))
    have c := hβ2 i (by have := i.2; omega)
    have hp : 0 ≤ β ^ (i:ℕ) := by positivity
    simp only [B, Matrix.of_apply, ite_true, zero_mul, sub_zero, Fin.val_zero, zero_add]
    rw [a]
    rw [abs_le] at b ⊢
    constructor <;> nlinarith
  have hrow : ∀ m : Fin d, ∀ i, |B m.succ i| ≤ 6 * r := fun m i => by
    have a := he (m.succ + i) (by have := m.succ.2; have := i.2; omega)
    have b := he i (by have := i.2; omega)
    have c := hβ2 m.succ (by have := m.succ.2; omega)
    have hp : 0 ≤ β ^ (m.succ:ℕ) := by positivity
    have e : B m.succ i = ((P (m.succ + i) : ℝ) - j * β ^ ((m.succ:ℕ) + i)) -
        β ^ (m.succ:ℕ) * ((P i : ℝ) - j * β ^ (i:ℕ)) := by
      simp only [B, Matrix.of_apply, ite_eq_right (Fin.succ_ne_zero m), pow_add]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith [mul_le_mul c b (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have hbound : |B.det| ≤ (d + 1).factorial * (4 * j * (6 * r) ^ d) := by
    rw [Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))),
        |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, B (σ i) i| ≤ 4 * j * (6 * r) ^ d := fun σ _ => by
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hs, one_mul, Finset.abs_prod,
        ← Equiv.prod_comp σ.symm (fun i => |B (σ i) i|)]
      simp only [Equiv.apply_symm_apply]
      rw [Fin.prod_univ_succ]
      refine mul_le_mul (hrow0 _) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      calc _ ≤ ∏ _m : Fin d, 6 * r := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun m _ => hrow m _
        _ = _ := by simp
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp [Fintype.card_perm]
  rw [hB] at hdet1
  have := hdet1.trans hbound
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1:ℝ) ≤ _ := this
    _ = _ := by rw [mul_pow]; ring

lemma root_bound {d : ℕ} (hd : d ≠ 0) {c x r : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h : c ≤ x * r ^ d) : c ^ (1 / (d:ℝ)) ≤ x ^ (1 / (d:ℝ)) * r := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  calc c ^ (1 / (d:ℝ)) ≤ (x * r ^ d) ^ (1 / (d:ℝ)) :=
        rpow_le_rpow hc.le h (by positivity)
    _ = _ := by
        rw [mul_rpow hx (by positivity), ← rpow_natCast r d, ← rpow_mul hr,
          mul_one_div_cancel hd', rpow_one]

/-- For every `k ≥ 2` there are `k` distinct directions whose differences are badly approximable. -/
theorem exists_badlyApproximable (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    ∃ θ : Fin k → ℝ, θ 0 = 0 ∧ DistinctDirections θ ∧ BadlyApproximable θ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd : d ≠ 0 := by omega
  let β : ℝ := 2 ^ (1 / ((d + 1 : ℕ) : ℝ))
  have hβ : β ^ (d + 1) = 2 := by
    simp only [β]
    rw [← rpow_natCast, ← rpow_mul (by norm_num), one_div_mul_cancel (by positivity), rpow_one]
  have h1 : 1 < β := one_lt_rpow (by norm_num) (by positivity)
  let θ : Fin (d + 1) → ℝ := fun i => π * (β ^ (i : ℕ) - 1)
  have hθ0 : θ 0 = 0 := by simp [θ]
  refine ⟨θ, hθ0, ?_, ?_⟩
  · intro i i' hne n h
    have e : β ^ (i:ℕ) - β ^ (i':ℕ) = n := by
      have : π * (β ^ (i:ℕ) - β ^ (i':ℕ)) = π * n := by simp only [θ] at h; linarith
      exact mul_left_cancel₀ pi_ne_zero this
    have hlt : ∀ i : Fin (d + 1), β ^ (i:ℕ) < 2 := fun i => hβ ▸ pow_lt_pow_right₀ h1 i.2
    have hge : ∀ i : Fin (d + 1), 1 ≤ β ^ (i:ℕ) := fun i => one_le_pow₀ h1.le
    have a1 := hlt i; have a2 := hlt i'; have b1 := hge i; have b2 := hge i'
    have n1 : (n:ℝ) < 1 := by linarith
    have n2 : (-1:ℝ) < n := by linarith
    have n0 : n = 0 := by
      have : n < 1 := by exact_mod_cast n1
      have : -1 < n := by exact_mod_cast n2
      omega
    rw [n0, Int.cast_zero, sub_eq_zero] at e
    exact hne (Fin.ext (pow_right_injective₀ (by linarith) h1.ne' e))
  · obtain ⟨c, hc, h⟩ := beta_bad d h1.le hβ
    refine ⟨c ^ (1 / (d:ℝ)), by positivity, fun j _ hj => ?_⟩
    have e : ((d + 1 : ℕ) : ℝ) - 1 = d := by push_cast; ring
    rw [e]
    refine root_bound hd hc (by positivity) (resonance_nonneg θ j)
      (h j (by omega) _ (resonance_nonneg θ j) fun i hi => ?_)
    have := le_resonance θ j ⟨i, by omega⟩
    have e2 : (j:ℝ) * ((θ ⟨i, by omega⟩ - θ 0) / π) = j * β ^ i - (j : ℤ) := by
      rw [hθ0]; simp only [θ]; field_simp; push_cast; ring
    rwa [e2, distInt_sub_int] at this

/-- Pigeonhole: even denominators at most `2 N^d` with error at most `1 / N`. -/
lemma exists_even_small {d : ℕ} (θ : Fin (d + 1) → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ j ≤ 2 * N ^ d ∧ resonance θ j ≤ 1 / N := by
  let α : Fin d → ℝ := fun i => (θ i.succ - θ 0) / π
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  let box : Fin (N ^ d + 1) → (Fin d → Fin N) := fun h i =>
    ⟨⌊N * Int.fract (2 * (h:ℕ) * α i)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hNR.le (Int.fract_nonneg _))]
      have := Int.fract_lt_one (2 * ((h:ℕ):ℝ) * α i)
      nlinarith⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hlt' : (a:ℕ) < b := hlt
  refine ⟨2 * (b - a), even_two_mul _, by omega, by have := b.2; omega, ?_⟩
  refine resonance_le θ _ fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · have h1 := congrArg Fin.val (congrFun he i)
    simp only [box] at h1
    set x := 2 * ((a:ℕ):ℝ) * α i with hx
    set y := 2 * ((b:ℕ):ℝ) * α i with hy
    have f1 := Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg x))
    have f2 := Nat.lt_floor_add_one (N * Int.fract x)
    have g1 := Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg y))
    have g2 := Nat.lt_floor_add_one (N * Int.fract y)
    rw [h1] at f1 f2
    have e : ((2 * (b - a) : ℕ) : ℝ) * ((θ i.succ - θ 0) / π) - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) =
        Int.fract y - Int.fract x := by
      have : (((b:ℕ) - (a:ℕ) : ℕ) : ℝ) = (b:ℕ) - (a:ℕ) := Nat.cast_sub hlt'.le
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, hx, hy]
      push_cast [this]
      simp only [α]; ring
    refine (distInt_le _ (⌊y⌋ - ⌊x⌋)).trans ?_
    rw [e, abs_le, neg_le, le_div_iff₀ hNR, le_div_iff₀ hNR]
    constructor <;> nlinarith

/-- For any finite set of directions, `j^(1/d) r_j ≤ 2` for arbitrarily large even `j`. -/
theorem frequently_small {d : ℕ} (hd : d ≠ 0) (θ : Fin (d + 1) → ℝ) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ (j:ℝ) ^ (1 / (d:ℝ)) * resonance θ j ≤ 2 := by
  by_cases hz : ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ resonance θ j = 0
  · obtain ⟨j, he, h2, h0⟩ := hz
    refine ⟨(M + 1) * j, he.mul_left _, by nlinarith, by nlinarith, ?_⟩
    rw [resonance_mul_eq_zero θ j h0]; simp
  · push Not at hz
    -- a positive lower bound for the finitely many `j < M`
    have hpos : ∃ ε > 0, ∀ j < M, Even j → 2 ≤ j → ε ≤ resonance θ j := by
      clear hd
      induction M with
      | zero => exact ⟨1, one_pos, fun j hj => absurd hj (by omega)⟩
      | succ M ih =>
        obtain ⟨ε, hε, h⟩ := ih
        by_cases hM : Even M ∧ 2 ≤ M
        · have hp : 0 < resonance θ M :=
            lt_of_le_of_ne (resonance_nonneg θ M) (hz M hM.1 hM.2).symm
          refine ⟨min ε (resonance θ M), lt_min hε hp, fun j hj he h2 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
          · exact (min_le_left _ _).trans (h j h' he h2)
          · exact min_le_right _ _
        · refine ⟨ε, hε, fun j hj he h2 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
          · exact h j h' he h2
          · exact absurd ⟨he, h2⟩ hM
    obtain ⟨ε, hε, h⟩ := hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, he, h2, hj, hr⟩ := exists_even_small θ (Nat.succ_pos n)
    refine ⟨j, he, h2, ?_, ?_⟩
    · by_contra hlt
      have := h j (by omega) he h2
      push_cast at hr
      linarith
    · have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
      have hd1 : 1 / (d:ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      have hN : (0:ℝ) < (n.succ : ℕ) := by positivity
      have a : (j:ℝ) ^ (1 / (d:ℝ)) ≤ 2 * (n.succ : ℕ) := by
        calc (j:ℝ) ^ (1 / (d:ℝ)) ≤ (2 * (n.succ:ℝ) ^ d) ^ (1 / (d:ℝ)) :=
              rpow_le_rpow (by positivity) (by exact_mod_cast hj) (by positivity)
          _ = 2 ^ (1 / (d:ℝ)) * (n.succ:ℕ) := by
              rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast _ d,
                ← rpow_mul hN.le, mul_one_div_cancel hd', rpow_one]
          _ ≤ 2 * (n.succ:ℕ) := by
              gcongr
              calc (2:ℝ) ^ (1 / (d:ℝ)) ≤ 2 ^ (1:ℝ) :=
                    rpow_le_rpow_of_exponent_le (by norm_num) hd1
                _ = 2 := rpow_one 2
      calc _ ≤ 2 * (n.succ:ℕ) * (1 / (n.succ:ℕ) : ℝ) :=
            mul_le_mul a hr (resonance_nonneg θ j) (by positivity)
        _ = 2 := by field_simp

end FixedWidths
