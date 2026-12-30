module

public import FixedWidths.Defs
public import FixedWidths.Robust
public import FixedWidths.Approx
public import FixedWidths.Roots

@[expose] public section

/-! # From the threshold at one root to the exponent over all even roots

The criterion over all even roots is deduced here from three analytic statements, which are kept as
explicit hypotheses of *conditional* theorems: the upper and the lower half of the threshold at
large roots and the identification at every single root. The three statements are proved in this
library, and the unconditional theorems are in `FixedWidths/Main.lean`. -/

open Real Finset

namespace FixedWidths

lemma Determines.mono {q δ δ' : ℝ} {k : ℕ} {θ : Fin k → ℝ} {S : Finset (Fin k)}
    (h : Determines q δ θ S) (hd : δ' ≤ δ) : Determines q δ' θ S := fun K L hK hL =>
  h K L ⟨hK.body, hK.centered, hK.deviation_le.trans hd⟩
    ⟨hL.body, hL.centered, hL.deviation_le.trans hd⟩

section

variable {k : ℕ} [NeZero k] (θ : Fin k → ℝ)

/-- Upper half of the threshold at large even roots. -/
def UpperLocal : Prop :=
  ∃ a > 0, ∃ C > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → C * (j:ℝ) ^ 3 * δ < resonance θ j → Determines q δ θ univ

/-- Lower half of the threshold at large even roots. -/
def LowerLocal : Prop :=
  ∃ a > 0, ∃ c > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
    ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ¬ Determines q δ θ univ

/-- Local identification at each single even root for which some pair of directions is good. -/
def SmallRoots : Prop :=
  ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q → resonance θ j ≠ 0 →
    ∃ b > 0, Determines q b θ univ

end

lemma exists_pos_forall_lt (P : ℕ → ℝ → Prop) (hP : ∀ j b b', b' ≤ b → P j b → P j b')
    (h : ∀ j, ∃ b > 0, P j b) (J : ℕ) : ∃ b > 0, ∀ j < J, P j b := by
  induction J with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ J ih =>
    obtain ⟨b, hb, H⟩ := ih
    obtain ⟨b', hb', H'⟩ := h J
    refine ⟨min b b', lt_min hb hb', fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hP _ _ _ (min_le_left _ _) (H j hj)
    · exact hP _ _ _ (min_le_right _ _) H'

lemma gammaExp_succ (d : ℕ) : gammaExp (d + 1) = 3 / 2 + 1 / (2 * (d:ℝ)) := by
  unfold gammaExp; push_cast; congr 3; ring

lemma sq_rpow_neg {x : ℝ} (hx : 0 < x) (g : ℝ) : (x ^ 2) ^ (-g) = x ^ (-(2 * g)) := by
  rw [← rpow_natCast x 2, ← rpow_mul hx.le]; congr 1; push_cast; ring

lemma scale_upper {j : ℕ} {q g : ℝ} (h2 : 2 ≤ j) (h : IsResonant j q) (hg : 0 ≤ g) :
    q ^ (-g) ≤ (j:ℝ) ^ (-(2 * g)) := by
  have hj : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  rw [← sq_rpow_neg hj]
  exact rpow_le_rpow_of_nonpos (by positivity) (sq_lt_of_resonant (by omega) h).le (by linarith)

lemma scale_lower {j : ℕ} {q g : ℝ} (hj : Even j) (h2 : 2 ≤ j) (h : IsResonant j q) (hg : 0 ≤ g) :
    2 ^ (-g) * (j:ℝ) ^ (-(2 * g)) ≤ q ^ (-g) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  rw [← sq_rpow_neg hj0, ← mul_rpow (by norm_num) (by positivity)]
  exact rpow_le_rpow_of_nonpos (by linarith [h.1]) (by linarith [resonant_le hj h]) (by linarith)

lemma cube_mul_rpow {x : ℝ} (hx : 0 < x) (e : ℝ) : x ^ 3 * x ^ e = x ^ (3 + e) := by
  rw [rpow_add hx]; norm_cast

/-- **The necessity of the approximation condition**, for any identification property which is monotone in the
scale and fails below the threshold. -/
theorem badlyApproximable_of_lower {k : ℕ} [NeZero k] (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (D : ℝ → ℝ → Prop) (hD : ∀ q δ δ', δ' ≤ δ → D q δ → D q δ')
    (hL : ∃ a > 0, ∃ c > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
      ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ¬ D q δ)
    (H : ∃ b > 0, ∀ j : ℕ, Even j → 2 ≤ j → ∀ q, IsResonant j q →
      D q (b * q ^ (-gammaExp k))) : BadlyApproximable θ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcast : (((d + 1 : ℕ):ℝ) - 1) = d := by push_cast; ring
  have hγ := gammaExp_succ d
  have hγ0 : 0 ≤ gammaExp (d + 1) := by rw [hγ]; positivity
  have hexp : 3 + -(2 * gammaExp (d + 1)) = -(1 / (d:ℝ)) := by rw [hγ]; field_simp; ring
  obtain ⟨b, hb, H⟩ := H
  obtain ⟨a, ha, c, hc, J, hL⟩ := hL
  set b' := min b a with hb'
  have hb'0 : 0 < b' := lt_min hb ha
  set c₁ := c * b' * 2 ^ (-gammaExp (d + 1)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have big : ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → c₁ < (j:ℝ) ^ (1 / (d:ℝ)) * resonance θ j := by
    intro j hj h2 hJ
    obtain ⟨q, hq, -⟩ := existsUnique_resonant hj h2
    have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hq0 : 0 < q := by linarith [hq.1]
    by_contra hcon
    push Not at hcon
    have hup := scale_upper h2 hq hγ0
    have hlo := scale_lower hj h2 hq hγ0
    refine hL j hj h2 hJ q hq (b' * q ^ (-gammaExp (d + 1))) (by positivity) ?_ ?_
      (hD _ _ _ (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (H j hj h2 q hq))
    · rw [le_div_iff₀ (by positivity)]
      have : (j:ℝ) ^ 3 * q ^ (-gammaExp (d + 1)) ≤ 1 := by
        calc _ ≤ (j:ℝ) ^ 3 * (j:ℝ) ^ (-(2 * gammaExp (d + 1))) := by gcongr
          _ = (j:ℝ) ^ (-(1 / (d:ℝ))) := by rw [cube_mul_rpow hj0, hexp]
          _ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hj1 (by
            have : 0 < 1 / (d:ℝ) := by positivity
            linarith)
      calc _ = b' * ((j:ℝ) ^ 3 * q ^ (-gammaExp (d + 1))) := by ring
        _ ≤ b' * 1 := by gcongr
        _ ≤ a := by rw [mul_one]; exact min_le_right _ _
    · have hx : 0 < (j:ℝ) ^ (1 / (d:ℝ)) := by positivity
      have e1 : (j:ℝ) ^ 3 * (j:ℝ) ^ (-(2 * gammaExp (d + 1))) = ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by
        rw [cube_mul_rpow hj0, hexp, rpow_neg hj0.le]
      calc resonance θ j ≤ c₁ * ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith
        _ = c * j ^ 3 * (b' * (2 ^ (-gammaExp (d + 1)) *
              (j:ℝ) ^ (-(2 * gammaExp (d + 1))))) := by rw [← e1, hc₁]; ring
        _ ≤ _ := by gcongr
  have pos : ∀ j : ℕ, Even j → 2 ≤ j → 0 < resonance θ j := by
    intro j hj h2
    refine lt_of_le_of_ne (resonance_nonneg θ j) fun h0 => ?_
    have h1 := big ((J + 1) * j) (hj.mul_left _) (by nlinarith) (by nlinarith)
    rw [resonance_mul_eq_zero θ j h0.symm, mul_zero] at h1
    linarith
  obtain ⟨c₂, hc₂, H₂⟩ := exists_pos_forall_lt
    (fun j c => Even j → 2 ≤ j → c ≤ (j:ℝ) ^ (1 / (d:ℝ)) * resonance θ j)
    (fun j b b' hbb h hj h2 => hbb.trans (h hj h2)) (fun j => by
      by_cases h : Even j ∧ 2 ≤ j
      · have : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        exact ⟨_, mul_pos (by positivity) (pos j h.1 h.2), fun _ _ => le_rfl⟩
      · exact ⟨1, one_pos, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩) J
  refine ⟨min c₁ c₂, lt_min hc₁0 hc₂, fun j hj h2 => ?_⟩
  rw [hcast]
  rcases lt_or_ge j J with hJ | hJ
  · exact (min_le_right _ _).trans (H₂ j hJ hj h2)
  · exact (min_le_left _ _).trans (big j hj h2 hJ).le

/-- **Conditional form of the criterion.** Given the threshold at large roots and identification at
each single root, the scale `q ^ (-γ_k)` is admissible at all even roots exactly when the
directions are badly approximable. -/
theorem identifiesAt_gammaExp_iff_of_local {k : ℕ} [NeZero k] (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (hU : UpperLocal θ) (hL : LowerLocal θ) (hS : SmallRoots θ) :
    IdentifiesAt θ (gammaExp k) ↔ BadlyApproximable θ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcast : (((d + 1 : ℕ):ℝ) - 1) = d := by push_cast; ring
  have hγ := gammaExp_succ d
  have hγ0 : 0 ≤ gammaExp (d + 1) := by rw [hγ]; positivity
  have hexp : 3 + -(2 * gammaExp (d + 1)) = -(1 / (d:ℝ)) := by rw [hγ]; field_simp; ring
  constructor
  · exact badlyApproximable_of_lower hk θ (fun q δ => Determines q δ θ univ)
      (fun q δ δ' h hD => hD.mono h) hL
  · rintro ⟨c, hc, H⟩
    rw [hcast] at H
    obtain ⟨a, ha, C, hC, J, hU⟩ := hU
    obtain ⟨b₂, hb₂, H₂⟩ := exists_pos_forall_lt
      (fun j b => Even j → 2 ≤ j → ∀ q, IsResonant j q → Determines q b θ univ)
      (fun j b b' hbb h hj h2 q hq => (h hj h2 q hq).mono hbb) (fun j => by
        by_cases h : Even j ∧ 2 ≤ j
        · obtain ⟨q, hq, huq⟩ := existsUnique_resonant h.1 h.2
          have hne : resonance θ j ≠ 0 := by
            intro h0
            have := H j h.1 h.2
            rw [h0, mul_zero] at this; linarith
          obtain ⟨b, hb, hD⟩ := hS j h.1 h.2 q hq hne
          exact ⟨b, hb, fun _ _ q' hq' => by rw [huq q' hq']; exact hD⟩
        · exact ⟨1, one_pos, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩) J
    set b := min (min a (c / (2 * C))) b₂ with hb
    have hb0 : 0 < b := lt_min (lt_min ha (by positivity)) hb₂
    have hba : b ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have hbC : b ≤ c / (2 * C) := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨b, hb0, fun j hj h2 q hq => ?_⟩
    have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hq0 : 0 < q := by linarith [hq.1]
    rcases lt_or_ge j J with hJ | hJ
    · refine (H₂ j hJ hj h2 q hq).mono ?_
      calc b * q ^ (-gammaExp (d + 1)) ≤ b * 1 := by
            gcongr
            exact rpow_le_one_of_one_le_of_nonpos (by linarith [hq.1]) (by linarith)
        _ ≤ b₂ := by rw [mul_one]; exact min_le_right _ _
    · have hup := scale_upper h2 hq hγ0
      have hx : 0 < (j:ℝ) ^ (1 / (d:ℝ)) := by positivity
      have e1 : (j:ℝ) ^ 3 * (j:ℝ) ^ (-(2 * gammaExp (d + 1))) = ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by
        rw [cube_mul_rpow hj0, hexp, rpow_neg hj0.le]
      have hx1 : 1 ≤ (j:ℝ) ^ (1 / (d:ℝ)) := one_le_rpow hj1 (by positivity)
      have h3 : (j:ℝ) ^ 3 * q ^ (-gammaExp (d + 1)) ≤ ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by
        rw [← e1]; gcongr
      refine hU j hj h2 hJ q hq _ (by positivity) ?_ ?_
      · rw [le_div_iff₀ (by positivity)]
        calc _ = b * ((j:ℝ) ^ 3 * q ^ (-gammaExp (d + 1))) := by ring
          _ ≤ b * 1 := by gcongr; exact h3.trans (inv_le_one_of_one_le₀ hx1)
          _ ≤ a := by rw [mul_one]; exact hba
      · have hH := H j hj h2
        have h4 : c * ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ ≤ resonance θ j := by
          rw [← div_eq_mul_inv, div_le_iff₀ hx]; linarith
        have h5 : C * b ≤ c / 2 := by
          calc C * b ≤ C * (c / (2 * C)) := by gcongr
            _ = c / 2 := by field_simp
        calc _ = C * b * ((j:ℝ) ^ 3 * q ^ (-gammaExp (d + 1))) := by ring
          _ ≤ c / 2 * ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by gcongr
          _ < c * ((j:ℝ) ^ (1 / (d:ℝ)))⁻¹ := by
            have := inv_pos.mpr hx
            nlinarith
          _ ≤ _ := h4

/-- **Optimality of the exponent**, for any identification property which is monotone in the
scale and fails below the threshold. -/
theorem not_of_lt_gammaExp {k : ℕ} [NeZero k] (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (D : ℝ → ℝ → Prop) (hD : ∀ q δ δ', δ' ≤ δ → D q δ → D q δ')
    (hL : ∃ a > 0, ∃ c > 0, ∃ J : ℕ, ∀ j : ℕ, Even j → 2 ≤ j → J ≤ j → ∀ q, IsResonant j q →
      ∀ δ, 0 < δ → δ ≤ a / (j:ℝ) ^ 3 → resonance θ j ≤ c * (j:ℝ) ^ 3 * δ → ¬ D q δ)
    {γ b : ℝ} (hγ : γ < gammaExp k) (hb : 0 < b) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧ ¬ D q (b * q ^ (-γ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd0 : d ≠ 0 := by omega
  have hd : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [gammaExp_succ] at hγ
  set g := max γ 0 with hg
  have hg0 : 0 ≤ g := le_max_right _ _
  have hgd : 0 < 1 / (d:ℝ) + (3 + -(2 * g)) := by
    have h1 : g < 3 / 2 + 1 / (2 * (d:ℝ)) := max_lt hγ (by positivity)
    have h2 : 1 / (2 * (d:ℝ)) = 1 / (d:ℝ) / 2 := by field_simp
    rw [h2] at h1; linarith
  obtain ⟨a, ha, c, hc, J, hL⟩ := hL
  have ht1 := (tendsto_rpow_atTop (by positivity : 0 < 1 / (d:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht2 := (tendsto_rpow_atTop hgd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (ht1.eventually_ge_atTop (2 / (c * a)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    (ht2.eventually_ge_atTop (2 / (c * b * 2 ^ (-g))))
  obtain ⟨j, hj, h2, hM, hr⟩ := frequently_small hd0 θ (max (max M J) (max M₁ M₂))
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨q, hq, -⟩ := existsUnique_resonant hj h2
  have hq0 : 0 < q := by linarith [hq.1]
  refine ⟨j, hj, h2, by omega, q, hq, fun hq' => ?_⟩
  have hx : 0 < (j:ℝ) ^ (1 / (d:ℝ)) := by positivity
  have hr' : resonance θ j ≤ 2 / (j:ℝ) ^ (1 / (d:ℝ)) := by rw [le_div_iff₀ hx]; linarith
  have hlo := scale_lower hj h2 hq hg0
  have hgq : b * q ^ (-g) ≤ b * q ^ (-γ) := by
    gcongr
    · linarith [hq.1]
    · exact le_max_left _ _
  refine hL j hj h2 (by omega) q hq (min (a / (j:ℝ) ^ 3) (b * q ^ (-g)))
    (lt_min (by positivity) (by positivity)) (min_le_left _ _) ?_
    (hD _ _ _ ((min_le_right _ _).trans hgq) hq')
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h1 := hM₁ j (by omega)
    simp only [Function.comp] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    calc _ ≤ 2 / (j:ℝ) ^ (1 / (d:ℝ)) := hr'
      _ ≤ c * a := by rw [div_le_iff₀ hx]; linarith
      _ = _ := by field_simp
  · have h1 := hM₂ j (by omega)
    simp only [Function.comp] at h1
    rw [div_le_iff₀ (by positivity), rpow_add hj0] at h1
    calc _ ≤ 2 / (j:ℝ) ^ (1 / (d:ℝ)) := hr'
      _ ≤ c * b * 2 ^ (-g) * (j:ℝ) ^ (3 + -(2 * g)) := by rw [div_le_iff₀ hx]; linarith
      _ = c * (j:ℝ) ^ 3 * (b * (2 ^ (-g) * (j:ℝ) ^ (-(2 * g)))) := by
        rw [← cube_mul_rpow hj0]; ring
      _ ≤ _ := by gcongr

/-- **Conditional optimality of the exponent.** Given the lower half of the threshold, no fixed
configuration of `k` directions identifies at a scale `b q ^ (-γ)` with `γ < γ_k`: this fails at
infinitely many even roots. -/
theorem not_determines_of_lt_gammaExp_of_local {k : ℕ} [NeZero k] (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (hL : LowerLocal θ) {γ b : ℝ} (hγ : γ < gammaExp k) (hb : 0 < b) (M : ℕ) :
    ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ M ≤ j ∧ ∃ q, IsResonant j q ∧
      ¬ Determines q (b * q ^ (-γ)) θ univ :=
  not_of_lt_gammaExp hk θ (fun q δ => Determines q δ θ univ)
      (fun q δ δ' h hD => hD.mono h) hL hγ hb M

end FixedWidths
