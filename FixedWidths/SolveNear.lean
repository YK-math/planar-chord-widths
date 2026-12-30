module

public import FixedWidths.LambdaNear
public import FixedWidths.Construct

@[expose] public section

/-!
# The correction system with a constant term

Near a resonant exponent the mode of frequency `j` is not in the kernel of the linearised operator.
The system of `Solve.lean` therefore gets a constant term `G` in the equation of the remainder.
-/

open Real Set

namespace FixedWidths.NearRes

section
variable {A Z Y V I : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup I] [NormedSpace ℝ I]

/-- The data of the correction system. -/
structure Sys (C ε η ζ : ℝ) (u₀ : V) (Ψ : A →L[ℝ] V) (c : Z →L[ℝ] V) (Om : A →L[ℝ] V) (L : Y →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] Y) (S : V → V → Y) (φ : V) (p : Y →L[ℝ] Z) (R : I →L[ℝ] A)
    (ev : V →L[ℝ] I) (D : A →L[ℝ] I) (d : I) (G : Y) : Prop where
  hC : 1 ≤ C
  hε : ε ≤ epsC C
  hη : 0 < η
  hηε : η ≤ ε
  hζ : 0 ≤ ζ
  hζη : ζ ≤ ε * η
  hu₀ : ‖u₀‖ ≤ ε
  hΨ : ∀ a, ‖Ψ a‖ ≤ C * ‖a‖
  hc : ∀ a, ‖c a‖ ≤ C * ‖a‖
  hOm : ∀ a, ‖Om a‖ ≤ C * ‖a‖
  hL : ∀ a, ‖L a‖ ≤ C * ‖a‖
  hB : ∀ v w, ‖B v w‖ ≤ C * (‖v‖ * ‖w‖)
  hS0 : ‖S 0 φ‖ ≤ C * ζ
  hS : ∀ u u' w w', ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 →
    ‖S u w - S u' w'‖ ≤ C * ζ * (‖u - u'‖ + ‖w - w'‖)
  hφ : ‖φ‖ ≤ 1
  hp : ∀ a, ‖p a‖ ≤ C * ‖a‖
  hR : ∀ a, ‖R a‖ ≤ C * ‖a‖
  hev : ∀ a, ‖ev a‖ ≤ ‖a‖
  hD : ∀ a, ‖D a‖ ≤ ε * ‖a‖
  hd : ‖d‖ ≤ ε
  hG : ‖G‖ ≤ ε

variable {C ε η ζ : ℝ} {u₀ : V} {Ψ : A →L[ℝ] V} {c : Z →L[ℝ] V} {Om : A →L[ℝ] V} {L : Y →L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] Y} {S : V → V → Y} {φ : V} {p : Y →L[ℝ] Z} {R : I →L[ℝ] A}
    {ev : V →L[ℝ] I} {D : A →L[ℝ] I} {d : I} {G : Y}

set_option maxHeartbeats 1000000 in
theorem Sys.exists_solution (H : Sys C ε η ζ u₀ Ψ c Om L B S φ p R ev D d G) :
    ∃ (a : A) (σ : Z) (e : Y), ‖u₀ + (Ψ a + η • c σ)‖ ≤ 1 ∧ ‖Om a + L e‖ ≤ 1 ∧
      a = -R (d + ev (L e) + D a) ∧
      σ = -p (B (u₀ + (Ψ a + η • c σ)) (Om a + L e) +
        η⁻¹ • S (u₀ + (Ψ a + η • c σ)) (φ + η • (Om a + L e))) ∧
      e = -(B u₀ φ + G + η • B (c σ) φ + η • B (u₀ + (Ψ a + η • c σ)) (Om a + L e) +
        S (u₀ + (Ψ a + η • c σ)) (φ + η • (Om a + L e))) := by
  obtain ⟨hC, hε, hη, hηε, hζ, hζη, hu₀, hΨ, hc, hOm, hL, hB, hS0, hS, hφ, hp, hR, hev, hD, hd, hG⟩ := H
  have C0 : 0 < C := by linarith
  have ε0 : 0 < ε := by linarith
  -- the smallness of `ε`
  have E8 : C ^ 8 * ε ≤ 1 / 1024 := by
    calc _ ≤ C ^ 8 * epsC C := by gcongr
      _ = _ := by unfold epsC; field_simp
  have E : ∀ i : ℕ, i ≤ 8 → C ^ i * ε ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hi) ε0.le).trans E8
  have P : ∀ i : ℕ, 1 ≤ C ^ i := fun i => one_le_pow₀ hC
  have hη1 : η ≤ 1 := by have := E 0 (by norm_num); simp at this; linarith
  set μ : ℝ := 1 / (4 * C ^ 3) with hμ
  set ρ : ℝ := 1 / (32 * C ^ 4) with hρ
  have μ0 : 0 < μ := by positivity
  have ρ0 : 0 < ρ := by positivity
  have μ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; linarith [P 3]
  have Cρ : 2 * C * ρ ≤ 1 / 2 := by
    rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
    linarith
  have ερ : ε ≤ 2 * C * ρ := by
    have : 2 * C * ρ = 1 / 16 / C ^ 3 := by rw [hρ]; field_simp; norm_num
    rw [this, le_div_iff₀ (by positivity)]
    have := E 3 (by norm_num); linarith
  -- the unknowns
  let l : A × Z × Y → V := fun x => Ψ (ρ • x.1) + η • c (ρ • x.2.1)
  let u : A × Z × Y → V := fun x => u₀ + l x
  let ω : A × Z × Y → V := fun x => Om (ρ • x.1) + L ((ρ * μ) • x.2.2)
  have hl : ∀ x, ‖l x‖ ≤ 2 * C * ρ * ‖x‖ := fun x => by
    have a1 := hΨ (ρ • x.1)
    have a2 := hc (ρ • x.2.1)
    rw [norm_smul_pos ρ0.le] at a1 a2
    have b1 := norm_fst_le x
    have b2 := (norm_fst_le x.2).trans (norm_snd_le x)
    calc _ ≤ ‖Ψ (ρ • x.1)‖ + 1 * ‖c (ρ • x.2.1)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul_pos hη.le]; gcongr
      _ ≤ C * (ρ * ‖x‖) + 1 * (C * (ρ * ‖x‖)) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
      _ = _ := by ring
  have hω : ∀ x, ‖ω x‖ ≤ 2 * C * ρ * ‖x‖ := fun x => by
    have a1 := hOm (ρ • x.1)
    have a2 := hL ((ρ * μ) • x.2.2)
    rw [norm_smul_pos (by positivity)] at a1 a2
    have b1 := norm_fst_le x
    have b2 := (norm_snd_le x.2).trans (norm_snd_le x)
    have b3 : ρ * μ * ‖x.2.2‖ ≤ ρ * 1 * ‖x‖ := by gcongr
    calc _ ≤ ‖Om (ρ • x.1)‖ + ‖L ((ρ * μ) • x.2.2)‖ := norm_add_le _ _
      _ ≤ C * (ρ * ‖x‖) + C * (ρ * 1 * ‖x‖) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
      _ = _ := by ring
  have usub : ∀ x y, u x - u y = l (x - y) := fun x y => by
    simp only [u, l, Prod.fst_sub, Prod.snd_sub, smul_sub, map_sub]; abel
  have ωsub : ∀ x y, ω x - ω y = ω (x - y) := fun x y => by
    simp only [ω, Prod.fst_sub, Prod.snd_sub, smul_sub, map_sub]; abel
  let F : A × Z × Y → A × Z × Y := fun x =>
    (ρ⁻¹ • -R (d + ev (L ((ρ * μ) • x.2.2)) + D (ρ • x.1)),
      ρ⁻¹ • -p (B (u x) (ω x) + η⁻¹ • S (u x) (φ + η • ω x)),
      (ρ * μ)⁻¹ • -(B u₀ φ + G + η • B (c (ρ • x.2.1)) φ + η • B (u x) (ω x) + S (u x) (φ + η • ω x)))
  have hu2 : ∀ x, ‖x‖ ≤ 1 → ‖u x‖ ≤ 4 * C * ρ := fun x hx => by
    have h1 := (hl x).trans (mul_le_of_le_one_right (by positivity) hx)
    calc _ ≤ ‖u₀‖ + ‖l x‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hu1 : ∀ x, ‖x‖ ≤ 1 → ‖u x‖ ≤ 1 := fun x hx => (hu2 x hx).trans (by linarith)
  have hω1 : ∀ x, ‖x‖ ≤ 1 → ‖ω x‖ ≤ 1 := fun x hx =>
    (hω x).trans ((mul_le_of_le_one_right (by positivity) hx).trans (by linarith))
  have hw : ∀ x, ‖x‖ ≤ 1 → ‖φ + η • ω x‖ ≤ 2 := fun x hx => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_pos hη.le]
    have : η * ‖ω x‖ ≤ 1 * 1 := by gcongr; exact hω1 x hx
    linarith
  have hBd : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖B (u x) (ω x) - B (u y) (ω y)‖ ≤ 12 * C ^ 3 * ρ ^ 2 * ‖x - y‖ := fun x y hx hy => by
    have e : B (u x) (ω x) - B (u y) (ω y) = B (l (x - y)) (ω x) + B (u y) (ω (x - y)) := by
      rw [← usub, ← ωsub, map_sub, map_sub, sub_apply]; abel
    have x1 : ‖ω x‖ ≤ 2 * C * ρ :=
      (hω x).trans (mul_le_of_le_one_right (by positivity) hx)
    have y1 : ‖u y‖ ≤ 4 * C * ρ := hu2 y hy
    rw [e]
    calc _ ≤ C * (‖l (x - y)‖ * ‖ω x‖) + C * (‖u y‖ * ‖ω (x - y)‖) :=
          (norm_add_le _ _).trans (add_le_add (hB _ _) (hB _ _))
      _ ≤ C * ((2 * C * ρ * ‖x - y‖) * (2 * C * ρ)) + C * ((4 * C * ρ) * (2 * C * ρ * ‖x - y‖)) := by
          gcongr
          · exact hl _
          · exact hω _
      _ = _ := by ring
  have hSd : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖S (u x) (φ + η • ω x) - S (u y) (φ + η • ω y)‖ ≤
      4 * C ^ 2 * ζ * ρ * ‖x - y‖ := fun x y hx hy => by
    refine (hS _ _ _ _ ((hu1 x hx).trans one_le_two) ((hu1 y hy).trans one_le_two)
      (hw x hx) (hw y hy)).trans ?_
    have e : φ + η • ω x - (φ + η • ω y) = η • ω (x - y) := by rw [← ωsub, smul_sub]; abel
    rw [e, usub, norm_smul_pos hη.le]
    calc _ ≤ C * ζ * (2 * C * ρ * ‖x - y‖ + 1 * (2 * C * ρ * ‖x - y‖)) := by
          gcongr
          · exact hl _
          · exact hω _
      _ = _ := by ring
  have key : ∃ x, ‖x‖ ≤ 1 ∧ F x = x := by
    refine exists_fixed_of_ball F ?_ fun x y hx hy => ?_
    · have u0 : u 0 = u₀ := by simp [u, l]
      have ω0 : ω 0 = 0 := by simp [ω]
      have hS1 : ‖S u₀ φ‖ ≤ 2 * C * ζ := by
        have h1 := hS u₀ 0 φ φ (by linarith [E 0 (by norm_num)]) (by simp) (by linarith)
          (by linarith)
        rw [sub_self, norm_zero, add_zero, sub_zero] at h1
        have h2 := norm_sub_norm_le (S u₀ φ) (S 0 φ)
        have h3 : C * ζ * ‖u₀‖ ≤ C * ζ * 1 := by
          gcongr; linarith [E 0 (by norm_num)]
        linarith
      have e : F 0 = (ρ⁻¹ • -R d, ρ⁻¹ • -p (η⁻¹ • S u₀ φ), (ρ * μ)⁻¹ • -(B u₀ φ + G + S u₀ φ)) := by
        simp only [F, u0, ω0]; simp
      rw [e]
      refine max_le ?_ (max_le ?_ ?_)
      · simp only
        rw [norm_smul_pos (by positivity), norm_neg]
        calc _ ≤ ρ⁻¹ * (C * ε) := by gcongr; exact (hR d).trans (by gcongr)
          _ = 32 * (C ^ 5 * ε) := by rw [hρ]; field_simp
          _ ≤ _ := by linarith [E 5 (by norm_num)]
      · simp only
        rw [norm_smul_pos (by positivity), norm_neg]
        calc _ ≤ ρ⁻¹ * (C * (η⁻¹ * (2 * C * (ε * η)))) := by
              gcongr
              refine (hp _).trans ?_
              rw [norm_smul_pos (by positivity)]
              gcongr; exact hS1.trans (by gcongr)
          _ = 64 * (C ^ 6 * ε) := by rw [hρ]; field_simp; norm_num
          _ ≤ _ := by linarith [E 6 (by norm_num)]
      · simp only
        rw [norm_smul_pos (by positivity), norm_neg]
        have : ζ ≤ ε := hζη.trans (mul_le_of_le_one_right ε0.le hη1)
        calc _ ≤ (ρ * μ)⁻¹ * (C * (ε * 1) + ε + 2 * C * ε) := by
              gcongr
              refine norm_add₃_le.trans (add_le_add (add_le_add ((hB _ _).trans ?_) hG)
                (hS1.trans (by gcongr)))
              gcongr
          _ = 384 * (C ^ 8 * ε) + 128 * (C ^ 7 * ε) := by rw [hρ, hμ]; field_simp; ring
          _ ≤ _ := by linarith [E8, E 7 (by norm_num)]
    · set N := ‖x - y‖ with hN
      have N0 : 0 ≤ N := norm_nonneg _
      have b1 : ‖x.1 - y.1‖ ≤ N := norm_fst_le (x - y)
      have b2 : ‖x.2.1 - y.2.1‖ ≤ N := (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
      have b3 : ‖x.2.2 - y.2.2‖ ≤ N := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
      have B1 := hBd x y hx hy
      have S1 := hSd x y hx hy
      refine max_le ?_ (max_le ?_ ?_)
      · have e : (F x - F y).1 =
            ρ⁻¹ • -R (ev (L ((ρ * μ) • (x.2.2 - y.2.2))) + D (ρ • (x.1 - y.1))) := by
          simp only [F, Prod.fst_sub, smul_sub, map_sub, map_add, smul_add, smul_neg, neg_add]
          abel
        rw [e, norm_smul_pos (by positivity), norm_neg]
        calc _ ≤ ρ⁻¹ * (C * (C * (ρ * μ * N) + ε * (ρ * N))) := by
              gcongr
              refine (hR _).trans ?_
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · refine (hev _).trans ((hL _).trans ?_)
                rw [norm_smul_pos (by positivity)]; gcongr
              · refine (hD _).trans ?_
                rw [norm_smul_pos (by positivity)]; gcongr
          _ = (C ^ 2 * μ + C ^ 1 * ε) * N := by field_simp
          _ ≤ 1 / 2 * N := by
              gcongr
              have : C ^ 2 * μ ≤ 1 / 4 := by
                rw [hμ, mul_one_div, div_le_iff₀ (by positivity)]
                nlinarith [pow_le_pow_right₀ hC (show 2 ≤ 3 by norm_num)]
              linarith [E 1 (by norm_num)]
      · have e : (F x - F y).2.1 = ρ⁻¹ • -p ((B (u x) (ω x) - B (u y) (ω y)) +
            η⁻¹ • (S (u x) (φ + η • ω x) - S (u y) (φ + η • ω y))) := by
          simp only [F, Prod.snd_sub, Prod.fst_sub, smul_sub, map_sub, map_add, smul_add, smul_neg,
            neg_add]
          abel
        rw [e, norm_smul_pos (by positivity), norm_neg]
        calc _ ≤ ρ⁻¹ * (C * (12 * C ^ 3 * ρ ^ 2 * N +
              η⁻¹ * (4 * C ^ 2 * (ε * η) * ρ * N))) := by
              gcongr
              refine (hp _).trans ?_
              gcongr
              refine (norm_add_le _ _).trans (add_le_add B1 ?_)
              rw [norm_smul_pos (by positivity)]
              gcongr; exact S1.trans (by gcongr)
          _ = (12 * (C ^ 4 * ρ) + 4 * (C ^ 3 * ε)) * N := by field_simp
          _ ≤ 1 / 2 * N := by
              gcongr
              have : C ^ 4 * ρ = 1 / 32 := by rw [hρ]; field_simp
              linarith [E 3 (by norm_num)]
      · have e : (F x - F y).2.2 = (ρ * μ)⁻¹ • -(η • B (c (ρ • (x.2.1 - y.2.1))) φ +
            η • (B (u x) (ω x) - B (u y) (ω y)) +
            (S (u x) (φ + η • ω x) - S (u y) (φ + η • ω y))) := by
          simp only [F, Prod.snd_sub]
          rw [← smul_sub]
          congr 1
          simp only [smul_sub, map_sub, sub_apply]
          abel
        rw [e, norm_smul_pos (by positivity), norm_neg]
        have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; linarith [P 4]
        calc _ ≤ (ρ * μ)⁻¹ * (ε * (C * (C * (ρ * N) * 1)) + ε * (12 * C ^ 3 * (ρ * 1) * N) +
              4 * C ^ 2 * (ε * 1) * ρ * N) := by
              gcongr
              refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
              · rw [norm_smul_pos hη.le]
                gcongr
                refine (hB _ _).trans ?_
                gcongr
                refine (hc _).trans ?_
                rw [norm_smul_pos ρ0.le]; gcongr
              · rw [norm_smul_pos hη.le]
                gcongr
                refine B1.trans ?_
                rw [sq]; gcongr
              · refine S1.trans ?_
                gcongr
                exact hζη.trans (by gcongr)
          _ = (20 * (C ^ 5 * ε) + 48 * (C ^ 6 * ε)) * N := by rw [hμ]; field_simp; ring
          _ ≤ 1 / 2 * N := by
              gcongr
              linarith [E 5 (by norm_num), E 6 (by norm_num)]
  obtain ⟨x, hx, hfix⟩ := key
  refine ⟨ρ • x.1, ρ • x.2.1, (ρ * μ) • x.2.2, hu1 x hx, hω1 x hx, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hfix]
    exact smul_inv_smul₀ ρ0.ne' _
  · conv_lhs => rw [← hfix]
    exact smul_inv_smul₀ ρ0.ne' _
  · conv_lhs => rw [← hfix]
    exact smul_inv_smul₀ (mul_pos ρ0 μ0).ne' _

end

section
variable {j r : ℝ} (H : Reg j r) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CompleteSpace A] {C ε η ζ : ℝ} {u₀ : JS} {Ψ : A →L[ℝ] JS} {c : (ℝ × ℝ) →L[ℝ] JS} {Om : A →L[ℝ] JS}
  {L : YS →L[ℝ] JS} {φ : JS} {p : YS →L[ℝ] (ℝ × ℝ)} {k : ℕ} {θ : Fin k → ℝ}
  {R : (Fin k → ℝ) →L[ℝ] A} {D M0 : A →L[ℝ] (Fin k → ℝ)} {d : Fin k → ℝ} {h : ℕ} {G : YS}

/-- The equation at a solution. -/
lemma equation_of_solution (hη : η = j * ζ) (hη0 : η ≠ 0)
    (hpB : ∀ σ, p (opB H (c σ) φ) = σ) (hp0 : p (opB H u₀ φ + G) = 0)
    (hpe : ∀ e, p e = 0 → prP h e = 0)
    (hOm : ∀ a, opN H 0 (Om a) = (-j⁻¹) • opB H (Ψ a) φ)
    (hL : ∀ e, opN H 0 (L e) = j⁻¹ • (e - prP h e)) (hφ0 : opN H 0 φ = ζ • G)
    {a : A} {σ : ℝ × ℝ} {e S : YS} {u ω : JS} (hu : u = u₀ + (Ψ a + η • c σ)) (hω : ω = Om a + L e)
    (hσ : σ = -p (opB H u ω + η⁻¹ • S))
    (he : e = -(opB H u₀ φ + G + η • opB H (c σ) φ + η • opB H u ω + S)) :
    opN H 0 (φ + η • ω) + ζ • opB H u (φ + η • ω) + ζ • S = 0 := by
  have h0 := H.j0.ne'
  have hpe0 : p e = 0 := by
    have e1 : p e = -(η • σ + η • p (opB H u ω) + p S) := by
      conv_lhs => rw [he]
      rw [map_neg, map_add, map_add, map_add, map_smul, map_smul, hpB, hp0, zero_add]
    have e2 : η • σ = -(η • p (opB H u ω) + p S) := by
      conv_lhs => rw [hσ]
      rw [map_add, map_smul, smul_neg, smul_add, smul_inv_smul₀ hη0]
    rw [e1, e2]; abel
  have hP := hpe e hpe0
  have e3 : opN H 0 ω = (-j⁻¹) • opB H (Ψ a) φ + j⁻¹ • e := by
    rw [hω, opN_add, hOm, hL, hP, sub_zero]
  have e4 : opB H u φ = opB H u₀ φ + (opB H (Ψ a) φ + η • opB H (c σ) φ) := by
    rw [hu, opB_add_left, opB_add_left, opB_smul_left]
  have e5 : η * j⁻¹ = ζ := by rw [hη]; field_simp
  rw [opN_add, hφ0, opN_smul, e3, opB_add, opB_smul, e4, smul_add, smul_smul, smul_smul,
    mul_neg, e5]
  have e6 : ζ • e = -(ζ • (opB H u₀ φ + G + η • opB H (c σ) φ + η • opB H u ω + S)) := by
    conv_lhs => rw [he]
    rw [smul_neg]
  rw [e6]
  simp only [smul_add, neg_smul]
  abel

/-- Two bodies from a solution. -/
theorem exists_jets_of_sys
    (hS : Sys C ε η ζ u₀ Ψ c Om L (opBL H) (rem H ζ) φ p R (ev θ) D d G)
    (hη : η = j * ζ) (hη1 : η ≤ 1 / 2) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 12)
    (hpB : ∀ σ, p (opB H (c σ) φ) = σ) (hp0 : p (opB H u₀ φ + G) = 0)
    (hpe : ∀ e, p e = 0 → prP h e = 0)
    (hOm : ∀ a, opN H 0 (Om a) = (-j⁻¹) • opB H (Ψ a) φ)
    (hL : ∀ e, opN H 0 (L e) = j⁻¹ • (e - prP h e)) (hφ0 : opN H 0 φ = ζ • G)
    (hD : ∀ a, ev θ (Om a) = M0 a + D a) (hM : ∀ y, M0 (R y) = y) (hd : ev θ φ = η • d)
    (ju₀ : IsJet j u₀)
    (jΨ : ∀ a, IsJet j (Ψ a)) (jc : ∀ σ, IsJet j (c σ)) (jOm : ∀ a, IsJet j (Om a))
    (jL : ∀ e, IsJet j (L e)) (jφ : IsJet j φ) {δ : ℝ} (hδ : 12 * ζ / j ^ 2 ≤ δ) :
    ∃ (a : A) (σ : ℝ × ℝ) (ω u w : JS), u = u₀ + (Ψ a + η • c σ) ∧ w = φ + η • ω ∧ ‖ω‖ ≤ 1 ∧
      IsJet j (ζ • u + ζ • w) ∧ IsJet j (ζ • u - ζ • w) ∧
      ‖ζ • u + ζ • w‖ ≤ 3 * ζ ∧ ‖ζ • u - ζ • w‖ ≤ 3 * ζ ∧
      Admissible δ (wulff (jh j (ζ • u + ζ • w))) ∧ Admissible δ (wulff (jh j (ζ • u - ζ • w))) ∧
      SameChord (2 * r + 3) (wulff (jh j (ζ • u + ζ • w))) (wulff (jh j (ζ • u - ζ • w))) ∧
      ∀ i, width (wulff (jh j (ζ • u + ζ • w))) (θ i) =
        width (wulff (jh j (ζ • u - ζ • w))) (θ i) := by
  obtain ⟨a, σ, e, hu, hω, ha, hσ, he⟩ := hS.exists_solution
  have hη0 := hS.hη
  have j0 := H.j0
  set u := u₀ + (Ψ a + η • c σ) with hudef
  set ω := Om a + L e with hωdef
  have eqn := equation_of_solution H hη hη0.ne' hpB hp0 hpe hOm hL hφ0 hudef hωdef hσ he
  have val := values_of_solution hη0.ne' hD hM hd ha
  rw [← hωdef] at val
  set w := φ + η • ω with hwdef
  have hηω : ‖η • ω‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hη0.le]
    calc _ ≤ 1 / 2 * 1 := mul_le_mul hη1 hω (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hw : ‖w‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [hS.hφ])
  have ju : IsJet j u := ju₀.add ((jΨ a).add ((jc σ).smul η))
  have jw : IsJet j w := jφ.add (((jOm a).add (jL e)).smul η)
  have nu : ‖ζ • u‖ ≤ ζ := by
    rw [norm_smul, Real.norm_of_nonneg hζ0.le]
    calc _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left hu hζ0.le
      _ = _ := mul_one _
  have nw : ‖ζ • w‖ ≤ 2 * ζ := by
    rw [norm_smul, Real.norm_of_nonneg hζ0.le]
    calc _ ≤ ζ * 2 := mul_le_mul_of_nonneg_left hw hζ0.le
      _ = _ := mul_comm _ _
  have n1 : ‖ζ • u + ζ • w‖ ≤ 3 * ζ := (norm_add_le _ _).trans (by linarith)
  have n2 : ‖ζ • u - ζ • w‖ ≤ 3 * ζ := (norm_sub_le _ _).trans (by linarith)
  have dl : ∀ v : JS, ‖v‖ ≤ 3 * ζ → 4 * ‖v‖ / j ^ 2 ≤ δ := fun v hv => by
    refine le_trans ?_ hδ
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have jp := (ju.smul ζ).add (jw.smul ζ)
  have jm := (ju.smul ζ).sub (jw.smul ζ)
  refine ⟨a, σ, ω, u, w, rfl, rfl, hω, jp, jm, n1, n2, pair_of_jets H jp jm
    (n1.trans (by linarith)) (n2.trans (by linarith)) (dl _ n1) (dl _ n2) (fun y => ?_)
    (fun i => ?_)⟩
  · have := opF_seg H hζ0 (by linarith) (hu.trans (by norm_num)) hw ju jw y
    rw [eqn] at this
    have h0 : (0 : YS) (y : Circ) = 0 := rfl
    rw [h0, mul_zero] at this
    linarith
  · have h1 : (w (θ i : Circ)).1 = 0 := congrFun val i
    change ζ * (u (θ i : Circ)).1 + ζ * (w (θ i : Circ)).1 =
      ζ * (u (θ i : Circ)).1 - ζ * (w (θ i : Circ)).1
    rw [h1]; ring

end

end FixedWidths.NearRes
