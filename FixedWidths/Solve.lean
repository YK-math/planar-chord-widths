module

public import Mathlib

@[expose] public section

/-!
# The abstract fixed point

The system for the correction parameters is a contraction of a small ball once a single smallness
parameter `ε` is below a constant depending only on the bound `C` of the linear data.
-/

open Set

namespace FixedWidths

/-- A `1/2`-contraction of the unit ball. -/
lemma exists_fixed_of_ball {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] (F : X → X)
    (h0 : ‖F 0‖ ≤ 1 / 2)
    (hF : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ ≤ 1 / 2 * ‖x - y‖) : ∃ x, ‖x‖ ≤ 1 ∧ F x = x := by
  have hm : MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 := hF x 0 hx (by simp)
    rw [sub_zero] at h1
    calc ‖F x‖ = ‖(F x - F 0) + F 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hc : ContractingWith (1 / 2 : NNReal) (hm.restrict F _ _) := by
    refine ⟨by
      rw [← NNReal.coe_lt_coe]; push_cast; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hF x y (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨y, hy, h, -⟩ := hc.exists_fixedPoint' (x := 0) Metric.isClosed_closedBall.isComplete
    hm (by simp) (edist_ne_top _ _)
  exact ⟨y, mem_closedBall_zero_iff.mp hy, h⟩

/-- The smallness threshold. -/
noncomputable def epsC (C : ℝ) : ℝ := 1 / (1024 * C ^ 8)

lemma epsC_pos {C : ℝ} (hC : 1 ≤ C) : 0 < epsC C := by
  have : 0 < C := by linarith
  unfold epsC; positivity

section
variable {A Z Y V I : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup I] [NormedSpace ℝ I]

/-- The data of the correction system. -/
structure Sys (C ε η ζ : ℝ) (u₀ : V) (Ψ : A →L[ℝ] V) (c : Z →L[ℝ] V) (Om : A →L[ℝ] V) (L : Y →L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] Y) (S : V → V → Y) (φ : V) (p : Y →L[ℝ] Z) (R : I →L[ℝ] A)
    (ev : V →L[ℝ] I) (D : A →L[ℝ] I) (d : I) : Prop where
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

variable {C ε η ζ : ℝ} {u₀ : V} {Ψ : A →L[ℝ] V} {c : Z →L[ℝ] V} {Om : A →L[ℝ] V} {L : Y →L[ℝ] V}
    {B : V →L[ℝ] V →L[ℝ] Y} {S : V → V → Y} {φ : V} {p : Y →L[ℝ] Z} {R : I →L[ℝ] A}
    {ev : V →L[ℝ] I} {D : A →L[ℝ] I} {d : I}

lemma norm_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} (ht : 0 ≤ t)
    (x : E) : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht]

set_option maxHeartbeats 1000000 in
theorem Sys.exists_solution (H : Sys C ε η ζ u₀ Ψ c Om L B S φ p R ev D d) :
    ∃ (a : A) (σ : Z) (e : Y), ‖u₀ + (Ψ a + η • c σ)‖ ≤ 1 ∧ ‖Om a + L e‖ ≤ 1 ∧
      a = -R (d + ev (L e) + D a) ∧
      σ = -p (B (u₀ + (Ψ a + η • c σ)) (Om a + L e) +
        η⁻¹ • S (u₀ + (Ψ a + η • c σ)) (φ + η • (Om a + L e))) ∧
      e = -(B u₀ φ + η • B (c σ) φ + η • B (u₀ + (Ψ a + η • c σ)) (Om a + L e) +
        S (u₀ + (Ψ a + η • c σ)) (φ + η • (Om a + L e))) := by
  obtain ⟨hC, hε, hη, hηε, hζ, hζη, hu₀, hΨ, hc, hOm, hL, hB, hS0, hS, hφ, hp, hR, hev, hD, hd⟩ := H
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
      (ρ * μ)⁻¹ • -(B u₀ φ + η • B (c (ρ • x.2.1)) φ + η • B (u x) (ω x) + S (u x) (φ + η • ω x)))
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
      have e : F 0 = (ρ⁻¹ • -R d, ρ⁻¹ • -p (η⁻¹ • S u₀ φ), (ρ * μ)⁻¹ • -(B u₀ φ + S u₀ φ)) := by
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
        calc _ ≤ (ρ * μ)⁻¹ * (C * (ε * 1) + 2 * C * ε) := by
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ((hB _ _).trans ?_)
                (hS1.trans (by gcongr)))
              gcongr
          _ = 384 * (C ^ 8 * ε) := by rw [hρ, hμ]; field_simp; ring
          _ ≤ _ := by linarith [E8]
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

end FixedWidths
