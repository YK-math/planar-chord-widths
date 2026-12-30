module

public import FixedWidths.Defs
public import FixedWidths.Robust
public import FixedWidths.Smooth

@[expose] public section

/-!
# Similar bodies

Similarity of plane sets, and a quantitative separation of support functions which excludes it.
-/

open Real Set
open scoped RealInnerProductSpace

namespace FixedWidths

lemma Similar.refl (K : Set Plane) : Similar K K := ⟨DilationEquiv.refl Plane, by simp⟩

lemma Determines.sim {q δ : ℝ} {k : ℕ} {θ : Fin k → ℝ} {S : Finset (Fin k)}
    (h : Determines q δ θ S) : DeterminesSim q δ θ S := fun K L hK hL hs hw =>
  h K L hK hL hs hw ▸ Similar.refl K

/-- A linear isometry of the plane acts on the unit vectors by a rotation or a reflection. -/
lemma exists_angle (A : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ s α : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, A (dir x) = dir (s * x + α) := by
  obtain ⟨α, hα⟩ := exists_dir (v := A (dir 0)) (by rw [A.norm_map, norm_dir])
  have h1 : ⟪dir α, A (tan' 0)⟫ = 0 := by
    rw [← hα, A.inner_map_map, inner_dir]; simp [tan']
  have h2 : ‖A (tan' 0)‖ = 1 := by
    rw [A.norm_map]; simp [tan', EuclideanSpace.norm_eq, Fin.sum_univ_two]
  set s := ⟪tan' α, A (tan' 0)⟫ with hs
  have e1 : A (tan' 0) = s • tan' α := by
    refine eq_of_frame α ?_ ?_
    · rw [h1, inner_smul_right, inner_dir]; simp [tan']; right; ring
    · have nt : ⟪tan' α, tan' α⟫ = 1 := by
        rw [inner_tan]; simp only [tan']; simp
        linear_combination sin_sq_add_cos_sq α
      rw [inner_smul_right, nt, mul_one]
  have h3 : s ^ 2 = 1 := by
    have : ‖tan' α‖ = 1 := by
      simp [tan', EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [e1, norm_smul, this, mul_one, Real.norm_eq_abs] at h2
    rw [← sq_abs, h2, one_pow]
  have h4 : s = 1 ∨ s = -1 := eq_or_eq_neg_of_sq_eq_sq s 1 (by rw [h3, one_pow])
  refine ⟨s, α, h4, fun x => ?_⟩
  have e2 : dir x = cos x • dir 0 + sin x • tan' 0 := by
    ext i; fin_cases i <;> simp [dir, tan']
  rw [e2, map_add, map_smul, map_smul, hα, e1]
  ext i
  rcases h4 with h | h <;> rw [h] <;> fin_cases i <;>
    simp [dir, tan', cos_add, sin_add] <;> ring

/-- The support function of a similar body. -/
lemma supp_of_similar {K L : Set Plane} (hK : IsBody K) (hL : IsBody L) (f : Plane ≃ᵈ Plane)
    (h : f '' K = L) : ∃ ρ s α : ℝ, ∃ t : Plane, 0 < ρ ∧ (s = 1 ∨ s = -1) ∧
      ∀ x, supp L x = ⟪dir x, t⟫ + ρ * supp K (s * x + α) := by
  set ρ : ℝ := (Dilation.ratio f : ℝ) with hρ
  have ρ0 : 0 < ρ := by exact_mod_cast Dilation.ratio_pos f
  let g : Plane → Plane := fun y => ρ⁻¹ • (f y - f 0)
  have g1 : Isometry g := Isometry.of_dist_eq fun x y => by
    simp only [g, dist_smul₀, dist_sub_right, Dilation.dist_eq, ← hρ]
    rw [Real.norm_of_nonneg (by positivity)]; field_simp
  have g2 : Function.Surjective g := fun y => by
    obtain ⟨x, hx⟩ := f.surjective (ρ • y + f 0)
    exact ⟨x, by simp only [g]; rw [hx, add_sub_cancel_right, inv_smul_smul₀ ρ0.ne']⟩
  let G : Plane ≃ᵢ Plane := ⟨Equiv.ofBijective g ⟨g1.injective, g2⟩, g1⟩
  have G0 : G 0 = 0 := by change g 0 = 0; simp [g]
  let A := G.toRealLinearIsometryEquivOfMapZero G0
  have hA : ∀ y, f y = f 0 + ρ • A y := fun y => by
    change f y = f 0 + ρ • g y
    simp only [g]; rw [smul_inv_smul₀ ρ0.ne']; abel
  obtain ⟨s, α, hs, hsα⟩ := exists_angle A.symm
  have key : ∀ x y, ⟪dir x, f y⟫ = ⟪dir x, f 0⟫ + ρ * ⟪dir (s * x + α), y⟫ := fun x y => by
    rw [hA y, inner_add_right, inner_smul_right, ← hsα]
    congr 2
    rw [← A.inner_map_map (A.symm (dir x)) y, A.apply_symm_apply]
  refine ⟨ρ, s, α, f 0, ρ0, hs, fun x => le_antisymm (hL.supp_le ?_) ?_⟩
  · rw [← h]; rintro _ ⟨y, hy, rfl⟩
    rw [key]; gcongr; exact hK.inner_le _ hy
  · obtain ⟨y, hy, e⟩ := hK.exists_eq (s * x + α)
    rw [← e, ← key]
    exact hL.inner_le x (h ▸ mem_image_of_mem f hy)

/-- Origin-symmetric bodies whose support functions stay apart under every scaling, rotation and
reflection are not similar. -/
lemma not_similar_of_far {K L : Set Plane} (hK : IsBody K) (hL : IsBody L)
    (pK : Function.Periodic (supp K) π) (pL : Function.Periodic (supp L) π) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) →
      ∃ x, κ ≤ |supp K x - ρ * supp L (s * x + α)|) : ¬ Similar K L := by
  rintro ⟨f, hf⟩
  obtain ⟨ρ, s, α, t, hρ, hs, H⟩ := supp_of_similar hL hK f.symm (by
    rw [← hf, ← image_comp]; simp)
  obtain ⟨x, hx⟩ := h ρ s α hρ hs
  have h1 := H x
  have h2 := H (x + π)
  have e : supp L (s * (x + π) + α) = supp L (s * x + α) := by
    rcases hs with h | h <;> rw [h]
    · rw [show 1 * (x + π) + α = 1 * x + α + π by ring, pL]
    · rw [← pL (-1 * (x + π) + α)]; congr 1; ring
  rw [pK, e, dir_add_pi, inner_neg_left] at h2
  have : supp K x - ρ * supp L (s * x + α) = 0 := by linarith
  rw [this, abs_zero] at hx
  linarith

/-- The two bodies stay at distance `κ` from each other under every scaling, rotation and
reflection. -/
structure FarPair (κ : ℝ) (K L : Set Plane) : Prop where
  symm_left : Function.Periodic (supp K) π
  symm_right : Function.Periodic (supp L) π
  far : ∀ ρ s α : ℝ, 0 < ρ → (s = 1 ∨ s = -1) → ∃ x, κ ≤ |supp K x - ρ * supp L (s * x + α)|

end FixedWidths
