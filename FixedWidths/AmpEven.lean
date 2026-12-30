module

public import FixedWidths.AmpFix
public import FixedWidths.Reflect

@[expose] public section

/-!
# Evenness of the fixed point

The equation commutes with the reflection `θ ↦ -θ`, so the solution for an even base is even.
-/

open Real MeasureTheory Set

namespace FixedWidths
open Jet

namespace Jet
variable (u v w : Jet) (θ α x : ℝ)

/-- The reflected jet. -/
noncomputable def nj (u : Jet) : Jet where
  f0 t := u.f0 (-t)
  f1 t := -u.f1 (-t)
  f2 t := u.f2 (-t)
  d1 t := ((u.d1 (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  d2 t := ((u.d2 (-t)).comp t (hasDerivAt_neg t)).fun_neg.congr_deriv (by ring)
  c2 := u.c2.comp continuous_neg
  per t := by
    have := u.per (-t - 2 * π)
    rw [sub_add_cancel] at this
    rw [this]; congr 1; ring

lemma nj_lin : (u.lin x v).nj = u.nj.lin x v.nj := ext' fun _ => rfl
lemma nj_const (c : ℝ) : (const c).nj = const c := ext' fun _ => rfl

lemma W_nj (p : ℝ) : W p u.nj θ = W p u (-θ) := by
  have e : ∀ α, u.nj.R θ α ^ p * (u.nj.rho α * u.nj.B θ α) = (fun α => u.R (-θ) α ^ p * (u.rho α * u.B (-θ) α)) (-α) := fun α => by
    have c1 : cos (-α - -θ) = cos (α - θ) := by rw [← cos_neg]; congr 1; ring
    have c2 : sin (-α - -θ) = -sin (α - θ) := by rw [← sin_neg]; congr 1; ring
    have b : u.nj.B θ α = u.B (-θ) (-α) := by simp only [B, nj, c1, c2]; ring
    have s : u.nj.S θ α = -u.S (-θ) (-α) := by simp only [S, nj, c1, c2]; ring
    have r : u.nj.rho α = u.rho (-α) := rfl
    beta_reduce
    rw [R, R, b, s, r, neg_sq]
  have per : Function.Periodic (fun α => u.R (-θ) α ^ p * (u.rho α * u.B (-θ) α)) (2 * π) := fun α => by
    simp only [u.rho_per, u.B_per, u.R_per]
  rw [W, W]
  simp only [e]
  rw [intervalIntegral.integral_comp_neg (fun α => u.R (-θ) α ^ p * (u.rho α * u.B (-θ) α))]
  have := per.intervalIntegral_add_eq (-(2 * π)) 0
  simpa using this

lemma F_nj (p : ℝ) : F p u.nj θ = F p u (-θ) := by rw [F, F, W_nj]; rfl

lemma FN_nj (p j : ℝ) : FN p j u.nj θ = FN p j u (-θ) := by
  rw [FN, FN, ← F_nj, pert, pert, nj_lin, nj_const]

lemma Tq_nj (p j e : ℝ) : Tq p j e v.nj w.nj θ = Tq p j e v w (-θ) := by
  rw [Tq, Tq, ← nj_lin, ← nj_lin, FN_nj, FN_nj]

lemma cosJ_nj (n : ℤ) : (cosJ n 0).nj = cosJ n 0 := ext' fun t => by
  change cos (n * -t + 0) = cos (n * t + 0)
  rw [← cos_neg]; congr 1; ring

end Jet

lemma CF_rfY (n : ℤ) (b : ℝ) (g : YS) : CF n b (rfY g) = CF n (-b) g := by
  have : (CF n b).comp rfY = CF n (-b) := ext_cosY fun m a => by
    change CF n b (rfY (cosY m a)) = CF n (-b) (cosY m a)
    rw [rfY_cosY, CF_cosY, CF_cosY, show -b - a = -(b - -a) by ring, show -b + a = -(b + -a) by ring,
      cos_neg, cos_neg]
  exact congrArg (fun f : YS →L[ℝ] ℝ => f g) this

lemma RM_rfY {m : ℕ → ℝ} (h : ∃ A, IsMult (fun n => (m n.natAbs : ℂ)) A) (g : YS) : RM m (rfY g) = rfY (RM m g) := by
  have : (RM m).comp rfY = rfY.comp (RM m) := ext_cosY fun n a => by
    change RM m (rfY (cosY n a)) = rfY (RM m (cosY n a))
    rw [rfY_cosY, RM_cosY h, RM_cosY h, map_smul, rfY_cosY]
  exact congrArg (fun f : YS →L[ℝ] YS => f g) this

lemma SB.rfl' {j : ℕ} {s : ℝ} {g : YS} (h : SB j s g) : SB j s (rfY g) :=
  ⟨(norm_rfY_le g).trans h.b, fun n hn b => by rw [CF_rfY]; exact h.c n hn _⟩

namespace Amp
variable {p : ℝ} {j : ℕ} (H : Amp (2 * p + 3) j) (R : Reg j p)

include H in
lemma LamJ_nj (g : YS) : (H.LamJ g).nj = H.LamJ (rfY g) := ext' fun t => by
  change RM _ g ((-t / 2 : ℝ) : Circ) = RM _ (rfY g) ((t / 2 : ℝ) : Circ)
  rw [RM_rfY H.ex_mu, rfY_apply, ← AddCircle.coe_neg, neg_div]

include H in
lemma wJ_nj (g : YS) : (H.wJ g).nj = H.wJ (rfY g) := by rw [wJ, wJ, nj_lin, cosJ_nj, H.LamJ_nj]

lemma TY_nj (v : Jet) (hv : v.nj = v) (e : ℝ) (g : YS) : TY R v (H.wJ (rfY g)) e = rfY (TY R v (H.wJ g) e) := by
  ext x
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  rw [rfY_apply]
  change Tq p j e v (H.wJ (rfY g)) (2 * x) = Tq p j e v (H.wJ g) (2 * -x)
  rw [← H.wJ_nj]
  conv_lhs => rw [← hv]
  rw [Tq_nj, mul_neg]

lemma PsiE_nj (v : Jet) (hv : v.nj = v) (e : ℝ) (g : YS) : H.PsiE R v e (rfY g) = rfY (H.PsiE R v e g) := by
  have hP : ∀ g, Pr j (rfY g) = rfY (Pr j g) := RM_rfY ⟨2, mult_Pr j⟩
  simp only [PsiE, EE, TY_nj H R v hv, hP, map_sub, map_neg]

/-- The fixed point over an even base is even. -/
lemma Ok.even {v : Jet} {e D B : ℝ} (O : H.Ok v e D B) (hv : v.nj = v) {g : YS} (hg : SB j (24 * eeK * D) g)
    (h : H.PsiE R v e g = g) : rfY g = g := by
  have := fix_close (Ψ := H.PsiE R v e) (Ψ' := H.PsiE R v e) (by have := H.j2; omega)
    (fun g g' s hg hg' hs => O.contr R hg hg' hs) hg.rfl' hg (by rw [PsiE_nj H R v hv, h]) h
  rw [sub_self, norm_zero, mul_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The quotient over an even base has no sine part. -/
lemma Ok.sine {v : Jet} {e D B : ℝ} (O : H.Ok v e D B) (hv : v.nj = v) {g : YS} (hg : SB j (24 * eeK * D) g)
    (h : H.PsiE R v e g = g) (n : ℤ) : CF n (π / 2) (TY R v (H.wJ g) e) = 0 := by
  have h1 := TY_nj H R v hv e g
  rw [O.even H R hv hg h] at h1
  have h2 := CF_rfY n (π / 2) (TY R v (H.wJ g) e)
  rw [← h1] at h2
  have h3 : CF n (-(π / 2)) (TY R v (H.wJ g) e) = -CF n (π / 2) (TY R v (H.wJ g) e) := by
    rw [CF_apply, CF_apply, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    beta_reduce
    rw [show (n:ℝ) * θ + π / 2 = n * θ + -(π / 2) + π by ring, cos_add_pi]; ring
  linarith

end Amp
end FixedWidths
