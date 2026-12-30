module

public import FixedWidths.Approx

@[expose] public section

/-! # One configuration all of whose sub-configurations are badly approximable

We construct `x : Fin k → ℝ` such that, for every `d ≥ 1` and every choice of `d + 1` different
indices, the `d` differences of the chosen coordinates are badly approximable with the exponent
`1/d`. The construction is the avoidance of rational hyperplanes: near a given point, the rational
points of bounded denominator lie on one hyperplane, and one can move away from it; the finitely
many sub-configurations are treated one after the other at every scale. -/

open Finset

namespace FixedWidths

/-- The row `(1, y)`. -/
def row {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 y

/-- The constant of the simplex lemma. -/
noncomputable def simC (d : ℕ) (R : ℝ) : ℝ := ((d + 1).factorial : ℝ) * R ^ d

/-- Determinant form of the simplex lemma. -/
lemma det_rows_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin d → ℝ) (j : Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → Fin d → ℤ) (h1 : ∀ a, 1 ≤ j a) (h2 : ∀ a, simC d R * (j a : ℝ) ^ (d + 1) < 1)
    (h3 : ∀ a i, |(p a i : ℝ) / j a - z i| ≤ R) :
    (Matrix.of fun a => row fun i => (p a i : ℝ) / j a).det = 0 := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun a => row fun i => (p a i : ℝ) / j a
    with hM
  by_contra hne
  have j0 : ∀ a, (0:ℝ) < j a := fun a => by exact_mod_cast h1 a
  -- the determinant is large
  let W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Matrix.of fun a => Fin.cons (j a : ℤ) (p a)
  have hW : (W.det : ℝ) = (∏ a, (j a : ℝ)) * M.det := by
    rw [← Matrix.det_mul_column, ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det]
    congr 1
    ext a c
    refine Fin.cases ?_ (fun i => ?_) c
    · simp [W, M, row]
    · simp only [W, M, row, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Fin.cons_succ, eq_intCast]
      have := (j0 a).ne'
      field_simp
  have hP : 0 < ∏ a, (j a : ℝ) := Finset.prod_pos fun a _ => j0 a
  have hW1 : 1 ≤ (∏ a, (j a : ℝ)) * |M.det| := by
    rw [← abs_of_pos hP, ← abs_mul, ← hW]
    have : W.det ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at hW
      exact hW.elim hP.ne' hne
    exact_mod_cast Int.one_le_abs this
  -- and small
  have hdet : |M.det| ≤ simC d R := by
    let c : Fin (d + 1) → ℝ := Fin.cons 0 fun i => -z i
    let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun a b => M a b + c b * M a 0
    have e : M'.det = M.det := by
      rw [← Matrix.det_transpose M', ← Matrix.det_transpose M]
      exact Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun a b => rfl
    let v : Fin (d + 1) → ℝ := Fin.cons R fun _ => 1
    have e2 : (Matrix.of fun a b => v b * M' a b).det = R * M.det := by
      rw [Matrix.det_mul_row, e, Fin.prod_univ_succ]
      simp [v]
    have hb := Matrix.det_le (A := Matrix.of fun a b => v b * M' a b)
      (abv := AbsoluteValue.abs) (x := R) (fun a b => by
        refine Fin.cases ?_ (fun i => ?_) b
        · simp [v, M', c, M, row, abs_of_pos hR]
        · have := h3 a i
          simpa [v, M', c, M, row, sub_eq_add_neg] using this)
    rw [e2] at hb
    simp only [AbsoluteValue.abs_apply, abs_mul, abs_of_pos hR, Fintype.card_fin, nsmul_eq_mul,
      pow_succ] at hb
    unfold simC
    nlinarith [hb]
  have h4 : (simC d R * ∏ a, (j a : ℝ)) ^ (d + 1) < 1 := by
    have e : (simC d R * ∏ a, (j a : ℝ)) ^ (d + 1) =
        ∏ a : Fin (d + 1), (simC d R * (j a : ℝ) ^ (d + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, mul_pow]; simp
    have hs : 0 < simC d R := by unfold simC; positivity
    rw [e]
    calc _ < ∏ _a : Fin (d + 1), (1:ℝ) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun a _ => by have := j0 a; positivity)
            (fun a _ => h2 a) univ_nonempty
      _ = 1 := by simp
  have h5 : 1 ≤ simC d R * ∏ a, (j a : ℝ) :=
    hW1.trans (by rw [mul_comm]; gcongr)
  exact absurd h4 (not_lt.mpr (one_le_pow₀ h5))

/-- **Simplex lemma.** The rational points of small denominator near `z` lie on a hyperplane. -/
lemma exists_hyperplane {d : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin d → ℝ) :
    ∃ (b : ℝ) (a : Fin d → ℝ), (b ≠ 0 ∨ a ≠ 0) ∧ ∀ (j : ℕ) (p : Fin d → ℤ), 1 ≤ j →
      simC d R * (j:ℝ) ^ (d + 1) < 1 → (∀ i, |(p i : ℝ) / j - z i| ≤ R) →
        b + ∑ i, a i * ((p i : ℝ) / j) = 0 := by
  let V : Set (Fin (d + 1) → ℝ) := {v | ∃ (j : ℕ) (p : Fin d → ℤ), 1 ≤ j ∧
    simC d R * (j:ℝ) ^ (d + 1) < 1 ∧ (∀ i, |(p i : ℝ) / j - z i| ≤ R) ∧
      v = row fun i => (p i : ℝ) / j}
  have hV : Submodule.span ℝ V < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    let B := Module.Basis.ofSpan htop.ge
    have hB : ∀ i, B i ∈ V := fun i => Module.Basis.ofSpan_subset htop.ge ⟨i, rfl⟩
    have : Fintype _ := FiniteDimensional.fintypeBasisIndex B
    let e := Fintype.equivFinOfCardEq
      ((Module.finrank_eq_card_basis B).symm.trans (Module.finrank_fin_fun ℝ))
    let B' := B.reindex e
    have hB' : ∀ i, B' i ∈ V := fun i => by simpa [B'] using hB (e.symm i)
    choose j p h1 h2 h3 h4 using hB'
    have h0 := det_rows_eq_zero hR z j p h1 h2 h3
    have hu := (Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun a => row fun i => (p a i : ℝ) / j a)).1 (by
        have : (Matrix.of fun a => row fun i => (p a i : ℝ) / j a).row = B' := by
          funext a; exact (h4 a).symm
        rw [this]; exact B'.linearIndependent)
    rw [Matrix.isUnit_iff_isUnit_det, h0] at hu
    exact not_isUnit_zero hu
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hV
  have key : ∀ y : Fin d → ℝ, f (row y) =
      f (Pi.single 0 1) + ∑ i, f (Pi.single (Fin.succ i) 1) * y i := by
    intro y
    have : row y = ∑ c, row y c • (Pi.single c (1:ℝ) : Fin (d + 1) → ℝ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, Fin.sum_univ_succ]
    simp [row, mul_comm]
  refine ⟨f (Pi.single 0 1), fun i => f (Pi.single (Fin.succ i) 1), ?_, fun j p h1 h2 h3 => ?_⟩
  · by_contra hcon
    push Not at hcon
    refine hf (LinearMap.pi_ext' fun c => LinearMap.ext_ring ?_)
    refine Fin.cases ?_ (fun i => ?_) c
    · simpa using hcon.1
    · simpa using congrFun hcon.2 i
  · rw [← key]
    exact hle (Submodule.subset_span ⟨j, p, h1, h2, h3, rfl⟩)

section steps

variable {k : ℕ}

/-- The rational point `p / j` is far from the differences of the coordinates `e` of `x`. -/
def FarFrom {d : ℕ} (e : Fin (d + 1) → Fin k) (r : ℝ) (x : Fin k → ℝ) (j : ℕ) (p : Fin d → ℤ) :
    Prop := ∃ i : Fin d, r ≤ |x (e i.succ) - x (e 0) - (p i : ℝ) / j|

lemma abs_sub_le_of_mem {x z : Fin k → ℝ} {r : ℝ} (h : x ∈ Metric.closedBall z r) (i : Fin k) :
    |x i - z i| ≤ r := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist x z i).trans h

/-- One move, away from one hyperplane. -/
lemma one_move {d : ℕ} {e : Fin (d + 1) → Fin k} (he : Function.Injective e) (z : Fin k → ℝ)
    {R : ℝ} (hR : 0 < R) :
    ∃ z', dist z' z ≤ R / 2 ∧ ∀ x ∈ Metric.closedBall z' (R / 8), ∀ (j : ℕ) (p : Fin d → ℤ),
      1 ≤ j → simC d (4 * R) * (j:ℝ) ^ (d + 1) < 1 → FarFrom e (R / 8) x j p := by
  obtain ⟨b, a, hab, H⟩ := exists_hyperplane (R := 4 * R) (by positivity)
    fun i : Fin d => z (e i.succ) - z (e 0)
  let g : (Fin k → ℝ) → ℝ := fun x => b + ∑ i, a i * (x (e i.succ) - x (e 0))
  set S := ∑ i, |a i| with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, |s| = 1 ∧ s * g z = |g z| := by
    rcases le_total 0 (g z) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  let v : Fin k → ℝ := fun c => ∑ i : Fin d, if c = e i.succ then (SignType.sign (a i) : ℝ) else 0
  have v0 : v (e 0) = 0 := Finset.sum_eq_zero fun i _ =>
    ite_eq_right fun h => (Fin.succ_ne_zero i (he h).symm).elim
  have vs : ∀ i : Fin d, v (e i.succ) = SignType.sign (a i) := fun i => by
    simp only [v, he.eq_iff, Fin.succ_inj]
    simp
  have vb : ∀ c, |v c| ≤ 1 := by
    intro c
    by_cases hc : ∃ i : Fin d, c = e i.succ
    · obtain ⟨i, rfl⟩ := hc
      rw [vs]
      rcases lt_trichotomy (a i) 0 with h | h | h <;> simp [h]
    · push Not at hc
      rw [show v c = 0 from Finset.sum_eq_zero fun i _ => ite_eq_right (hc i)]
      simp
  let z' : Fin k → ℝ := fun c => z c + s * (R / 2) * v c
  have hz' : dist z' z ≤ R / 2 := by
    refine (dist_pi_le_iff (by positivity)).2 fun c => ?_
    rw [Real.dist_eq, show z' c - z c = s * (R / 2) * v c by simp only [z']; ring, abs_mul, abs_mul,
      hs, one_mul, abs_of_pos (by positivity)]
    have := vb c
    nlinarith
  have hg' : s * g z' = |g z| + R / 2 * S := by
    have e1 : g z' = g z + s * (R / 2) * S := by
      simp only [g, z', hS, v0, vs]
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← self_mul_sign (a i)]; ring
    have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    rw [e1, mul_add, hsg]
    linear_combination (R / 2 * S) * hss
  refine ⟨z', hz', fun x hx j p h1 h2 => ?_⟩
  by_contra hcon
  unfold FarFrom at hcon
  push Not at hcon
  have hxz : ∀ c, |x c - z c| ≤ 5 * R / 8 := fun c => by
    have h3 := abs_sub_le_of_mem hx c
    have h4 := abs_sub_le_of_mem (Metric.mem_closedBall.2 hz') c
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hnear := H j p h1 h2 fun i => by
    have h3 := hxz (e i.succ)
    have h4 := hxz (e 0)
    have h5 := (hcon i).le
    rw [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  have hgx : |g x| ≤ R / 8 * S := by
    have e1 : g x = ∑ i, a i * (x (e i.succ) - x (e 0) - (p i : ℝ) / j) := by
      have e2 : ∀ i, a i * (x (e i.succ) - x (e 0) - (p i : ℝ) / j) =
          a i * (x (e i.succ) - x (e 0)) - a i * ((p i : ℝ) / j) := fun i => by ring
      simp only [g, e2, Finset.sum_sub_distrib]
      linarith
    rw [e1, hS, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hcon i).le (abs_nonneg _)
  have hgd : |g x - g z'| ≤ R / 4 * S := by
    have e1 : g x - g z' =
        ∑ i, a i * ((x (e i.succ) - z' (e i.succ)) - (x (e 0) - z' (e 0))) := by
      simp only [g]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hS, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h3 := abs_sub_le_of_mem hx (e i.succ)
    have h4 := abs_sub_le_of_mem hx (e 0)
    refine (abs_sub _ _).trans (by linarith)
  have hS0 : S = 0 := by
    have h3 : s * g z' ≤ |g z'| := by
      calc _ ≤ |s * g z'| := le_abs_self _
        _ = _ := by rw [abs_mul, hs, one_mul]
    have h4 : |g z'| ≤ |g x| + |g x - g z'| := by
      have := abs_sub_abs_le_abs_sub (g z') (g x)
      rw [abs_sub_comm] at this; linarith
    have h5 := abs_nonneg (g z)
    nlinarith
  have ha : ∀ i, a i = 0 := fun i =>
    abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (a i)).1 hS0 i
      (mem_univ i))
  simp only [ha, zero_mul, Finset.sum_const_zero, add_zero] at hnear
  exact hab.elim (fun h => h hnear) fun h => h (funext ha)

/-- The indices of the sub-configurations. -/
abbrev Sub (k : ℕ) := (d : Fin k) × (Fin (d.1 + 1) → Fin k)

/-- One scale, with all sub-configurations of a finite set. -/
lemma all_moves (F : Finset (Sub k)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ (z : Fin k → ℝ) (R : ℝ), 0 < R →
      ∃ z', dist z' z + ρ * R ≤ R ∧ ∀ x ∈ Metric.closedBall z' (ρ * R), ∀ t ∈ F,
        Function.Injective t.2 → ∀ (j : ℕ) (p : Fin t.1 → ℤ), 1 ≤ j →
          simC t.1 (4 * R) * (j:ℝ) ^ (t.1.1 + 1) < 1 → FarFrom t.2 (ρ * R) x j p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, le_rfl, fun z R hR => ⟨z, by rw [dist_self]; linarith,
      fun x _ t ht => by simp at ht⟩⟩
  | insert t F _ ih =>
    obtain ⟨ρ, ρ0, ρ1, H⟩ := ih
    refine ⟨ρ / 8, by positivity, by linarith, fun z R hR => ?_⟩
    obtain ⟨z₁, h1, H1⟩ := H z R hR
    have hρR : 0 < ρ * R := by positivity
    obtain ⟨z₂, h2, H2⟩ : ∃ z₂, dist z₂ z₁ ≤ ρ * R / 2 ∧ (Function.Injective t.2 →
        ∀ x ∈ Metric.closedBall z₂ (ρ * R / 8), ∀ (j : ℕ) (p : Fin t.1 → ℤ), 1 ≤ j →
          simC t.1 (4 * (ρ * R)) * (j:ℝ) ^ (t.1.1 + 1) < 1 →
            FarFrom t.2 (ρ * R / 8) x j p) := by
      by_cases ht : Function.Injective t.2
      · obtain ⟨z₂, h, H⟩ := one_move ht z₁ hρR
        exact ⟨z₂, h, fun _ => H⟩
      · exact ⟨z₁, by rw [dist_self]; positivity, fun h => (ht h).elim⟩
    have e8 : ρ / 8 * R = ρ * R / 8 := by ring
    refine ⟨z₂, ?_, fun x hx t' ht' hi j p hj hs => ?_⟩
    · have := dist_triangle z₂ z₁ z
      rw [e8]; linarith
    · rw [e8] at hx ⊢
      rcases Finset.mem_insert.1 ht' with rfl | ht'
      · refine H2 hi x hx j p hj (lt_of_le_of_lt ?_ hs)
        unfold simC
        have : ρ * R ≤ R := by nlinarith
        gcongr
      · obtain ⟨i, h⟩ := H1 x (Metric.closedBall_subset_closedBall' (by linarith) hx) t' ht' hi
          j p hj hs
        exact ⟨i, le_trans (by linarith) h⟩

/-- **The configuration.** All differences in all sub-configurations are badly approximable, with
the exponent belonging to the size of the sub-configuration. -/
theorem exists_all_bad (k : ℕ) : ∃ x : Fin k → ℝ, ∀ (d : ℕ) (e : Fin (d + 1) → Fin k),
    1 ≤ d → Function.Injective e → ∃ c > 0, ∀ (j : ℕ) (p : Fin d → ℤ), 1 ≤ j →
      ∃ i : Fin d, c ≤ j * |j * (x (e i.succ) - x (e 0)) - p i| ^ d := by
  obtain ⟨ρ, ρ0, ρ1, H⟩ := all_moves (k := k) univ
  choose f hf Hf using H
  let z : ℕ → Fin k → ℝ := fun n => Nat.rec 0 (fun n y => f y (ρ ^ n) (by positivity)) n
  have zs : ∀ n, z (n + 1) = f (z n) (ρ ^ n) (by positivity) := fun n => rfl
  have hsub : ∀ n, Metric.closedBall (z (n + 1)) (ρ ^ (n + 1)) ⊆ Metric.closedBall (z n) (ρ ^ n) :=
    fun n => Metric.closedBall_subset_closedBall' (by
      have := hf (z n) (ρ ^ n) (by positivity)
      rw [zs, pow_succ']; linarith)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Metric.closedBall (z n) (ρ ^ n)) hsub
    (fun n => Metric.nonempty_closedBall.2 (by positivity)) (isCompact_closedBall _ _)
    (fun n => Metric.isClosed_closedBall)
  rw [Set.mem_iInter] at hx
  refine ⟨x, fun d e hd he => ?_⟩
  have hdk : d < k := by simpa using Fintype.card_le_of_injective e he
  have hC : 1 ≤ simC d 4 := by
    unfold simC
    have : (1:ℝ) ≤ (d + 1).factorial := by exact_mod_cast (d + 1).factorial_pos
    exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ (by norm_num))
  have hCn : ∀ n, simC d (4 * ρ ^ n) = simC d 4 * (ρ ^ d) ^ n := fun n => by
    unfold simC; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n d, mul_assoc]
  refine ⟨(ρ ^ d) ^ 2 / simC d 4, by positivity, fun j p hj => ?_⟩
  have j0 : (0:ℝ) < j := by exact_mod_cast hj
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hρd : ρ ^ d < 1 := pow_lt_one₀ ρ0.le (by linarith) (by omega)
  have hex : ∃ n, simC d (4 * ρ ^ n) * (j:ℝ) ^ (d + 1) < 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (simC d 4 * (j:ℝ) ^ (d + 1)) by
      positivity) hρd
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hn
    rw [hCn]; linarith
  classical
  set n := Nat.find hex with hn
  have hn1 : simC d (4 * ρ ^ n) * (j:ℝ) ^ (d + 1) < 1 := Nat.find_spec hex
  obtain ⟨i, hi⟩ := Hf (z n) (ρ ^ n) (by positivity) x (by
    have := hx (n + 1); rwa [zs, pow_succ'] at this) ⟨⟨d, hdk⟩, e⟩ (mem_univ _) he j p hj hn1
  refine ⟨i, ?_⟩
  -- the scale `n` is comparable with `j ^ (-(1 + 1/d))`
  have hlow : (ρ ^ d) ^ 2 ≤ simC d 4 * (j:ℝ) ^ (d + 1) * (ρ ^ d * (ρ ^ d) ^ n) := by
    have hp : 0 < ρ ^ d := by positivity
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h6 : 1 ≤ simC d 4 * (j:ℝ) ^ (d + 1) :=
        one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ j1)
      rw [h0, pow_zero, mul_one]
      calc (ρ ^ d) ^ 2 = ρ ^ d * ρ ^ d := sq _
        _ ≤ simC d 4 * (j:ℝ) ^ (d + 1) * ρ ^ d := by gcongr; linarith
    · have h6 := Nat.find_min hex (m := n - 1) (by omega)
      rw [not_lt, hCn] at h6
      have e6 : (ρ ^ d) ^ n = (ρ ^ d) ^ (n - 1) * ρ ^ d := by
        rw [← pow_succ]; congr 1; omega
      rw [e6]
      calc (ρ ^ d) ^ 2 = (ρ ^ d) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (ρ ^ d) ^ 2 * (simC d 4 * (ρ ^ d) ^ (n - 1) * (j:ℝ) ^ (d + 1)) := by gcongr
        _ = _ := by ring
  have hi' : ρ * ρ ^ n * j ≤ |j * (x (e i.succ) - x (e 0)) - p i| := by
    have e7 : (j:ℝ) * (x (e i.succ) - x (e 0)) - p i =
        (x (e i.succ) - x (e 0) - (p i : ℝ) / j) * j := by field_simp
    rw [e7, abs_mul, abs_of_pos j0]
    exact mul_le_mul_of_nonneg_right hi j0.le
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hlow
    _ = j * (ρ * ρ ^ n * j) ^ d * simC d 4 := by ring
    _ ≤ _ := by gcongr

end steps

end FixedWidths
