module
public import FixedWidths.Smoothing

/-!
# Trigonometric polynomials, their `L¹` norm, and smoothing kernels
-/
@[expose] public section
open Real MeasureTheory Set Finset
open scoped RealInnerProductSpace

namespace FixedWidths

lemma int_cos_int {k : ℤ} (hk : k ≠ 0) : ∫ s in (0:ℝ)..2 * π, cos (k * s) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos, mul_zero, sin_zero,
    sub_zero, show (k:ℝ) * (2 * π) = (2 * k : ℤ) * π by push_cast; ring, sin_int_mul_pi, smul_zero]

/-- Orthogonality of the cosines. -/
lemma int_cos_cos (l m : ℕ) : ∫ s in (0:ℝ)..2 * π, cos (l * s) * cos (m * s) =
    if l = m then (if l = 0 then 2 * π else π) else 0 := by
  have e : ∀ s : ℝ, cos (l * s) * cos (m * s) = (1 / 2) * cos (((l - m : ℤ):ℝ) * s) + (1 / 2) * cos (((l + m : ℤ):ℝ) * s) := by
    intro s
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]; ring
  have h1 : Continuous fun s : ℝ => (1 / 2 : ℝ) * cos (((l - m : ℤ):ℝ) * s) := by fun_prop
  have h2 : Continuous fun s : ℝ => (1 / 2 : ℝ) * cos (((l + m : ℤ):ℝ) * s) := by fun_prop
  simp only [e]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rcases eq_or_ne l m with rfl | hlm
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp; ring
    · rw [int_cos_int (k := (l + l : ℤ)) (by omega)]
      have : l ≠ 0 := by omega
      simp [this]
  · rw [int_cos_int (k := (l - m : ℤ)) (by omega), int_cos_int (k := (l + m : ℤ)) (by omega)]
    simp [hlm]

namespace Jet

/-- `θ ↦ ∑ c_l cos l (θ - x)`. -/
noncomputable def trig (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : Jet where
  f0 t := ∑ l ∈ range n, c l * cos (l * (t - x))
  f1 t := ∑ l ∈ range n, -(l * c l * sin (l * (t - x)))
  f2 t := ∑ l ∈ range n, -(l ^ 2 * c l * cos (l * (t - x)))
  d1 t := HasDerivAt.fun_sum fun l _ => by
    have h : HasDerivAt (fun t : ℝ => (l:ℝ) * (t - x)) l t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (l:ℝ)
    exact (h.cos.const_mul (c l)).congr_deriv (by ring)
  d2 t := HasDerivAt.fun_sum fun l _ => by
    have h : HasDerivAt (fun t : ℝ => (l:ℝ) * (t - x)) l t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (l:ℝ)
    exact (h.sin.const_mul (l * c l)).fun_neg.congr_deriv (by ring)
  c2 := by fun_prop
  per t := by
    refine sum_congr rfl fun l _ => ?_
    rw [show (l:ℝ) * (t + 2 * π - x) = l * (t - x) + l * (2 * π) by ring, cos_add_nat_mul_two_pi]

variable (c c' : ℕ → ℝ) (n : ℕ) (x t : ℝ)

lemma trig_f0 : (trig c n x).f0 t = ∑ l ∈ range n, c l * cos (l * (t - x)) := rfl

lemma trig_rho : (trig c n x).rho t = ∑ l ∈ range n, (1 - (l:ℝ) ^ 2) * c l * cos (l * (t - x)) := by
  show (∑ l ∈ range n, c l * cos (l * (t - x))) + (∑ l ∈ range n, -(l ^ 2 * c l * cos (l * (t - x)))) = _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

lemma cos_nat_add_pi (l : ℕ) (a : ℝ) : cos (l * (a + π)) = (-1) ^ l * cos (l * a) := by
  rw [mul_add, cos_add, cos_nat_mul_pi, sin_nat_mul_pi]; ring

lemma trig_G : (trig c n x).G t = ∑ l ∈ range n, (1 + (-1) ^ l) * c l * cos (l * (t - x)) := by
  rw [G, trig_f0, trig_f0, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [show t + π - x = t - x + π by ring, cos_nat_add_pi]; ring

lemma trig_G1 : (trig c n x).G1 t = ∑ l ∈ range n, -((1 + (-1) ^ l) * l * c l * sin (l * (t - x))) := by
  show (∑ l ∈ range n, -(l * c l * sin (l * (t - x)))) + (∑ l ∈ range n, -(l * c l * sin (l * (t + π - x)))) = _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [show t + π - x = t - x + π by ring, mul_add (l:ℝ) (t - x) π, sin_add, cos_nat_mul_pi, sin_nat_mul_pi]; ring

lemma shift_period {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) :
    ∫ t in (0:ℝ)..2 * π, F (t - x) = ∫ t in (0:ℝ)..2 * π, F t := by
  rw [intervalIntegral.integral_comp_sub_right]
  have := hF.intervalIntegral_add_eq (0 - x) 0
  rw [zero_add] at this
  rw [← this]; congr 1; ring

lemma cos_nat_per (l : ℕ) (s : ℝ) : cos (l * (s + 2 * π)) = cos (l * s) := by
  rw [mul_add, cos_add_nat_mul_two_pi]

lemma sq_cos : ∫ s in (0:ℝ)..2 * π, (∑ l ∈ range n, c l * cos (l * s)) ^ 2 ≤ 2 * π * ∑ l ∈ range n, c l ^ 2 := by
  have e : ∀ s : ℝ, (∑ l ∈ range n, c l * cos (l * s)) ^ 2 =
      ∑ l ∈ range n, ∑ m ∈ range n, c l * c m * (cos (l * s) * cos (m * s)) := fun s => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, int_cos_cos, mul_ite, mul_zero, sum_ite_eq, hl, if_true]
  split_ifs
  · nlinarith
  · nlinarith [mul_nonneg pi_pos.le (sq_nonneg (c l))]


lemma int_sin_sin (l m : ℕ) : ∫ s in (0:ℝ)..2 * π, sin (l * s) * sin (m * s) =
    if l = m then (if l = 0 then 0 else π) else 0 := by
  have h := int_cos_cos l m
  have e : ∀ s : ℝ, sin (l * s) * sin (m * s) = cos (((l - m : ℤ):ℝ) * s) - cos (l * s) * cos (m * s) := by
    intro s; push_cast; rw [sub_mul, cos_sub]; ring
  have h1 : Continuous fun s : ℝ => cos (((l - m : ℤ):ℝ) * s) := by fun_prop
  have h2 : Continuous fun s : ℝ => cos (l * s) * cos (m * s) := by fun_prop
  simp only [e]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), h]
  rcases eq_or_ne l m with rfl | hlm
  · by_cases h0 : l = 0
    · simp [h0]
    · simp [h0]; ring
  · rw [int_cos_int (k := (l - m : ℤ)) (by omega)]; simp [hlm]

lemma sq_sin : ∫ s in (0:ℝ)..2 * π, (∑ l ∈ range n, c l * sin (l * s)) ^ 2 ≤ 2 * π * ∑ l ∈ range n, c l ^ 2 := by
  have e : ∀ s : ℝ, (∑ l ∈ range n, c l * sin (l * s)) ^ 2 =
      ∑ l ∈ range n, ∑ m ∈ range n, c l * c m * (sin (l * s) * sin (m * s)) := fun s => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
  refine sum_le_sum fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, int_sin_sin, mul_ite, mul_zero, sum_ite_eq, hl, if_true]
  split_ifs
  · exact mul_nonneg two_pi_pos.le (sq_nonneg _)
  · nlinarith [mul_nonneg pi_pos.le (sq_nonneg (c l))]

/-- `L¹` norm from the square norm. -/
lemma l1_of_sq {F : ℝ → ℝ} (hF : Continuous F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫ s in (0:ℝ)..2 * π, F s ^ 2 ≤ 2 * π * A ^ 2) : ∫ s in (0:ℝ)..2 * π, |F s| ≤ 2 * π * A := by
  rcases hA.eq_or_lt with rfl | hA
  · have h0 : ∀ B > 0, ∫ s in (0:ℝ)..2 * π, |F s| ≤ 2 * π * B := fun B hB => by
      have : ∫ s in (0:ℝ)..2 * π, |F s| ≤ ∫ s in (0:ℝ)..2 * π, (F s ^ 2 / (2 * B) + B / 2) :=
        intervalIntegral.integral_mono_on two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s _ => by
          rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (|F s| - B), sq_abs (F s)]
      have h1 : Continuous fun s => F s ^ 2 / (2 * B) := by fun_prop
      have h2 : Continuous fun _ : ℝ => B / 2 := by fun_prop
      rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at this
      have h3 : (∫ s in (0:ℝ)..2 * π, F s ^ 2) / (2 * B) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by simpa using h) (by positivity)
      nlinarith [pi_pos]
    refine le_of_forall_pos_le_add fun e he => ?_
    have := h0 (e / (2 * π)) (by positivity)
    rw [mul_div_cancel₀ _ two_pi_pos.ne'] at this
    linarith
  · have : ∫ s in (0:ℝ)..2 * π, |F s| ≤ ∫ s in (0:ℝ)..2 * π, (F s ^ 2 / (2 * A) + A / 2) :=
      intervalIntegral.integral_mono_on two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s _ => by
        rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|F s| - A), sq_abs (F s)]
    have h1 : Continuous fun s => F s ^ 2 / (2 * A) := by fun_prop
    have h2 : Continuous fun _ : ℝ => A / 2 := by fun_prop
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at this
    have h3 : (∫ s in (0:ℝ)..2 * π, F s ^ 2) / (2 * A) ≤ π * A := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [pi_pos]

/-- `L¹` norm of a cosine polynomial. -/
lemma l1_cos {A : ℝ} (hA : 0 ≤ A) (h : ∑ l ∈ range n, c l ^ 2 ≤ A ^ 2) :
    ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, c l * cos (l * (t - x))| ≤ 2 * π * A := by
  have hp : Function.Periodic (fun s : ℝ => |∑ l ∈ range n, c l * cos (l * s)|) (2 * π) := fun s => by
    simp only [cos_nat_per]
  have := shift_period x hp
  rw [this]
  refine l1_of_sq (by fun_prop) hA ((sq_cos c n).trans ?_)
  have := two_pi_pos; gcongr

lemma sin_nat_per (l : ℕ) (s : ℝ) : sin (l * (s + 2 * π)) = sin (l * s) := by
  rw [mul_add, sin_add_nat_mul_two_pi]

/-- `L¹` norm of a sine polynomial. -/
lemma l1_sin {A : ℝ} (hA : 0 ≤ A) (h : ∑ l ∈ range n, c l ^ 2 ≤ A ^ 2) :
    ∫ t in (0:ℝ)..2 * π, |∑ l ∈ range n, c l * sin (l * (t - x))| ≤ 2 * π * A := by
  have hp : Function.Periodic (fun s : ℝ => |∑ l ∈ range n, c l * sin (l * s)|) (2 * π) := fun s => by
    simp only [sin_nat_per]
  have := shift_period x hp
  rw [this]
  refine l1_of_sq (by fun_prop) hA ((sq_sin c n).trans ?_)
  have := two_pi_pos; gcongr

/-- Coefficients of a probability density. -/
lemma coeff_eq (m : ℕ) (hm : m < n) : ∫ s in (0:ℝ)..2 * π, (trig c n 0).f0 s * cos (m * s) =
    c m * (if m = 0 then 2 * π else π) := by
  have e : ∀ s, (trig c n 0).f0 s * cos (m * s) = ∑ l ∈ range n, c l * (cos (l * s) * cos (m * s)) := fun s => by
    rw [trig_f0, sum_mul, sub_zero]; exact sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun l _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, int_cos_cos, mul_ite, mul_zero]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd (mem_range.2 hm) h)]
  simp

lemma Ker.coeff_zero {ν : ℝ} (k : Ker ν (trig c n 0)) (hn : 0 < n) : c 0 = 1 / (2 * π) := by
  have := coeff_eq c n 0 hn
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, if_true] at this
  rw [k.mass] at this
  field_simp; linarith

lemma Ker.coeff_le {ν : ℝ} (k : Ker ν (trig c n 0)) {m : ℕ} (hm : m < n) : |c m| ≤ 1 := by
  have h1 := coeff_eq c n m hm
  have h2 := k.abs_avg_le (f := fun s => cos (m * s)) (by fun_prop) (C := 1) fun s => abs_cos_le_one _
  have e : ∫ s in (0:ℝ)..2 * π, cos (m * s) * (trig c n 0).f0 s = ∫ s in (0:ℝ)..2 * π, (trig c n 0).f0 s * cos (m * s) := by
    simp only [mul_comm]
  rw [e, h1, abs_mul] at h2
  have h3 : (1:ℝ) ≤ |if m = 0 then 2 * π else π| := by
    split_ifs
    · rw [abs_of_pos two_pi_pos]; linarith [pi_gt_three]
    · rw [abs_of_pos pi_pos]; linarith [pi_gt_three]
  nlinarith [abs_nonneg (c m)]

end Jet

/-- `∫ ((1 + cos s) / 2) ^ n`. -/
noncomputable def cosI (n : ℕ) : ℝ := ∫ s in (0:ℝ)..2 * π, ((1 + cos s) / 2) ^ n

lemma cosI_pos (n : ℕ) : 0 < cosI n := by
  refine intervalIntegral.integral_pos two_pi_pos (by fun_prop) (fun s _ => ?_) ⟨0, ⟨le_rfl, two_pi_pos.le⟩, by simp⟩
  have := neg_one_le_cos s
  exact pow_nonneg (by linarith) _

lemma cosI_succ (n : ℕ) : (2 * n + 2) * cosI (n + 1) = (2 * n + 1) * cosI n := by
  have d : ∀ s, HasDerivAt (fun s => sin s * ((1 + cos s) / 2) ^ n)
      ((2 * n + 2) * ((1 + cos s) / 2) ^ (n + 1) - (2 * n + 1) * ((1 + cos s) / 2) ^ n) s := fun s => by
    have h1 : HasDerivAt (fun s => (1 + cos s) / 2) (-sin s / 2) s := ((hasDerivAt_cos s).const_add 1).div_const 2
    refine ((hasDerivAt_sin s).fun_mul (h1.fun_pow n)).congr_deriv ?_
    rcases n with _ | n
    · simp; ring
    · simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ _ (n + 1), pow_succ _ n]
      linear_combination -((n:ℝ) + 1) / 2 * ((1 + cos s) / 2) ^ n * sin_sq_add_cos_sq s
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π) (fun s _ => d s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h1 : Continuous fun s : ℝ => (2 * (n:ℝ) + 2) * ((1 + cos s) / 2) ^ (n + 1) := by fun_prop
  have h2 : Continuous fun s : ℝ => (2 * (n:ℝ) + 1) * ((1 + cos s) / 2) ^ n := by fun_prop
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  simp at this
  unfold cosI; linarith

/-- The span of the cosines. -/
noncomputable def cosSpan : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range fun l : ℕ => fun s : ℝ => cos (l * s))

lemma cos_mem (l : ℕ) : (fun s : ℝ => cos (l * s)) ∈ cosSpan := Submodule.subset_span ⟨l, rfl⟩

lemma mul_mem {f : ℝ → ℝ} (hf : f ∈ cosSpan) : (fun s => (1 + cos s) / 2 * f s) ∈ cosSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    rcases l with _ | l
    · have h := cosSpan.add_mem (cosSpan.smul_mem (1 / 2) (cos_mem 0)) (cosSpan.smul_mem (1 / 2) (cos_mem 1))
      convert h using 1
      funext s; simp; ring
    · have h := cosSpan.add_mem (cosSpan.smul_mem (1 / 2) (cos_mem (l + 1)))
        (cosSpan.add_mem (cosSpan.smul_mem (1 / 4) (cos_mem (l + 2))) (cosSpan.smul_mem (1 / 4) (cos_mem l)))
      convert h using 1
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [show ((l:ℝ) + 2) * s = (l + 1) * s + s by ring, show (l:ℝ) * s = (l + 1) * s - s by ring, cos_add, cos_sub]
      ring
  | zero => convert cosSpan.zero_mem using 1; funext s; simp
  | add f g _ _ hf hg => convert cosSpan.add_mem hf hg using 1; funext s; simp; ring
  | smul a f _ hf => convert cosSpan.smul_mem a hf using 1; funext s; simp; ring

lemma pow_mem (n : ℕ) : (fun s => ((1 + cos s) / 2) ^ n) ∈ cosSpan := by
  induction n with
  | zero => convert cos_mem 0 using 1; funext s; simp
  | succ n ih => convert mul_mem ih using 1; funext s; rw [pow_succ']

/-- Smoothing kernels that are cosine polynomials. -/
theorem exists_ker {ν : ℝ} (hν : 0 < ν) : ∃ c : ℕ → ℝ, ∃ n, 2 ≤ n ∧ Jet.Ker ν (Jet.trig c n 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ν ^ 2)
  have hI := cosI_pos N
  have hN0 : (0:ℝ) < N + 1 := by positivity
  set a : ℝ := (1 - 1 / (N + 1)) / cosI N with ha
  set b : ℝ := 1 / (N + 1) / (2 * π) with hb
  have he : 1 / ((N:ℝ) + 1) ≤ 1 := by rw [div_le_one hN0]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hI.le
  have hb0 : 0 < b := by positivity
  have hm := cosSpan.add_mem (cosSpan.smul_mem a (pow_mem N)) (cosSpan.smul_mem b (cos_mem 0))
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hm
  have hP : Continuous fun s : ℝ => a * ((1 + cos s) / 2) ^ N := by fun_prop
  have key : ∀ n, c.support.sup id + 1 ≤ n → ∀ s, (Jet.trig c n 0).f0 s = a * ((1 + cos s) / 2) ^ N + b := by
    intro n hn s
    have h1 := congrFun hc s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_zero, zero_mul, cos_zero, mul_one] at h1
    rw [← h1, Jet.trig_f0, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, sub_zero]
    refine (Finset.sum_subset (fun l hl => ?_) fun l _ hl => ?_).symm
    · rw [Finset.mem_range]
      have := Finset.le_sup (f := id) hl
      simp only [id] at this; omega
    · rw [Finsupp.notMem_support_iff.1 hl, zero_mul]
  set n := c.support.sup id + 2 with hn
  have k := key n (by omega)
  refine ⟨c, n, by omega, ?_, ?_, ?_⟩
  · refine ⟨b, hb0, fun s => ?_⟩
    rw [k]
    have := neg_one_le_cos s
    have : 0 ≤ ((1 + cos s) / 2) ^ N := pow_nonneg (by linarith) _
    have := mul_nonneg ha0 this
    linarith
  · simp only [k]
    rw [intervalIntegral.integral_add (hP.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change a * cosI N + _ = 1
    rw [ha, hb]; field_simp; ring
  · simp only [k]
    have e : ∀ s, (1 - cos s) * (a * ((1 + cos s) / 2) ^ N + b) =
        2 * a * ((1 + cos s) / 2) ^ N - 2 * a * ((1 + cos s) / 2) ^ (N + 1) + b * (1 - cos s) := fun s => by
      rw [pow_succ]; ring
    simp only [e]
    have h1 : Continuous fun s : ℝ => 2 * a * ((1 + cos s) / 2) ^ N := by fun_prop
    have h2 : Continuous fun s : ℝ => 2 * a * ((1 + cos s) / 2) ^ (N + 1) := by fun_prop
    have h3 : Continuous fun s : ℝ => b * (1 - cos s) := by fun_prop
    have h12 : Continuous fun s : ℝ => 2 * a * ((1 + cos s) / 2) ^ N - 2 * a * ((1 + cos s) / 2) ^ (N + 1) := h1.sub h2
    rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _)]
    have e1 : ∫ s in (0:ℝ)..2 * π, cos s = 0 := by simp
    rw [e1, intervalIntegral.integral_const]
    change 2 * a * cosI N - 2 * a * cosI (N + 1) + _ ≤ _
    have e2 : cosI (N + 1) = (2 * N + 1) / (2 * N + 2) * cosI N := by
      have := cosI_succ N
      field_simp; linarith
    have e3 : 2 * a * cosI N - 2 * a * cosI (N + 1) = (1 - 1 / (N + 1)) / (N + 1) := by
      rw [e2, ha]; field_simp; ring
    have e4 : b * ((2 * π - 0) • (1:ℝ) - 0) = 1 / (N + 1) := by
      rw [hb, smul_eq_mul]; field_simp; ring
    rw [e3, e4]
    have e5 : (1 - 1 / ((N:ℝ) + 1)) / (N + 1) ≤ 1 / (N + 1) := by
      have : 0 < 1 / ((N:ℝ) + 1) := by positivity
      gcongr; linarith
    have e6 : 1 / ((N:ℝ) + 1) ≤ ν ^ 2 / 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN
      rw [div_le_iff₀ hN0]
      nlinarith [sq_nonneg ν]
    linarith

end FixedWidths
