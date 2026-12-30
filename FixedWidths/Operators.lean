module

public import FixedWidths.Flux

@[expose] public section

/-!
# The operators on scaled jets

For continuous fields `v, w` of scaled two-jets on the circle `ℝ / π ℤ` we define the linearised
operator `opN v w`, its derivative at the disc `opB v w`, and the remainder `opT v w`, with bounds
which do not depend on the frequency.
-/

open Real MeasureTheory Set

namespace FixedWidths

instance factPi : Fact (0 < π) := ⟨pi_pos⟩

/-- The circle `ℝ / π ℤ`. -/
abbrev Circ := AddCircle π
/-- Continuous jet fields. -/
abbrev JS := C(Circ, VecJet)
/-- Continuous functions. -/
abbrev YS := C(Circ, ℝ)

/-- The pair of jets at `x` and `x + s`. -/
noncomputable def pt (v : JS) (x : Circ) (s : ℝ) : Jet2 := (v x, v (x + (s : Circ)))

@[simp] lemma pt_zero (x : Circ) (s : ℝ) : pt 0 x s = 0 := rfl
lemma pt_add (v w : JS) (x : Circ) (s : ℝ) : pt (v + w) x s = pt v x s + pt w x s := rfl
lemma pt_sub (v w : JS) (x : Circ) (s : ℝ) : pt (v - w) x s = pt v x s - pt w x s := rfl
lemma pt_smul (c : ℝ) (v : JS) (x : Circ) (s : ℝ) : pt (c • v) x s = c • pt v x s := rfl

lemma norm_pt_le (v : JS) (x : Circ) (s : ℝ) : ‖pt v x s‖ ≤ ‖v‖ :=
  (Prod.norm_def _).trans_le (max_le (v.norm_coe_le_norm _) (v.norm_coe_le_norm _))

lemma continuous_pt (v : JS) : Continuous fun q : Circ × ℝ => pt v q.1 q.2 := by
  have : Continuous fun q : Circ × ℝ => q.1 + (q.2 : Circ) :=
    continuous_fst.add ((AddCircle.continuous_mk' π).comp continuous_snd)
  exact (v.continuous.comp continuous_fst).prodMk (v.continuous.comp this)

section cont
variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {p w : X → Jet2} (hf : Continuous f)
  (hp : Continuous p) (hw : Continuous w) (j : ℝ)
include hf hp

lemma continuous_beta : Continuous fun x => beta j (f x) (p x) := by
  simp only [beta_apply]; fun_prop

lemma continuous_beta' : Continuous fun x => beta' j (f x) (p x) := by
  simp only [beta'_apply]; fun_prop

lemma continuous_bI : Continuous fun x => bI j (f x) (p x) :=
  (by fun_prop : Continuous fun x => 1 + cos (f x)).add (continuous_beta hf hp j)

lemma continuous_bI' : Continuous fun x => bI' j (f x) (p x) :=
  (by fun_prop : Continuous fun x => -sin (f x)).add (continuous_beta' hf hp j)

lemma continuous_nI_rpow {r : ℝ} (hr : 0 ≤ r) : Continuous fun x => nI j (f x) (p x) ^ r :=
  (((continuous_bI hf hp j).pow 2).add ((continuous_bI' hf hp j).pow 2)).rpow_const
    fun _ => Or.inr hr

include hw

lemma continuous_gI {r : ℝ} (hr : 0 ≤ r) : Continuous fun x => gI j r (f x) (p x) (w x) := by
  have a := continuous_nI_rpow hf hp j hr
  have b := continuous_beta hf hw j
  have b2 := continuous_beta hf hp j
  have c : Continuous fun x => rhoA j (p x) := (rhoA j).continuous.comp hp
  have d : Continuous fun x => rhoT j (p x) := (rhoT j).continuous.comp hp
  have e : Continuous fun x => rhoT j (w x) := (rhoT j).continuous.comp hw
  simp only [gI, add_apply, smul_apply, smul_eq_mul]
  fun_prop

lemma continuous_dgI {r : ℝ} (hr : 1 ≤ r) : Continuous fun x => dgI j r (f x) (p x) (w x) := by
  have a : Continuous fun x => (2 + 2 * cos (f x)) ^ r :=
    (continuous_base r (by linarith)).comp hf
  have a' : Continuous fun x => (2 + 2 * cos (f x)) ^ (r - 1) :=
    (continuous_base (r - 1) (by linarith)).comp hf
  have b := continuous_beta hf hw j
  have b2 := continuous_beta hf hp j
  have b3 := continuous_beta' hf hp j
  have c : Continuous fun x => rhoA j (p x) := (rhoA j).continuous.comp hp
  have d : Continuous fun x => rhoT j (p x) := (rhoT j).continuous.comp hp
  have e : Continuous fun x => rhoT j (w x) := (rhoT j).continuous.comp hw
  simp only [dgI]
  fun_prop

end cont

section lin
variable (j r s : ℝ) (p p' w w' : Jet2) (c : ℝ)

lemma gI_add : gI j r s p (w + w') = gI j r s p w + gI j r s p w' := by
  simp only [gI, map_add, add_apply, smul_apply, smul_eq_mul]; ring
lemma gI_smul : gI j r s p (c • w) = c * gI j r s p w := by
  simp only [gI, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
lemma dgI_add : dgI j r s p (w + w') = dgI j r s p w + dgI j r s p w' := by
  simp only [dgI, map_add]; ring
lemma dgI_smul : dgI j r s p (c • w) = c * dgI j r s p w := by
  simp only [dgI, map_smul, smul_eq_mul]; ring
lemma dgI_add_left : dgI j r s (p + p') w = dgI j r s p w + dgI j r s p' w := by
  simp only [dgI, map_add]; ring
lemma dgI_smul_left : dgI j r s (c • p) w = c * dgI j r s p w := by
  simp only [dgI, map_smul, smul_eq_mul]; ring

end lin

variable {j r : ℝ}

/-- Integration of a jointly continuous integrand. -/
noncomputable def avg (r : ℝ) (G : Circ → ℝ → ℝ) (hG : Continuous fun q : Circ × ℝ => G q.1 q.2) :
    YS :=
  ⟨fun x => (Zk r)⁻¹ * ∫ s in -π..π, G x s,
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG _ _)⟩

/-- The linearisation at `v` in the direction `w`. -/
noncomputable def opN (H : Reg j r) (v w : JS) : YS :=
  avg r (fun x s => gI j r s (pt v x s) (pt w x s))
    (continuous_gI continuous_snd (continuous_pt v) (continuous_pt w) j H.r0.le)

/-- The second derivative at the disc. -/
noncomputable def opB (H : Reg j r) (v w : JS) : YS :=
  avg r (fun x s => dgI j r s (pt v x s) (pt w x s))
    (continuous_dgI continuous_snd (continuous_pt v) (continuous_pt w) j (by linarith [H.r2]))

/-- The remainder. -/
noncomputable def opT (H : Reg j r) (v w : JS) : YS := opN H v w - opN H 0 w - opB H v w

variable (H : Reg j r)

lemma opN_apply (v w : JS) (x : Circ) : opN H v w x =
    (Zk r)⁻¹ * ∫ s in -π..π, gI j r s (pt v x s) (pt w x s) := rfl

lemma opB_apply (v w : JS) (x : Circ) : opB H v w x =
    (Zk r)⁻¹ * ∫ s in -π..π, dgI j r s (pt v x s) (pt w x s) := rfl

include H in
lemma intN (v w : JS) (x : Circ) (a b : ℝ) :
    IntervalIntegrable (fun s => gI j r s (pt v x s) (pt w x s)) volume a b :=
  ((continuous_gI continuous_snd (continuous_pt v) (continuous_pt w) j H.r0.le).comp
    (Continuous.prodMk_right x)).intervalIntegrable _ _

include H in
lemma intB (v w : JS) (x : Circ) (a b : ℝ) :
    IntervalIntegrable (fun s => dgI j r s (pt v x s) (pt w x s)) volume a b :=
  ((continuous_dgI continuous_snd (continuous_pt v) (continuous_pt w) j
    (by linarith [H.r2])).comp (Continuous.prodMk_right x)).intervalIntegrable _ _

lemma opN_add (v w w' : JS) : opN H v (w + w') = opN H v w + opN H v w' := by
  ext x
  rw [add_apply, opN_apply, opN_apply, opN_apply, ← mul_add,
    ← intervalIntegral.integral_add (intN H _ _ _ _ _) (intN H _ _ _ _ _)]
  simp only [pt_add, gI_add]

lemma opN_smul (c : ℝ) (v w : JS) : opN H v (c • w) = c • opN H v w := by
  ext x
  rw [smul_apply, opN_apply, opN_apply, smul_eq_mul, mul_left_comm c,
    ← intervalIntegral.integral_const_mul c]
  simp only [pt_smul, gI_smul]

lemma opB_add (v w w' : JS) : opB H v (w + w') = opB H v w + opB H v w' := by
  ext x
  rw [add_apply, opB_apply, opB_apply, opB_apply, ← mul_add,
    ← intervalIntegral.integral_add (intB H _ _ _ _ _) (intB H _ _ _ _ _)]
  simp only [pt_add, dgI_add]

lemma opB_smul (c : ℝ) (v w : JS) : opB H v (c • w) = c • opB H v w := by
  ext x
  rw [smul_apply, opB_apply, opB_apply, smul_eq_mul, mul_left_comm c,
    ← intervalIntegral.integral_const_mul c]
  simp only [pt_smul, dgI_smul]

lemma opB_add_left (v v' w : JS) : opB H (v + v') w = opB H v w + opB H v' w := by
  ext x
  rw [add_apply, opB_apply, opB_apply, opB_apply, ← mul_add,
    ← intervalIntegral.integral_add (intB H _ _ _ _ _) (intB H _ _ _ _ _)]
  simp only [pt_add, dgI_add_left]

lemma opB_smul_left (c : ℝ) (v w : JS) : opB H (c • v) w = c • opB H v w := by
  ext x
  rw [smul_apply, opB_apply, opB_apply, smul_eq_mul, mul_left_comm c,
    ← intervalIntegral.integral_const_mul c]
  simp only [pt_smul, dgI_smul_left]

/-- The absolute constant of the operator bounds. -/
noncomputable def opC : ℝ := 2 * π * gaussC * ptC

lemma ptC_pos : 0 < ptC := by unfold ptC; norm_num

lemma opC_pos : 0 < opC := by
  have := gaussC_pos; have := ptC_pos; unfold opC; positivity

include H in
lemma avg_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ s, |s| ≤ π → |f s| ≤ ptC * c * (major j s ^ r * (1 + j * |s|) ^ 3)) :
    |(Zk r)⁻¹ * ∫ s in -π..π, f s| ≤ opC * c := by
  have := normalized_le H.j1 H.lo H.hi (by linarith [H.r2]) (mul_nonneg ptC_pos.le hc) hf
  refine this.trans (le_of_eq ?_)
  unfold opC; ring

lemma weight_nonneg (H : Reg j r) {s : ℝ} (hs : |s| ≤ π) :
    0 ≤ major j s ^ r * (1 + j * |s|) ^ 3 := by
  have h0 := H.j0
  have := rpow_nonneg (show 0 ≤ major j s by linarith [two_le_major h0 hs]) r
  positivity

theorem norm_opN_le {v : JS} (hv : ‖v‖ ≤ 1) (w : JS) : ‖opN H v w‖ ≤ opC * ‖w‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg opC_pos.le (norm_nonneg _))]
  intro x
  refine avg_le H (norm_nonneg _) fun s hs => ?_
  refine (abs_gI_zero_le H hs _ _ ((norm_pt_le v x s).trans hv)).trans ?_
  have := weight_nonneg H hs
  have := ptC_pos.le
  have := norm_pt_le w x s
  gcongr

theorem norm_opB_le (v w : JS) : ‖opB H v w‖ ≤ opC * (‖v‖ * ‖w‖) := by
  rw [ContinuousMap.norm_le _ (mul_nonneg opC_pos.le (by positivity))]
  intro x
  refine avg_le H (by positivity) fun s hs => ?_
  refine (abs_dgI_le H hs _ _).trans ?_
  have := weight_nonneg H hs
  have := ptC_pos.le
  have := norm_pt_le w x s
  have := norm_pt_le v x s
  rw [← mul_assoc ptC]
  gcongr

theorem norm_opT_sub_le {R : ℝ} (hR : R ≤ 1) {v v' : JS} (hv : ‖v‖ ≤ R) (hv' : ‖v'‖ ≤ R)
    (w : JS) : ‖opT H v w - opT H v' w‖ ≤ opC * (R * ‖v - v'‖ * ‖w‖) := by
  have hR0 : 0 ≤ R := (norm_nonneg v).trans hv
  rw [ContinuousMap.norm_le _ (mul_nonneg opC_pos.le (by positivity))]
  intro x
  have e : (opT H v w - opT H v' w) x = (Zk r)⁻¹ * ∫ s in -π..π,
      ((gI j r s (pt v x s) (pt w x s) - gI j r s 0 (pt w x s) - dgI j r s (pt v x s) (pt w x s)) -
      (gI j r s (pt v' x s) (pt w x s) - gI j r s 0 (pt w x s) -
        dgI j r s (pt v' x s) (pt w x s))) := by
    have i0 := intN H 0 w x (-π) π
    simp only [pt_zero] at i0
    rw [intervalIntegral.integral_sub (((intN H _ _ _ _ _).sub i0).sub (intB H _ _ _ _ _))
      (((intN H _ _ _ _ _).sub i0).sub (intB H _ _ _ _ _)),
      intervalIntegral.integral_sub ((intN H _ _ _ _ _).sub i0) (intB H _ _ _ _ _),
      intervalIntegral.integral_sub ((intN H _ _ _ _ _).sub i0) (intB H _ _ _ _ _),
      intervalIntegral.integral_sub (intN H _ _ _ _ _) i0,
      intervalIntegral.integral_sub (intN H _ _ _ _ _) i0]
    simp only [opT, sub_apply, opN_apply, opB_apply, pt_zero]
    ring
  rw [e]
  refine avg_le H (by positivity) fun s hs => ?_
  refine (abs_taylor_le H hs hR ((norm_pt_le v x s).trans hv) ((norm_pt_le v' x s).trans hv')
    _).trans ?_
  have := weight_nonneg H hs
  have := ptC_pos.le
  have := norm_pt_le w x s
  have h2 := norm_pt_le (v - v') x s
  rw [pt_sub] at h2
  calc _ ≤ ptC * R * ‖v - v'‖ * ‖w‖ * (major j s ^ r * (1 + j * |s|) ^ 3) := by gcongr
    _ = _ := by ring

lemma opT_zero_left (w : JS) : opT H 0 w = 0 := by
  have : opB H 0 w = 0 := by
    have := opB_smul_left H 0 0 w
    simpa using this
  simp [opT, this]

theorem norm_opT_le {R : ℝ} (hR : R ≤ 1) {v : JS} (hv : ‖v‖ ≤ R) (w : JS) :
    ‖opT H v w‖ ≤ opC * (R ^ 2 * ‖w‖) := by
  have hR0 : 0 ≤ R := (norm_nonneg v).trans hv
  have := norm_opT_sub_le H hR hv (by simpa using hR0 : ‖(0:JS)‖ ≤ R) w
  rw [opT_zero_left, sub_zero, sub_zero] at this
  refine this.trans ?_
  have := opC_pos.le
  rw [pow_two]
  gcongr

lemma opT_add (v w w' : JS) : opT H v (w + w') = opT H v w + opT H v w' := by
  simp only [opT, opN_add, opB_add]; abel

lemma opT_smul (c : ℝ) (v w : JS) : opT H v (c • w) = c • opT H v w := by
  simp only [opT, opN_smul, opB_smul, smul_sub]

end FixedWidths
