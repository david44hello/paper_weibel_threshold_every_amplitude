-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearCutoff.lean - the nonlinear estimate: a smooth cutoff in the momenta, and tails of the uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBasic

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

/-- One factor of the cutoff: it is one for `r² ≤ R²` and zero for `r² ≥ 2 R²`, as a function of `s = r²`. -/
noncomputable def step (R s : ℝ) : ℝ := Real.smoothTransition (2 - s / R ^ 2)

theorem step_nonneg (R s : ℝ) : 0 ≤ step R s := Real.smoothTransition.nonneg _

theorem step_le_one (R s : ℝ) : step R s ≤ 1 := Real.smoothTransition.le_one _

theorem step_eq_one {R s : ℝ} (hR : 0 < R) (hs : s ≤ R ^ 2) : step R s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : s / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hs
  linarith

theorem step_eq_zero {R s : ℝ} (hR : 0 < R) (hs : 2 * R ^ 2 ≤ s) : step R s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ s / R ^ 2 := (le_div_iff₀ (by positivity)).2 hs
  linarith

/-- The smooth cutoff in `(P, w)`: one for `|P|, |w| ≤ R` and zero if `|P| > 2 R` or `|w| > 2 R`. -/
noncomputable def cut {d : ℕ} (R : ℝ) (q : ℝ × Mom d) : ℝ := step R (q.1 ^ 2) * step R (‖q.2‖ ^ 2)

variable {d : ℕ} {R : ℝ}

theorem cut_nonneg (R : ℝ) (q : ℝ × Mom d) : 0 ≤ cut R q := mul_nonneg (step_nonneg _ _) (step_nonneg _ _)

theorem cut_le_one (R : ℝ) (q : ℝ × Mom d) : cut R q ≤ 1 := mul_le_one₀ (step_le_one _ _) (step_nonneg _ _) (step_le_one _ _)

theorem cut_eq_one (hR : 0 < R) {q : ℝ × Mom d} (h1 : |q.1| ≤ R) (h2 : ‖q.2‖ ≤ R) : cut R q = 1 := by
  rw [cut, step_eq_one hR (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2), step_eq_one hR (pow_le_pow_left₀ (norm_nonneg _) h2 2), one_mul]

theorem cut_eq_zero (hR : 0 < R) {q : ℝ × Mom d} (h : 2 * R < |q.1| ∨ 2 * R < ‖q.2‖) : cut R q = 0 := by
  rcases h with h | h
  · rw [cut, step_eq_zero (s := q.1 ^ 2) hR (by rw [← sq_abs q.1]; nlinarith), zero_mul]
  · rw [cut, step_eq_zero (s := ‖q.2‖ ^ 2) hR (by nlinarith), mul_zero]

theorem contDiff_step (R : ℝ) : ContDiff ℝ ∞ (step R) := by
  unfold step
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

theorem contDiff_cut (R : ℝ) : ContDiff ℝ ∞ (cut (d := d) R) :=
  ((contDiff_step R).comp (contDiff_fst.pow 2)).mul ((contDiff_step R).comp (contDiff_snd.norm_sq ℝ))

theorem continuous_cut (R : ℝ) : Continuous (cut (d := d) R) := (contDiff_cut R).continuous

theorem cut_flip (R : ℝ) (j : Fin d) (P : ℝ) (w : Mom d) : cut R (P, flipW j w) = cut R (P, w) := by simp only [cut, OptStart.norm_flipW]

/-- The derivative of the cutoff in the momentum component `w i`. -/
noncomputable def cutD (R : ℝ) (i : Fin d) (q : ℝ × Mom d) : ℝ := step R (q.1 ^ 2) * (deriv (step R) (‖q.2‖ ^ 2) * (2 * q.2 i))

theorem continuous_cutD (R : ℝ) (i : Fin d) : Continuous (cutD R i) := by
  have h1 : Continuous (deriv (step R)) := (contDiff_step R).continuous_deriv (by simp)
  have h2 : Continuous (step R) := (contDiff_step R).continuous
  unfold cutD
  exact (h2.comp (by fun_prop)).mul ((h1.comp (by fun_prop)).mul (by fun_prop))

theorem hasLineDerivAt_cut (R : ℝ) (i : Fin d) (P : ℝ) (w : Mom d) :
    HasLineDerivAt ℝ (fun w' => cut R (P, w')) (cutD R i (P, w)) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun s : ℝ => ‖w + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * w i) 0 := hasLineDerivAt_normSq i w
  have h0 : ‖w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖w‖ ^ 2 := by simp
  have h2 : HasDerivAt (step R) (deriv (step R) (‖w‖ ^ 2)) (‖w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) := by
    rw [h0]
    exact ((contDiff_step R).differentiable (by simp) _).hasDerivAt
  exact (HasDerivAt.comp (h₂ := step R) (h := fun s : ℝ => ‖w + s • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) 0 h2 h1).const_mul (step R (P ^ 2))

/-! ### Tails -/

/-- One outside of the box `|P|, |w| ≤ R`, and zero inside. -/
noncomputable def far (R : ℝ) (q : ℝ × Mom d) : ℝ := ({q | R < |q.1| ∨ R < ‖q.2‖} : Set (ℝ × Mom d)).indicator (fun _ => 1) q

theorem measurableSet_far (R : ℝ) : MeasurableSet ({q | R < |q.1| ∨ R < ‖q.2‖} : Set (ℝ × Mom d)) := by
  have h1 : MeasurableSet {q : ℝ × Mom d | R < |q.1|} := measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {q : ℝ × Mom d | R < ‖q.2‖} := measurableSet_lt measurable_const (by fun_prop)
  exact h1.union h2

theorem measurable_far (R : ℝ) : Measurable (far (d := d) R) := measurable_const.indicator (measurableSet_far R)

theorem far_nonneg (R : ℝ) (q : ℝ × Mom d) : 0 ≤ far R q := indicator_nonneg (fun _ _ => zero_le_one) _

theorem far_le_one (R : ℝ) (q : ℝ × Mom d) : far R q ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _

theorem far_eq_one {q : ℝ × Mom d} (h : R < |q.1| ∨ R < ‖q.2‖) : far R q = 1 := indicator_of_mem (s := {q : ℝ × Mom d | R < |q.1| ∨ R < ‖q.2‖}) h _

theorem one_sub_cut_le (hR : 0 < R) (q : ℝ × Mom d) : 1 - cut R q ≤ far R q := by
  by_cases h : R < |q.1| ∨ R < ‖q.2‖
  · rw [far_eq_one h]
    linarith [cut_nonneg R q]
  · push Not at h
    rw [cut_eq_one hR h.1 h.2, sub_self]
    exact far_nonneg R q

/-- The tail of the weight in the uniform state. -/
noncomputable def tail (ε : Mom d → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (R : ℝ) : ℝ := ∫ q, far R q * wt q ∂uniformState ε b g

variable {ε : Mom d → ℝ → ℝ} {b : ℝ} {g : Measure ℝ}

theorem integrable_far_wt (hw : Integrable (wt (d := d)) (uniformState ε b g)) (R : ℝ) : Integrable (fun q => far R q * wt q) (uniformState ε b g) :=
  hw.bdd_mul (c := 1) (measurable_far R).aestronglyMeasurable (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (far_nonneg R q)]; exact far_le_one R q)

theorem tail_nonneg (R : ℝ) : 0 ≤ tail ε b g R := integral_nonneg fun q => mul_nonneg (far_nonneg R q) (zero_le_one.trans (one_le_wt q))

theorem tendsto_tail (hw : Integrable (wt (d := d)) (uniformState ε b g)) : Tendsto (tail ε b g) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _q : ℝ × Mom d, (0 : ℝ) ∂uniformState ε b g := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun q => wt q) (Eventually.of_forall fun R => (integrable_far_wt hw R).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun q => ?_) hw (Eventually.of_forall fun q => ?_)
  · have h1 := zero_le_one.trans (one_le_wt q)
    rw [Real.norm_of_nonneg (mul_nonneg (far_nonneg R q) h1)]
    exact mul_le_of_le_one_left h1 (far_le_one R q)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max |q.1| ‖q.2‖)] with R hR
    have h1 : q ∉ {q : ℝ × Mom d | R < |q.1| ∨ R < ‖q.2‖} := by
      simp only [mem_setOf_eq, not_or, not_lt]
      exact ⟨(le_max_left _ _).trans hR, (le_max_right _ _).trans hR⟩
    rw [far, indicator_of_notMem h1, zero_mul]

/-- The part of an integral that the cutoff removes. -/
theorem abs_integral_cut_sub_le (hw : Integrable (wt (d := d)) (uniformState ε b g)) (hR : 0 < R) {f : ℝ × Mom d → ℝ}
    (hf : AEStronglyMeasurable f (uniformState ε b g)) {C : ℝ} (hC : ∀ q, |f q| ≤ C * wt q) :
    |∫ q, f q ∂uniformState ε b g - ∫ q, cut R q * f q ∂uniformState ε b g| ≤ C * tail ε b g R := by
  have h1 : Integrable f (uniformState ε b g) := (hw.const_mul C).mono' hf (Eventually.of_forall hC)
  have h2 : Integrable (fun q => cut R q * f q) (uniformState ε b g) := h1.bdd_mul (c := 1) (continuous_cut R).aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (cut_nonneg R q)]; exact cut_le_one R q)
  rw [← integral_sub h1 h2, tail, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (h1.sub h2).abs ((integrable_far_wt hw R).const_mul C) fun q => ?_)
  have h3 : f q - cut R q * f q = (1 - cut R q) * f q := by ring
  simp only
  rw [h3, abs_mul, abs_of_nonneg (by linarith [cut_le_one R q])]
  calc _ ≤ far R q * (C * wt q) := mul_le_mul (one_sub_cut_le hR q) (hC q) (abs_nonneg _) (far_nonneg R q)
    _ = _ := by ring

end WeibelThreshold.OptNL
