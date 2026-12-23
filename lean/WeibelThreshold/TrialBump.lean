-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialBump.lean - a smooth periodic function that is one on a short part of the period and zero outside a slightly longer part
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Main
public import WeibelThreshold.Rectangle

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-- The bump, before the choice of the two levels `α < β`. -/
noncomputable def bump (α β y : ℝ) : ℝ := Real.smoothTransition ((-Real.cos (2 * π * y) - α) / (β - α))

theorem bump_contDiff (α β : ℝ) : ContDiff ℝ 2 (bump α β) := by
  have h1 : ContDiff ℝ 2 fun y : ℝ => (-Real.cos (2 * π * y) - α) / (β - α) := by fun_prop
  have h2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact h2.comp h1

theorem bump_periodic (α β : ℝ) : Function.Periodic (bump α β) 1 := by
  intro y
  have h : Real.cos (2 * π * (y + 1)) = Real.cos (2 * π * y) := by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  simp only [bump, h]

/-- On the period `[0,1]` the function `-cos (2πy)` depends only on the distance from the middle. -/
theorem neg_cos_eq (y : ℝ) : -Real.cos (2 * π * y) = Real.cos (2 * π * |y - 1 / 2|) := by
  have h1 : 2 * π * |y - 1 / 2| = |2 * π * y - π| := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
    congr 1
    ring
  rw [h1, Real.cos_abs, Real.cos_sub_pi]

/-- **The bump function**: period one, values in `[0,1]`, equal to one on the middle fraction `(1-θ)θ` of the period and zero outside the middle fraction `θ`. -/
theorem exists_bump {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ Function.Periodic h 1 ∧ (∀ y, 0 ≤ h y) ∧ (∀ y, h y ≤ 1) ∧ (∃ D : ℝ, ∀ y, |deriv h y| ≤ D) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, |y - 1 / 2| ≤ (1 - θ) * θ / 2 → h y = 1) ∧ ∀ y ∈ Ioc (0 : ℝ) 1, ¬ |y - 1 / 2| ≤ θ / 2 → h y = 0 := by
  have hpi := Real.pi_pos
  have hθ : (1 - θ) * θ < θ := by nlinarith
  have hθ0 : 0 < (1 - θ) * θ := mul_pos (by linarith) h0
  have hlt : Real.cos (π * θ) < Real.cos (π * ((1 - θ) * θ)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  set α := Real.cos (π * θ) with hα
  set β := Real.cos (π * ((1 - θ) * θ)) with hβ
  have hαβ : 0 < β - α := by linarith
  have hhalf : ∀ y ∈ Ioc (0 : ℝ) 1, |y - 1 / 2| ≤ 1 / 2 := fun y hy => by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨bump α β, bump_contDiff α β, bump_periodic α β, fun y => Real.smoothTransition.nonneg _, fun y => Real.smoothTransition.le_one _, ?_, ?_, ?_⟩
  · refine periodic_bounded one_pos (fun y => ?_) ((bump_contDiff α β).continuous_deriv (by norm_num))
    have h2 : (fun z => bump α β (z + 1)) = bump α β := funext (bump_periodic α β)
    rw [← deriv_comp_add_const, h2]
  · intro y hy hy1
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div hαβ, neg_cos_eq]
    have : β ≤ Real.cos (2 * π * |y - 1 / 2|) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) ?_
      calc 2 * π * |y - 1 / 2| ≤ 2 * π * ((1 - θ) * θ / 2) := by gcongr
        _ = _ := by ring
    linarith
  · intro y hy hy1
    refine Real.smoothTransition.zero_of_nonpos ?_
    refine div_nonpos_of_nonpos_of_nonneg ?_ hαβ.le
    rw [neg_cos_eq]
    have h3 := hhalf y hy
    have : Real.cos (2 * π * |y - 1 / 2|) ≤ α := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) ?_
      calc π * θ = 2 * π * (θ / 2) := by ring
        _ ≤ _ := by
          have := (not_le.1 hy1).le
          gcongr
    linarith

/-- The middle fraction `s` of the period `L`. -/
def middle (L s : ℝ) : Set ℝ := {x | |x / L - 1 / 2| ≤ s / 2}

theorem measurableSet_middle (L s : ℝ) : MeasurableSet (middle L s) :=
  measurableSet_le (by fun_prop) measurable_const

theorem boxMeasure_middle {L s : ℝ} (hL : 0 < L) (h0 : 0 ≤ s) (h1 : s < 1) : (boxMeasure L).real (middle L s) = s := by
  have h : middle L s ∩ Ioc 0 L = Icc (L * ((1 - s) / 2)) (L * ((1 + s) / 2)) := by
    ext x
    simp only [middle, mem_inter_iff, mem_setOf_eq, mem_Ioc, mem_Icc, abs_le]
    have h2 : x / L - 1 / 2 ≤ s / 2 ↔ x ≤ L * ((1 + s) / 2) := by
      rw [← div_le_iff₀' hL]
      constructor <;> intro _ <;> linarith
    have h3 : -(s / 2) ≤ x / L - 1 / 2 ↔ L * ((1 - s) / 2) ≤ x := by
      rw [← le_div_iff₀' hL]
      constructor <;> intro _ <;> linarith
    rw [h2, h3]
    constructor
    · rintro ⟨⟨h4, h5⟩, _⟩
      exact ⟨h4, h5⟩
    · rintro ⟨h4, h5⟩
      refine ⟨⟨h4, h5⟩, lt_of_lt_of_le (mul_pos hL (by linarith)) h4, h5.trans ?_⟩
      nlinarith
  rw [Measure.real, boxMeasure, Measure.smul_apply, Measure.restrict_apply (measurableSet_middle L s), h, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le), ENNReal.toReal_ofReal]
  · field_simp
    ring
  · have : 0 ≤ L * ((1 + s) / 2) - L * ((1 - s) / 2) := by nlinarith
    positivity

/-- Points of the box, in units of its length. -/
theorem ae_box_mem {L : ℝ} (hL : 0 < L) : ∀ᵐ x ∂boxMeasure L, x / L ∈ Ioc (0 : ℝ) 1 := by
  unfold boxMeasure
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ⟨div_pos hx.1 hL, (div_le_one hL).2 hx.2⟩

end WeibelThreshold
