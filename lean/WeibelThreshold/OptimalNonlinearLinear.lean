-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearLinear.lean - the nonlinear estimate: charge, current and the conserved quadratic form of the linear solution
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearCutoff

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

/-! ### Means over the box -/

section Box

variable {L κ : ℝ}

theorem box_wave (hL : 0 < L) (hκ : κ = 2 * π / L) : 0 < κ ∧ κ * L = 2 * π ∧ 2 * π / κ = L := by
  have := Real.pi_pos
  subst hκ
  refine ⟨by positivity, by field_simp, by field_simp⟩

theorem integral_cos_box (hL : 0 < L) (hκ : κ = 2 * π / L) : ∫ x, Real.cos (κ * x) ∂boxMeasure L = 0 := by
  obtain ⟨h0, h1, -⟩ := box_wave hL hκ
  rw [integral_boxMeasure hL, mean, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) h0.ne', h1]
  simp

theorem integral_sin_box (hL : 0 < L) (hκ : κ = 2 * π / L) : ∫ x, Real.sin (κ * x) ∂boxMeasure L = 0 := by
  obtain ⟨h0, h1, -⟩ := box_wave hL hκ
  rw [integral_boxMeasure hL, mean, intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) h0.ne', h1]
  simp

theorem integral_cos_sq_box (hL : 0 < L) (hκ : κ = 2 * π / L) : ∫ x, Real.cos (κ * x) ^ 2 ∂boxMeasure L = 1 / 2 := by
  obtain ⟨h0, h1, -⟩ := box_wave hL hκ
  rw [integral_boxMeasure hL, mean, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) h0.ne', h1, integral_cos_sq]
  simp only [mul_zero, Real.sin_zero, Real.sin_two_pi, Real.cos_two_pi, smul_eq_mul]
  rw [← h1]
  field_simp
  ring

theorem integral_sin_sq_box (hL : 0 < L) (hκ : κ = 2 * π / L) : ∫ x, Real.sin (κ * x) ^ 2 ∂boxMeasure L = 1 / 2 := by
  obtain ⟨h0, h1, -⟩ := box_wave hL hκ
  rw [integral_boxMeasure hL, mean, intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) h0.ne', h1, integral_sin_sq]
  simp only [mul_zero, Real.sin_zero, Real.sin_two_pi, Real.cos_two_pi, smul_eq_mul]
  rw [← h1]
  field_simp
  ring

/-- A function with derivative zero inside an interval has the same value at both ends. -/
theorem eq_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f a = f b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd (by simp)
  simp only [intervalIntegral.integral_zero] at h
  linarith

end Box

/-! ### Velocities -/

section Velocity

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S : ℝ} {g : Measure ℝ} (hS : Setting n ε h k b g S)
include hS

theorem Setting.velW_le (i : Fin (n + 1)) (w : Mom (n + 1)) (p : ℝ) : |velW ε i w p| ≤ ‖w‖ := by
  rw [hS.kin.velW_eq]
  exact OneDim.abs_coord_mul_le hS.kin i w p

theorem Setting.velZ_le (w : Mom (n + 1)) (p : ℝ) : |velZ ε w p| ≤ |p| := by
  rw [hS.kin.velZ_eq]
  exact OneDim.abs_p_mul_le hS.kin w p

theorem Setting.law : EnergyLaw volume ε b := trial_energyLaw hS.energy hS.b_pos

theorem Setting.radial : IsRadial ε := by
  rcases hS.energy with h | h <;> subst h
  · exact isRadial_energyNR _
  · exact isRadial_energyRel _

/-- A continuous function that the weight dominates is integrable in the uniform state. -/
theorem Setting.dom {f : ℝ × Mom (n + 1) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ q, |f q| ≤ C * wt q) : Integrable f (uniformState ε b g) :=
  (hS.weight.const_mul C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

/-- The mean velocity along `x` is zero, also with an even factor. -/
theorem Setting.integral_odd {f : ℝ × Mom (n + 1) → ℝ} (hf : Measurable f) (ho : ∀ P w, f (P, flipW 0 w) = -f (P, w)) : ∫ q, f q ∂uniformState ε b g = 0 := by
  have := hS.prob
  refine integral_odd_of_map (measurePreserving_uniformState hS.law hS.radial (flipZero n)) hf fun q => ?_
  rw [← ho, OptStart.flipW_zero]

theorem Setting.velW_flip (P : ℝ) (w : Mom (n + 1)) : velW ε 0 (flipW 0 w) P = -velW ε 0 w P := by
  have h1 : h (flipW 0 w) P = h w P := by
    rcases hS.energy with h2 | h2
    · subst h2
      have h3 : ∀ w p, velZ energyNR w p = p * h w p := hS.kin.velZ_eq
      have h4 : ∀ (w : Mom (n + 1)) i p, w i * h w p = w i * 1 := fun w i p => by rw [← hS.kin.velW_eq, kinetic_NR.velW_eq]
      by_cases hP : w 0 = 0
      · have : flipW 0 w = w := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [flipW, hP]
          · simp [flipW, Fin.succ_ne_zero]
        rw [this]
      · have h5 := mul_left_cancel₀ hP (h4 w 0 P)
        have h6 : (flipW 0 w) 0 ≠ 0 := by simpa [flipW] using hP
        rw [h5, mul_left_cancel₀ h6 (h4 (flipW 0 w) 0 P)]
    · subst h2
      have h4 : ∀ (w : Mom (n + 1)) i p, w i * h w p = w i * (1 / lorentz w p) := fun w i p => by rw [← hS.kin.velW_eq, kinetic_Rel.velW_eq]
      by_cases hP : w 0 = 0
      · have : flipW 0 w = w := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [flipW, hP]
          · simp [flipW, Fin.succ_ne_zero]
        rw [this]
      · have h5 := mul_left_cancel₀ hP (h4 w 0 P)
        have h6 : (flipW 0 w) 0 ≠ 0 := by simpa [flipW] using hP
        rw [h5, mul_left_cancel₀ h6 (h4 (flipW 0 w) 0 P), lorentz, lorentz, OptStart.norm_flipW]
  rw [hS.kin.velW_eq, hS.kin.velW_eq, h1]
  simp [flipW]

theorem Setting.integral_velW : ∫ q, velW ε 0 q.2 q.1 ∂uniformState ε b g = 0 :=
  hS.integral_odd (hS.kin.continuous_velW_prod 0).measurable fun P w => hS.velW_flip P w

end Velocity

end WeibelThreshold.OptNL
