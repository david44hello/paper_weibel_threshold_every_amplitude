-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymReduce.lean - relativistic beams with unsymmetric drifts: the elementary inequality follows from the simplified inequality at one point
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymMono

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-! ### The heat -/

theorem hasDerivAt_logAux (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ ↦ x * (6 + x) / (6 + 4 * x) - Real.log (1 + x)) (4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x))) x := by
  have h1 : (6 + 4 * x) ≠ 0 := by positivity
  have h2 : (1 + x) ≠ 0 := by positivity
  have ha : HasDerivAt (fun x : ℝ ↦ x * (6 + x)) (1 * (6 + x) + x * 1) x := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add 6)
  have hb : HasDerivAt (fun x : ℝ ↦ 6 + 4 * x) (4 * 1) x := ((hasDerivAt_id' x).const_mul 4).const_add 6
  have hc : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := ((hasDerivAt_id' x).const_add 1).log h2
  refine ((ha.div hb h1).sub hc).congr_deriv ?_
  field_simp; ring

/-- `ln (1 + t) ≤ t (6 + t) / (6 + 4 t)`. -/
theorem log_le_pade {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ t * (6 + t) / (6 + 4 * t) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x * (6 + x) / (6 + 4 * x) - Real.log (1 + x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hasDerivAt_logAux x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_logAux x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := hx
      rw [(hasDerivAt_logAux x hx0.le).deriv]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at this
  linarith

/-- The heat costs at most `t² ((3 + t) / (6 + 4 t) + χ)`. -/
theorem heatCost_le {t χ : ℝ} (ht : 0 ≤ t) (hχ : 0 ≤ χ) (hχ1 : χ ≤ 1) :
    (1 + t) * (2 * cOne (1 - 1 / (1 + t)) - cOne ((1 - 1 / (1 + t)) * (1 - χ))) ≤ t ^ 2 * ((3 + t) / (6 + 4 * t) + χ) := by
  have h1 : 0 < 1 + t := by positivity
  have hτ : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp; ring
  have hq : 0 < 1 + t * χ := by positivity
  have e1 : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
  have e2 : 1 - t / (1 + t) * (1 - χ) = (1 + t * χ) / (1 + t) := by field_simp; ring
  have l1 : Real.log ((1 + t)⁻¹) = -Real.log (1 + t) := Real.log_inv _
  have l2 : Real.log ((1 + t * χ) / (1 + t)) = Real.log (1 + t * χ) - Real.log (1 + t) := Real.log_div hq.ne' h1.ne'
  have l3 : Real.log (1 + t * χ) ≤ t * χ := by linarith [Real.log_le_sub_one_of_pos hq]
  have l4 := log_le_pade ht
  rw [hτ, cOne, cOne, e1, e2, l1, l2]
  have h6 : 0 < 6 + 4 * t := by positivity
  have key : (1 + t) * (2 * (- -Real.log (1 + t) - t / (1 + t)) - (-(Real.log (1 + t * χ) - Real.log (1 + t)) - t / (1 + t) * (1 - χ)))
      = (1 + t) * Real.log (1 + t) + (1 + t) * Real.log (1 + t * χ) - t * (1 + χ) := by field_simp; ring
  rw [key]
  have h7 : (1 + t) * (t * (6 + t) / (6 + 4 * t)) = t ^ 2 * ((3 + t) / (6 + 4 * t)) + t := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left l3 h1.le, mul_le_mul_of_nonneg_left l4 h1.le]

/-! ### The power -/

/-- `(1 + X)^p ≥ 1 + p X / (1 + (1 - p) X)` for `0 ≤ p ≤ 1`. -/
theorem rpow_lower {X p : ℝ} (hX : 0 ≤ X) (hp : 0 ≤ p) (hp1 : p ≤ 1) : 1 + p * X / (1 + (1 - p) * X) ≤ (1 + X) ^ p := by
  have h1 : 0 < 1 + X := by positivity
  have h2 : (1 + X) ^ (1 - p) ≤ 1 + (1 - p) * X := rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have h3 : 0 < 1 + (1 - p) * X := by nlinarith [mul_nonneg (sub_nonneg.2 hp1) hX]
  have h4 : (1 + X) ^ p * (1 + X) ^ (1 - p) = 1 + X := by rw [← Real.rpow_add h1]; simp
  have h5 : 1 + p * X / (1 + (1 - p) * X) = (1 + X) / (1 + (1 - p) * X) := by field_simp; ring
  rw [h5, div_le_iff₀ h3]
  calc 1 + X = (1 + X) ^ p * (1 + X) ^ (1 - p) := h4.symm
    _ ≤ (1 + X) ^ p * (1 + (1 - p) * X) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1.le _)

end WeibelThreshold
