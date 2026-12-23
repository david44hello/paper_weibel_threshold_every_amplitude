-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux10.lean - the numerical inequalities at the end of the proof of the sharp torus inequality
-/
-- version 1.0, December 2026
module

public import Mathlib

@[expose] public section

namespace WeibelThreshold

/-- Case `t ≤ 0.42 d` or `t ≥ 2.38 d`. -/
theorem chain_far {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (h : t ≤ 0.42 * d ∨ 2.38 * d ≤ t) : 2 * d * t ≤ 5 / 12 * (d + t) ^ 2 := by
  rcases h with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h), mul_nonneg hd (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h), mul_nonneg hd (sub_nonneg.2 h)]

/-- Case `d ≥ 1/8`: the maximum over `t`. -/
theorem chain_mid {d t g κ : ℝ} (hg : 3 / 5 * g ^ 2 - g ≤ κ) : g * d * t ≤ κ * d ^ 2 + 5 / 12 * (d + t) ^ 2 := by
  have h1 := mul_nonneg (sub_nonneg.2 hg) (sq_nonneg d)
  nlinarith [sq_nonneg (t + 6 / 5 * (5 / 6 - g) * d)]

/-- The first polynomial, `d ≤ 0.06`, at the end point. -/
theorem poly_one {ρ : ℝ} (h1 : 0.42 ≤ ρ) (h2 : ρ ≤ 2.38) :
    0 ≤ 7 / 12 * (ρ - 1) ^ 2 + 0.06 * (-0.13 + 1.75 * ρ - 1.2 * ρ ^ 2 - 0.145 * ρ ^ 3) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (ρ - 1.07)), sq_nonneg (ρ - 1.07)]

/-- The second polynomial, `d ≤ 1/8`, at the end point. -/
theorem poly_two {ρ : ℝ} (h1 : 0.42 ≤ ρ) (h2 : ρ ≤ 2.38) :
    0 ≤ 7 / 12 * (ρ - 1) ^ 2 + 1 / 8 * (-0.13 + 1.58 * ρ - 0.57 * ρ ^ 2 - 0.16 * ρ ^ 3) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (ρ - 1.01)), sq_nonneg (ρ - 1.01)]

/-- From the end point to all smaller `d`. -/
theorem poly_scale {d d1 ρ J : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ d1) (hd0 : 0 < d1) (h : 0 ≤ 7 / 12 * (ρ - 1) ^ 2 + d1 * J) :
    0 ≤ 7 / 12 * (ρ - 1) ^ 2 + d * J := by
  have h1 : 0 ≤ (d1 - d) * (7 / 12 * (ρ - 1) ^ 2) := mul_nonneg (by linarith) (by positivity)
  have h2 := mul_nonneg hd h
  have h3 : d1 * (7 / 12 * (ρ - 1) ^ 2 + d * J) = (d1 - d) * (7 / 12 * (ρ - 1) ^ 2) + d * (7 / 12 * (ρ - 1) ^ 2 + d1 * J) := by ring
  have h4 : 0 ≤ d1 * (7 / 12 * (ρ - 1) ^ 2 + d * J) := by linarith
  exact nonneg_of_mul_nonneg_right h4 hd0

/-- Case `d ≤ 1/8` and `0.42 d ≤ t ≤ 2.38 d`. Here `σ` is the slope in `l0 α ≥ 1/6 - σ d`. -/
theorem chain_near {d t W α l0 g σ τ d1 : ℝ} (hd : 0 < d) (hd1 : d ≤ d1) (h1 : 0.42 * d ≤ t) (h2 : t ≤ 2.38 * d)
    (hW : W = 2 * d - g * d ^ 2) (hlW : l0 ≤ 1 + W) (hα0 : 0 ≤ α) (hα : 1 / 6 - σ * d ≤ l0 * α) (hτ : 0.13 * (1 + W) ≤ τ)
    (hpoly : ∀ ρ : ℝ, 0.42 ≤ ρ → ρ ≤ 2.38 → 0 ≤ 7 / 12 * (ρ - 1) ^ 2 + d1 * (-0.13 + g * ρ - σ * ρ ^ 2 - τ * ρ ^ 3)) :
    d - (1 / 6 - 0.13 * d) * d ^ 2 + (1 + W) * (t - (α - 0.13 * t) * t ^ 2) ≤ (d + t) + 5 / 12 * (d + t) ^ 2 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, t = ρ * d := ⟨t / d, by field_simp⟩
  have hρ1 : 0.42 ≤ ρ := by
    rw [hρ] at h1
    exact le_of_mul_le_mul_right h1 hd
  have hρ2 : ρ ≤ 2.38 := by
    rw [hρ] at h2
    exact le_of_mul_le_mul_right h2 hd
  have h3 := poly_scale hd.le hd1 (by linarith) (hpoly ρ hρ1 hρ2)
  have h4 := mul_nonneg (sq_nonneg d) h3
  have h5 : l0 * α ≤ (1 + W) * α := mul_le_mul_of_nonneg_right hlW hα0
  have ht0 : 0 ≤ t := by rw [hρ]; exact mul_nonneg (by linarith) hd.le
  have h6 := mul_le_mul_of_nonneg_right (hα.trans h5) (sq_nonneg t)
  have h7 := mul_le_mul_of_nonneg_right hτ (pow_nonneg ht0 3)
  have h8 : d ^ 2 * (7 / 12 * (ρ - 1) ^ 2 + d * (-0.13 + g * ρ - σ * ρ ^ 2 - τ * ρ ^ 3))
      = 7 / 12 * (t - d) ^ 2 + (-0.13 * d ^ 3 + g * d ^ 2 * t - σ * d * t ^ 2 - τ * t ^ 3) := by
    rw [hρ]
    ring
  rw [h8] at h4
  have h9 : W * t = 2 * d * t - g * d ^ 2 * t := by rw [hW]; ring
  nlinarith

/-- The lower bound of `l0 α`, first range. -/
theorem alpha_one {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 0.06) :
    1 / 6 - 1.2 * d ≤ (1 + 1.89 * d) / 2 - (1 + 1.89 * d) ^ 2 / (4 * ((1 + 1.89 * d) - (1 / 4 + 3.16 * d))) := by
  have h : 0 < 4 * ((1 + 1.89 * d) - (1 / 4 + 3.16 * d)) := by linarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  nlinarith [mul_nonneg hd (sub_nonneg.2 hd1)]

/-- The lower bound of `l0 α`, second range. -/
theorem alpha_two {d : ℝ} (hd : 0.06 ≤ d) (hd1 : d ≤ 1 / 8) :
    1 / 6 - 0.57 * d ≤ (1 + 1.8 * d) / 2 - (1 + 1.8 * d) ^ 2 / (4 * ((1 + 1.8 * d) - (0.2987 + 1.34 * d))) := by
  have h : 0 < 4 * ((1 + 1.8 * d) - (0.2987 + 1.34 * d)) := by linarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hd1)]

end WeibelThreshold
