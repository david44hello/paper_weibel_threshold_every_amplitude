-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymReduce2.lean - relativistic beams with unsymmetric drifts: the Bessel ratios and the factor of the slowing in the scaled variables
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymReduce

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- The data of a point of the elementary inequality in the scaled variables. Here `ζ = b g`, `q = 2 + ζ y`. -/
structure RatioVars (s u g ζ q : ℝ) : Prop where
  s_pos : 0 < s
  s_lt : s < 1
  u_pos : 0 < u
  g_pos : 0 < g
  g_sq : g ^ 2 = 1 - u ^ 2
  ze_eq : s * ζ = 10 * (1 - s) * g
  q_ge : (ζ + 1) ^ 2 / (ζ + 1 / 2) ≤ q
  q_le : q ^ 2 - 3 * q ≤ ζ ^ 2

namespace RatioVars

variable {s u g ζ q : ℝ}

theorem ze_pos (h : RatioVars s u g ζ q) : 0 < ζ := by
  have h1 : 0 < s * ζ := by rw [h.ze_eq]; exact mul_pos (mul_pos (by norm_num) (by linarith [h.s_lt])) h.g_pos
  exact (mul_pos_iff_of_pos_left h.s_pos).1 h1

theorem q_pos (h : RatioVars s u g ζ q) : 0 < q := by
  have := h.ze_pos
  exact lt_of_lt_of_le (by positivity) h.q_ge

theorem g_le (h : RatioVars s u g ζ q) : g ^ 2 ≤ 1 := by rw [h.g_sq]; nlinarith [sq_nonneg u]

theorem e_eq (h : RatioVars s u g ζ q) : s * pK s g = 1 / (ζ + 1) := by
  have h1 := h.ze_pos
  have h2 : s + 10 * (1 - s) * g = s * (ζ + 1) := by rw [← h.ze_eq]; ring
  have h3 := h.s_pos
  rw [pK, h2]; field_simp

theorem inv_q_le (h : RatioVars s u g ζ q) : 1 / q ≤ (ζ + 1 / 2) / (ζ + 1) ^ 2 := by
  have h1 := h.ze_pos
  have h2 := one_div_le_one_div_of_le (by positivity) h.q_ge
  rwa [one_div_div] at h2

/-- `χ` is at most `pChi`. -/
theorem chi_le (h : RatioVars s u g ζ q) : g ^ 2 / q ≤ pChi s u g := by
  have h1 := h.ze_pos
  have h2 : pChi s u g = g ^ 2 * ((ζ + 1 / 2) / (ζ + 1) ^ 2) := by
    rw [pChi, h.e_eq, ← h.g_sq]; field_simp; ring
  rw [h2, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h.inv_q_le (sq_nonneg g)

/-- The Turan ratio `K₁ K₃ / K₂²` is at most `1 + pPi e`. -/
theorem turan_le (h : RatioVars s u g ζ q) : (ζ / q) ^ 2 + 4 / q ≤ 1 + pPi (s * pK s g) := by
  have h1 := h.ze_pos
  have h2 := h.q_pos
  have h3 := h.inv_q_le
  have h4 : 1 + pPi (s * pK s g) = (ζ * ((ζ + 1 / 2) / (ζ + 1) ^ 2)) ^ 2 + 4 * ((ζ + 1 / 2) / (ζ + 1) ^ 2) := by
    rw [h.e_eq, pPi]; field_simp; ring
  have h5 : 0 < 1 / q := by positivity
  rw [h4, div_eq_mul_one_div ζ q, div_eq_mul_one_div 4 q]
  gcongr

theorem turan_pos (h : RatioVars s u g ζ q) : 0 < (ζ / q) ^ 2 + 4 / q := by
  have h1 := h.ze_pos
  have h2 := h.q_pos
  positivity

/-- `p ≤ 1`. -/
theorem p_le (h : RatioVars s u g ζ q) : 1 + g ^ 2 / q ≤ (ζ / q) ^ 2 + 4 / q := by
  have h2 := h.q_pos
  have h3 : (ζ / q) ^ 2 + 4 / q - (1 + g ^ 2 / q) = (ζ ^ 2 + 4 * q - q ^ 2 - g ^ 2 * q) / q ^ 2 := by field_simp; ring
  have h4 : 0 ≤ ζ ^ 2 + 4 * q - q ^ 2 - g ^ 2 * q := by nlinarith [h.q_le, h.g_le]
  have h5 : 0 ≤ (ζ ^ 2 + 4 * q - q ^ 2 - g ^ 2 * q) / q ^ 2 := by positivity
  linarith

/-- The slowing exponent without `t`. -/
theorem kq_ge (h : RatioVars s u g ζ q) : s * (((ζ / q) ^ 2 + 4 / q) / (g ^ 2 / q)) ≤ pKq s u g := by
  have h1 := h.ze_pos
  have h2 := h.q_pos
  have hg := h.g_pos
  have hs := h.s_pos
  have h3 : s * (((ζ / q) ^ 2 + 4 / q) / (g ^ 2 / q)) = 4 * s / g ^ 2 + s * ζ ^ 2 / g ^ 2 * (1 / q) := by field_simp; ring
  have h4 : pK s g = 1 / (s * (ζ + 1)) := by rw [pK]; congr 1; rw [← h.ze_eq]; ring
  have h5 : (100 : ℝ) * (1 - s) ^ 2 = (s * ζ) ^ 2 / g ^ 2 := by rw [h.ze_eq]; field_simp; ring
  have h6 : pKq s u g = 4 * s / g ^ 2 + s * ζ ^ 2 / g ^ 2 * ((ζ + 1 / 2) / (ζ + 1) ^ 2) := by
    rw [pKq, ← h.g_sq, h.e_eq, h4]
    have : 100 * ((1 - s) ^ 2 * (1 / (s * (ζ + 1))) * (1 - 1 / (ζ + 1) / 2)) = 100 * (1 - s) ^ 2 * ((1 / (s * (ζ + 1))) * (1 - 1 / (ζ + 1) / 2)) := by ring
    rw [this, h5]; field_simp; ring
  have h7 : s * ζ ^ 2 / g ^ 2 * (1 / q) ≤ s * ζ ^ 2 / g ^ 2 * ((ζ + 1 / 2) / (ζ + 1) ^ 2) := mul_le_mul_of_nonneg_left h.inv_q_le (by positivity)
  rw [h3, h6]; linarith

/-- `(1 + t m)^p ≥ 1 + T pQ` with `T = s t`. -/
theorem power_ge (h : RatioVars s u g ζ q) {t : ℝ} (ht : 0 < t) :
    1 + s * t * pQ s (s * t) u g
      ≤ (1 + t * (g ^ 2 / q / (1 + g ^ 2 / q))) ^ ((1 + g ^ 2 / q) / ((ζ / q) ^ 2 + 4 / q)) := by
  have hq := h.q_pos
  have hg := h.g_pos
  have hs := h.s_pos
  have hc : 0 < g ^ 2 / q := by positivity
  have hP := h.turan_pos
  have h1 := h.p_le
  have h2 := h.turan_le
  have h3 := h.kq_ge
  set c := g ^ 2 / q
  set P := (ζ / q) ^ 2 + 4 / q
  have hp1 : (1 + c) / P ≤ 1 := (div_le_one hP).2 h1
  refine le_trans ?_ (rpow_lower (by positivity) (by positivity) hp1)
  have hP1 : 1 ≤ P := by linarith
  have e1 : (1 + c) / P * (t * (c / (1 + c))) = t * c / P := by field_simp
  have e2 : (1 - (1 + c) / P) * (t * (c / (1 + c))) = t * (c / (1 + c)) - t * c / P := by field_simp
  have e3 : c / (1 + c) ≤ c := div_le_self hc.le (by linarith)
  have e4 : 0 < 1 + (1 - (1 + c) / P) * (t * (c / (1 + c))) := by
    have : 0 ≤ (1 - (1 + c) / P) * (t * (c / (1 + c))) := mul_nonneg (by linarith) (by positivity)
    linarith
  have e5 : 1 + (1 - (1 + c) / P) * (t * (c / (1 + c))) ≤ 1 + t * c - t * c / P := by rw [e2]; nlinarith
  have e6 : t * c / P / (1 + t * c - t * c / P) = s * t * (1 / (s * (P / c) + s * t * (P - 1))) := by
    have : 0 < 1 + t * c - t * c / P := lt_of_lt_of_le e4 e5
    have h7 : 0 < P + t * c * P - t * c := by
      have := mul_pos this hP
      have e : (1 + t * c - t * c / P) * P = P + t * c * P - t * c := by field_simp
      linarith
    have h8 : 1 + t * c - t * c / P = (P + t * c * P - t * c) / P := by field_simp
    have h9 : s * (P / c) + s * t * (P - 1) = s * (P + t * c * P - t * c) / c := by field_simp; ring
    rw [h8, h9]; field_simp
  have e7 : t * c / P / (1 + t * c - t * c / P) ≤ t * c / P / (1 + (1 - (1 + c) / P) * (t * (c / (1 + c)))) :=
    div_le_div_of_nonneg_left (by positivity) e4 e5
  have e8 : pQ s (s * t) u g ≤ 1 / (s * (P / c) + s * t * (P - 1)) := by
    refine one_div_le_one_div_of_le ?_ ?_
    · have : 0 ≤ s * t * (P - 1) := mul_nonneg (by positivity) (by linarith)
      have : 0 < s * (P / c) := by positivity
      linarith
    · have : s * t * (P - 1) ≤ s * t * pPi (s * pK s g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  rw [e1]
  have e9 : s * t * pQ s (s * t) u g ≤ s * t * (1 / (s * (P / c) + s * t * (P - 1))) := mul_le_mul_of_nonneg_left e8 (by positivity)
  linarith

/-- `t m ≤ T pM` with `T = s t`. -/
theorem m_le (h : RatioVars s u g ζ q) : g ^ 2 / q / (1 + g ^ 2 / q) ≤ s * pM s u g := by
  have hq := h.q_pos
  have hg := h.g_pos
  have hs := h.s_pos
  have hc : 0 < g ^ 2 / q := by positivity
  have h1 := h.chi_le
  have h2 : pChi s u g = s * ((1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2))) := by rw [pChi]; ring
  rw [h2] at h1
  set c := g ^ 2 / q
  set x := (1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2))
  have hx : 0 < x := by
    by_contra hcon
    nlinarith
  have h3 : s * pM s u g = s * x / (1 + s * x) := by
    change s * (1 / (1 / x + s)) = _
    field_simp
  rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end RatioVars

end WeibelThreshold
