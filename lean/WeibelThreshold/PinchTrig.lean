-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchTrig.lean - means of powers of the cosine, densities with a large mean square, and bounds for the entropy density
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.PinchProfile

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.Pinch

/-! ### Means of powers of the cosine -/

/-- `⟨cosⁿ⟩` over one period. -/
noncomputable def cosMean (n : ℕ) : ℝ := mean (2 * π) fun x => Real.cos x ^ n

theorem cosMean_zero : cosMean 0 = 1 := by
  simp only [cosMean, pow_zero]
  exact mean_const (by positivity) 1

theorem cosMean_one : cosMean 1 = 0 := by
  simp [cosMean, mean, integral_cos]

theorem cosMean_add_two (n : ℕ) : cosMean (n + 2) = (n + 1) / (n + 2) * cosMean n := by
  unfold cosMean mean
  rw [integral_cos_pow]
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add]
  ring

theorem cosMean_two : cosMean 2 = 1 / 2 := by
  rw [cosMean_add_two 0, cosMean_zero]; norm_num

theorem cosMean_three : cosMean 3 = 0 := by
  rw [cosMean_add_two 1, cosMean_one, mul_zero]

theorem cosMean_four : cosMean 4 = 3 / 8 := by
  rw [cosMean_add_two 2, cosMean_two]; norm_num

theorem cosMean_five : cosMean 5 = 0 := by
  rw [cosMean_add_two 3, cosMean_three, mul_zero]

theorem cosMean_six : cosMean 6 = 5 / 16 := by
  rw [cosMean_add_two 4, cosMean_four]; norm_num

theorem cosMean_seven : cosMean 7 = 0 := by
  rw [cosMean_add_two 5, cosMean_five, mul_zero]

theorem cosMean_eight : cosMean 8 = 35 / 128 := by
  rw [cosMean_add_two 6, cosMean_six]; norm_num

/-- Mean of a polynomial of degree 8 in the cosine. -/
theorem mean_cos_poly (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) :
    mean (2 * π) (fun x => a₀ + a₁ * Real.cos x ^ 1 + a₂ * Real.cos x ^ 2 + a₃ * Real.cos x ^ 3 + a₄ * Real.cos x ^ 4 + a₅ * Real.cos x ^ 5
      + a₆ * Real.cos x ^ 6 + a₇ * Real.cos x ^ 7 + a₈ * Real.cos x ^ 8) = a₀ + a₂ / 2 + 3 * a₄ / 8 + 5 * a₆ / 16 + 35 * a₈ / 128 := by
  have h1 := cosMean_one
  have h2 := cosMean_two
  have h3 := cosMean_three
  have h4 := cosMean_four
  have h5 := cosMean_five
  have h6 := cosMean_six
  have h7 := cosMean_seven
  have h8 := cosMean_eight
  unfold cosMean at h1 h2 h3 h4 h5 h6 h7 h8
  iterate 8 rw [mean_add (by fun_prop) (by fun_prop)]
  rw [mean_const (by positivity)]
  simp only [mean_const_mul, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-! ### A density with a large mean square: a high power of the cosine -/

theorem cosMean_even_pos (m : ℕ) : 0 < cosMean (2 * m) := by
  induction m with
  | zero => rw [mul_zero, cosMean_zero]; exact one_pos
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, cosMean_add_two]
    positivity

theorem cosMean_even_sq_le (m : ℕ) : cosMean (2 * m) ^ 2 * (2 * m + 1) ≤ 1 := by
  induction m with
  | zero => rw [mul_zero, cosMean_zero]; norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, cosMean_add_two]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cosMean (2 * m) := ⟨_, rfl⟩
    rw [← hc] at ih ⊢
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h : ((2 * (m : ℝ) + 1) / (2 * m + 2) * c) ^ 2 * (2 * (m + 1) + 1)
        = c ^ 2 * (2 * m + 1) * ((2 * m + 1) * (2 * m + 3) / (2 * m + 2) ^ 2) := by
      field_simp
      ring
    rw [h]
    have h2 : (2 * (m : ℝ) + 1) * (2 * m + 3) / (2 * m + 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_one₀ ih (by positivity) h2

theorem one_le_cosMean_even_sq (m : ℕ) : 1 ≤ cosMean (2 * (m + 1)) ^ 2 * (4 * (m + 1)) := by
  induction m with
  | zero => rw [zero_add, mul_one, cosMean_two]; norm_num
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, cosMean_add_two]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = cosMean (2 * (m + 1)) := ⟨_, rfl⟩
    rw [← hc] at ih ⊢
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h : ((2 * ((m : ℝ) + 1) + 1) / (2 * (m + 1) + 2) * c) ^ 2 * (4 * (m + 1 + 1))
        = c ^ 2 * (4 * (m + 1)) * ((2 * m + 3) ^ 2 / ((2 * m + 4) * (2 * m + 2))) := by
      field_simp
      ring
    rw [h]
    have h2 : 1 ≤ (2 * (m : ℝ) + 3) ^ 2 / ((2 * m + 4) * (2 * m + 2)) := by
      rw [one_le_div (by positivity)]
      nlinarith
    exact one_le_mul_of_one_le_of_one_le ih h2

/-- There are smooth densities on the circle with mean one and any large mean square. -/
theorem exists_peak (C : ℝ) : ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ Function.Periodic h (2 * π) ∧ (∀ x, 0 ≤ h x) ∧ mean (2 * π) h = 1 ∧
    C ≤ mean (2 * π) (fun x => h x ^ 2) ∧ ∃ H : ℝ, 0 < H ∧ ∀ x, h x ≤ H := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * C ^ 2)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = cosMean (2 * (m + 1)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = cosMean (2 * (2 * m + 1 + 1)) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ cosMean_even_pos _
  have hW0 : 0 < W := hW ▸ cosMean_even_pos _
  have h1 : w ^ 2 * (2 * m + 3) ≤ 1 := by
    have := cosMean_even_sq_le (m + 1)
    rw [← hw] at this
    push_cast at this
    linarith
  have h2 : 1 ≤ W ^ 2 * (8 * (m + 1)) := by
    have := one_le_cosMean_even_sq (2 * m + 1)
    rw [← hW] at this
    push_cast at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨fun x => 1 / w * Real.cos x ^ (2 * (m + 1)), contDiff_const.mul (Real.contDiff_cos.pow _), fun x => by simp only [Real.cos_add_two_pi],
    fun x => mul_nonneg (by positivity) ((even_two_mul _).pow_nonneg _), ?_, ?_, 1 / w, by positivity, fun x => ?_⟩
  · rw [mean_const_mul]
    change 1 / w * cosMean (2 * (m + 1)) = 1
    rw [← hw]
    field_simp
  · have h : (fun x => (1 / w * Real.cos x ^ (2 * (m + 1))) ^ 2) = fun x => 1 / w ^ 2 * Real.cos x ^ (2 * (2 * m + 1 + 1)) := by
      funext x
      rw [mul_pow, ← pow_mul, div_pow, one_pow]
      congr 2
      ring
    rw [h, mean_const_mul]
    change C ≤ 1 / w ^ 2 * cosMean (2 * (2 * m + 1 + 1))
    rw [← hW, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (abs_le_of_sq_le_sq' ?_ hW0.le).2
    have h3 : w ^ 4 * (2 * m + 3) ^ 2 ≤ 1 := by
      have := mul_le_one₀ h1 (by positivity) h1
      linarith [show w ^ 2 * (2 * m + 3) * (w ^ 2 * (2 * m + 3)) = w ^ 4 * (2 * (m : ℝ) + 3) ^ 2 by ring]
    have h4 : C ^ 2 * (8 * (m + 1)) ≤ (2 * m + 3) ^ 2 := by nlinarith
    have h5 : (C * w ^ 2) ^ 2 * (8 * (m + 1)) ≤ W ^ 2 * (8 * (m + 1)) := by
      calc (C * w ^ 2) ^ 2 * (8 * (m + 1)) = w ^ 4 * (C ^ 2 * (8 * (m + 1))) := by ring
        _ ≤ w ^ 4 * (2 * m + 3) ^ 2 := by gcongr
        _ ≤ 1 := h3
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right h5 (by positivity)
  · refine mul_le_of_le_one_right (by positivity) ?_
    rw [pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one x)

/-! ### Bounds for the entropy density -/

theorem ent_le_sq {y : ℝ} (hy : 0 ≤ 1 + y) : ent y ≤ y + y ^ 2 := by
  unfold ent
  rcases hy.eq_or_lt with h | h
  · rw [← h, zero_mul]
    obtain rfl : y = -1 := by linarith
    norm_num
  · have := Real.log_le_sub_one_of_pos h
    nlinarith

/-- `h log h ≤ h² / R + (log R - 1) h`. -/
theorem mul_log_le {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h) : h * Real.log h ≤ 1 / R * h ^ 2 + (Real.log R - 1) * h := by
  rcases hh.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · have h1 := Real.log_le_sub_one_of_pos (div_pos h0 hR)
    rw [Real.log_div h0.ne' hR.ne'] at h1
    have h2 : h * Real.log h ≤ h * (h / R - 1 + Real.log R) := mul_le_mul_of_nonneg_left (by linarith) hh
    refine h2.trans (le_of_eq ?_)
    ring

theorem ent_le_poly {y : ℝ} (hy : |y| ≤ 1 / 2) : ent y ≤ y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 12 + 4 * |y| ^ 5 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 4
  rw [abs_neg, sub_neg_eq_add] at h
  have h0 : |y| ^ 5 / (1 - |y|) ≤ 2 * |y| ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg y) 5]
  have h1 := (abs_le.1 (h.trans h0)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  have h2 : Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + 2 * |y| ^ 5 := by linarith
  have h3 := abs_le.1 hy
  have h4 : ent y ≤ (1 + y) * (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + 2 * |y| ^ 5) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : -|y| ^ 5 ≤ y ^ 5 := by
    rw [← abs_pow]
    exact neg_abs_le _
  have h6 : y * |y| ^ 5 ≤ 1 / 2 * |y| ^ 5 := mul_le_mul_of_nonneg_right h3.2 (by positivity)
  have h7 : 0 ≤ |y| ^ 5 := by positivity
  have h8 : (1 + y) * (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + 2 * |y| ^ 5)
      = y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 12 - y ^ 5 / 4 + 2 * |y| ^ 5 + 2 * (y * |y| ^ 5) := by ring
  rw [h8] at h4
  linarith

end WeibelThreshold.Pinch
