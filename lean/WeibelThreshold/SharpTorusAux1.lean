-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux1.lean - the test density for the sharp torus inequality: moments and an upper bound of its entropy
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Torus

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- Taylor bound for `(1+r) log (1+r)` with an error of fifth order. -/
theorem mul_log_taylor {r : ℝ} (hr : |r| ≤ 1 / 2) :
    (1 + r) * Real.log (1 + r) ≤ r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 12 + 4 * |r| ^ 5 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -r) (by rw [abs_neg]; linarith) 4
  rw [abs_neg, sub_neg_eq_add] at h
  have h0 := abs_nonneg r
  have h1 : |r| ^ (4 + 1) / (1 - |r|) ≤ 2 * |r| ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |r| ^ 5 := by positivity
    norm_num
    nlinarith
  have h2 := (le_abs_self _).trans (h.trans h1)
  simp only [sum_range_succ, range_zero, sum_empty] at h2
  norm_num at h2
  have hr1 := abs_le.1 hr
  have h3 : Real.log (1 + r) ≤ r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + 2 * |r| ^ 5 := by nlinarith
  have h4 : (1 + r) * Real.log (1 + r) ≤ (1 + r) * (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + 2 * |r| ^ 5) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : -r ^ 5 ≤ |r| ^ 5 := by
    rw [← abs_pow]
    linarith [neg_abs_le (r ^ 5)]
  have h6 : 0 ≤ |r| ^ 5 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hr1.2 h6]

/-- `cos (2 π k x)` on the circle. -/
noncomputable def cosK (k : ℕ) (x : Circ) : ℝ := (fourier (k : ℤ) x : ℂ).re

theorem continuous_cosK (k : ℕ) : Continuous (cosK k) := Complex.continuous_re.comp (map_continuous (fourier (k : ℤ)))

theorem abs_cosK_le (k : ℕ) (x : Circ) : |cosK k x| ≤ 1 := (Complex.abs_re_le_norm _).trans (by simp)

theorem cosK_zero (x : Circ) : cosK 0 x = 1 := by simp [cosK]

theorem integral_fourier (n : ℤ) : ∫ x, (fourier n x : ℂ) ∂circM = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  rw [h, Pi.single_apply]
  simp [eq_comm]

theorem integral_cosK {k : ℕ} (hk : k ≠ 0) : ∫ x, cosK k x ∂circM = 0 := by
  have h1 : Integrable (fun x : Circ => (fourier (k : ℤ) x : ℂ)) circM :=
    (map_continuous (fourier (k : ℤ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_re h1
  simp only [RCLike.re_to_complex] at h
  simp only [cosK]
  rw [h, integral_fourier]
  simp [hk]

theorem cosK_eq (k : ℕ) (x : Circ) : cosK k x = ((fourier 1 x : ℂ) ^ k).re := by rw [cosK, fourier_nat]

theorem fourier_one_circle (x : Circ) : (fourier 1 x : ℂ).re ^ 2 + (fourier 1 x : ℂ).im ^ 2 = 1 := by
  have h := norm_fourier_one x
  have h2 : Complex.normSq (fourier 1 x : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, h, one_pow]
  rw [Complex.normSq_apply] at h2
  linarith

theorem cosK_two (x : Circ) : cosK 2 x = 2 * cosK 1 x ^ 2 - 1 := by
  have h := fourier_one_circle x
  simp only [cosK_eq, pow_two, pow_one, Complex.mul_re] at h ⊢
  linarith

theorem cosK_three (x : Circ) : cosK 3 x = 4 * cosK 1 x ^ 3 - 3 * cosK 1 x := by
  have h := fourier_one_circle x
  simp only [cosK_eq, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] at h ⊢
  linear_combination (-3 * (fourier 1 x : ℂ).re) * h

theorem cosK_four (x : Circ) : cosK 4 x = 8 * cosK 1 x ^ 4 - 8 * cosK 1 x ^ 2 + 1 := by
  have h := fourier_one_circle x
  simp only [cosK_eq, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] at h ⊢
  linear_combination ((fourier 1 x : ℂ).im * (fourier 1 x : ℂ).im - 7 * (fourier 1 x : ℂ).re * (fourier 1 x : ℂ).re + 1) * h

theorem integrable_cosK (k : ℕ) : Integrable (cosK k) circM :=
  (continuous_cosK k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_cosK_pow (k : ℕ) : Integrable (fun x => cosK 1 x ^ k) circM :=
  ((continuous_cosK 1).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The moments of `cos`. -/
noncomputable def cosMom : Fin 5 → ℝ := ![1, 0, 1 / 2, 0, 3 / 8]

theorem integral_cosK_pow (i : Fin 5) : ∫ x, cosK 1 x ^ (i : ℕ) ∂circM = cosMom i := by
  have h2 : ∫ x, cosK 1 x ^ 2 ∂circM = 1 / 2 := by
    have h : ∀ x, cosK 1 x ^ 2 = 1 / 2 * cosK 2 x + 1 / 2 := fun x => by rw [cosK_two]; ring
    simp_rw [h]
    rw [integral_add ((integrable_cosK 2).const_mul _) (integrable_const _), integral_const_mul, integral_cosK two_ne_zero]
    simp
  fin_cases i
  · simp [cosMom]
  · simpa [cosMom] using integral_cosK one_ne_zero
  · simpa [cosMom] using h2
  · have h : ∀ x, cosK 1 x ^ 3 = 1 / 4 * cosK 3 x + 3 / 4 * cosK 1 x := fun x => by rw [cosK_three]; ring
    simp only [cosMom]
    simp_rw [h]
    rw [integral_add ((integrable_cosK 3).const_mul _) ((integrable_cosK 1).const_mul _), integral_const_mul, integral_const_mul,
      integral_cosK three_ne_zero, integral_cosK one_ne_zero]
    simp
  · have h : ∀ x, cosK 1 x ^ 4 = 1 / 8 * cosK 4 x + 1 / 2 * cosK 2 x + 3 / 8 := fun x => by rw [cosK_four, cosK_two]; ring
    have hi : Integrable (fun x => 1 / 8 * cosK 4 x + 1 / 2 * cosK 2 x) circM :=
      ((integrable_cosK 4).const_mul _).add ((integrable_cosK 2).const_mul _)
    simp only [cosMom]
    simp_rw [h]
    rw [integral_add hi (integrable_const _),
      integral_add ((integrable_cosK 4).const_mul _) ((integrable_cosK 2).const_mul _), integral_const_mul, integral_const_mul,
      integral_cosK four_ne_zero, integral_cosK two_ne_zero]
    simp

/-- Integral of a polynomial in `cos x` and `cos y`. -/
theorem integral_cos_poly (c : Fin 5 → Fin 5 → ℝ) :
    Integrable (fun z : Circ × Circ => ∑ i, ∑ j, c i j * (cosK 1 z.1 ^ (i : ℕ) * cosK 1 z.2 ^ (j : ℕ))) torM ∧
      ∫ z : Circ × Circ, ∑ i, ∑ j, c i j * (cosK 1 z.1 ^ (i : ℕ) * cosK 1 z.2 ^ (j : ℕ)) ∂torM
        = ∑ i, ∑ j, c i j * (cosMom i * cosMom j) := by
  have hi : ∀ i j : Fin 5, Integrable (fun z : Circ × Circ => c i j * (cosK 1 z.1 ^ (i : ℕ) * cosK 1 z.2 ^ (j : ℕ))) torM :=
    fun i j => ((integrable_cosK_pow i).mul_prod (integrable_cosK_pow j)).const_mul _
  refine ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j, ?_⟩
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hi i j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : Circ => cosK 1 x ^ (i : ℕ)) (fun y : Circ => cosK 1 y ^ (j : ℕ)),
    integral_cosK_pow, integral_cosK_pow]

end WeibelThreshold
