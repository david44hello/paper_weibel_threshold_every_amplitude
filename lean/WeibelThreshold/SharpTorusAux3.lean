-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux3.lean - the test density for the sharp torus inequality: Fourier coefficients and optimality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux2

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- Fourier coefficients of `cosK k`. -/
noncomputable def cosC' (k : ℕ) (m : ℤ) : ℝ := ((if m = k then 1 else 0) + (if m = -k then 1 else 0)) / 2

theorem cosK_complex (k : ℕ) (x : Circ) : (cosK k x : ℂ) = ((fourier (k : ℤ) x : ℂ) + (fourier (-(k : ℤ)) x : ℂ)) / 2 := by
  rw [fourier_neg, Complex.add_conj, cosK]
  push_cast
  ring

theorem integral_fourier_cosK (k : ℕ) (m : ℤ) : ∫ x, (fourier (-m) x : ℂ) * (cosK k x : ℂ) ∂circM = (cosC' k m : ℂ) := by
  have h1 : ∀ x : Circ, (fourier (-m) x : ℂ) * (cosK k x : ℂ) = 1 / 2 * (fourier (-m + k) x : ℂ) + 1 / 2 * (fourier (-m + -k) x : ℂ) := by
    intro x
    rw [cosK_complex, fourier_add, fourier_add]
    ring
  have hi : ∀ n : ℤ, Integrable (fun x : Circ => (fourier n x : ℂ)) circM := fun n =>
    (map_continuous (fourier n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [h1]
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul, integral_const_mul, integral_fourier, integral_fourier]
  have e1 : (-m + k = 0) ↔ (m = k) := by omega
  have e2 : (-m + -k = 0) ↔ (m = -k) := by omega
  simp only [e1, e2, cosC']
  split_ifs <;> norm_num

theorem continuous_term (k l : ℕ) (m n : ℤ) :
    Continuous fun z : Circ × Circ => ((fourier (-m) z.1 : ℂ) * (cosK k z.1 : ℂ)) * ((fourier (-n) z.2 : ℂ) * (cosK l z.2 : ℂ)) := by
  have h1 := continuous_cosK k
  have h2 := continuous_cosK l
  fun_prop

/-- Fourier coefficients of a sum of products of cosines. -/
theorem coeff2_cos_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (k l : ι → ℕ) (m n : ℤ) :
    coeff2 (fun z => ∑ i, w i * (cosK (k i) z.1 * cosK (l i) z.2)) m n = ((∑ i, w i * (cosC' (k i) m * cosC' (l i) n) : ℝ) : ℂ) := by
  have h1 : ∀ z : Circ × Circ, (fourier (-m) z.1 : ℂ) * ((fourier (-n) z.2 : ℂ) * ((∑ i, w i * (cosK (k i) z.1 * cosK (l i) z.2) : ℝ) : ℂ))
      = ∑ i, (w i : ℂ) * (((fourier (-m) z.1 : ℂ) * (cosK (k i) z.1 : ℂ)) * ((fourier (-n) z.2 : ℂ) * (cosK (l i) z.2 : ℂ))) := by
    intro z
    push_cast
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [coeff2]
  simp_rw [h1]
  rw [integral_finset_sum _ fun i _ => ((continuous_term (k i) (l i) m n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : Circ => (fourier (-m) x : ℂ) * (cosK (k i) x : ℂ))
    (fun y : Circ => (fourier (-n) y : ℂ) * (cosK (l i) y : ℂ)), integral_fourier_cosK, integral_fourier_cosK]

theorem coeff2_testP (a : ℝ) (m n : ℤ) :
    coeff2 (testP a) m n = ((cosC' 0 m * cosC' 0 n + a * (cosC' 1 m * cosC' 0 n) + a * (cosC' 0 m * cosC' 1 n)
      + a ^ 2 / 3 * (cosC' 2 m * cosC' 0 n) + a ^ 2 / 3 * (cosC' 0 m * cosC' 2 n) + 2 * a ^ 2 * (cosC' 1 m * cosC' 1 n) : ℝ) : ℂ) := by
  have h := coeff2_cos_sum ![1, a, a, a ^ 2 / 3, a ^ 2 / 3, 2 * a ^ 2] ![0, 1, 0, 2, 0, 1] ![0, 0, 1, 0, 2, 1] m n
  have he : (fun z : Circ × Circ => ∑ i, (![1, a, a, a ^ 2 / 3, a ^ 2 / 3, 2 * a ^ 2] : Fin 6 → ℝ) i
      * (cosK ((![0, 1, 0, 2, 0, 1] : Fin 6 → ℕ) i) z.1 * cosK ((![0, 0, 1, 0, 2, 1] : Fin 6 → ℕ) i) z.2)) = testP a := by
    ext z
    simp [Fin.sum_univ_six, testP, testR, cosK_zero]
    ring
  rw [he] at h
  rw [h]
  congr 1
  simp [Fin.sum_univ_six]

/-- The twelve indices with nonzero coefficients. -/
def testS : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)}

theorem sum_testS (f : ℤ × ℤ → ℝ) : ∑ k ∈ testS, f k = f (1, 0) + f (-1, 0) + f (0, 1) + f (0, -1) + f (2, 0) + f (-2, 0) + f (0, 2) + f (0, -2)
    + f (1, 1) + f (1, -1) + f (-1, 1) + f (-1, -1) := by
  unfold testS
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

/-- Lower bound of the left side for the test density. -/
theorem energy_testP {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) :
    a ^ 2 / 2 + 19 / 72 * a ^ 4 ≤ 1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 (testP a) k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  have hs := (torus_entropy_inequality (testP_isDensity ha0 ha)).1
  have h := hs.sum_le_tsum testS fun k _ => by positivity
  generalize ∑' k : ℤ × ℤ, ‖coeff2 (testP a) k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = Q at h ⊢
  rw [sum_testS] at h
  simp only [coeff2_testP, Complex.norm_real, Real.norm_eq_abs, sq_abs, cosC'] at h
  norm_num at h
  linarith

theorem entropy_tor_nonneg {p : Circ × Circ → ℝ} (hp : IsDensity torM p) : 0 ≤ entropy torM p := by
  have h := rows_le hp 0
  have hd := entropy_nonneg (marg_isDensity hp)
  rw [range_zero, sum_empty] at h
  have h2 := nonneg_of_mul_nonneg_right h (by linarith : 0 < 1 + 2 * entropy circM (marg p))
  linarith

theorem entropy_testP_le' {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) : entropy torM (testP a) ≤ a ^ 2 / 2 + 111 * a ^ 4 := by
  have h := entropy_testP_le ha0 ha
  have h1 : a ^ 5 ≤ 1 / 10 * a ^ 4 := by
    have := mul_le_mul_of_nonneg_right ha (pow_nonneg ha0 4)
    calc a ^ 5 = a * a ^ 4 := by ring
      _ ≤ _ := this
  have h2 := pow_nonneg ha0 4
  linarith

/-- The coefficient of `D` cannot be lowered. -/
theorem optimal_linear {c : ℝ} (hc : c < 1) : ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧
    c * entropy torM p + 5 / 12 * entropy torM p ^ 2
      < 1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  set c' := max c 0 with hc'
  have h0 : 0 ≤ c' := le_max_right _ _
  have h1 : c' < 1 := max_lt hc one_pos
  set a := (1 - c') / 1000 with ha
  have ha0 : 0 < a := div_pos (by linarith) (by norm_num)
  have ha1 : a ≤ 1 / 1000 := by rw [ha]; linarith
  have hp := testP_isDensity ha0.le (by linarith : a ≤ 1 / 10)
  refine ⟨testP a, hp, ?_⟩
  have hD := entropy_testP_le' ha0.le (by linarith : a ≤ 1 / 10)
  have hE := energy_testP ha0.le (by linarith : a ≤ 1 / 10)
  have hD0 := entropy_tor_nonneg hp
  set D := entropy torM (testP a)
  have a2 : 0 < a ^ 2 := by positivity
  have a21 : a ^ 2 ≤ 1 / 1000 * a := by nlinarith
  have a4 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
  have hD2 : D ≤ a ^ 2 := by nlinarith
  have hDD : D ^ 2 ≤ a ^ 4 := by rw [a4, sq D]; gcongr
  have hcD : c * D ≤ c' * D := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  have hcD2 : c' * D ≤ c' * (a ^ 2 / 2 + 111 * a ^ 4) := mul_le_mul_of_nonneg_left hD h0
  have hc3 : c' * (111 * a ^ 4) ≤ 111 * a ^ 4 := by nlinarith [pow_pos ha0 4]
  have hkey : 112 * a ^ 4 < (1 - c') * (a ^ 2 / 2) := by
    have : 1 - c' = 1000 * a := by rw [ha]; ring
    rw [this, a4]
    nlinarith
  nlinarith [pow_pos ha0 4]

/-- The coefficient of `D²` cannot be lowered. -/
theorem optimal_square {c : ℝ} (hc : c < 5 / 12) : ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧
    entropy torM p + c * entropy torM p ^ 2
      < 1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  set c' := max c 0 with hc'
  have h0 : 0 ≤ c' := le_max_right _ _
  have h1 : c' < 5 / 12 := max_lt hc (by norm_num)
  set a := (5 / 12 - c') / 10000 with ha
  have ha0 : 0 < a := div_pos (by linarith) (by norm_num)
  have ha1 : a ≤ 1 / 10000 := by rw [ha]; linarith
  have hp := testP_isDensity ha0.le (by linarith : a ≤ 1 / 10)
  refine ⟨testP a, hp, ?_⟩
  have hD := entropy_testP_le ha0.le (by linarith : a ≤ 1 / 10)
  have hD' := entropy_testP_le' ha0.le (by linarith : a ≤ 1 / 10)
  have hE := energy_testP ha0.le (by linarith : a ≤ 1 / 10)
  have hD0 := entropy_tor_nonneg hp
  set D := entropy torM (testP a)
  have a4 : 0 < a ^ 4 := by positivity
  have hD2 : D ≤ a ^ 2 * (1 / 2 + a) := by
    have : 111 * a ^ 4 ≤ a ^ 3 := by
      have h3 : a ^ 4 ≤ 1 / 10000 * a ^ 3 := by
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ _ := by gcongr
      nlinarith [pow_pos ha0 3]
    nlinarith
  have hDD : D ^ 2 ≤ a ^ 4 * (1 / 4 + 2 * a) := by
    calc D ^ 2 ≤ (a ^ 2 * (1 / 2 + a)) ^ 2 := by gcongr
      _ = a ^ 4 * (1 / 4 + a + a ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) a4.le
  have hcD : c * D ^ 2 ≤ c' * D ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg D)
  have hcD2 : c' * D ^ 2 ≤ c' * (a ^ 4 * (1 / 4 + 2 * a)) := mul_le_mul_of_nonneg_left hDD h0
  have hc3 : c' * (a ^ 4 * (2 * a)) ≤ a ^ 4 * a := by nlinarith [mul_pos a4 ha0]
  have hkey : a ^ 4 * (1200 * a) < a ^ 4 * ((5 / 12 - c') / 4) := by
    have : 5 / 12 - c' = 10000 * a := by rw [ha]; ring
    rw [this]
    gcongr
    linarith
  nlinarith [mul_pos a4 ha0]

end WeibelThreshold
