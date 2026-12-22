-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PoissonMeans.lean - means against the Poisson kernel on the circle, and orthogonality of cosines and sines
-/
-- version 1.0, December 2026
module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import WeibelThreshold.Fejer

@[expose] public section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Real

namespace WeibelThreshold.Pinch

/-! ### The Poisson kernel -/

/-- `|1 - r e^{iθ}|² = 1 - 2 r cos θ + r²`. -/
noncomputable def den (r θ : ℝ) : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2

/-- The Poisson kernel `(1 - r²) / |1 - r e^{iθ}|²`. -/
noncomputable def pker (r θ : ℝ) : ℝ := (1 - r ^ 2) / den r θ

section Kernel

variable {r a : ℝ}

theorem den_pos (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < den r θ := by
  unfold den
  nlinarith [mul_nonneg h0 (sub_nonneg.2 (Real.cos_le_one θ)), pow_pos (sub_pos.2 h1) 2]

theorem pker_pos (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < pker r θ := div_pos (by nlinarith) (den_pos h0 h1 θ)

theorem contDiff_den {n : WithTop ℕ∞} (r : ℝ) : ContDiff ℝ n (den r) :=
  (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).add contDiff_const

@[fun_prop]
theorem continuous_den (r : ℝ) : Continuous (den r) := (contDiff_den (n := 0) r).continuous

theorem contDiff_pker {n : WithTop ℕ∞} (h0 : 0 ≤ r) (h1 : r < 1) : ContDiff ℝ n (pker r) :=
  contDiff_const.div (contDiff_den r) fun θ => (den_pos h0 h1 θ).ne'

theorem continuous_log_den (h0 : 0 ≤ r) (h1 : r < 1) : Continuous fun θ => Real.log (den r θ) :=
  (continuous_den r).log fun θ => (den_pos h0 h1 θ).ne'

theorem periodic_pker (r : ℝ) : Function.Periodic (pker r) (2 * π) := fun θ => by simp only [pker, den, Real.cos_add_two_pi]

theorem circleMap_eq (θ : ℝ) : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]

theorem norm_sub_sq (r θ : ℝ) : ‖circleMap 0 1 θ - r‖ ^ 2 = den r θ := by
  rw [circleMap_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, den]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem norm_one_sub_sq (a θ : ℝ) : ‖1 - a * circleMap 0 1 θ‖ ^ 2 = den a θ := by
  rw [circleMap_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, den]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Poisson's formula: the mean of a harmonic function against the kernel is its value at `r`. -/
theorem mean_pker_mul {F : ℂ → ℝ} (hF : HarmonicOnNhd F (closedBall 0 1)) (h0 : 0 ≤ r) (h1 : r < 1) :
    mean (2 * π) (fun θ => pker r θ * F (circleMap 0 1 θ)) = F r := by
  have hr : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1
  rw [← hF.circleAverage_poissonKernel_smul hr, Real.circleAverage_def, mean, smul_eq_mul]
  congr 2
  funext θ
  rw [Pi.smul_apply', smul_eq_mul, poissonKernel_def, sub_zero, sub_zero, norm_sub_sq, pker, Complex.norm_real, Real.norm_of_nonneg h0]
  congr 3
  simp [circleMap_eq, Complex.norm_exp_ofReal_mul_I]

theorem harmonic_pow_re (n : ℕ) : HarmonicOnNhd (fun z : ℂ => (z ^ n).re) (closedBall 0 1) :=
  fun z _ => AnalyticAt.harmonicAt_re (analyticAt_id.pow n)

theorem harmonic_log (h0 : 0 ≤ a) (h1 : a < 1) : HarmonicOnNhd (fun z : ℂ => Real.log ‖1 - a * z‖) (closedBall 0 1) := by
  intro z hz
  refine AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => 1 - a * z) (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ?_
  intro h
  have h2 : ‖(a : ℂ) * z‖ = 1 := by
    rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0] at h2
  have h3 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  nlinarith [norm_nonneg z]

theorem log_norm_circle (h0 : 0 ≤ a) (h1 : a < 1) (θ : ℝ) : Real.log (den a θ) = 2 * Real.log ‖1 - a * circleMap 0 1 θ‖ := by
  rw [← norm_one_sub_sq, Real.log_pow]
  norm_num

/-- `⟨h cos nθ⟩ = rⁿ`. -/
theorem mean_pker_cos (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) : mean (2 * π) (fun θ => pker r θ * Real.cos (n * θ)) = r ^ n := by
  have h := mean_pker_mul (harmonic_pow_re n) h0 h1
  have h2 : ((r : ℂ) ^ n).re = r ^ n := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h2] at h
  rw [← h]
  congr 1
  funext θ
  congr 1
  rw [circleMap_eq, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem mean_pker (h0 : 0 ≤ r) (h1 : r < 1) : mean (2 * π) (pker r) = 1 := by
  have h := mean_pker_cos h0 h1 0
  simpa using h

/-- `⟨h ln |1 - a e^{iθ}|²⟩ = 2 ln (1 - a r)`. -/
theorem mean_pker_log (h0 : 0 ≤ r) (h1 : r < 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    mean (2 * π) (fun θ => pker r θ * Real.log (den a θ)) = 2 * Real.log (1 - a * r) := by
  have h := mean_pker_mul (harmonic_log ha0 ha1) h0 h1
  have h2 : ‖1 - (a : ℂ) * r‖ = 1 - a * r := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  simp only [h2] at h
  rw [← h, ← mean_const_mul]
  congr 1
  funext θ
  rw [log_norm_circle ha0 ha1]
  ring

theorem mean_log_den (ha0 : 0 ≤ a) (ha1 : a < 1) : mean (2 * π) (fun θ => Real.log (den a θ)) = 0 := by
  have h := mean_pker_log le_rfl one_pos ha0 ha1
  simpa [pker, den] using h

end Kernel

/-! ### Orthogonality -/

theorem mean_cos_int {k : ℤ} (hk : k ≠ 0) : mean (2 * π) (fun x => Real.cos (k * x)) = 0 := by
  have h := mean_cos_nat (Int.natAbs_ne_zero.2 hk)
  rw [← h]
  congr 1
  funext x
  rw [← Real.cos_abs (k * x), ← Real.cos_abs (k.natAbs * x), abs_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs, abs_abs]

theorem mean_cos_mul_cos (i j : ℕ) :
    mean (2 * π) (fun x => Real.cos ((i + 1 : ℕ) * x) * Real.cos ((j + 1 : ℕ) * x)) = if i = j then 1 / 2 else 0 := by
  have h : (fun x : ℝ => Real.cos ((i + 1 : ℕ) * x) * Real.cos ((j + 1 : ℕ) * x))
      = fun x => 1 / 2 * Real.cos (((i : ℤ) - j : ℤ) * x) + 1 / 2 * Real.cos (((i : ℤ) + j + 2 : ℤ) * x) := by
    funext x
    have h1 : (((i : ℤ) - j : ℤ) : ℝ) * x = (i + 1 : ℕ) * x - (j + 1 : ℕ) * x := by push_cast; ring
    have h2 : (((i : ℤ) + j + 2 : ℤ) : ℝ) * x = (i + 1 : ℕ) * x + (j + 1 : ℕ) * x := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [h, mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_cos_int (k := (i : ℤ) + j + 2) (by omega)]
  split_ifs with hij
  · subst hij
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero]
    rw [mean_const (by positivity)]
    norm_num
  · rw [mean_cos_int (by omega)]
    norm_num

theorem mean_sin_mul_sin (i j : ℕ) :
    mean (2 * π) (fun x => Real.sin ((i + 1 : ℕ) * x) * Real.sin ((j + 1 : ℕ) * x)) = if i = j then 1 / 2 else 0 := by
  have h : (fun x : ℝ => Real.sin ((i + 1 : ℕ) * x) * Real.sin ((j + 1 : ℕ) * x))
      = fun x => 1 / 2 * Real.cos (((i : ℤ) - j : ℤ) * x) - 1 / 2 * Real.cos (((i : ℤ) + j + 2 : ℤ) * x) := by
    funext x
    have h1 : (((i : ℤ) - j : ℤ) : ℝ) * x = (i + 1 : ℕ) * x - (j + 1 : ℕ) * x := by push_cast; ring
    have h2 : (((i : ℤ) + j + 2 : ℤ) : ℝ) * x = (i + 1 : ℕ) * x + (j + 1 : ℕ) * x := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [h, mean_sub (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_cos_int (k := (i : ℤ) + j + 2) (by omega)]
  split_ifs with hij
  · subst hij
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero]
    rw [mean_const (by positivity)]
    norm_num
  · rw [mean_cos_int (by omega)]
    norm_num

/-- Mean square of a finite sum of orthogonal functions with the mean square `1/2`. -/
theorem mean_sum_sq {φ : ℕ → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) (horth : ∀ i j, mean (2 * π) (fun x => φ i x * φ j x) = if i = j then 1 / 2 else 0)
    (N : ℕ) (c : ℕ → ℝ) : mean (2 * π) (fun x => (∑ i ∈ Finset.range N, c i * φ i x) ^ 2) = ∑ i ∈ Finset.range N, c i ^ 2 / 2 := by
  have h : (fun x => (∑ i ∈ Finset.range N, c i * φ i x) ^ 2)
      = fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c i * c j * (φ i x * φ j x) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∀ i j, Continuous fun x => c i * c j * (φ i x * φ j x) := fun i j => continuous_const.mul ((hφ i).mul (hφ j))
  rw [h, mean_sum (f := fun i x => ∑ j ∈ Finset.range N, c i * c j * (φ i x * φ j x)) _ fun i => continuous_finset_sum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mean_sum (f := fun j x => c i * c j * (φ i x * φ j x)) _ (h1 i)]
  simp only [mean_const_mul, horth, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hi]
  ring

end WeibelThreshold.Pinch
