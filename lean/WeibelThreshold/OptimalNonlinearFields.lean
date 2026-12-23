-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearFields.lean - the nonlinear estimate: bounds for the fields of a solution by its budget
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBasic

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold.OptNL

variable {L : ℝ}

/-- The mean of `|f|` is at most `N`, if the mean of `f²` is at most `N²`. -/
theorem mean_abs_le (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) {N : ℝ} (hN : 0 ≤ N) (h : ∫ x, f x ^ 2 ∂boxMeasure L ≤ N ^ 2) : ∫ x, |f x| ∂boxMeasure L ≤ N := by
  have := boxMeasure_isProbability hL
  have i1 : Integrable (fun x => |f x|) (boxMeasure L) := integrable_boxMeasure hf.abs
  have i2 : Integrable (fun x => f x ^ 2) (boxMeasure L) := integrable_boxMeasure (hf.pow 2)
  set E := ∫ x, |f x| ∂boxMeasure L with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x => abs_nonneg _
  have h1 : 0 ≤ ∫ x, (|f x| - E) ^ 2 ∂boxMeasure L := integral_nonneg fun x => sq_nonneg _
  have h2 : ∀ x, (|f x| - E) ^ 2 = f x ^ 2 + (-(2 * E) * |f x| + E ^ 2) := fun x => by rw [← sq_abs (f x)]; ring
  have i3 : Integrable (fun x => -(2 * E) * |f x| + E ^ 2) (boxMeasure L) := (i1.const_mul _).add (integrable_const _)
  simp only [h2] at h1
  rw [integral_add i2 i3, integral_add (i1.const_mul _) (integrable_const _), integral_const_mul, ← hE] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  exact le_of_sq_le_sq (by nlinarith) hN

/-- A periodic function differs from its mean by at most `L` times the mean of `|f'|`. -/
theorem abs_sub_mean_le (hL : 0 < L) {f f' : ℝ → ℝ} (hper : Function.Periodic f L) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') {N : ℝ}
    (hN : ∫ x, |f' x| ∂boxMeasure L ≤ N) (x : ℝ) : |f x - ∫ y, f y ∂boxMeasure L| ≤ L * N := by
  have := boxMeasure_isProbability hL
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 : ∫ r in (0 : ℝ)..L, |f' r| ≤ L * N := by
    rw [integral_boxMeasure hL, mean] at hN
    calc _ = L * (L⁻¹ * ∫ r in (0 : ℝ)..L, |f' r|) := by rw [mul_inv_cancel_left₀ hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hL.le
  have h2 : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |f x - f y| ≤ L * N := fun x hx y hy => by
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x) (fun r _ => hd r) (hc.intervalIntegrable _ _)
    rw [← h3]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f')).trans ?_
    rw [intervalIntegral.integral_of_le hL.le] at h1
    refine (setIntegral_mono_set (hc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun r => abs_nonneg _) ?_).trans h1
    exact Eventually.of_forall fun r (hr : r ∈ uIoc y x) => (⟨(le_min hy.1 hx.1).trans_lt hr.1, hr.2.trans (max_le hy.2 hx.2)⟩ : r ∈ Ioc 0 L)
  obtain ⟨x', hx', hxx⟩ := hper.exists_mem_Ico₀ hL x
  rw [hxx]
  have i1 : Integrable f (boxMeasure L) := integrable_boxMeasure hf
  have h4 : f x' - ∫ y, f y ∂boxMeasure L = ∫ y, (f x' - f y) ∂boxMeasure L := by
    rw [integral_sub (integrable_const _) i1]
    simp
  rw [h4]
  have h5 : ∀ᵐ y ∂boxMeasure L, ‖f x' - f y‖ ≤ L * N := by
    have h6 : ∀ᵐ y ∂boxMeasure L, y ∈ Icc 0 L := by
      rw [← boxMeasure_restrict_Icc L]
      exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h6] with y hy using h2 x' (Ico_subset_Icc_self hx') y hy
  simpa using norm_integral_le_of_norm_le_const h5

/-! ### The fields of a solution -/

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} {I : Set ℝ} {lam t₁ : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- The mean squares of the fields are at most the field energy, up to the factor `2 / λ²`. -/
theorem field_squares_le (hL : 0 < L) (hlam : 0 < lam) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) {N : ℝ} (hE : Φ.energy I L lam t ≤ lam ^ 2 / 2 * N ^ 2) :
    ∫ x, dt I Φ.A t x ^ 2 ∂boxMeasure L ≤ N ^ 2 ∧ ∫ x, dx Φ.A t x ^ 2 ∂boxMeasure L ≤ N ^ 2 ∧ ∫ x, Φ.Ex t x ^ 2 ∂boxMeasure L ≤ N ^ 2 := by
  have hz := hsol.smooth_Ez.cont ht
  have hy := hsol.smooth_By.cont ht
  have hx := hsol.smooth_Ex.cont ht
  have he := fun i => (hsol.smooth_Et i).cont ht
  have hb := fun i => (hsol.smooth_Bt i).cont ht
  have hc : Continuous fun x => dt I Φ.A t x ^ 2 + dx Φ.A t x ^ 2 + Φ.Ex t x ^ 2 + ∑ i, (Φ.Et i t x ^ 2 + Φ.Bt i t x ^ 2) :=
    (((hz.pow 2).add (hy.pow 2)).add (hx.pow 2)).add (continuous_finset_sum _ fun i _ => ((he i).pow 2).add ((hb i).pow 2))
  rw [Fields1.energy, ← integral_boxMeasure hL] at hE
  have h1 := le_of_mul_le_mul_left hE (by positivity)
  have h2 : ∀ x, 0 ≤ ∑ i, (Φ.Et i t x ^ 2 + Φ.Bt i t x ^ 2) := fun x => Finset.sum_nonneg fun i _ => by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (integral_mono (integrable_boxMeasure (hz.pow 2)) (integrable_boxMeasure hc) fun x => ?_).trans h1
    simp only [Pi.pow_apply]
    linarith [h2 x, sq_nonneg (dx Φ.A t x), sq_nonneg (Φ.Ex t x)]
  · refine (integral_mono (integrable_boxMeasure (hy.pow 2)) (integrable_boxMeasure hc) fun x => ?_).trans h1
    simp only [Pi.pow_apply]
    linarith [h2 x, sq_nonneg (dt I Φ.A t x), sq_nonneg (Φ.Ex t x)]
  · refine (integral_mono (integrable_boxMeasure (hx.pow 2)) (integrable_boxMeasure hc) fun x => ?_).trans h1
    simp only [Pi.pow_apply]
    linarith [h2 x, sq_nonneg (dt I Φ.A t x), sq_nonneg (dx Φ.A t x)]

/-- The potential is small everywhere, if it starts from zero and the field energy stays small. -/
theorem potential_le (hL : 0 < L) (hlam : 0 < lam) (hsol : IsSolution1 ε g L lam I Φ ρ) (ht₁ : t₁ ∈ I) (hA : ∀ x, Φ.A 0 x = 0) {N : ℝ} (hN : 0 ≤ N)
    (hE : ∀ t ∈ Icc 0 t₁, Φ.energy I L lam t ≤ lam ^ 2 / 2 * N ^ 2) {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : |Φ.A t x| ≤ (t₁ + L) * N := by
  have := boxMeasure_isProbability hL
  have hI : Icc 0 t₁ ⊆ I := hsol.interval.out hsol.zero_mem ht₁
  have h1 := integral_sub_eq_integral_dt isCompact_Icc (boxMeasure_restrict_Icc L) hsol.interval hsol.nontrivial hsol.smooth_A hsol.zero_mem (hI ht)
  simp only [hA, integral_zero, sub_zero] at h1
  have h2 : |∫ y, Φ.A t y ∂boxMeasure L| ≤ t₁ * N := by
    rw [h1]
    have h3 : ∀ s ∈ uIoc 0 t, ‖∫ y, dt I Φ.A s y ∂boxMeasure L‖ ≤ N := fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (norm_integral_le_integral_norm _).trans ?_
      exact mean_abs_le hL (hsol.smooth_Ez.cont (hI hs')) hN (field_squares_le hL hlam hsol (hI hs') (hE s hs')).1
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h3).trans ?_
    rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    exact mul_le_mul_of_nonneg_right ht.2 hN
  have h4 := abs_sub_mean_le hL (hsol.periodic_A t (hI ht)) (fun y => OneDim.hasDerivAt_dx hsol.smooth_A (hI ht) y) (hsol.smooth_By.cont (hI ht))
    (mean_abs_le hL (hsol.smooth_By.cont (hI ht)) hN (field_squares_le hL hlam hsol (hI ht) (hE t ht)).2.1) x
  have h5 := abs_add_le (Φ.A t x - ∫ y, Φ.A t y ∂boxMeasure L) (∫ y, Φ.A t y ∂boxMeasure L)
  rw [sub_add_cancel] at h5
  linarith

end WeibelThreshold.OptNL
