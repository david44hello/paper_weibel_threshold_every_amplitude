-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearRate.lean - the nonlinear estimate: the linear parts of the pairing cancel by Maxwell's equations
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearSource
public import WeibelThreshold.OptimalNonlinearTails
public import WeibelThreshold.OptimalNonlinearFields

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L m : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- A solution without transverse fields that starts with `A = 0` and stays close to the uniform state on `[0, t₁]`. The size of the deviation is `m`. -/
structure Near (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L lam : ℝ) (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t₁ m : ℝ) : Prop where
  sol : IsSolution1 ε g L lam I Φ ρ
  mem : t₁ ∈ I
  no_Et : ∀ i, ∀ t ∈ I, ∀ x, Φ.Et i t x = 0
  no_Bt : ∀ i, ∀ t ∈ I, ∀ x, Φ.Bt i t x = 0
  start_A : ∀ x, Φ.A 0 x = 0
  A_le : ∀ t ∈ Icc 0 t₁, ∀ x, |Φ.A t x| ≤ m
  At_sq : ∀ t ∈ Icc 0 t₁, ∫ x, dt I Φ.A t x ^ 2 ∂boxMeasure L ≤ m ^ 2
  Ax_sq : ∀ t ∈ Icc 0 t₁, ∫ x, dx Φ.A t x ^ 2 ∂boxMeasure L ≤ m ^ 2
  E_sq : ∀ t ∈ Icc 0 t₁, ∫ x, Φ.Ex t x ^ 2 ∂boxMeasure L ≤ m ^ 2
  dist : ∀ t ∈ Icc 0 t₁, Integrable (fun z => sqd (ρ t z) (ref ε b z)) (phaseMeasure volume g L) ∧ ∫ z, sqd (ρ t z) (ref ε b z) ∂phaseMeasure volume g L ≤ m ^ 2
  top : ∀ t ∈ Icc 0 t₁, ∀ᵐ z ∂phaseMeasure volume g L, ρ t z ≤ Real.exp 2 / partitionFn volume ε b z.1

theorem Near.sub (hN : Near ε b g L lam I Φ ρ t₁ m) : Icc 0 t₁ ⊆ I := hN.sol.interval.out hN.sol.zero_mem hN.mem

theorem Near.dens (hN : Near ε b g L lam I Φ ρ t₁ m) {t : ℝ} (ht : t ∈ Icc 0 t₁) : Dens g L (ρ t) :=
  ⟨hN.sol.measurable.comp (measurable_const.prodMk measurable_id), hN.sol.nonneg t (hN.sub ht), hN.sol.mass.mono fun _ h => h t (hN.sub ht)⟩

/-! ### Integration by parts over the box -/

section Parts

variable {f f' : ℝ → ℝ} (hL : 0 < L) (hκ : κ = 2 * π / L) (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hp : Function.Periodic f L)
include hL hκ hf hc hp

theorem parts_cos : ∫ x, f' x * Real.cos (κ * x) ∂boxMeasure L = κ * ∫ x, f x * Real.sin (κ * x) ∂boxMeasure L := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => κ * x) κ x := fun x => by simpa using (hasDerivAt_id x).const_mul κ
  have h2 := integral_box_deriv_eq_zero hL (g := fun x => f x * Real.cos (κ * x)) (g' := fun x => f' x * Real.cos (κ * x) - κ * (f x * Real.sin (κ * x)))
    (fun x => ((hf x).mul (h1 x).cos).congr_deriv (by ring)) (by fun_prop) (by
      have h3 := hp 0
      rw [zero_add] at h3
      rw [h3, (box_wave hL hκ).2.1]
      simp)
  have i1 : Integrable (fun x => f' x * Real.cos (κ * x)) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => κ * (f x * Real.sin (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  rw [integral_sub i1 i2, integral_const_mul] at h2
  linarith

theorem parts_sin : ∫ x, f' x * Real.sin (κ * x) ∂boxMeasure L = -(κ * ∫ x, f x * Real.cos (κ * x) ∂boxMeasure L) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => κ * x) κ x := fun x => by simpa using (hasDerivAt_id x).const_mul κ
  have h2 := integral_box_deriv_eq_zero hL (g := fun x => f x * Real.sin (κ * x)) (g' := fun x => f' x * Real.sin (κ * x) + κ * (f x * Real.cos (κ * x)))
    (fun x => ((hf x).mul (h1 x).sin).congr_deriv (by ring)) (by fun_prop) (by
      have h3 := hp 0
      rw [zero_add] at h3
      rw [h3, (box_wave hL hκ).2.1]
      simp)
  have i1 : Integrable (fun x => f' x * Real.sin (κ * x)) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => κ * (f x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  rw [integral_add i1 i2, integral_const_mul] at h2
  linarith

end Parts

/-! ### Maxwell's equations of the solution, tested with one wave -/

section Maxwell

variable (hS : Setting n ε h k b g S) (hL : 0 < L) (hκ : κ = 2 * π / L) (hN : Near ε b g L lam I Φ ρ t₁ m) {t : ℝ} (ht : t ∈ Icc 0 t₁)
include hS hL hκ hN ht

/-- An integral over phase space with a wave as a factor, as a mean over the box. -/
theorem wave_moment {φ : Mom (n + 1) → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ)) (hle : ∀ w p, |φ w p| ≤ 1 + |p|) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * φ z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * φ z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z ∂phaseMeasure volume g L
        = ∫ x, Real.cos (κ * x) * moment g (Φ.A t) (ρ t) φ x ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have := hS.prob
  have cA : Continuous (Φ.A t) := hN.sol.smooth_A.cont (hN.sub ht)
  have c1 : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * φ z.2.2 (z.1 - Φ.A t z.2.1) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1)).mul (hφ.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.2.2, z.1 - Φ.A t z.2.1)))
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hN.A_le t ht 0)
  have i1 := (hN.dens ht).int hS hL c1.measurable (C := 2 + m) fun z => by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ((hle _ _).trans ?_)
    have h1 := (abs_sub z.1 (Φ.A t z.2.1)).trans (add_le_add le_rfl (hN.A_le t ht z.2.1))
    have h2 : |z.1| ≤ 1 + z.1 ^ 2 := by nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1, abs_nonneg z.1]
    have h3 : 0 ≤ m * z.1 ^ 2 := by positivity
    nlinarith [sq_nonneg z.1]
  refine ⟨i1, ?_⟩
  have h1 := integral_reorder (m := boxMeasure L) (κ := (volume : Measure (Mom (n + 1)))) (g := g) i1
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [moment]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)

/-- Ampère's law along `z`: `λ² ⟨Ä cos⟩ = -λ² κ² ⟨A cos⟩ + ⟨j cos⟩`. -/
theorem ampere_wave : lam ^ 2 * ∫ x, dt I (dt I Φ.A) t x * Real.cos (κ * x) ∂boxMeasure L
    = -((κ * lam) ^ 2 * ∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L)
      + ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * velZ ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z ∂phaseMeasure volume g L := by
  have hI := hN.sub ht
  have hsol := hN.sol
  have c1 : Continuous (dx (dx Φ.A) t) := slab_continuous_at_time (OneDim.continuousOn_dx hsol.smooth_By hsol.interval hsol.nontrivial) hI
  have c2 : Continuous (dt I (dt I Φ.A) t) := hsol.smooth_Ez.continuous_dt hsol.interval hsol.nontrivial hI
  have h1 := parts_cos hL hκ (OneDim.hasDerivAt_dx hsol.smooth_By hI) c1 (OneDim.periodic_dx hsol.periodic_A t hI)
  have h2 := parts_sin hL hκ (OneDim.hasDerivAt_dx hsol.smooth_A hI) (hsol.smooth_By.cont hI) (hsol.periodic_A t hI)
  have h3 := (wave_moment hS hL hκ hN ht hS.kin.continuous_velZ fun w p => (hS.velZ_le w p).trans (by linarith)).2
  have h4 : ∀ x, Real.cos (κ * x) * moment g (Φ.A t) (ρ t) (velZ ε) x = lam ^ 2 * (dt I (dt I Φ.A) t x * Real.cos (κ * x)) - lam ^ 2 * (dx (dx Φ.A) t x * Real.cos (κ * x)) := fun x => by
    rw [← hsol.ampere_z t hI x]
    ring
  have i1 : Integrable (fun x => lam ^ 2 * (dt I (dt I Φ.A) t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => lam ^ 2 * (dx (dx Φ.A) t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  simp only [h4] at h3
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, h1, h2] at h3
  rw [h3]
  ring

/-- Gauss's law: `⟨n cos⟩ = -λ² κ ⟨E_x sin⟩`. -/
theorem gauss_wave : ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * 1 * ρ t z ∂phaseMeasure volume g L = -(lam ^ 2 * κ * ∫ x, Φ.Ex t x * Real.sin (κ * x) ∂boxMeasure L) := by
  have hI := hN.sub ht
  have hsol := hN.sol
  have c1 : Continuous (dx Φ.Ex t) := slab_continuous_at_time (OneDim.continuousOn_dx hsol.smooth_Ex hsol.interval hsol.nontrivial) hI
  have h1 := parts_cos hL hκ (OneDim.hasDerivAt_dx hsol.smooth_Ex hI) c1 (hsol.periodic_Ex t hI)
  have h3 := (wave_moment hS hL hκ hN ht (φ := fun _ _ => 1) continuous_const fun w p => by rw [abs_one]; linarith [abs_nonneg p]).2
  have h4 : ∀ x, Real.cos (κ * x) * moment g (Φ.A t) (ρ t) (fun _ _ => 1) x = Real.cos (κ * x) - lam ^ 2 * (dx Φ.Ex t x * Real.cos (κ * x)) := fun x => by
    linear_combination Real.cos (κ * x) * hsol.gauss t hI x
  have i1 : Integrable (fun x => Real.cos (κ * x)) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => lam ^ 2 * (dx Φ.Ex t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  simp only [h4] at h3
  rw [h3, integral_sub i1 i2, integral_const_mul, h1, integral_cos_box hL hκ]
  ring

end Maxwell

end WeibelThreshold.OptNL
