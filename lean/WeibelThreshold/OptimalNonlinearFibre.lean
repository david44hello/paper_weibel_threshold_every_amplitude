-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearFibre.lean - the nonlinear estimate: the pairing at one canonical momentum changes by an explicit source
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearWeights

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-! ### The pairing and its source -/

/-- The force along `x` without transverse fields, `v_z(w, P - A) ∂ₓA - E_x`. -/
noncomputable def gam (ε : Mom (n + 1) → ℝ → ℝ) (Φ : Fields1 n) (t P x : ℝ) (w : Mom (n + 1)) : ℝ := velZ ε w (P - Φ.A t x) * dx Φ.A t x - Φ.Ex t x

/-- The shifted uniform state `ρ⁰ (1 + b v_z A)`. -/
noncomputable def shifted (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (Φ : Fields1 n) (t P x : ℝ) (w : Mom (n + 1)) : ℝ :=
  gibbsAt volume ε b P w * (1 + b * velZ ε w P * Φ.A t x)

/-- The rate of change of the shifted uniform state along the motion. -/
noncomputable def shiftedRate (ε k : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (Φ : Fields1 n) (I : Set ℝ) (t P x : ℝ) (w : Mom (n + 1)) : ℝ :=
  gibbsAt volume ε b P w * (b * velZ ε w P * dt I Φ.A t x) + velW ε 0 w (P - Φ.A t x) * (gibbsAt volume ε b P w * (b * velZ ε w P * dx Φ.A t x))
    + gam ε Φ t P x w * (gibbsAt volume ε b P w * (-b * velW ε 0 w P * (1 + b * velZ ε w P * Φ.A t x) + b * (P * (w 0 * k w P)) * Φ.A t x))

/-- The rate of change of the test function `χ Z` along the motion. -/
noncomputable def testRate (V : LinearBack ε b g lam κ t₁) (R : ℝ) (Φ : Fields1 n) (t P x : ℝ) (w : Mom (n + 1)) : ℝ :=
  cut R (P, w) * zt V t x (P, w) + velW ε 0 w (P - Φ.A t x) * (cut R (P, w) * zx V t x (P, w)) + gam ε Φ t P x w * zw V R 0 t x (P, w)

/-- The pairing at one point of phase space, `(ρ - ρ⁰ (1 + b v_z A)) χ Z`. -/
noncomputable def pairU (V : LinearBack ε b g lam κ t₁) (R : ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ) (z : ℝ × ℝ × Mom (n + 1)) : ℝ :=
  (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2))

/-- The source of the pairing. -/
noncomputable def pairS (k : Mom (n + 1) → ℝ → ℝ) (V : LinearBack ε b g lam κ t₁) (R : ℝ) (Φ : Fields1 n) (I : Set ℝ) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ)
    (z : ℝ × ℝ × Mom (n + 1)) : ℝ :=
  -shiftedRate ε k b Φ I t z.1 z.2.1 z.2.2 * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2))
    + (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) * testRate V R Φ t z.1 z.2.1 z.2.2

/-! ### The two weights -/

section Weights

variable {P C : ℝ} (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam)
  (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc 0 t₁ ⊆ I) (hP : OneDim.RegularAt ε L I Φ ρ P)
  (hC : ∀ j, ∀ t ∈ Icc 0 t₁, ∀ x w, |Φ.force ε t P x w j| ≤ C * (1 + ‖w‖))

/-- The test function as a weight. -/
noncomputable def testWeight (R : ℝ) : Weight (OneDim.particleData hS.kin hsol hab hP hC) :=
  weightOf _ (fun t y => cut R (P, y.2) * zf V t y.1 (P, y.2)) (fun t y => cut R (P, y.2) * zt V t y.1 (P, y.2)) (fun t y => cut R (P, y.2) * zx V t y.1 (P, y.2))
    (fun i t y => zw V R i t y.1 (P, y.2))
    (((continuous_cut R).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))).mul
      ((cont_zf V).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.1, (P, z.2.2))))).continuousOn
    (((continuous_cut R).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))).continuousOn.mul
      ((cont_zt hS V).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.1, (P, z.2.2))).continuousOn fun z hz => ⟨hz.1, mem_univ _⟩))
    (((continuous_cut R).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))).mul
      ((cont_zx V).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.1, (P, z.2.2))))).continuousOn
    (fun i => ((cont_zw V R i).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.1, (P, z.2.2)))).continuousOn)
    (fun t ht y => HasDerivAt.const_mul (cut R (P, y.2)) (hasDerivAt_zt hS V (box_wave hL hκ).1 hlam ht y.1 (P, y.2)))
    (fun t _ x w => HasDerivAt.const_mul (cut R (P, w)) (hasDerivAt_zx V (box_wave hL hκ).1 t x (P, w)))
    (fun i t _ x w => hasLineDerivAt_zw V R i t x P w)
    (fun t _ x w => by simp only [zf_per V hL hκ])

/-- The shifted uniform state as a weight. -/
noncomputable def shiftedWeight : Weight (OneDim.particleData hS.kin hsol hab hP hC) :=
  have cg : Continuous fun z : ℝ × ℝ × Mom (n + 1) => gibbsAt volume ε b P z.2.2 := hS.continuous_gibbs.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))
  have cz : Continuous fun z : ℝ × ℝ × Mom (n + 1) => velZ ε z.2.2 P := hS.kin.continuous_velZ_prod.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))
  have hm : MapsTo (fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.1)) (Icc 0 t₁ ×ˢ univ) (I ×ˢ univ) := fun z hz => ⟨hab hz.1, mem_univ _⟩
  have cA : ContinuousOn (fun z : ℝ × ℝ × Mom (n + 1) => Φ.A z.1 z.2.1) (Icc 0 t₁ ×ˢ univ) := (OneDim.continuousOn_uncurry hsol.smooth_A).comp (by fun_prop) hm
  have cAt : ContinuousOn (fun z : ℝ × ℝ × Mom (n + 1) => dt I Φ.A z.1 z.2.1) (Icc 0 t₁ ×ˢ univ) := (OneDim.continuousOn_uncurry hsol.smooth_Ez).comp (by fun_prop) hm
  have cAx : ContinuousOn (fun z : ℝ × ℝ × Mom (n + 1) => dx Φ.A z.1 z.2.1) (Icc 0 t₁ ×ˢ univ) := (OneDim.continuousOn_uncurry hsol.smooth_By).comp (by fun_prop) hm
  weightOf _ (fun t y => shifted ε b Φ t P y.1 y.2) (fun t y => gibbsAt volume ε b P y.2 * (b * velZ ε y.2 P * dt I Φ.A t y.1))
    (fun t y => gibbsAt volume ε b P y.2 * (b * velZ ε y.2 P * dx Φ.A t y.1))
    (fun i t y => gibbsAt volume ε b P y.2 * (-b * velW ε i y.2 P * (1 + b * velZ ε y.2 P * Φ.A t y.1) + b * (P * (y.2 i * k y.2 P)) * Φ.A t y.1))
    (cg.continuousOn.mul (continuousOn_const.add ((continuous_const.mul cz).continuousOn.mul cA)))
    (cg.continuousOn.mul ((continuous_const.mul cz).continuousOn.mul cAt))
    (cg.continuousOn.mul ((continuous_const.mul cz).continuousOn.mul cAx))
    (fun i => by
      have c0 : Continuous fun z : ℝ × ℝ × Mom (n + 1) => velW ε i z.2.2 P := (hS.kin.continuous_velW_prod i).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (P, z.2.2))
      have ck : Continuous fun z : ℝ × ℝ × Mom (n + 1) => k z.2.2 P := hS.kin.cont_k.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.2.2, P))
      have cw : Continuous fun z : ℝ × ℝ × Mom (n + 1) => z.2.2 i := by fun_prop
      exact cg.continuousOn.mul (((continuous_const.mul c0).continuousOn.mul (continuousOn_const.add ((continuous_const.mul cz).continuousOn.mul cA))).add
        ((continuous_const.mul (continuous_const.mul (cw.mul ck))).continuousOn.mul cA)))
    (fun t ht y => HasDerivAt.const_mul (gibbsAt volume ε b P y.2) (((OneDim.hasDerivAt_dt hsol.smooth_A hsol.interval hsol.nontrivial hab ht y.1).const_mul (b * velZ ε y.2 P)).const_add 1))
    (fun t ht x w => HasDerivAt.const_mul (gibbsAt volume ε b P w) (((OneDim.hasDerivAt_dx hsol.smooth_A (hab ht) x).const_mul (b * velZ ε w P)).const_add 1))
    (fun i t _ x w => hS.hasLineDerivAt_shifted i P (Φ.A t x) w)
    (fun t ht x w => by simp only [shifted, hsol.periodic_A t (hab ht) x])

/-- The pairing as a weight. -/
noncomputable def pairWeight (R : ℝ) : Weight (OneDim.particleData hS.kin hsol hab hP hC) :=
  (subWeight (OneDim.particleData hS.kin hsol hab hP hC).self (shiftedWeight hS hsol hab hP hC)).mul (testWeight hS V hL hκ hlam hsol hab hP hC R)

theorem pairWeight_e (R t : ℝ) (y : (ℝ × ℝ) × Mom (n + 1)) : (pairWeight hS V hL hκ hlam hsol hab hP hC R).e t y = pairU V R Φ ρ t (P, y.1.1, y.2) := rfl

variable (hEt : ∀ i, ∀ t ∈ I, ∀ x, Φ.Et i t x = 0) (hBt : ∀ i, ∀ t ∈ I, ∀ x, Φ.Bt i t x = 0)

include hS hEt hBt in
/-- Without transverse fields only the first component of the force is left. -/
theorem force_sum {t : ℝ} (ht : t ∈ I) (P x : ℝ) (w : Mom (n + 1)) (f : Fin (n + 1) → ℝ) : ∑ i, Φ.force ε t P x w i * f i = gam ε Φ t P x w * f 0 := by
  rw [Fin.sum_univ_succ, OneDim.force_zero hS.kin]
  have h1 : ∑ i : Fin n, Φ.force ε t P x w (Fin.succ i) * f (Fin.succ i) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [OneDim.force_succ hS.kin, hEt i t ht x, hBt i t ht x]
    ring
  have h2 : ∑ i : Fin n, w (Fin.succ i) * h w (P - Φ.A t x) * Φ.Bt i t x = 0 := Finset.sum_eq_zero fun i _ => by rw [hBt i t ht x, mul_zero]
  rw [h1, h2, gam, hS.kin.velZ_eq]
  ring

include hEt hBt in
theorem pairWeight_R (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 t₁) (y : (ℝ × ℝ) × Mom (n + 1)) :
    (pairWeight hS V hL hκ hlam hsol hab hP hC R).R t y = pairS k V R Φ I ρ t (P, y.1.1, y.2) := by
  have h1 := force_sum hS hEt hBt (hab ht) P y.1.1 y.2
    fun i => gibbsAt volume ε b P y.2 * (-b * velW ε i y.2 P * (1 + b * velZ ε y.2 P * Φ.A t y.1.1) + b * (P * (y.2 i * k y.2 P)) * Φ.A t y.1.1)
  have h2 := force_sum hS hEt hBt (hab ht) P y.1.1 y.2 fun i => zw V R i t y.1.1 (P, y.2)
  change (0 - (gibbsAt volume ε b P y.2 * (b * velZ ε y.2 P * dt I Φ.A t y.1.1) + velW ε 0 y.2 (P - Φ.A t y.1.1) * (gibbsAt volume ε b P y.2 * (b * velZ ε y.2 P * dx Φ.A t y.1.1))
      + ∑ i, Φ.force ε t P y.1.1 y.2 i * (gibbsAt volume ε b P y.2 * (-b * velW ε i y.2 P * (1 + b * velZ ε y.2 P * Φ.A t y.1.1) + b * (P * (y.2 i * k y.2 P)) * Φ.A t y.1.1))))
      * (cut R (P, y.2) * zf V t y.1.1 (P, y.2))
    + (ρ t (P, y.1.1, y.2) - shifted ε b Φ t P y.1.1 y.2) * (cut R (P, y.2) * zt V t y.1.1 (P, y.2) + velW ε 0 y.2 (P - Φ.A t y.1.1) * (cut R (P, y.2) * zx V t y.1.1 (P, y.2))
      + ∑ i, Φ.force ε t P y.1.1 y.2 i * zw V R i t y.1.1 (P, y.2)) = _
  rw [h1, h2, zero_sub]
  rfl

/-! ### The identity at one canonical momentum -/

theorem pairU_eq_zero {R : ℝ} (hR : 0 < R) (t : ℝ) {z : ℝ × ℝ × Mom (n + 1)} (h : 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖) : pairU V R Φ ρ t z = 0 := by
  rw [pairU, cut_eq_zero (q := (z.1, z.2.2)) hR h, zero_mul, mul_zero]

theorem pairS_eq_zero {R : ℝ} (hR : 0 < R) (t : ℝ) {z : ℝ × ℝ × Mom (n + 1)} (h : 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖) : pairS k V R Φ I ρ t z = 0 := by
  have h1 := cut_eq_zero (q := (z.1, z.2.2)) hR h
  have h2 := cutD_eq_zero (q := (z.1, z.2.2)) hR 0 h
  simp only [pairS, testRate, zw, h1, h2]
  ring

include hS hL hκ hlam hsol hab hP hEt hBt in
/-- **The pairing at one canonical momentum.** -/
theorem pair_fibre (ht₁ : 0 ≤ t₁) {R : ℝ} (hR : 0 < R) :
    ∫ y, pairU V R Φ ρ t₁ (P, y) ∂(boxMeasure L).prod volume - ∫ y, pairU V R Φ ρ 0 (P, y) ∂(boxMeasure L).prod volume
      = ∫ t in (0 : ℝ)..t₁, ∫ y, pairS k V R Φ I ρ t (P, y) ∂(boxMeasure L).prod volume := by
  obtain ⟨C, hC⟩ := OneDim.exists_force_growth hS.kin hL hsol hab P
  set W := pairWeight hS V hL hκ hlam hsol hab hP hC R with hW
  have hWe : ∀ t y, W.e t y = pairU V R Φ ρ t (P, y.1.1, y.2) := pairWeight_e hS V hL hκ hlam hsol hab hP hC R
  have hWR : ∀ t ∈ Icc 0 t₁, ∀ y, W.R t y = pairS k V R Φ I ρ t (P, y.1.1, y.2) := fun t ht y => pairWeight_R hS V hL hκ hlam hsol hab hP hC hEt hBt R ht y
  have hR1 : ∀ w : Mom (n + 1), 2 * R + 1 ≤ ‖w‖ → 2 * R < ‖w‖ := fun w hw => by linarith
  have hslice : ∀ {f : ℝ → (ℝ × ℝ) × Mom (n + 1) → ℝ}, ContinuousOn (Function.uncurry f) (Icc 0 t₁ ×ˢ univ) → ∀ t ∈ Icc 0 t₁, Continuous fun y : ℝ × Mom (n + 1) => f t ((y.1, 0), y.2) :=
    fun hf t ht => (continuous_slice hf ht).comp (by fun_prop)
  have cU : ∀ t ∈ Icc 0 t₁, Continuous fun y : ℝ × Mom (n + 1) => pairU V R Φ ρ t (P, y) := fun t ht => (hslice W.cont_e t ht).congr fun y => hWe t _
  have cS : ∀ t ∈ Icc 0 t₁, Continuous fun y : ℝ × Mom (n + 1) => pairS k V R Φ I ρ t (P, y) := fun t ht => (hslice W.cont_R t ht).congr fun y => hWR t ht _
  -- outside of `[0, t₁]` the source is replaced by zero
  have iU : Integrable (Function.uncurry W.data.U) ((volume.restrict (Icc 0 t₁)).prod (rectPhase (n + 1) L 1)) :=
    integrable_time_rectPhase L 1 0 t₁ (R := 2 * R + 1) W.cont_e fun t x w hw => (hWe t (x, w)).trans (pairU_eq_zero V hR t (Or.inr (hR1 w hw)))
  have iS : Integrable (Function.uncurry W.data.S) ((volume.restrict (Icc 0 t₁)).prod (rectPhase (n + 1) L 1)) := by
    have h1 := integrable_time_rectPhase L 1 0 t₁ (R := 2 * R + 1) (g := fun t y => (Icc 0 t₁).indicator (fun t => W.R t y) t)
      (W.cont_R.congr fun z hz => by simp only [Function.uncurry]; rw [indicator_of_mem hz.1]) fun t x w hw => by
        by_cases ht : t ∈ Icc 0 t₁
        · rw [indicator_of_mem ht, hWR t ht]
          exact pairS_eq_zero V hR t (Or.inr (hR1 w hw))
        · rw [indicator_of_notMem ht]
    refine h1.congr ?_
    have h2 : ∀ᵐ z ∂(volume.restrict (Icc 0 t₁)).prod (rectPhase (n + 1) L 1), z.1 ∈ Icc 0 t₁ := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h2] with z hz
    simp only [Function.uncurry]
    rw [indicator_of_mem hz]
    rfl
  have iE : ∀ t ∈ Icc 0 t₁, Integrable (W.data.U t) (rectPhase (n + 1) L 1) := fun t ht =>
    integrable_rectPhase L 1 (R := 2 * R + 1) (continuous_slice W.cont_e ht) fun x w hw => (hWe t (x, w)).trans (pairU_eq_zero V hR t (Or.inr (hR1 w hw)))
  have key := W.data.integral_sub hL one_pos ht₁ iU iS (iE 0 (left_mem_Icc.2 ht₁)) (iE t₁ (right_mem_Icc.2 ht₁))
  have eU : ∀ t ∈ Icc 0 t₁, ∫ y, W.data.U t y ∂rectPhase (n + 1) L 1 = ∫ y, pairU V R Φ ρ t (P, y) ∂(boxMeasure L).prod volume := fun t ht =>
    OneDim.integral_drop hL (cU t ht)
  rw [eU t₁ (right_mem_Icc.2 ht₁), eU 0 (left_mem_Icc.2 ht₁)] at key
  refine key.trans (intervalIntegral.integral_congr fun t ht => ?_)
  rw [uIcc_of_le ht₁] at ht
  refine Eq.trans ?_ (OneDim.integral_drop hL (cS t ht))
  exact integral_congr_ae (Eventually.of_forall fun y => hWR t ht y)

end Weights

end WeibelThreshold.OptNL
