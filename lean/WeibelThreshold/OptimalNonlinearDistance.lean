-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearDistance.lean - the nonlinear estimate: a solution with a small budget stays close to the uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearPhase

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S L lam : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- The second moment of the canonical momentum. -/
noncomputable def msq (g : Measure ℝ) : ℝ := ∫ P, P ^ 2 ∂g

theorem msq_nonneg (g : Measure ℝ) : 0 ≤ msq g := integral_nonneg fun P => sq_nonneg P

section Density

variable {r : ℝ × ℝ × Mom (n + 1) → ℝ}

/-- Mass, and moments in `P`, of a density with mass one at every `P`. -/
theorem density_moments (hL : 0 < L) [IsProbabilityMeasure g] (hm : Measurable r) (h0 : ∀ z, 0 ≤ r z) (h1 : ∀ᵐ P ∂g, ∫ y, r (P, y) ∂(boxMeasure L).prod volume = 1) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hi : Integrable φ g) :
    Integrable (fun z => φ z.1 * r z) (phaseMeasure volume g L) ∧ ∫ z, φ z.1 * r z ∂phaseMeasure volume g L = ∫ P, φ P ∂g := by
  have := boxMeasure_isProbability hL
  exact ⟨(fiber_integrable_iff hm h0 h1 hφ).2 hi, fiber_integral hm h0 h1 hφ hi⟩

theorem density_mass (hL : 0 < L) [IsProbabilityMeasure g] (hm : Measurable r) (h0 : ∀ z, 0 ≤ r z) (h1 : ∀ᵐ P ∂g, ∫ y, r (P, y) ∂(boxMeasure L).prod volume = 1) :
    Integrable r (phaseMeasure volume g L) ∧ ∫ z, r z ∂phaseMeasure volume g L = 1 := by
  have h2 := density_moments hL hm h0 h1 (φ := fun _ => 1) measurable_const (integrable_const _)
  simpa using h2

end Density

/-- `∫ A v_z f₀ = 0`. -/
theorem Setting.integral_mean_z (hS : Setting n ε h k b g S) (hL : 0 < L) {A : ℝ → ℝ} (hA : Continuous A) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * (A z.2.1 * velZ ε z.2.2 z.1)) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (A z.2.1 * velZ ε z.2.2 z.1) ∂phaseMeasure volume g L = 0 := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have hi : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => A z.1 * velZ ε z.2.2 z.2.1) ((boxMeasure L).prod (uniformState ε b g)) :=
    (integrable_boxMeasure hA).mul_prod (hS.facts.mem_z.integrable one_le_two)
  obtain ⟨h1, h2⟩ := hS.phase_integral hL hi
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_prod_mul A (fun q : ℝ × Mom (n + 1) => velZ ε q.2 q.1), hS.facts.mean_z, mul_zero]

/-- The pointwise inequality behind the bound: convexity of the energy replaces the potential by the current `v_z`. -/
theorem half_sqd_le (hS : Setting n ε h k b g S) {r a A P : ℝ} (w : Mom (n + 1)) (hr : 0 ≤ r) (hA : |A| ≤ a) :
    1 / 2 * sqd r (gibbsAt volume ε b P w) ≤ r * Real.log r + b * (ε w (P - A) * r) + Real.log (partitionFn volume ε b P) * r - r + gibbsAt volume ε b P w
      + b * (gibbsAt volume ε b P w * (A * velZ ε w P)) + b ^ 2 * a ^ 2 * (P ^ 2 * r + P ^ 2 * gibbsAt volume ε b P w) := by
  have hb := hS.b_pos
  set r₀ := gibbsAt volume ε b P w with hr₀
  have hr0 : 0 < r₀ := gibbsAt_pos hS.law P w
  have h1 := sqd_le_entropy hr hr0
  have h2 : Real.log r₀ = -b * ε w P - Real.log (partitionFn volume ε b P) := by
    rw [hr₀, gibbsAt, Real.log_div (Real.exp_pos _).ne' (hS.law.partitionFn_pos P).ne', Real.log_exp]
  have h3 := hS.convex w P A
  have h4 : b * (ε w P * r) ≤ b * (ε w (P - A) * r) + b * (A * velZ ε w P * r) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hr) hb.le
    linarith
  have h5 := abs_sub_le_sqd hr hr0.le one_pos (b * (A * velZ ε w P))
  have h6 : b * (A * velZ ε w P * r) ≤ b * (r₀ * (A * velZ ε w P)) + |b * (A * velZ ε w P)| * |r - r₀| := by
    have := le_abs_self (b * (A * velZ ε w P) * (r - r₀))
    rw [abs_mul] at this
    linarith
  have h7 : (b * (A * velZ ε w P)) ^ 2 ≤ b ^ 2 * a ^ 2 * P ^ 2 := by
    have h8 : |A * velZ ε w P| ≤ a * |P| := by
      rw [abs_mul]
      exact mul_le_mul hA (hS.velZ_le w P) (abs_nonneg _) ((abs_nonneg _).trans hA)
    have h9 := pow_le_pow_left₀ (abs_nonneg _) h8 2
    rw [sq_abs, mul_pow a, sq_abs] at h9
    calc _ = b ^ 2 * (A * velZ ε w P) ^ 2 := by ring
      _ ≤ b ^ 2 * (a ^ 2 * P ^ 2) := mul_le_mul_of_nonneg_left h9 (sq_nonneg b)
      _ = _ := by ring
  have h10 := mul_le_mul_of_nonneg_right h7 (add_nonneg hr hr0.le)
  rw [h2] at h1
  rw [div_one] at h5
  linarith

/-- **Distance from the uniform state.** The budget controls `∫ (√ρ - √ρ⁰)²` at every time. -/
theorem distance_le (hS : Setting n ε h k b g S) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) {B a : ℝ}
    (hB : budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) ≤ B) (hA : ∀ x, |Φ.A t x| ≤ a) :
    Integrable (fun z => sqd (ρ t z) (ref ε b z)) (phaseMeasure volume g L) ∧
      ∫ z, sqd (ρ t z) (ref ε b z) ∂phaseMeasure volume g L ≤ 2 * b * B + 4 * b ^ 2 * a ^ 2 * msq g := by
  have := hS.prob
  have hb := hS.b_pos
  have hev := hsol.isEvolution hS.energy hL
  have hs := hev.state t ht
  have hs0 := hev.state 0 hsol.zero_mem
  have cA : Continuous (Φ.A t) := hsol.smooth_A.cont ht
  have hZi := (integrable_abs_and_log hS.law hb hL hA hs).2
  have hZm := hS.law.measurable_partitionFn.log
  have hrm := hS.measurable_ref
  have hr0 : ∀ z : ℝ × ℝ × Mom (n + 1), 0 ≤ ref ε b z := fun z => (hS.ref_pos z).le
  have hr1 : ∀ᵐ P ∂g, ∫ y : ℝ × Mom (n + 1), ref ε b (P, y) ∂(boxMeasure L).prod volume = 1 := Eventually.of_forall (hS.ref_mass hL)
  obtain ⟨iρ, eρ⟩ := density_mass hL hs.measurable hs.nonneg hs.mass
  obtain ⟨ir, er⟩ := density_mass hL hrm hr0 hr1
  obtain ⟨iρ2, eρ2⟩ := density_moments hL hs.measurable hs.nonneg hs.mass (φ := fun P => P ^ 2) (by fun_prop) hS.integrable_sq
  obtain ⟨ir2, er2⟩ := density_moments hL hrm hr0 hr1 (φ := fun P => P ^ 2) (by fun_prop) hS.integrable_sq
  obtain ⟨iZ, eZ⟩ := density_moments hL hs.measurable hs.nonneg hs.mass hZm hZi
  obtain ⟨iz, ez⟩ := hS.integral_mean_z hL cA
  have hsm : Measurable fun z => sqd (ρ t z) (ref ε b z) := by
    unfold sqd
    exact ((hs.measurable.sqrt).sub (hrm.sqrt)).pow_const 2
  have isq : Integrable (fun z => sqd (ρ t z) (ref ε b z)) (phaseMeasure volume g L) :=
    (iρ.add ir).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sqd_nonneg _ _)]
      exact sqd_le_add (hs.nonneg z) (hr0 z))
  refine ⟨isq, ?_⟩
  -- the integral of the pointwise inequality
  have j1 := hs.finite_entropy.add (hs.finite_energy.const_mul b)
  have j2 := j1.add iZ
  have j3 := j2.sub iρ
  have j4 := j3.add ir
  have j5 := j4.add (iz.const_mul b)
  have j6 := j5.add ((iρ2.add ir2).const_mul (b ^ 2 * a ^ 2))
  have key := integral_mono (isq.const_mul (1 / 2)) j6 fun z => half_sqd_le hS z.2.2 (hs.nonneg z) (hA z.2.1)
  rw [integral_const_mul, integral_add' j5 ((iρ2.add ir2).const_mul (b ^ 2 * a ^ 2)), integral_add' j4 (iz.const_mul b), integral_add' j3 ir, integral_sub' j2 iρ,
    integral_add' j1 iZ, integral_add' hs.finite_entropy (hs.finite_energy.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul, integral_add' iρ2 ir2,
    eρ, er, eρ2, er2, eZ, ez] at key
  have h1 := hev.energy t ht
  have h2 := hev.entropy t ht
  have h3 : 0 ≤ Φ.energy I L lam t := (mul_nonneg (by positivity) (mean_nonneg hL fun x => sq_nonneg _)).trans (hev.field t ht)
  have h4 : b * budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      = b * (Φ.energy I L lam 0 + kineticEnergy volume ε g L (Φ.A 0) (ρ 0)) + entropyIntegral volume g L (ρ 0) + ∫ P, Real.log (partitionFn volume ε b P) ∂g := by
    rw [budget]
    field_simp
    ring
  have h5 := mul_le_mul_of_nonneg_left hB hb.le
  have h6 := mul_le_mul_of_nonneg_left h1 hb.le
  have h7 := mul_nonneg hb.le h3
  change 1 / 2 * _ ≤ entropyIntegral volume g L (ρ t) + b * kineticEnergy volume ε g L (Φ.A t) (ρ t) + _ - 1 + 1 + b * 0 + b ^ 2 * a ^ 2 * (msq g + msq g) at key
  linarith

end WeibelThreshold.OptNL
