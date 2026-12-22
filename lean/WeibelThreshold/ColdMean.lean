-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
ColdMean.lean - mean and mean square of the canonical momentum for beams that are colder along the drift
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Thresholds

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Real NNReal

namespace WeibelThreshold

/-- The momentum distribution of beams that are colder along the drift has mean zero and `E[P²] = ⟨u²⟩ + T_par`. -/
theorem cold_beams_mean_square {Tpar : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (coldMomentum Tpar ν) ∧ Integrable (fun P => P ^ 2) (coldMomentum Tpar ν) ∧ ∫ P, P ∂coldMomentum Tpar ν = 0 ∧
      ∫ P, P ^ 2 ∂coldMomentum Tpar ν = ∫ u, u ^ 2 ∂ν + Tpar := by
  have hG2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 Tpar) := (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_gaussianReal 2)
  have hG1 : Integrable (fun y : ℝ => y) (gaussianReal 0 Tpar) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hν1 : Integrable (fun u : ℝ => u) ν := ((memLp_two_iff_integrable_sq (by fun_prop)).2 hν2).integrable one_le_two
  refine ⟨coldMomentum_isProbability Tpar ν, ?_, ?_, integral_sq_coldMomentum hν2 hν0⟩
  · unfold coldMomentum
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    have h1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) (ν.prod (gaussianReal 0 Tpar)) := hν2.comp_fst _
    have h2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (ν.prod (gaussianReal 0 Tpar)) := hG2.comp_snd _
    have h3 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (ν.prod (gaussianReal 0 Tpar)) := hν1.mul_prod hG1
    refine ((h1.add h2).add (h3.const_mul 2)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  · unfold coldMomentum
    rw [integral_map (by fun_prop) (by fun_prop), integral_add (hν1.comp_fst _) (hG1.comp_snd _), integral_fun_fst (fun u : ℝ => u), integral_fun_snd (fun y : ℝ => y),
      hν0, integral_id_gaussianReal]
    simp

end WeibelThreshold
