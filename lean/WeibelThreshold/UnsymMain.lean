-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymMain.lean - relativistic beams with unsymmetric drifts: the threshold theorem
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Unsym
public import WeibelThreshold.UnsymBoxes

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {b L₁ L₂ ℓ lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}

/-- **Theorem 24.** -/
theorem threshold_2_unsymmetric (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 9 / 10) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2)
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          + 5 / b * ∫ P, max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2
              ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  first | exact threshold_2_unsymmetric_of unsym_inequality hb h₁ h₂ hℓ hν hν0 hsol hκ hthr ht | (apply threshold_2_unsymmetric_of unsym_inequality <;> assumption)

end WeibelThreshold
