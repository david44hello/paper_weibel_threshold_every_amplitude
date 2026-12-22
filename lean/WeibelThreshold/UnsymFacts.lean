-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymFacts.lean - drifting relativistic beams: Bessel ratios, slowing by heat, comparison of two drifts
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.UnsymDefs
public import WeibelThreshold.UnsymBessel5
public import WeibelThreshold.SquareRel

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {b : ℝ}

/-- **Bessel ratio and slowing by heat.** For the drift `u` there is a number `y` (it is `K₀(ζ)/K₁(ζ)` with `ζ = b/γ`) between the bounds, such that
`χ = 1 / (γ² (2 + ζ y))` is the mean of `T/(T + M)`, and the slowing of a beam with another drift `v` is bounded by the numbers `m, p` of the drift `u`:
from above if `v ≥ u`, from below if `v ≤ u`. -/
theorem beam_ratio (hb : 0 < b) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    ∃ y : ℝ, RatioBounds (driftZeta b u) y ∧ heatFrac b u = chiF b u y ∧
      ∀ v : ℝ, 0 < v → v < 1 → ∀ t : ℝ, 0 ≤ t →
        (u ≤ v → v ≤ slowDrift b (1 + t) v * (1 + t * mF b u y)) ∧
        (v ≤ u → slowDrift b (1 + t) v * (1 + t * mF b u y) ^ pF b u y ≤ v) :=
  ⟨beamRatio b u, beam_ratio_aux hb hu hu1⟩

/-- **Relative entropy of two beams.** `D(μ_u | μ_v) = ln N(v) - ln N(u) - b (v - u) E_u P ≤ ½ Λ(max(u,v)) (v - u)²`. -/
theorem beam_entropy (hb : 0 < b) {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Real.log (jnorm b v) - Real.log (jnorm b u) - b * (v - u) * ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P
      ≤ 1 / 2 * lambdaF b (max u v) * (v - u) ^ 2 :=
  beam_entropy_aux hb hu hu1 hv hv1

/-- Every speed `w ∈ (0,1)` is the mean velocity after heating of exactly the beams with some drift `v ∈ (0,1)`; here existence. -/
theorem slowDrift_surjective (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) {w : ℝ} (hw : 0 < w) (hw1 : w < 1) : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ slowDrift b θ v = w :=
  slowDrift_surjective_aux hb hθ hw hw1

end WeibelThreshold
