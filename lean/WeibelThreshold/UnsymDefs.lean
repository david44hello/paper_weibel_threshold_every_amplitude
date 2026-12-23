-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymDefs.lean - relativistic beams with unsymmetric drifts: the elementary functions of the proof and its elementary inequality
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Slowdown

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-- Lorentz factor of the drift `v`. -/
noncomputable def driftGamma (v : ℝ) : ℝ := 1 / √(1 - v ^ 2)

/-- `ζ = b / γ`, the argument of the Bessel functions. -/
noncomputable def driftZeta (b v : ℝ) : ℝ := b * √(1 - v ^ 2)

/-- The bounds for the Bessel ratio `y = K₀(ζ) / K₁(ζ)`. -/
def RatioBounds (ζ y : ℝ) : Prop := ζ / √(ζ ^ 2 + ζ + 1 / 10) ≤ y ∧ y ≤ √(ζ / (ζ + 1))

/-- `χ = K₁ / (ζ γ² K₂) = 1 / (γ² (2 + ζ y))`. -/
noncomputable def chiF (b v y : ℝ) : ℝ := 1 / (driftGamma v ^ 2 * (2 + driftZeta b v * y))

/-- `m = χ / (1 + χ)`. -/
noncomputable def mF (b v y : ℝ) : ℝ := chiF b v y / (1 + chiF b v y)

/-- `K₁ K₃ / K₂² = (ζ / (2 + ζ y))² + 4 / (2 + ζ y)`. -/
noncomputable def turanF (b v y : ℝ) : ℝ := (driftZeta b v / (2 + driftZeta b v * y)) ^ 2 + 4 / (2 + driftZeta b v * y)

/-- `p = (1 + χ) K₂² / (K₁ K₃)`. -/
noncomputable def pF (b v y : ℝ) : ℝ := (1 + chiF b v y) / turanF b v y

/-- `c₁(σ) = -ln (1 - σ) - σ`. -/
noncomputable def cOne (σ : ℝ) : ℝ := -Real.log (1 - σ) - σ

/-- `Λ(v) = γ⁴ (4 + 4 v²) + b γ³`, a bound for the second derivative of `ln N`. -/
noncomputable def lambdaF (b v : ℝ) : ℝ := driftGamma v ^ 4 * (4 + 4 * v ^ 2) + b * driftGamma v ^ 3

/-- `ς(z) = s ω / 10 + s² ω (ω + 2) / 50` with `ω = √(1 + z) - 1` and `s = 10 / (10 + b)`. -/
noncomputable def slowF (b z : ℝ) : ℝ :=
  1 / 10 * (10 / (10 + b)) * (√(1 + z) - 1) + 1 / 50 * (10 / (10 + b)) ^ 2 * (√(1 + z) - 1) * (√(1 + z) + 1)

/-- `r̂ = (1 + ς(z))^{-1/2}`. -/
noncomputable def rHat (b z : ℝ) : ℝ := 1 / √(1 + slowF b z)

/-- `θ = √(1 + z u²)`. -/
noncomputable def thetaF (z u : ℝ) : ℝ := √(1 + z * u ^ 2)

/-- `u₊ = r̂ u (1 + t m)` with `t = θ - 1`. -/
noncomputable def uPlus (b z u y : ℝ) : ℝ := rHat b z * u * (1 + (thetaF z u - 1) * mF b u y)

/-- `u₋ = r̂ u (1 + t m)^p`. -/
noncomputable def uMinus (b z u y : ℝ) : ℝ := rHat b z * u * (1 + (thetaF z u - 1) * mF b u y) ^ pF b u y

/-- The cost of the heating, `θ [2 c₁(τ) - c₁(τ (1 - χ))]` with `τ = 1 - 1/θ`. -/
noncomputable def heatCost (b z u y : ℝ) : ℝ :=
  thetaF z u * (2 * cOne (1 - 1 / thetaF z u) - cOne ((1 - 1 / thetaF z u) * (1 - chiF b u y)))

/-- The right side of the elementary inequality, `(11/20) t² + (3/5) ς(z) z u²`. -/
noncomputable def heatGain (b z u : ℝ) : ℝ := 11 / 20 * (thetaF z u - 1) ^ 2 + 3 / 5 * slowF b z * z * u ^ 2

/-- **The elementary inequality** of the theorem on unsymmetric beams, for all `b, z > 0`, `0 < u ≤ 9/10` and `y` between its bounds.
First case: comparison with a faster beam `u₊`. Second case: comparison with a slower beam `u₋`. -/
def UnsymInequality : Prop :=
  ∀ b z u y : ℝ, 0 < b → 0 < z → 0 < u → u ≤ 9 / 10 → RatioBounds (driftZeta b u) y →
    (u < uPlus b z u y → uPlus b z u y < 1 ∧
      heatCost b z u y + thetaF z u / 2 * lambdaF b (uPlus b z u y) * (uPlus b z u y - u) ^ 2 ≤ heatGain b z u) ∧
    heatCost b z u y + thetaF z u / 2 * lambdaF b u * max (u - uMinus b z u y) 0 ^ 2 ≤ heatGain b z u

end WeibelThreshold
