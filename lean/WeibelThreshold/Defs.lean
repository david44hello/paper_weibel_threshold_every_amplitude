-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Defs.lean - definitions for the one-dimensional nonlinear Weibel threshold
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import Mathlib

@[expose] public section

open MeasureTheory
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W]

/-- What the proof uses about the kinetic energy `ε(w,p)`. The nonrelativistic and the relativistic energy both satisfy it
(`Instances.lean`). -/
structure EnergyLaw (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ε)
  nonneg : ∀ w p, 0 ≤ ε w p
  integrable_exp : ∀ p, Integrable (fun w => Real.exp (-b * ε w p)) μ
  shift : ∀ w p a, |ε w (p - a) - ε w p| ≤ |a| * (|p| + |a| + 1)
  growth : ∀ w w' p, |ε w p - ε w 0| ≤ ε w' p + 1
  moment : ∀ w p, |p| ≤ ε w p + 1

/-- Relative entropy `H₀` of a state with `A = 0` with respect to the uniform state `exp (-b ε(w,P)) / Z(P)` with the same `g`. -/
noncomputable def relativeEntropy (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L : ℝ)
    (ρ : ℝ × ℝ × W → ℝ) : ℝ :=
  ∫ z, ρ z * Real.log (ρ z / (Real.exp (-b * ε z.2.2 z.1) / partitionFn μ ε b z.1)) ∂phaseMeasure μ g L

/-- What the theorem uses about a solution of the Vlasov-Maxwell equations on the set `I` of times.
`Em` is the total electromagnetic energy per electron, `lam = c/ω_p`, `A` the potential along the ignorable direction, `A'` its derivative.
That `g` does not depend on time is conservation of canonical momentum. Smooth decaying solutions satisfy `energy` and `entropy` with equality. -/
structure IsEvolution (μ : Measure W) (ε : W → ℝ → ℝ) (g : Measure ℝ) (L lam : ℝ) (I : Set ℝ)
    (Em : ℝ → ℝ) (A A' : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ × ℝ × W → ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ I
  state : ∀ t ∈ I, IsState μ ε g L (A t) (ρ t)
  periodic : ∀ t ∈ I, Function.Periodic (A t) L
  deriv : ∀ t ∈ I, ∀ x, HasDerivAt (A t) (A' t x) x
  deriv_cont : ∀ t ∈ I, Continuous (A' t)
  field : ∀ t ∈ I, lam ^ 2 / 2 * mean L (fun x => A' t x ^ 2) ≤ Em t
  energy : ∀ t ∈ I, Em t + kineticEnergy μ ε g L (A t) (ρ t) ≤ Em 0 + kineticEnergy μ ε g L (A 0) (ρ 0)
  entropy : ∀ t ∈ I, entropyIntegral μ g L (ρ t) ≤ entropyIntegral μ g L (ρ 0)

end WeibelThreshold
