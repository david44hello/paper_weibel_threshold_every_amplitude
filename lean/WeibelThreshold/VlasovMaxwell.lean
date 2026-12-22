-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
VlasovMaxwell.lean - classical solutions of the Vlasov-Maxwell equations with one ignorable direction, in one and two space dimensions
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Instances
public import WeibelThreshold.SquareNonrel

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-! ### Velocities

The velocity is the derivative of the kinetic energy `ε(w, p)` with respect to the kinetic momentum `(w, p)`. -/

/-! ### One space dimension

The position is `x`, the direction of variation. The momentum `w` has `n + 1` components: `w 0` along `x`, and `n` components across `x` and `z`
(`n = 0` or `n = 1` in the paper). Units: electron mass, electron charge and speed of light are one, `lam = c / ω_p`. -/

namespace Fields1

variable {n : ℕ} (Φ : Fields1 n) (I : Set ℝ)

end Fields1

/-! ### Two space dimensions

The position is `x = (x₁, x₂)` in a rectangle, and `w` has two components along `x₁` and `x₂`. -/

namespace Fields2

variable (Φ : Fields2) (I : Set ℝ)

end Fields2

end WeibelThreshold
