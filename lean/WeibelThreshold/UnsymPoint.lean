-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymPoint.lean - relativistic beams with unsymmetric drifts: the simplified inequality at one point, in the scaled variables
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymDefs

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-!
Variables: `s = 10 / (10 + b)`, `T = s t` with `t = θ - 1`, the drift `u`, `g = √(1 - u²)`, and
`a = ς(z) / (2 T) = (R / 20 + (T + 2 s) / 100) / u²` with `R = (t + 2) / (ω + 2)`.
-/

/-- `k = e / s` with `e = 1 / (1 + ζ)`. -/
noncomputable def pK (s g : ℝ) : ℝ := 1 / (s + 10 * (1 - s) * g)

/-- Upper bound of `χ`: `(1 - u²) e (1 - e/2)`. -/
noncomputable def pChi (s u g : ℝ) : ℝ := (1 - u ^ 2) * (s * pK s g) * (1 - s * pK s g / 2)

/-- `K₁ K₃ / K₂² - 1` as a polynomial in `e`. -/
noncomputable def pPi (e : ℝ) : ℝ := e * (1 + e * (5 / 4 + e * (e / 4 - 3 / 2)))

/-- The part of the slowing exponent without `t`. -/
noncomputable def pKq (s u g : ℝ) : ℝ := 4 * s / (1 - u ^ 2) + 100 * ((1 - s) ^ 2 * pK s g * (1 - s * pK s g / 2))

/-- Lower bound for `((1 + t m)^p - 1) / T`. -/
noncomputable def pQ (s T u g : ℝ) : ℝ := 1 / (pKq s u g + T * pPi (s * pK s g))

/-- Upper bound for `m / s`. -/
noncomputable def pM (s u g : ℝ) : ℝ := 1 / (1 / ((1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2))) + s)

/-- What is left of the right side, divided by `t²`, after the heat has been paid. -/
noncomputable def pS (s T u g a : ℝ) : ℝ := 1 / 20 + T / (6 * s + 4 * T) + 6 / 5 * (T + 2 * s) * a - pChi s u g

/-- `s u² Λ(u)`. -/
noncomputable def pL (s u g : ℝ) : ℝ := u ^ 2 * (s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 + 10 * (1 - s) / ((1 - u ^ 2) * g))

/-- Upper bound for `(u - u₋) / (u T)`. -/
noncomputable def pD (s T u g a : ℝ) : ℝ :=
  (2 * (a - pQ s T u g) + T * a * (a - 2 * pQ s T u g)) / (2 + T * a * (4 + T * a))

/-- `(u₊ - u) / (u T)` is at most this number divided by `1 + 2 T a`. -/
noncomputable def pGap (s T u g a : ℝ) : ℝ := pM s u g + pM s u g ^ 2 * T / 2 - a

/-- Upper bound for `u₊²`. -/
noncomputable def pW (s T u g a : ℝ) : ℝ := u ^ 2 * (1 + T * pM s u g) ^ 2 / (1 + 2 * (T * a))

/-- Bound for `s Λ(v)` in terms of `W = v²`. -/
noncomputable def pLam (s W : ℝ) : ℝ := (s * (4 + 4 * W) + 10 * (1 - s) * (1 - W / 2)) / (1 - W) ^ 2

/-- The simplified inequality for the slower beam. -/
def PointDown (s T u g a : ℝ) : Prop := 0 ≤ pS s T u g a ∧ (s + T) / 2 * pL s u g * max (pD s T u g a) 0 ^ 2 ≤ pS s T u g a

/-- The simplified inequality for the faster beam. -/
def PointUp (s T u g a : ℝ) : Prop :=
  pGap s T u g a ≤ 0 ∨ pW s T u g a < 1 ∧
    (s + T) / 2 * u ^ 2 * (pGap s T u g a / (1 + 2 * (T * a))) ^ 2 * pLam s (pW s T u g a) ≤ pS s T u g a

/-- The admissible points: `Ω = s ω` with `ω = √(1 + z) - 1`. -/
structure PointVars (s T u g Ω : ℝ) : Prop where
  s_pos : 0 < s
  s_lt : s < 1
  T_pos : 0 < T
  u_pos : 0 < u
  u_le : u ≤ 9 / 10
  g_pos : 0 < g
  g_sq : g ^ 2 = 1 - u ^ 2
  Om_pos : 0 < Ω
  Om_eq : Ω * (Ω + 2 * s) * u ^ 2 = T * (T + 2 * s)

/-- The number `a` of a point. -/
noncomputable def pA (s T u Ω : ℝ) : ℝ := ((T + 2 * s) / (Ω + 2 * s) / 20 + (T + 2 * s) / 100) / u ^ 2

end WeibelThreshold
