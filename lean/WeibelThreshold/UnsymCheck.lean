-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymCheck.lean - relativistic beams with unsymmetric drifts: the finite check for the elementary inequality, in exact rational arithmetic
-/
-- version 1.0, December 2026
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section

namespace WeibelThreshold

/-- The test of one box `s₀ ≤ s ≤ s₁`, `T₀ ≤ T ≤ T₁` on the strip `u₀ ≤ u ≤ u₁`, where `g₀ ≤ √(1 - u₁²)`.
Every quantity is evaluated at the corner of the box where the bound is worst. -/
def boxTest (u₀ u₁ g₀ s₀ s₁ T₀ T₁ : ℚ) : Bool :=
  let G₀ := 1 - u₁ * u₁
  let G₁ := 1 - u₀ * u₀
  let k₁ := 1 / (s₁ + 10 * (1 - s₁) * g₀)
  let e₁ := s₁ * k₁
  let χ := G₁ * e₁ * (1 - e₁ / 2)
  let k₂ := 1 / (s₀ + 10 * (1 - s₀) * g₀)
  let Kq := 4 * s₁ / G₀ + 100 * ((1 - s₀) * (1 - s₀)) * k₂ * (1 - s₀ * k₂ / 2)
  let Pm := e₁ * (1 + e₁ * (5 / 4 + e₁ * (e₁ / 4 - 3 / 2)))
  let q := 1 / (Kq + T₁ * Pm)
  let Rh := u₁ * (s₁ + T₀) / (u₁ * s₁ + T₀)
  let v := 2 * (u₀ * u₀) * s₀
  let Rl := u₀ + (1 - u₀) * v / (v + (1 + u₀) * T₁)
  let X₀ := T₀ + 2 * s₀
  let ah := (Rh / 20 + (T₁ + 2 * s₁) / 100) / (u₀ * u₀)
  let al := (Rl / 20 + X₀ / 100) / (u₁ * u₁)
  let sh := T₁ * ah
  let sl := T₀ * al
  let S := 1 / 20 + T₀ / (6 * s₁ + 4 * T₀) + 6 / 5 * X₀ * al - χ
  let L := u₁ * u₁ * (s₁ * (4 + 4 * (u₁ * u₁)) / (G₀ * G₀) + 10 * (1 - s₀) / (G₀ * g₀))
  let A := ah - 2 * q
  let n := 2 * (ah - q) + (if 0 ≤ A then sh * A else sl * A)
  let c := (s₁ + T₁) / 2
  let d := n / (2 + sl * (4 + sl))
  let m := 1 / (1 / (G₁ * k₁ * (1 - s₀ * k₁ / 2)) + s₀)
  let F := m + m * m * T₁ / 2 - al
  let r := 1 + 2 * sl
  let E := F / r
  let f := 1 + T₁ * m
  let W := u₁ * u₁ * (f * f) / r
  let V := 1 - W
  0 ≤ S && (n ≤ 0 || c * L * (d * d) ≤ S) &&
    (F ≤ 0 || (W < 1 && c * (u₁ * u₁) * (E * E) * (s₁ * (4 + 4 * W) + 10 * (1 - s₀) * (1 - W / 2)) / (V * V) ≤ S))

/-- Bisection: a box passes if it passes the test or if both halves pass. -/
def boxCheck (u₀ u₁ g₀ : ℚ) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, s₀, s₁, T₀, T₁ =>
    if boxTest u₀ u₁ g₀ s₀ s₁ T₀ T₁ then true
    else if (s₁ - s₀) * (1 + T₀) < T₁ - T₀ then
      boxCheck u₀ u₁ g₀ fuel s₀ s₁ T₀ ((T₀ + T₁) / 2) && boxCheck u₀ u₁ g₀ fuel s₀ s₁ ((T₀ + T₁) / 2) T₁
    else boxCheck u₀ u₁ g₀ fuel s₀ ((s₀ + s₁) / 2) T₀ T₁ && boxCheck u₀ u₁ g₀ fuel ((s₀ + s₁) / 2) s₁ T₀ T₁

end WeibelThreshold
