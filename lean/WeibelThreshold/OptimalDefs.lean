-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalDefs.lean - optimality of the one-dimensional bound: admissible starts and the statement
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Modes

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-! ### Starts of the form `ρ⁰ e^y / mass` -/

/-! ### The linear solution that ends in the state `A = cos kx` -/

/-- A solution of the linearized equations with wavenumber `k` on `[0, t₁]`: `A = a cos kx`, `E_z = ad cos kx`, `E_x = e sin kx`, and the density `f₀ (1 + y)` with
`y = Y + b v_z A`. At the time `t₁` it is the state `A = cos kx`, `E_z = E_x = 0`, `Y = 0`. Points of `Y` are `(t, x, (P, w))`. -/
structure LinearBack {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (lam k t₁ : ℝ) where
  (a ad add e : ℝ → ℝ)
  (Y Yt Yx : ℝ → ℝ → ℝ × Mom (n + 1) → ℝ)
  (Yw : Fin (n + 1) → ℝ → ℝ → ℝ × Mom (n + 1) → ℝ)
  /-- constant in the growth bounds -/
  C : ℝ
  deriv_a : ∀ t, HasDerivAt a (ad t) t
  deriv_ad : ∀ t, HasDerivAt ad (add t) t
  cont_add : Continuous add
  cont_e : Continuous e
  smooth_Y : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℝ × ℝ × Mom (n + 1) => Y 0 z.2.1 (z.1, z.2.2)
  cont_Y : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Y z.1 z.2.1 z.2.2
  cont_Yt : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Yt z.1 z.2.1 z.2.2
  cont_Yx : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Yx z.1 z.2.1 z.2.2
  cont_Yw : ∀ i, Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Yw i z.1 z.2.1 z.2.2
  deriv_Yt : ∀ t x q, HasDerivAt (fun s => Y s x q) (Yt t x q) t
  deriv_Yx : ∀ t x q, HasDerivAt (fun r => Y t r q) (Yx t x q) x
  deriv_Yw : ∀ i t x P w, HasLineDerivAt ℝ (fun w' => Y t x (P, w')) (Yw i t x (P, w)) w (EuclideanSpace.single i 1)
  growth : ∀ t ∈ Icc 0 t₁, ∀ x P w, |Y t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖)) ∧ |Yt t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖) ^ 2) ∧
    |Yx t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖)) ∧ ∀ i, |Yw i t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖))
  periodic : ∀ t x q, Y t (x + 2 * π / k) q = Y t x q
  even : ∀ t x P w, Y t (-x) (P, flipW 0 w) = Y t x (P, w)
  even_transverse : ∀ (i : Fin n) t x P w, Y t x (P, flipW (Fin.succ i) w) = Y t x (P, w)
  /-- linearized Vlasov equation -/
  vlasov : ∀ t x P w, Yt t x (P, w) + velW ε 0 w P * Yx t x (P, w) = -b * velW ε 0 w P * (e t * Real.sin (k * x)) - b * velZ ε w P * (ad t * Real.cos (k * x))
  /-- linearized Ampère law along `z` -/
  ampere : ∀ t x, lam ^ 2 * (add t + k ^ 2 * a t) * Real.cos (k * x)
    = ∫ q, velZ ε q.2 q.1 * (Y t x q + b * velZ ε q.2 q.1 * (a t * Real.cos (k * x))) ∂uniformState ε b g
      - a t * Real.cos (k * x) * ∫ q, deriv (velZ ε q.2) q.1 ∂uniformState ε b g
  /-- linearized Gauss law -/
  gauss : ∀ t x, lam ^ 2 * (k * e t * Real.cos (k * x)) = -∫ q, (Y t x q + b * velZ ε q.2 q.1 * (a t * Real.cos (k * x))) ∂uniformState ε b g
  end_a : a t₁ = 1
  end_ad : ad t₁ = 0
  end_e : e t₁ = 0
  end_Y : ∀ x q, Y t₁ x q = 0

end WeibelThreshold
