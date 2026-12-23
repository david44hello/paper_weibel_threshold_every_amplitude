-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
RegistryChallenge.lean - the definitions and the main theorems of the paper, without proofs. Imports Mathlib only.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Real NNReal

namespace WeibelThreshold

/-! ### Uniform plasma, beams, and states in one dimension -/

section
variable {W : Type*} [MeasurableSpace W]

/-- Mean over one period `[0, L]`. -/
noncomputable def mean (L : ℝ) (f : ℝ → ℝ) : ℝ := L⁻¹ * ∫ x in (0 : ℝ)..L, f x

/-- Normalized Lebesgue measure on the box `(0, L]`. -/
noncomputable def boxMeasure (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal L⁻¹ • volume.restrict (Set.Ioc 0 L)

/-- `Z(p) = ∫ exp (-b ε(w,p)) dw`. Here `w` are the momenta that include the direction of variation and
`p` is the kinetic momentum along the ignorable direction. -/
noncomputable def partitionFn (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (p : ℝ) : ℝ :=
  ∫ w, Real.exp (-b * ε w p) ∂μ

/-- `N(u) = ∫ Z(p) exp (b u p) dp`, the normalization of the beam with drift velocity `u`. -/
noncomputable def beamNorm (μ : Measure W) (ε : W → ℝ → ℝ) (b u : ℝ) : ℝ :=
  ∫ p, partitionFn μ ε b p * Real.exp (b * u * p)

/-- Density in `P` of the beam with drift velocity `u`: `Z(P) exp (b u P) / N(u)`. -/
noncomputable def beamDensity (μ : Measure W) (ε : W → ℝ → ℝ) (b u P : ℝ) : ℝ :=
  partitionFn μ ε b P * Real.exp (b * u * P) / beamNorm μ ε b u

/-- Distribution `g` of the canonical momentum for drifting thermal beams with drift velocities distributed by `ν`:
`g(dP) = (∫ Z(P) exp (b u P) / N(u) ν(du)) dP`. -/
noncomputable def beamMomentum (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity fun P => ∫⁻ u, ENNReal.ofReal (beamDensity μ ε b u P) ∂ν

/-- Phase-space measure `g(dP) dx dw`, with normalized `dx`. A point is `(P, x, w)`. -/
noncomputable def phaseMeasure (μ : Measure W) (g : Measure ℝ) (L : ℝ) : Measure (ℝ × ℝ × W) :=
  g.prod ((boxMeasure L).prod μ)

/-- Kinetic energy per electron. The electrons with canonical momentum `P` have density `ρ (P, x, w)` and kinetic
momentum `P - A(x)` along the ignorable direction. -/
noncomputable def kineticEnergy (μ : Measure W) (ε : W → ℝ → ℝ) (g : Measure ℝ) (L : ℝ)
    (A : ℝ → ℝ) (ρ : ℝ × ℝ × W → ℝ) : ℝ :=
  ∫ z, ε z.2.2 (z.1 - A z.2.1) * ρ z ∂phaseMeasure μ g L

/-- Entropy integral `∫ ρ ln ρ`. -/
noncomputable def entropyIntegral (μ : Measure W) (g : Measure ℝ) (L : ℝ) (ρ : ℝ × ℝ × W → ℝ) : ℝ :=
  ∫ z, ρ z * Real.log (ρ z) ∂phaseMeasure μ g L

/-- The budget `B`: free energy of the initial state, measured from the uniform state `exp (-b ε(w,P)) / Z(P)` with the same `g`
and no fields. `Em0` is the initial field energy, `A` the initial potential, which may be different from zero. -/
noncomputable def budget (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L : ℝ) (Em0 : ℝ) (A : ℝ → ℝ)
    (ρ : ℝ × ℝ × W → ℝ) : ℝ :=
  Em0 + kineticEnergy μ ε g L A ρ + (entropyIntegral μ g L ρ + ∫ P, Real.log (partitionFn μ ε b P) ∂g) / b

/-- A plasma state at one time: nonnegative density, canonical-momentum distribution `g`, finite energy and entropy. -/
structure IsState (μ : Measure W) (ε : W → ℝ → ℝ) (g : Measure ℝ) (L : ℝ) (A : ℝ → ℝ) (ρ : ℝ × ℝ × W → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ z, 0 ≤ ρ z
  mass : ∀ᵐ P ∂g, ∫ y, ρ (P, y) ∂(boxMeasure L).prod μ = 1
  finite_energy : Integrable (fun z => ε z.2.2 (z.1 - A z.2.1) * ρ z) (phaseMeasure μ g L)
  finite_entropy : Integrable (fun z => ρ z * Real.log (ρ z)) (phaseMeasure μ g L)

/-- Momenta that include the direction of variation: `d` components. -/
abbrev Mom (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Nonrelativistic kinetic energy, `(|w|² + p²) / 2`. -/
noncomputable def energyNR {d : ℕ} (w : Mom d) (p : ℝ) : ℝ := (‖w‖ ^ 2 + p ^ 2) / 2

/-- Relativistic kinetic energy, `√(1 + |w|² + p²) - 1`. -/
noncomputable def energyRel {d : ℕ} (w : Mom d) (p : ℝ) : ℝ := √(1 + ‖w‖ ^ 2 + p ^ 2) - 1
end

/-! ### States in a box, budget, and coldness of the start -/

section
variable {W : Type*} [MeasurableSpace W] {X : Type*} [MeasurableSpace X]

/-- Normalized measure on the rectangle `(0, L₁] × (0, L₂]`. -/
noncomputable def rectMeasure (L₁ L₂ : ℝ) : Measure (ℝ × ℝ) := (boxMeasure L₁).prod (boxMeasure L₂)

/-- `ω(t) = ∫₀ᵗ (τ - ln (1 + τ)) dτ = t + t²/2 - (1 + t) ln (1 + t)`. -/
noncomputable def heatSlack (t : ℝ) : ℝ := t + t ^ 2 / 2 - (1 + t) * Real.log (1 + t)

/-- `κ₁(h) = sup_{t ≥ 0} (t h - ω(t))`. -/
noncomputable def coldPenalty (h : ℝ) : ℝ := ⨆ t : Set.Ici (0 : ℝ), ((t : ℝ) * h - heatSlack t)

/-- Kinetic energy of the electrons with canonical momentum `P`. -/
noncomputable def kineticAt (μ : Measure W) (ε : W → ℝ → ℝ) (m : Measure X) (A : X → ℝ) (ρ : ℝ × X × W → ℝ) (P : ℝ) : ℝ :=
  ∫ y, ε y.2 (P - A y.1) * ρ (P, y) ∂m.prod μ

/-- Entropy integral `S_P = ∫ ρ ln ρ` of the electrons with canonical momentum `P`. -/
noncomputable def entropyAt (μ : Measure W) (m : Measure X) (ρ : ℝ × X × W → ℝ) (P : ℝ) : ℝ :=
  ∫ y, ρ (P, y) * Real.log (ρ (P, y)) ∂m.prod μ

/-- A plasma state in a box at one time: nonnegative density, distribution `g` of the canonical momentum, finite energy and entropy. -/
structure IsBoxState (μ : Measure W) (ε : W → ℝ → ℝ) (g : Measure ℝ) (m : Measure X) (A : X → ℝ) (ρ : ℝ × X × W → ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ z, 0 ≤ ρ z
  mass : ∀ᵐ P ∂g, ∫ y, ρ (P, y) ∂m.prod μ = 1
  finite_energy : Integrable (fun z : ℝ × X × W => ε z.2.2 (z.1 - A z.2.1) * ρ z) (g.prod (m.prod μ))
  finite_entropy : Integrable (fun z : ℝ × X × W => ρ z * Real.log (ρ z)) (g.prod (m.prod μ))

/-- The budget `B` of a state in a box: free energy measured from the uniform state `exp (-b ε(w,P)) / Z(P)` with the same `g` and no fields. -/
noncomputable def boxBudget {X : Type*} [MeasurableSpace X] (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (m : Measure X) (Em0 : ℝ)
    (A : X → ℝ) (ρ : ℝ × X × W → ℝ) : ℝ :=
  Em0 + ∫ P, kineticAt μ ε m A ρ P ∂g + (∫ P, (entropyAt μ m ρ P + Real.log (partitionFn μ ε b P)) ∂g) / b

/-- `h_P = S_P + ln Z(P) + b U(P)`: how much colder than the reference state the electrons with canonical momentum `P` are.
`U` is the mean energy of the reference state at `P`. -/
noncomputable def coldness {X : Type*} [MeasurableSpace X] (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (U : ℝ → ℝ) (m : Measure X)
    (ρ : ℝ × X × W → ℝ) (P : ℝ) : ℝ :=
  entropyAt μ m ρ P + Real.log (partitionFn μ ε b P) + b * U P

/-- `M(P) = √(1 + P²)`, the energy (with rest energy) of an electron with `w = 0`. -/
noncomputable def relMass (P : ℝ) : ℝ := √(1 + P ^ 2)

/-- Mean energy of the undisturbed relativistic electrons with canonical momentum `P`, for two momentum components `w`: `U = M - 1 - M/(1 + b M) + 2/b`. -/
noncomputable def refEnergyRel (b P : ℝ) : ℝ := relMass P - 1 - relMass P / (1 + b * relMass P) + 2 / b
end

/-! ### The Vlasov-Maxwell equations -/

/-- Velocity components along the momenta `w`: the partial derivatives of `ε(w, p)` in `w`. -/
noncomputable def velW {d : ℕ} (ε : Mom d → ℝ → ℝ) (i : Fin d) (w : Mom d) (p : ℝ) : ℝ :=
  lineDeriv ℝ (fun w' => ε w' p) w (EuclideanSpace.single i 1)

/-- Velocity along the ignorable direction `z`: the derivative of `ε(w, p)` in `p`. -/
noncomputable def velZ {d : ℕ} (ε : Mom d → ℝ → ℝ) (w : Mom d) (p : ℝ) : ℝ := deriv (ε w) p

/-- Partial derivative in the momentum component `w i`. -/
noncomputable def dw {d : ℕ} (i : Fin d) (f : Mom d → ℝ) (w : Mom d) : ℝ := lineDeriv ℝ f w (EuclideanSpace.single i 1)

/-- The fields in one space dimension: the potential `A = A_z`, the electric field `Ex` along `x`, and for each transverse component `w (i+1)` the
electric field `Et i` along it and the magnetic field `Bt i` that turns `w 0` into it (for `n = 1`: `E_y` and `B_z`). Arguments: time, position.
The remaining components are `E_z = ∂ₜA` and `B_y = ∂ₓA`. -/
structure Fields1 (n : ℕ) where
  A : ℝ → ℝ → ℝ
  Ex : ℝ → ℝ → ℝ
  Et : Fin n → ℝ → ℝ → ℝ
  Bt : Fin n → ℝ → ℝ → ℝ

/-- Time derivative of a field on the time interval `I`, one-sided at an end of `I`. -/
noncomputable def dt (I : Set ℝ) {X : Type*} (f : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ := derivWithin (fun s => f s x) I t

/-- Space derivative of a field in one dimension. -/
noncomputable def dx (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (f t) x

/-- Continuously differentiable in time and space, on the time interval `I`. -/
def C1On (I : Set ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)

section
variable {n : ℕ} (Φ : Fields1 n) (I : Set ℝ)

/-- Electromagnetic energy per electron, `(λ²/2) ⟨|E|² + |B|²⟩`. -/
noncomputable def Fields1.energy (L lam t : ℝ) : ℝ :=
  lam ^ 2 / 2 * mean L fun x => dt I Φ.A t x ^ 2 + dx Φ.A t x ^ 2 + Φ.Ex t x ^ 2 + ∑ i, (Φ.Et i t x ^ 2 + Φ.Bt i t x ^ 2)
end

section
variable {n : ℕ} (Φ : Fields1 n) (I : Set ℝ)

/-- The force `-(E + v × B)` on an electron, component along `w j`, at canonical momentum `P`, that is at kinetic momentum `p = P - A(t,x)` along `z`. -/
noncomputable def Fields1.force (ε : Mom (n + 1) → ℝ → ℝ) (t P x : ℝ) (w : Mom (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.cons
    (-(Φ.Ex t x + ∑ i, velW ε (Fin.succ i) w (P - Φ.A t x) * Φ.Bt i t x - velZ ε w (P - Φ.A t x) * dx Φ.A t x))
    fun i => -(Φ.Et i t x - velW ε 0 w (P - Φ.A t x) * Φ.Bt i t x)
end

/-- `∫ g(dP) ∫ dw φ(w, P - A) ρ_P`: the density at one point `x` of a quantity `φ(w, p)` of the electrons. `φ = 1` gives the number density, a velocity
component gives the corresponding component of `∫ v f`. Here `X` is the space of positions. -/
noncomputable def moment {d : ℕ} {X : Type*} (g : Measure ℝ) (A : X → ℝ) (ρ : ℝ × X × Mom d → ℝ) (φ : Mom d → ℝ → ℝ) (x : X) : ℝ :=
  ∫ q : ℝ × Mom d, φ q.2 (q.1 - A x) * ρ (q.1, x, q.2) ∂g.prod volume

/-- The integral `moment` converges. -/
def MomentFinite {d : ℕ} {X : Type*} (g : Measure ℝ) (A : X → ℝ) (ρ : ℝ × X × Mom d → ℝ) (φ : Mom d → ℝ → ℝ) (x : X) : Prop :=
  Integrable (fun q : ℝ × Mom d => φ q.2 (q.1 - A x) * ρ (q.1, x, q.2)) (g.prod volume)

/-- **Classical solution of the Vlasov-Maxwell equations in one space dimension** on the time interval `I`, with period `L`.
`ρ t (P, x, w)` is the density, at time `t`, of the electrons with canonical momentum `P` along `z`; `g` is the distribution of `P`. -/
structure IsSolution1 {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (L lam : ℝ) (I : Set ℝ) (Φ : Fields1 n)
    (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) : Prop where
  /-- `I` is an interval of positive length that contains the initial time 0 -/
  zero_mem : (0 : ℝ) ∈ I
  interval : I.OrdConnected
  nontrivial : I.Nontrivial
  /-- the fields `A, E, B` are continuously differentiable -/
  smooth_A : C1On I Φ.A
  smooth_Ez : C1On I (dt I Φ.A)
  smooth_By : C1On I (dx Φ.A)
  smooth_Ex : C1On I Φ.Ex
  smooth_Et : ∀ i, C1On I (Φ.Et i)
  smooth_Bt : ∀ i, C1On I (Φ.Bt i)
  /-- period `L`; for `A` this says that there is no net magnetic flux across the ignorable direction -/
  periodic_A : ∀ t ∈ I, Function.Periodic (Φ.A t) L
  periodic_Ex : ∀ t ∈ I, Function.Periodic (Φ.Ex t) L
  periodic_Et : ∀ i, ∀ t ∈ I, Function.Periodic (Φ.Et i t) L
  periodic_Bt : ∀ i, ∀ t ∈ I, Function.Periodic (Φ.Bt i t) L
  periodic_ρ : ∀ᵐ P ∂g, ∀ t ∈ I, ∀ x w, ρ t (P, x + L, w) = ρ t (P, x, w)
  /-- the densities are measurable and nonnegative, and for almost every `P` they are continuously differentiable with total mass one -/
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ ρ t z
  smooth_ρ : ∀ᵐ P ∂g, C1On I fun t (y : ℝ × Mom (n + 1)) => ρ t (P, y)
  mass : ∀ᵐ P ∂g, ∀ t ∈ I, ∫ y, ρ t (P, y) ∂(boxMeasure L).prod volume = 1
  /-- the charge density and the current density are convergent integrals -/
  charge_finite : ∀ t ∈ I, ∀ x, MomentFinite g (Φ.A t) (ρ t) (fun _ _ => 1) x
  current_finite : ∀ t ∈ I, ∀ x, MomentFinite g (Φ.A t) (ρ t) (velZ ε) x ∧ ∀ j, MomentFinite g (Φ.A t) (ρ t) (velW ε j) x
  /-- Vlasov equation at fixed `P` -/
  vlasov : ∀ᵐ P ∂g, ∀ t ∈ I, ∀ x w,
    dt I (fun s (y : ℝ × Mom (n + 1)) => ρ s (P, y)) t (x, w) + velW ε 0 w (P - Φ.A t x) * deriv (fun y => ρ t (P, y, w)) x
      + ∑ j, Φ.force ε t P x w j * dw j (fun w' => ρ t (P, x, w')) w = 0
  /-- Faraday's law for the transverse fields; for `E_z = ∂ₜA`, `B_y = ∂ₓA` it holds by definition -/
  faraday : ∀ i, ∀ t ∈ I, ∀ x, dt I (Φ.Bt i) t x = -dx (Φ.Et i) t x
  /-- Ampère's law along `z`, along `x`, and along the transverse directions -/
  ampere_z : ∀ t ∈ I, ∀ x, lam ^ 2 * (dt I (dt I Φ.A) t x - dx (dx Φ.A) t x) = moment g (Φ.A t) (ρ t) (velZ ε) x
  ampere_x : ∀ t ∈ I, ∀ x, lam ^ 2 * dt I Φ.Ex t x = moment g (Φ.A t) (ρ t) (velW ε 0) x
  ampere_t : ∀ i, ∀ t ∈ I, ∀ x, lam ^ 2 * (dt I (Φ.Et i) t x + dx (Φ.Bt i) t x) = moment g (Φ.A t) (ρ t) (velW ε (Fin.succ i)) x
  /-- Gauss's law -/
  gauss : ∀ t ∈ I, ∀ x, lam ^ 2 * dx Φ.Ex t x = 1 - moment g (Φ.A t) (ρ t) (fun _ _ => 1) x
  /-- the initial state has finite kinetic energy and finite entropy -/
  finite_energy : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ε z.2.2 (z.1 - Φ.A 0 z.2.1) * ρ 0 z) (phaseMeasure volume g L)
  finite_entropy : Integrable (fun z => ρ 0 z * Real.log (ρ 0 z)) (phaseMeasure volume g L)

/-- The fields in two space dimensions: the potential `A = A_z`, the electric field `E1, E2` in the plane and the magnetic field `Bz` along `z`.
The remaining components are `E_z = ∂ₜA` and `(B₁, B₂) = (-∂₂A, ∂₁A)`. -/
structure Fields2 where
  A : ℝ → ℝ × ℝ → ℝ
  E1 : ℝ → ℝ × ℝ → ℝ
  E2 : ℝ → ℝ × ℝ → ℝ
  Bz : ℝ → ℝ × ℝ → ℝ

/-- Derivative along `x₁`. -/
noncomputable def d1 (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun r => f t (r, x.2)) x.1

/-- Derivative along `x₂`. -/
noncomputable def d2 (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun r => f t (x.1, r)) x.2

/-- Period `L₁` in `x₁` and `L₂` in `x₂`. -/
def Periodic2 (L₁ L₂ : ℝ) (f : ℝ × ℝ → ℝ) : Prop := (∀ x₁ x₂, f (x₁ + L₁, x₂) = f (x₁, x₂)) ∧ ∀ x₁ x₂, f (x₁, x₂ + L₂) = f (x₁, x₂)

section
variable (Φ : Fields2) (I : Set ℝ)

/-- Electromagnetic energy per electron, `(λ²/2) ⟨|E|² + |B|²⟩`. -/
noncomputable def Fields2.energy (L₁ L₂ lam t : ℝ) : ℝ :=
  lam ^ 2 / 2 * ∫ x, (dt I Φ.A t x ^ 2 + (d1 Φ.A t x ^ 2 + d2 Φ.A t x ^ 2) + (Φ.E1 t x ^ 2 + Φ.E2 t x ^ 2) + Φ.Bz t x ^ 2) ∂rectMeasure L₁ L₂
end

section
variable (Φ : Fields2) (I : Set ℝ)

/-- The force `-(E + v × B)` in the plane on an electron with canonical momentum `P`. -/
noncomputable def Fields2.force (ε : Mom 2 → ℝ → ℝ) (t P : ℝ) (x : ℝ × ℝ) (w : Mom 2) : Fin 2 → ℝ :=
  ![-(Φ.E1 t x + velW ε 1 w (P - Φ.A t x) * Φ.Bz t x - velZ ε w (P - Φ.A t x) * d1 Φ.A t x),
    -(Φ.E2 t x - velW ε 0 w (P - Φ.A t x) * Φ.Bz t x - velZ ε w (P - Φ.A t x) * d2 Φ.A t x)]
end

/-- **Classical solution of the Vlasov-Maxwell equations in two space dimensions** on the time interval `I`, in a rectangle with periods `L₁, L₂`.
`ρ t (P, x, w)` is the density, at time `t`, of the electrons with canonical momentum `P` along `z`; `g` is the distribution of `P`. -/
structure IsSolution2 (ε : Mom 2 → ℝ → ℝ) (g : Measure ℝ) (L₁ L₂ lam : ℝ) (I : Set ℝ) (Φ : Fields2)
    (ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ I
  interval : I.OrdConnected
  nontrivial : I.Nontrivial
  /-- the fields `A, E, B` are continuously differentiable -/
  smooth_A : C1On I Φ.A
  smooth_Ez : C1On I (dt I Φ.A)
  smooth_A1 : C1On I (d1 Φ.A)
  smooth_A2 : C1On I (d2 Φ.A)
  smooth_E1 : C1On I Φ.E1
  smooth_E2 : C1On I Φ.E2
  smooth_Bz : C1On I Φ.Bz
  /-- periods `L₁, L₂`; for `A` this says that there is no net magnetic flux in the plane of the box -/
  periodic_A : ∀ t ∈ I, Periodic2 L₁ L₂ (Φ.A t)
  periodic_E1 : ∀ t ∈ I, Periodic2 L₁ L₂ (Φ.E1 t)
  periodic_E2 : ∀ t ∈ I, Periodic2 L₁ L₂ (Φ.E2 t)
  periodic_Bz : ∀ t ∈ I, Periodic2 L₁ L₂ (Φ.Bz t)
  periodic_ρ : ∀ᵐ P ∂g, ∀ t ∈ I, ∀ w, Periodic2 L₁ L₂ fun x => ρ t (P, x, w)
  /-- the densities are measurable and nonnegative, and for almost every `P` they are continuously differentiable with total mass one -/
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ ρ t z
  smooth_ρ : ∀ᵐ P ∂g, C1On I fun t (y : (ℝ × ℝ) × Mom 2) => ρ t (P, y)
  mass : ∀ᵐ P ∂g, ∀ t ∈ I, ∫ y, ρ t (P, y) ∂(rectMeasure L₁ L₂).prod volume = 1
  /-- the charge density and the current density are convergent integrals -/
  charge_finite : ∀ t ∈ I, ∀ x, MomentFinite g (Φ.A t) (ρ t) (fun _ _ => 1) x
  current_finite : ∀ t ∈ I, ∀ x, MomentFinite g (Φ.A t) (ρ t) (velZ ε) x ∧ ∀ j, MomentFinite g (Φ.A t) (ρ t) (velW ε j) x
  /-- Vlasov equation at fixed `P` -/
  vlasov : ∀ᵐ P ∂g, ∀ t ∈ I, ∀ (x : ℝ × ℝ) (w : Mom 2),
    dt I (fun s (y : (ℝ × ℝ) × Mom 2) => ρ s (P, y)) t (x, w)
      + velW ε 0 w (P - Φ.A t x) * d1 (fun s y => ρ s (P, y, w)) t x + velW ε 1 w (P - Φ.A t x) * d2 (fun s y => ρ s (P, y, w)) t x
      + ∑ j, Φ.force ε t P x w j * dw j (fun w' => ρ t (P, x, w')) w = 0
  /-- Faraday's law for `Bz`; for `E_z = ∂ₜA` and `(B₁, B₂)` it holds by definition -/
  faraday : ∀ t ∈ I, ∀ x, dt I Φ.Bz t x = -(d1 Φ.E2 t x - d2 Φ.E1 t x)
  /-- Ampère's law along `z`, `x₁` and `x₂` -/
  ampere_z : ∀ t ∈ I, ∀ x, lam ^ 2 * (dt I (dt I Φ.A) t x - (d1 (d1 Φ.A) t x + d2 (d2 Φ.A) t x)) = moment g (Φ.A t) (ρ t) (velZ ε) x
  ampere_1 : ∀ t ∈ I, ∀ x, lam ^ 2 * (dt I Φ.E1 t x - d2 Φ.Bz t x) = moment g (Φ.A t) (ρ t) (velW ε 0) x
  ampere_2 : ∀ t ∈ I, ∀ x, lam ^ 2 * (dt I Φ.E2 t x + d1 Φ.Bz t x) = moment g (Φ.A t) (ρ t) (velW ε 1) x
  /-- Gauss's law -/
  gauss : ∀ t ∈ I, ∀ x, lam ^ 2 * (d1 Φ.E1 t x + d2 Φ.E2 t x) = 1 - moment g (Φ.A t) (ρ t) (fun _ _ => 1) x
  /-- the initial state has finite kinetic energy and finite entropy -/
  finite_energy : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ε z.2.2 (z.1 - Φ.A 0 z.2.1) * ρ 0 z) (g.prod ((rectMeasure L₁ L₂).prod volume))
  finite_entropy : Integrable (fun z => ρ 0 z * Real.log (ρ 0 z)) (g.prod ((rectMeasure L₁ L₂).prod volume))

/-- A neutral state without electric field in one dimension, with the smoothness that is asked of an initial state of a classical solution. -/
structure IsNeutralState1 {d : ℕ} (ε : Mom d → ℝ → ℝ) (g : Measure ℝ) (L : ℝ) (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom d → ℝ) : Prop where
  smooth_A : ContDiff ℝ 2 A
  periodic_A : Function.Periodic A L
  state : IsState volume ε g L A ρ
  smooth_ρ : ∀ᵐ P ∂g, ContDiff ℝ 1 fun y : ℝ × Mom d => ρ (P, y)
  periodic_ρ : ∀ᵐ P ∂g, ∀ x w, ρ (P, x + L, w) = ρ (P, x, w)
  charge_finite : ∀ x, MomentFinite g A ρ (fun _ _ => 1) x
  neutral : ∀ x, moment g A ρ (fun _ _ => 1) x = 1

/-- The same in two dimensions. -/
structure IsNeutralState2 (ε : Mom 2 → ℝ → ℝ) (g : Measure ℝ) (L₁ L₂ : ℝ) (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ) : Prop where
  smooth_A : ContDiff ℝ 2 A
  periodic_A : Periodic2 L₁ L₂ A
  state : IsBoxState volume ε g (rectMeasure L₁ L₂) A ρ
  smooth_ρ : ∀ᵐ P ∂g, ContDiff ℝ 1 fun y : (ℝ × ℝ) × Mom 2 => ρ (P, y)
  periodic_ρ : ∀ᵐ P ∂g, ∀ w, Periodic2 L₁ L₂ fun x => ρ (P, x, w)
  charge_finite : ∀ x, MomentFinite g A ρ (fun _ _ => 1) x
  neutral : ∀ x, moment g A ρ (fun _ _ => 1) x = 1

/-- Magnetic energy of the potential `A` in one dimension. -/
noncomputable def magneticEnergy1 (L lam : ℝ) (A : ℝ → ℝ) : ℝ := lam ^ 2 / 2 * mean L fun x => deriv A x ^ 2

/-- Magnetic energy of the potential `A` in a rectangle. -/
noncomputable def magneticEnergy2 (L₁ L₂ lam : ℝ) (A : ℝ × ℝ → ℝ) : ℝ :=
  lam ^ 2 / 2 * ∫ x, (deriv (fun r => A (r, x.2)) x.1 ^ 2 + deriv (fun r => A (x.1, r)) x.2 ^ 2) ∂rectMeasure L₁ L₂

/-! ### The linearized equations -/

/-- The uniform state `f₀`, as a measure on the pairs `(P, w)`: canonical momentum distributed by `g`, and density `exp (-b ε(w,P)) / Z(P)` in `w`. -/
noncomputable def uniformState {d : ℕ} (ε : Mom d → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) : Measure (ℝ × Mom d) :=
  (g.prod volume).withDensity fun q => ENNReal.ofReal (Real.exp (-b * ε q.2 q.1) / partitionFn volume ε b q.1)

/-- **A mode of the equations linearized about the uniform state,** proportional to `e^{σ t + i k x}`, in one space dimension.
The perturbed density is `f₀ (1 + y)` with `y` square integrable with respect to `f₀`. The amplitudes of the fields are `a` for the potential `A`, `ex` for `E_x`,
`et i` and `bt i` for the transverse electric and magnetic fields. The equations are the linear parts of those in `IsSolution1`:
the coefficient `k² a` comes from `-∂ₓ²A`, and `-a ∫ ∂_p v_z f₀` from the change of `v_z(w, P - A)` at fixed `P`. -/
structure IsMode {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (lam k : ℝ) (σ : ℂ) (y : ℝ × Mom (n + 1) → ℂ) (a ex : ℂ) (et bt : Fin n → ℂ) :
    Prop where
  square_integrable : MemLp y 2 (uniformState ε b g)
  /-- the integrals in Maxwell's equations converge -/
  finite_charge : Integrable y (uniformState ε b g)
  finite_currents : Integrable (fun q => velZ ε q.2 q.1 * y q) (uniformState ε b g) ∧ ∀ j, Integrable (fun q => velW ε j q.2 q.1 * y q) (uniformState ε b g)
  finite_shift : Integrable (fun q => deriv (velZ ε q.2) q.1) (uniformState ε b g)
  vlasov : ∀ᵐ q ∂uniformState ε b g, (σ + Complex.I * k * velW ε 0 q.2 q.1) * y q
    = -b * velW ε 0 q.2 q.1 * ex + Complex.I * k * b * velW ε 0 q.2 q.1 * velZ ε q.2 q.1 * a - b * ∑ i, velW ε (Fin.succ i) q.2 q.1 * et i
  faraday : ∀ i, σ * bt i = -Complex.I * k * et i
  ampere_z : lam ^ 2 * (σ ^ 2 + k ^ 2) * a
    = ∫ q, velZ ε q.2 q.1 * y q ∂uniformState ε b g - a * ∫ q, ((deriv (velZ ε q.2) q.1 : ℝ) : ℂ) ∂uniformState ε b g
  ampere_x : lam ^ 2 * σ * ex = ∫ q, velW ε 0 q.2 q.1 * y q ∂uniformState ε b g
  ampere_t : ∀ i, lam ^ 2 * (σ * et i + Complex.I * k * bt i) = ∫ q, velW ε (Fin.succ i) q.2 q.1 * y q ∂uniformState ε b g
  gauss : lam ^ 2 * (Complex.I * k * ex) = -∫ q, y q ∂uniformState ε b g

/-- The mode is not zero. -/
def ModeNonzero {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (y : ℝ × Mom (n + 1) → ℂ) (a ex : ℂ) (et bt : Fin n → ℂ) : Prop :=
  ¬ (y =ᵐ[uniformState ε b g] 0 ∧ a = 0 ∧ ex = 0 ∧ et = 0 ∧ bt = 0)

/-- There is a nonzero mode with wavenumber `k` and rate `σ`. It grows if the real part of `σ` is positive. -/
def HasMode (n : ℕ) (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (lam k : ℝ) (σ : ℂ) : Prop :=
  ∃ (y : ℝ × Mom (n + 1) → ℂ) (a ex : ℂ) (et bt : Fin n → ℂ), IsMode ε b g lam k σ y a ex et bt ∧ ModeNonzero ε b g y a ex et bt

/-- **A mode in two space dimensions,** proportional to `e^{σ t + i (k₁ x₁ + k₂ x₂)}`: the linear parts of the equations in `IsSolution2`.
The amplitudes of the fields are `a` for the potential `A`, `e₁, e₂` for the electric field in the plane, and `bz` for `B_z`. -/
structure IsMode2 (ε : Mom 2 → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (lam k₁ k₂ : ℝ) (σ : ℂ) (y : ℝ × Mom 2 → ℂ) (a e₁ e₂ bz : ℂ) : Prop where
  square_integrable : MemLp y 2 (uniformState ε b g)
  finite_charge : Integrable y (uniformState ε b g)
  finite_currents : Integrable (fun q => velZ ε q.2 q.1 * y q) (uniformState ε b g) ∧ ∀ j, Integrable (fun q => velW ε j q.2 q.1 * y q) (uniformState ε b g)
  finite_shift : Integrable (fun q => deriv (velZ ε q.2) q.1) (uniformState ε b g)
  vlasov : ∀ᵐ q ∂uniformState ε b g, (σ + Complex.I * (k₁ * velW ε 0 q.2 q.1 + k₂ * velW ε 1 q.2 q.1)) * y q
    = -b * (velW ε 0 q.2 q.1 * e₁ + velW ε 1 q.2 q.1 * e₂) + Complex.I * b * (k₁ * velW ε 0 q.2 q.1 + k₂ * velW ε 1 q.2 q.1) * velZ ε q.2 q.1 * a
  faraday : σ * bz = -Complex.I * (k₁ * e₂ - k₂ * e₁)
  ampere_z : lam ^ 2 * (σ ^ 2 + (k₁ ^ 2 + k₂ ^ 2)) * a
    = ∫ q, velZ ε q.2 q.1 * y q ∂uniformState ε b g - a * ∫ q, ((deriv (velZ ε q.2) q.1 : ℝ) : ℂ) ∂uniformState ε b g
  ampere_1 : lam ^ 2 * (σ * e₁ - Complex.I * k₂ * bz) = ∫ q, velW ε 0 q.2 q.1 * y q ∂uniformState ε b g
  ampere_2 : lam ^ 2 * (σ * e₂ + Complex.I * k₁ * bz) = ∫ q, velW ε 1 q.2 q.1 * y q ∂uniformState ε b g
  gauss : lam ^ 2 * (Complex.I * (k₁ * e₁ + k₂ * e₂)) = -∫ q, y q ∂uniformState ε b g

/-- There is a nonzero mode with the wave vector `(k₁, k₂)` and rate `σ`. -/
def HasMode2 (ε : Mom 2 → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (lam k₁ k₂ : ℝ) (σ : ℂ) : Prop :=
  ∃ (y : ℝ × Mom 2 → ℂ) (a e₁ e₂ bz : ℂ), IsMode2 ε b g lam k₁ k₂ σ y a e₁ e₂ bz ∧ ¬ (y =ᵐ[uniformState ε b g] 0 ∧ a = 0 ∧ e₁ = 0 ∧ e₂ = 0 ∧ bz = 0)

/-! ### Starts for the optimality of the bound -/

/-- Reflection of the momentum component `w j`. -/
noncomputable def flipW {d : ℕ} (j : Fin d) (w : Mom d) : Mom d := WithLp.toLp 2 (Function.update (fun i => w i) j (-w j))

/-- The initial data of a plasma without magnetic field in one dimension: the density `ρ₀ (P, x, w)`, the field `E_z = ∂ₜA` and the field `E_x`. -/
structure Start1 (n : ℕ) where
  ρ₀ : ℝ × ℝ × Mom (n + 1) → ℝ
  ez : ℝ → ℝ
  ex : ℝ → ℝ

/-- **Admissible start** with `A = 0`: smooth, periodic, with the given `g`, finite energy and entropy, finite charge and current at every point, Gauss's law, and symmetric under
`(x, w₀) → (-x, -w₀)` and under the reflection of every transverse momentum component. There is no transverse field. -/
structure Start1.Admissible {n : ℕ} (s : Start1 n) (ε : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (L lam : ℝ) : Prop where
  smooth_ρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s.ρ₀
  smooth_ez : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s.ez
  smooth_ex : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s.ex
  periodic_ρ : ∀ P x w, s.ρ₀ (P, x + L, w) = s.ρ₀ (P, x, w)
  periodic_ez : Function.Periodic s.ez L
  periodic_ex : Function.Periodic s.ex L
  state : IsState volume ε g L (fun _ => 0) s.ρ₀
  charge_finite : ∀ x, MomentFinite g (fun _ => 0) s.ρ₀ (fun _ _ => 1) x
  current_finite : ∀ x, MomentFinite g (fun _ => 0) s.ρ₀ (velZ ε) x ∧ ∀ j, MomentFinite g (fun _ => 0) s.ρ₀ (velW ε j) x
  gauss : ∀ x, lam ^ 2 * deriv s.ex x = 1 - moment g (fun _ => 0) s.ρ₀ (fun _ _ => 1) x
  even_ρ : ∀ P x w, s.ρ₀ (P, -x, flipW 0 w) = s.ρ₀ (P, x, w)
  even_ρ_transverse : ∀ (i : Fin n) P x w, s.ρ₀ (P, x, flipW (Fin.succ i) w) = s.ρ₀ (P, x, w)
  even_ez : ∀ x, s.ez (-x) = s.ez x
  odd_ex : ∀ x, s.ex (-x) = -s.ex x

/-- Field energy at the start. -/
noncomputable def Start1.fieldEnergy {n : ℕ} (s : Start1 n) (L lam : ℝ) : ℝ := lam ^ 2 / 2 * mean L fun x => s.ez x ^ 2 + s.ex x ^ 2

/-- Budget of the start. -/
noncomputable def Start1.budget {n : ℕ} (s : Start1 n) (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L lam : ℝ) : ℝ :=
  WeibelThreshold.budget volume ε b g L (s.fieldEnergy L lam) (fun _ => 0) s.ρ₀

/-- The fields and densities `(Φ, ρ)` start from `s`, keep its symmetries and have no transverse fields; for the densities this is asked for almost every `P`.
That they solve the equations is a separate condition, `IsSolution1`. -/
structure Start1.Continues {n : ℕ} (s : Start1 n) (g : Measure ℝ) (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) : Prop where
  start_ρ : ∀ᵐ P ∂g, ∀ x w, ρ 0 (P, x, w) = s.ρ₀ (P, x, w)
  start_A : ∀ x, Φ.A 0 x = 0
  start_ez : ∀ x, dt I Φ.A 0 x = s.ez x
  start_ex : ∀ x, Φ.Ex 0 x = s.ex x
  even_ρ : ∀ᵐ P ∂g, ∀ t ∈ I, ∀ x w, ρ t (P, -x, flipW 0 w) = ρ t (P, x, w)
  even_ρ_transverse : ∀ (i : Fin n), ∀ᵐ P ∂g, ∀ t ∈ I, ∀ x w, ρ t (P, x, flipW (Fin.succ i) w) = ρ t (P, x, w)
  even_A : ∀ t ∈ I, ∀ x, Φ.A t (-x) = Φ.A t x
  odd_Ex : ∀ t ∈ I, ∀ x, Φ.Ex t (-x) = -Φ.Ex t x
  no_Et : ∀ i, ∀ t ∈ I, ∀ x, Φ.Et i t x = 0
  no_Bt : ∀ i, ∀ t ∈ I, ∀ x, Φ.Bt i t x = 0

/-- The density `ρ⁰_P e^y / ⟨∫ ρ⁰_P e^y dw⟩` at each canonical momentum, with the uniform density `ρ⁰_P ∝ exp (-b ε(w, P))`. -/
noncomputable def perturbedDensity {d : ℕ} (ε : Mom d → ℝ → ℝ) (b L : ℝ) (y : ℝ × ℝ × Mom d → ℝ) (z : ℝ × ℝ × Mom d) : ℝ :=
  Real.exp (-b * ε z.2.2 z.1 + y z) / ∫ q : ℝ × Mom d, Real.exp (-b * ε q.2 z.1 + y (z.1, q)) ∂(boxMeasure L).prod volume

/-- The start with this density, with `E_z = ez`, and with `E_x` from Gauss's law. -/
noncomputable def startOf {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L lam : ℝ) (y : ℝ × ℝ × Mom (n + 1) → ℝ) (ez : ℝ → ℝ) : Start1 n where
  ρ₀ := perturbedDensity ε b L y
  ez := ez
  ex x := 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - moment g (fun _ => 0) (perturbedDensity ε b L y) (fun _ _ => 1) r)

/-- Smooth perturbations with compact support in `(P, w)`, periodic, and with the symmetries of `Start1.Admissible`. -/
structure IsPerturbation {n : ℕ} (L : ℝ) (y : ℝ × ℝ × Mom (n + 1) → ℝ) (ez : ℝ → ℝ) : Prop where
  smooth_y : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y
  smooth_ez : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ez
  compact : ∃ R : ℝ, ∀ P x w, R < |P| ∨ R < ‖w‖ → y (P, x, w) = 0
  periodic_y : ∀ P x w, y (P, x + L, w) = y (P, x, w)
  periodic_ez : Function.Periodic ez L
  even_y : ∀ P x w, y (P, -x, flipW 0 w) = y (P, x, w)
  even_y_transverse : ∀ (i : Fin n) P x w, y (P, x, flipW (Fin.succ i) w) = y (P, x, w)
  even_ez : ∀ x, ez (-x) = ez x

/-! ### Special distributions and starts -/

/-- `κ_*(s) = sup_{n ≥ 1} (s n - 1) / n²`, over the integers `n = j + 1`. For `s > 0` it is a maximum. -/
noncomputable def kappaStar (s : ℝ) : ℝ := ⨆ j : ℕ, (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2

/-- `κ(h) = sup_{D ≥ 0} [D + D²/2 - e^{-h} (e^D - 1)]`. -/
noncomputable def kappaNR (h : ℝ) : ℝ := ⨆ D : Set.Ici (0 : ℝ), ((D : ℝ) + (D : ℝ) ^ 2 / 2 - Real.exp (-h) * (Real.exp D - 1))

/-- Two beams that are cold along `z`, with velocities `-u₁` and `u₂` and mean momentum zero. -/
noncomputable def twoColdBeams (u₁ u₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (u₂ / (u₁ + u₂)) • Measure.dirac (-u₁) + ENNReal.ofReal (u₁ / (u₁ + u₂)) • Measure.dirac u₂

/-- Distribution of the canonical momentum of nonrelativistic beams with drift velocities distributed by `ν` and internal temperature `Tpar` along `z`:
the law of `u + ξ`, with `u` distributed by `ν` and an independent Gaussian `ξ` of mean zero and variance `Tpar`. `Tpar = 0` means cold beams. -/
noncomputable def coldMomentum (Tpar : ℝ≥0) (ν : Measure ℝ) : Measure ℝ := (ν.prod (gaussianReal 0 Tpar)).map fun z => z.1 + z.2

/-- `h_P = S_P(0) + ln (2πe/b)`. -/
noncomputable def coldnessNR (b : ℝ) (m : Measure (ℝ × ℝ)) (ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ) (P : ℝ) : ℝ :=
  entropyAt volume m ρ₀ P + Real.log (2 * π * Real.exp 1 / b)

/-- The numerator `𝒩 = EM(0) + K(0) - ½ E[P²] - (1/b) E[e^{-h_P}] + (1/b) E[κ(h_P)]`. -/
noncomputable def numeratorNR (b : ℝ) (g : Measure ℝ) (m : Measure (ℝ × ℝ)) (Em0 : ℝ) (A₀ : ℝ × ℝ → ℝ) (ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ) : ℝ :=
  Em0 + ∫ P, kineticAt volume energyNR m A₀ ρ₀ P ∂g - 1 / 2 * ∫ P, P ^ 2 ∂g - 1 / b * ∫ P, Real.exp (-coldnessNR b m ρ₀ P) ∂g
    + 1 / b * ∫ P, kappaNR (coldnessNR b m ρ₀ P) ∂g

/-- The uniform beams `f₀(w, p) = ∫ ν(du) exp (-b ε(w,p) + b u p) / N(u)`. -/
noncomputable def uniformBeams {d : ℕ} (ε : Mom d → ℝ → ℝ) (b : ℝ) (ν : Measure ℝ) (w : Mom d) (p : ℝ) : ℝ :=
  ∫ u, Real.exp (-b * ε w p + b * u * p) / beamNorm (volume : Measure (Mom d)) ε b u ∂ν

/-- Density in `P` when the kinetic momentum has the distribution of the uniform beams and the start has the potential `A₀`: `⟨f₁(P - A₀(x))⟩`,
with `f₁(p) = ∫ f₀(w,p) dw`. The measure `m` is the normalized measure of the box. -/
noncomputable def seedDensity (d : ℕ) {X : Type*} [MeasurableSpace X] (ε : Mom d → ℝ → ℝ) (b : ℝ) (ν : Measure ℝ) (m : Measure X) (A₀ : X → ℝ) (P : ℝ) : ℝ :=
  ∫ x, ∫ u, beamDensity (volume : Measure (Mom d)) ε b u (P - A₀ x) ∂ν ∂m

/-- Distribution of the canonical momentum for the same start. -/
noncomputable def seedMomentum (d : ℕ) {X : Type*} [MeasurableSpace X] (ε : Mom d → ℝ → ℝ) (b : ℝ) (ν : Measure ℝ) (m : Measure X) (A₀ : X → ℝ) : Measure ℝ :=
  volume.withDensity fun P => ENNReal.ofReal (seedDensity d ε b ν m A₀ P)

/-! ### The torus -/

/-- A probability density with finite entropy. -/
structure IsDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → ℝ) : Prop where
  measurable : Measurable q
  nonneg : ∀ x, 0 ≤ q x
  mass : ∫ x, q x ∂μ = 1
  finite_entropy : Integrable (fun x => q x * Real.log (q x)) μ

/-- Entropy relative to `μ`: `D(q) = ∫ q ln q`. -/
noncomputable def entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → ℝ) : ℝ := ∫ x, q x * Real.log (q x) ∂μ

/-- The circle `ℝ/ℤ` with its probability measure. `fourier n` is `exp (2 π i n x)`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- Normalized measure on the circle. -/
noncomputable abbrev circM : Measure Circ := AddCircle.haarAddCircle

/-- Normalized measure on the torus. -/
noncomputable abbrev torM : Measure (Circ × Circ) := circM.prod circM

/-- Fourier coefficient on the torus. -/
noncomputable def coeff2 (p : Circ × Circ → ℝ) (m n : ℤ) : ℂ :=
  ∫ z, (fourier (-m) z.1 : ℂ) * ((fourier (-n) z.2 : ℂ) * (p z : ℂ)) ∂torM

/-- The left side `½ ∑_{k ≠ 0} |p̂_k|² / |k|²`. (The term `k = 0` is `0` because Lean sets `x / 0 = 0`.) -/
noncomputable def torusEnergy (p : Circ × Circ → ℝ) : ℝ := 1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
end WeibelThreshold

/-! ## The theorems -/

namespace WeibelThreshold.Paper

/-! ### Conservation laws (Section 2) -/

section Laws
variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ}

/-- **Energy law, one dimension.** Field energy plus kinetic energy is constant, for both kinetic energies. -/
theorem energy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (phaseMeasure volume g L) ∧
      Φ.energy I L lam t + kineticEnergy volume ε g L (Φ.A t) (ρ t) = Φ.energy I L lam 0 + kineticEnergy volume ε g L (Φ.A 0) (ρ 0) := by
  sorry

/-- **Entropy law, one dimension.** At almost every canonical momentum `P` the entropy integral `S_P` converges at all times and is constant. -/
theorem entropy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (phaseMeasure volume g L)) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((boxMeasure L).prod volume) ∧
        entropyAt volume (boxMeasure L) (ρ t) P = entropyAt volume (boxMeasure L) (ρ 0) P := by
  sorry

/-- **Energy law, two dimensions.** -/
theorem energy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (g.prod ((rectMeasure L₁ L₂).prod volume)) ∧
      Φ.energy I L₁ L₂ lam t + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P ∂g
        = Φ.energy I L₁ L₂ lam 0 + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A 0) (ρ 0) P ∂g := by
  sorry

/-- **Entropy law, two dimensions.** -/
theorem entropy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (g.prod ((rectMeasure L₁ L₂).prod volume))) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((rectMeasure L₁ L₂).prod volume) ∧
        entropyAt volume (rectMeasure L₁ L₂) (ρ t) P = entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P := by
  sorry
end Laws

/-! ### Theorem 2: exact threshold in one dimension -/

section OneDimension
variable {n : ℕ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- **Theorem 2(a), nonrelativistic beams.** -/
theorem threshold_1_nonrelativistic (hb : 0 < b) (hL : 0 < L) (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyNR (beamMomentum (volume : Measure (Mom (n + 1))) energyNR b ν) L lam I Φ ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b (beamMomentum (volume : Measure (Mom (n + 1))) energyNR b ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  sorry

/-- **Theorem 2(a), relativistic beams.** -/
theorem threshold_1_relativistic (hb : 0 < b) (hL : 0 < L) (hν : ∀ᵐ u ∂ν, |u| < 1) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyRel (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L lam I Φ ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  sorry
end OneDimension

/-! ### Proposition 3: the linear threshold, for nonrelativistic electrons also for every momentum distribution of mean zero and finite second moment -/

section Linear
variable (n : ℕ) {b lam : ℝ}

/-- **Linear threshold, nonrelativistic electrons with any distribution `g` of the canonical momentum** of mean zero and finite second moment.
For the beams of Theorem 2, `b E[P²] - 1 = b ⟨u²⟩`. For cold beams and for Theorem 19 it is `s - 1`. -/
theorem linear_threshold_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyNR b g lam k σ) ↔ (k * lam) ^ 2 < b * ∫ P, P ^ 2 ∂g - 1 := by
  sorry

/-- At and above the threshold for the smallest wavenumber `k₁` of the box no mode grows, for real or complex `σ`. -/
theorem linear_stable_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ P, P ^ 2 ∂g - 1 ≤ (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ} (hσ : 0 < σ.re) :
    ¬ HasMode n energyNR b g lam (j * k₁) σ := by
  sorry

/-- For the nonrelativistic beams of Theorem 2 the last two theorems apply, and their threshold is `b ⟨u²⟩`. -/
theorem beams_mean_square {d : ℕ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧ Integrable (fun P => P ^ 2) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧
      ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 ∧
      b * ∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν - 1 = b * ∫ u, u ^ 2 ∂ν := by
  sorry

/-- **Proposition 3, relativistic beams.** -/
theorem linear_threshold_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam k σ) ↔ (k * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν := by
  sorry

theorem linear_stable_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ u, u ^ 2 ∂ν < (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ}
    (hσ : 0 < σ.re) : ¬ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam (j * k₁) σ := by
  sorry
end Linear

/-- **The linear threshold in a rectangle,** for the beams of Theorems 10 and 24, and for those of Theorem 14 with `|u| ≤ 1 - δ₀`. The wave vectors of the box are `(2π m₁ / L₁, 2π m₂ / L₂)` with integers `m₁, m₂`.
A mode with real rate `σ > 0` exists if and only if `(k₁ λ)² < b ⟨u²⟩`, with `k₁ = 2π/ℓ` for the longest side `ℓ`. If `(k₁ λ)² ≥ b ⟨u²⟩`, then no mode grows, for real or complex `σ`. -/
theorem linear_threshold_2 {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ ℓ lam : ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂) (hlam : 0 < lam) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    ((∃ (m₁ m₂ : ℤ) (σ : ℝ), 0 < σ ∧ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) ↔ (2 * π / ℓ * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν) ∧
      (b * ∫ u, u ^ 2 ∂ν ≤ (2 * π / ℓ * lam) ^ 2 → ∀ (m₁ m₂ : ℤ) (σ : ℂ), 0 < σ.re →
        ¬ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) := by
  sorry

/-- **Theorem 2(b), magnetic seed.** The electrons start with the kinetic momentum distribution of the uniform beams, `g(P) ρ_P(x,w) = f₀(w, P - A₀(x))`. -/
theorem threshold_1_seed {n : ℕ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hb : 0 < b) (hL : 0 < L) (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyNR (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) L lam I Φ ρ)
    (hstart : ∀ᵐ P ∂seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0), ∀ x w,
      ρ 0 (P, x, w) = uniformBeams energyNR b ν w (P - Φ.A 0 x) / seedDensity (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0) P)
    (hA0 : mean L (Φ.A 0) = 0)
    (hthr : b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ Φ.energy I L lam 0 / (1 - b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) / (2 * π / L * lam) ^ 2) := by
  sorry

/-! ### Theorem 4: the bound is optimal -/

section Optimal
variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Theorem 4, first part.** Take beams with `⟨u⟩ = 0`, nonrelativistic with finite `⟨u²⟩`, or relativistic with `|u| ≤ 1 - δ₀` for some `δ₀ > 0`, and let `(k λ)² > b ⟨u²⟩`.
For every `δ > 0` there is a time `t₁`, and there are admissible starts without magnetic field of budget as small as we like, such that
every classical solution that starts from them, keeps the symmetries and exists up to `t₁` has `EM(t₁) ≥ (1 - δ) B / (1 - b ⟨u²⟩ / (k λ)²)`. -/
theorem bound_optimal (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ η : ℝ, 0 < η → ∃ s : Start1 n,
      (∃ y ez, IsPerturbation L y ez ∧ s = startOf ε b (beamMomentum volume ε b ν) L lam y ez) ∧ s.Admissible ε (beamMomentum volume ε b ν) L lam ∧
      0 < s.budget ε b (beamMomentum volume ε b ν) L lam ∧ s.budget ε b (beamMomentum volume ε b ν) L lam < η ∧
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε (beamMomentum volume ε b ν) L lam I Φ ρ →
        s.Continues (beamMomentum volume ε b ν) I Φ ρ →
        (1 - δ) * (s.budget ε b (beamMomentum volume ε b ν) L lam / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2)) ≤ Φ.energy I L lam t₁ := by
  sorry

/-- **Theorem 4, second part.** Let in addition the drift distribution have a finite exponential moment. Then `t₁` and the starts can be chosen such that the first part holds for them
and a solution that keeps the symmetries exists from them up to `t₁`. So the bound is reached, up to the factor `1 - δ`. -/
theorem bound_optimal_exists (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun u => Real.exp (c * |u|)) ν)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ η : ℝ, 0 < η → ∃ s : Start1 n,
      (∃ y ez, IsPerturbation L y ez ∧ s = startOf ε b (beamMomentum volume ε b ν) L lam y ez) ∧ s.Admissible ε (beamMomentum volume ε b ν) L lam ∧
      0 < s.budget ε b (beamMomentum volume ε b ν) L lam ∧ s.budget ε b (beamMomentum volume ε b ν) L lam < η ∧
      (∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε (beamMomentum volume ε b ν) L lam I Φ ρ →
        s.Continues (beamMomentum volume ε b ν) I Φ ρ →
        (1 - δ) * (s.budget ε b (beamMomentum volume ε b ν) L lam / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2)) ≤ Φ.energy I L lam t₁) ∧
      ∃ (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), IsSolution1 ε (beamMomentum volume ε b ν) L lam (Icc 0 t₁) Φ ρ ∧
        s.Continues (beamMomentum volume ε b ν) (Icc 0 t₁) Φ ρ := by
  sorry
end Optimal

/-! ### Theorem 6: a bound at every wavelength -/

section EveryWavelength
variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {b lam : ℝ}

/-- **Theorem 6(a), one dimension.** -/
theorem every_wavelength_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L : ℝ} (hL : 0 < L)
    {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} (hsol : IsSolution1 ε g L lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) := by
  sorry

/-- **Theorem 6(a), two dimensions.** -/
theorem every_wavelength_2 {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t ≤ boxBudget volume ε b g (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0) := by
  sorry

omit [IsProbabilityMeasure g] in
/-- The condition in the nonrelativistic case: `E[exp (b a P)] ≤ exp (b a² / 2)`. -/
theorem every_wavelength_condition (d : ℕ) (hb : 0 < b) (a : ℝ) :
    ∫⁻ P, ENNReal.ofReal (partitionFn (volume : Measure (Mom d)) energyNR b (P - a) / partitionFn (volume : Measure (Mom d)) energyNR b P) ∂g ≤ 1 ↔
      ∫⁻ P, ENNReal.ofReal (Real.exp (b * a * P)) ∂g ≤ ENNReal.ofReal (Real.exp (b * a ^ 2 / 2)) := by
  sorry
end EveryWavelength

/-- **Theorem 6(b), one dimension.** -/
theorem every_wavelength_sharp_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ),
      IsNeutralState1 ε g L A ρ ∧ budget volume ε b g L (magneticEnergy1 L lam A) A ρ < 0 := by
  sorry

/-- **Theorem 6(b), two dimensions.** Either side may be the long one. -/
theorem every_wavelength_sharp_2 {ε : Mom 2 → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, 0 < L₁ → 0 < L₂ → L₀ ≤ max L₁ L₂ → ∃ (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ),
      IsNeutralState2 ε g L₁ L₂ A ρ ∧ boxBudget volume ε b g (rectMeasure L₁ L₂) (magneticEnergy2 L₁ L₂ lam A) A ρ < 0 := by
  sorry

/-- **Theorem 6(c).** The condition of part (a) for two cold nonrelativistic beams with speeds `0 < u₁ ≤ u₂`. -/
theorem every_wavelength_two_beams {b u₁ u₂ : ℝ} (hb : 0 < b) (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) :
    (∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂ ≤ Real.exp (b * a ^ 2 / 2)) ↔
      (u₁ < u₂ → b / 2 * (u₂ ^ 2 - u₁ ^ 2) ≤ Real.log (u₂ / u₁)) ∧ (u₁ = u₂ → b * u₁ ^ 2 ≤ 1) := by
  sorry

/-! ### Theorem 10: exact threshold in two dimensions, nonrelativistic -/

section TwoDimensions
variable {b L₁ L₂ ℓ lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}

/-- **Theorem 10.** `ℓ` is the longest side, `k₁ = 2π/ℓ`. -/
theorem threshold_2_nonrelativistic (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ numeratorNR b (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  sorry

/-- **Theorem 10, the numerator.** For every state of finite energy and entropy with a continuous periodic potential, the mean of `e^{-h_P}` is finite. -/
theorem integrable_exp_neg_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g]
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀) :
    Integrable (fun P => Real.exp (-coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g := by
  sorry

/-- **Theorem 10, the numerator.** `𝒩 ≤ B + (1/b) E[κ(h_P)]`. -/
theorem numerator_le (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g) (Em0 : ℝ) :
      numeratorNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀
        ≤ boxBudget volume energyNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀ + 1 / b * ∫ P, kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P) ∂g := by
  sorry

/-- **Theorem 10, only the electric field disturbed:** `𝒩 = EM(0)`. -/
theorem numerator_undisturbed (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (Em0 : ℝ) :
    numeratorNR b g (rectMeasure L₁ L₂) Em0 (fun _ => 0) (fun z => Real.exp (-b * energyNR z.2.2 z.1) / partitionFn (volume : Measure (Mom 2)) energyNR b z.1) = Em0 := by
  sorry

/-- **Theorem 10, the function `κ`:** it is `O(h^{3/2})` as `h ↓ 0`, and at most `C (1 + h²)` for all `h`. -/
theorem kappaNR_small : (fun h : ℝ => kappaNR h) =O[nhdsWithin 0 (Set.Ioi 0)] fun h : ℝ => h ^ (3 / 2 : ℝ) := by
  sorry

theorem kappaNR_growth : ∃ C : ℝ, ∀ h : ℝ, kappaNR h ≤ C * (1 + h ^ 2) := by
  sorry

/-- **Theorem 10, magnetic seed.** The electrons start with the kinetic momentum distribution of the uniform beams in a field with potential `A₀ = Φ.A 0`. -/
theorem threshold_2_seed (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyNR (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) L₁ L₂ lam I Φ ρ)
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0), ∀ x w,
      ρ 0 (P, x, w) = uniformBeams energyNR b ν w (P - Φ.A 0 x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0) P)
    (hA0 : ∫ x, Φ.A 0 x ∂rectMeasure L₁ L₂ = 0)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P)) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)))
    (hthr : b * (∫ u, u ^ 2 ∂ν + ∫ x, Φ.A 0 x ^ 2 ∂rectMeasure L₁ L₂) < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
        ≤ numeratorNR b (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          / (1 - b * (∫ u, u ^ 2 ∂ν + ∫ x, Φ.A 0 x ^ 2 ∂rectMeasure L₁ L₂) / (2 * π / ℓ * lam) ^ 2) ∧
      numeratorNR b (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
        ≤ Φ.energy I L₁ L₂ lam 0
          + 1 / b * ∫ P, kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P) ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0) := by
  sorry

/-- **Theorem 10, magnetic seed:** `|(ln f₁)'(p)| ≤ b (|p| + sup |u|)` for the density `f₁` of the kinetic momentum. -/
theorem seed_log_deriv (hb : 0 < b) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) (p : ℝ) :
    ∃ f' : ℝ, HasDerivAt (fun q => Real.log (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u q ∂ν)) f' p ∧ |f'| ≤ b * (|p| + R) := by
  sorry

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` and almost every `P`, `h_P` is the entropy `D(p_P)` of the density `p_P(x) = f₁(P - A₀(x)) / g(P)` in the box, and it is at most the largest value of
`ln (f₁(P - A₀(x)) / f₁(P - A₀(x')))`. -/
theorem seed_coldness_eq (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hν2 : Integrable (fun u => u ^ 2) ν)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀,
      coldnessNR b (rectMeasure L₁ L₂) ρ₀ P
          = ∫ x, (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P
              * Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P)
              ∂rectMeasure L₁ L₂ ∧
        ∃ x x' : ℝ × ℝ, coldnessNR b (rectMeasure L₁ L₂) ρ₀ P
          ≤ Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν)
              / ∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x') ∂ν) := by
  sorry

/-- **Theorem 10, magnetic seed:** the logarithm of the ratio is at most `C (1 + |P|)` for a bounded potential and bounded drifts. -/
theorem seed_ratio_le (hb : 0 < b) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) {A₀ : ℝ × ℝ → ℝ} (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) (x x' : ℝ × ℝ) :
    Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / ∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x') ∂ν)
      ≤ 2 * b * M * (|P| + M + R) := by
  sorry

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a bounded continuous potential and bounded drifts, `0 ≤ h_P ≤ C (1 + |P|)` for almost every `P`. -/
theorem seed_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hM : ∀ x, |A₀ x| ≤ M) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, 0 ≤ coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ∧
      coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ≤ 2 * b * M * (|P| + M + R) := by
  sorry

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a continuous periodic potential and bounded drifts, the mean of `κ(h_P)` is finite. -/
theorem seed_kappa_finite (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) := by
  sorry

/-! ### Theorem 14: relativistic beams in two dimensions -/

/-- **Theorem 14.** `coldness … P` is `h_P = S_P(0) + ln Z_b(P) + b U_b(P)` and `coldPenalty` is `κ₁`. -/
theorem threshold_2_relativistic (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν : ∀ᵐ u ∂ν, |u| < 1) (hsym : Measure.map (fun u : ℝ => -u) ν = ν)
    (hsol : IsSolution2 energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P))
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          + (∫ P, coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P)
              ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν) / b)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  sorry

/-! ### Theorem 24: relativistic beams with unsymmetric drifts -/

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
  sorry
end TwoDimensions

/-! ### Theorems 15 and 19: beams colder along the drift, one dimension, nonrelativistic -/

section Cold
variable {n : ℕ} {b L lam : ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- **Theorem 15.** `T = 1/b`, and `E[P²] = ⟨u²⟩ + T_par`. -/
theorem threshold_cold (hb : 0 < b) (hL : 0 < L) {Tpar : ℝ≥0} (hT : (Tpar : ℝ) ≤ 1 / b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) (hfast : ∀ᵐ u ∂ν, √(1 / b - Tpar) ≤ |u|)
    (hsol : IsSolution1 energyNR (coldMomentum Tpar ν) L lam I Φ ρ)
    (hthr : b * (∫ P, P ^ 2 ∂coldMomentum Tpar ν) - 1 < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b (coldMomentum Tpar ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - (b * (∫ P, P ^ 2 ∂coldMomentum Tpar ν) - 1) / (2 * π / L * lam) ^ 2) := by
  sorry

/-- The momentum distribution of the beams of Theorem 15 has mean zero and `E[P²] = ⟨u²⟩ + T_par`. So the linear threshold `b E[P²] - 1` of
`linear_threshold_nonrelativistic` and `linear_stable_nonrelativistic` applies to these beams. -/
theorem cold_beams_mean_square {Tpar : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (coldMomentum Tpar ν) ∧ Integrable (fun P => P ^ 2) (coldMomentum Tpar ν) ∧ ∫ P, P ∂coldMomentum Tpar ν = 0 ∧
      ∫ P, P ^ 2 ∂coldMomentum Tpar ν = ∫ u, u ^ 2 ∂ν + Tpar := by
  sorry

/-- The maximum in `κ_*` is attained and positive. -/
theorem kappaStar_attained {s : ℝ} (hs : 0 < s) : (∃ j : ℕ, kappaStar s = (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2) ∧ 0 < kappaStar s := by
  sorry

/-- **Theorem 19(a).** -/
theorem threshold_every_g (hb : 0 < b) (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) (hpos : 0 < ∫ P, P ^ 2 ∂g) (hsol : IsSolution1 energyNR g L lam I Φ ρ)
    (hthr : kappaStar (b * ∫ P, P ^ 2 ∂g) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - kappaStar (b * ∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2) := by
  sorry

/-- **Theorem 19(b).** With part (a) and `linear_threshold_nonrelativistic`, the linear threshold is exact for `s ≥ 3/2`. -/
theorem kappaStar_eq {s : ℝ} (hs : 3 / 2 ≤ s) : kappaStar s = s - 1 := by
  sorry

/-- **Theorem 19(c).** The number `3/2` is optimal. -/
theorem three_halves_optimal (n : ℕ) (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs0 : 0 < s) (hs : s < 3 / 2) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧ max (s - 1) 0 < (2 * π / L * lam) ^ 2 ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  sorry
end Cold

/-! ### Theorems 7 and 22: the entropy inequality on the torus -/

/-- **Theorem 7.** For every probability density on the torus with finite entropy `D`, the sum converges, and `½ ∑_{k ≠ 0} |p̂_k|² / |k|² ≤ D + D²/2`. -/
theorem torus_inequality {p : Circ × Circ → ℝ} (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
      1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ entropy torM p + entropy torM p ^ 2 / 2 := by
  sorry

/-- **Theorem 22, the inequality.** -/
theorem torus_sharp {p : Circ × Circ → ℝ} (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
      torusEnergy p ≤ entropy torM p + 5 / 12 * entropy torM p ^ 2 := by
  sorry

/-- **Theorem 22, optimality.** Neither coefficient can be lowered while the other one is kept. -/
theorem torus_sharp_optimal :
    (∀ c : ℝ, c < 1 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ c * entropy torM p + 5 / 12 * entropy torM p ^ 2 < torusEnergy p) ∧
      ∀ c : ℝ, c < 5 / 12 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ entropy torM p + c * entropy torM p ^ 2 < torusEnergy p := by
  sorry

/-! ### Fields that persist (Propositions 17 and 18) -/

/-- **Fields of negative budget persist.** For nonrelativistic electrons in one dimension and every distribution `g` of the canonical momentum with mean zero and finite second moment: if the
budget is negative, the magnetic energy stays above a positive number for as long as the solution exists. -/
theorem field_persists_1 {n : ℕ} {b L lam : ℝ} (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hsol : IsSolution1 energyNR g L lam I Φ ρ) (hB : budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) < 0) {t : ℝ} (ht : t ∈ I) :
    0 < b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1 ∧
      -budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) / (b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1)
        ≤ lam ^ 2 / 2 * mean L (fun x => dx Φ.A t x ^ 2) := by
  sorry

/-- **Proposition 17, two beams.** For every `s > 0` there are two cold beams with `b E[P²] = s`, a wavelength, and a neutral state without electric field
that has the same distribution of canonical momentum and a negative budget. -/
theorem pinch_two_beams (n : ℕ) {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs : 0 < s) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  sorry

/-- **Linearly stable beams with a field that persists.** Two cold beams with the drifts `-0.3` and `3` and the density ratio 10 : 1, at the temperature one across
the beams. No mode grows at any wavelength. But at `(kλ)² = 1/20` there is a neutral state without electric field, with the density `|1 + P f(x)| M(w)` for a Maxwellian `M`,
whose budget is below `-0.0047`. (The absolute value matters only for values of `P` that do not occur.) In every solution from this state the magnetic energy is at least `0.0047 / 17` at all times. -/
theorem pinched_field_persists {n : ℕ} {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hk : (2 * π / L * lam) ^ 2 = 1 / 20) :
    (∀ (k : ℝ) (σ : ℂ), 0 < k → 0 < σ.re → ¬ HasMode n energyNR 1 (twoColdBeams (3 / 10) 3) lam k σ) ∧
      ∃ (A₀ f : ℝ → ℝ) (ρ₀ : ℝ × ℝ × Mom (n + 1) → ℝ), ContDiff ℝ 1 f ∧
        (∀ P x w, ρ₀ (P, x, w) = |1 + P * f x| * (Real.exp (-(1 / 2) * ‖w‖ ^ 2) / partitionFn (volume : Measure (Mom (n + 1))) energyNR 1 0)) ∧
        IsNeutralState1 energyNR (twoColdBeams (3 / 10) 3) L A₀ ρ₀ ∧ budget volume energyNR 1 (twoColdBeams (3 / 10) 3) L (magneticEnergy1 L lam A₀) A₀ ρ₀ < -0.0047 ∧
        ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), IsSolution1 energyNR (twoColdBeams (3 / 10) 3) L lam I Φ ρ →
          (∀ x, Φ.A 0 x = A₀ x) → (∀ᵐ P ∂twoColdBeams (3 / 10) 3, ∀ x w, ρ 0 (P, x, w) = ρ₀ (P, x, w)) →
          (∀ x, dt I Φ.A 0 x = 0 ∧ Φ.Ex 0 x = 0 ∧ ∀ i, Φ.Et i 0 x = 0 ∧ Φ.Bt i 0 x = 0) →
          ∀ t ∈ I, 0.0047 / 17 ≤ lam ^ 2 / 2 * mean L (fun x => dx Φ.A t x ^ 2) := by
  sorry

/-! ### The definitions of a solution can be met -/

/-- Uniform beams with mean drift zero and without fields are a solution for all times, if `⟨u²⟩` is finite (nonrelativistic) or `|u| ≤ 1 - δ₀` (relativistic).
Here in one dimension. -/
theorem solution_1_exists {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L : ℝ} (lam : ℝ) (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution1 ε (beamMomentum volume ε b ν) L lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 := by
  sorry

/-- The same in two dimensions. -/
theorem solution_2_exists {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution2 ε (beamMomentum volume ε b ν) L₁ L₂ lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 := by
  sorry

end WeibelThreshold.Paper
