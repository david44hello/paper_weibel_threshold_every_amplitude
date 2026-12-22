-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Definitions.lean - all definitions behind the main theorems, in the order of RegistryChallenge.lean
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
