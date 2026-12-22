-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Paper.lean - the main theorems of the paper, in the order of the paper
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.ColdMean
public import WeibelThreshold.Conservation
public import WeibelThreshold.Elementary
public import WeibelThreshold.EveryWavelength
public import WeibelThreshold.Linear
public import WeibelThreshold.Modes2
public import WeibelThreshold.Optimal
public import WeibelThreshold.OptimalLinearFacts
public import WeibelThreshold.Persist
public import WeibelThreshold.Pinch
public import WeibelThreshold.PinchExample
public import WeibelThreshold.Seeds
public import WeibelThreshold.SharpTorus
public import WeibelThreshold.States
public import WeibelThreshold.Thresholds
public import WeibelThreshold.Torus
public import WeibelThreshold.TrialState
public import WeibelThreshold.TwoDimNonrel
public import WeibelThreshold.UnsymMain
public import WeibelThreshold.Witness

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Real NNReal

namespace WeibelThreshold.Paper


/-! ### Conservation laws (Section 2) -/

section Laws

variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ}

/-- **Energy law, one dimension.** Field energy plus kinetic energy is constant, for both kinetic energies. -/
theorem energy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (phaseMeasure volume g L) ∧
      Φ.energy I L lam t + kineticEnergy volume ε g L (Φ.A t) (ρ t) = Φ.energy I L lam 0 + kineticEnergy volume ε g L (Φ.A 0) (ρ 0) := by
  apply WeibelThreshold.energy_law_1 <;> assumption

/-- **Entropy law, one dimension.** At almost every canonical momentum `P` the entropy integral `S_P` converges at all times and is constant. -/
theorem entropy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (phaseMeasure volume g L)) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((boxMeasure L).prod volume) ∧
        entropyAt volume (boxMeasure L) (ρ t) P = entropyAt volume (boxMeasure L) (ρ 0) P := by
  apply WeibelThreshold.entropy_law_1 <;> assumption

/-- **Energy law, two dimensions.** -/
theorem energy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (g.prod ((rectMeasure L₁ L₂).prod volume)) ∧
      Φ.energy I L₁ L₂ lam t + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P ∂g
        = Φ.energy I L₁ L₂ lam 0 + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A 0) (ρ 0) P ∂g := by
  apply WeibelThreshold.energy_law_2 <;> assumption

/-- **Entropy law, two dimensions.** -/
theorem entropy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (g.prod ((rectMeasure L₁ L₂).prod volume))) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((rectMeasure L₁ L₂).prod volume) ∧
        entropyAt volume (rectMeasure L₁ L₂) (ρ t) P = entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P := by
  apply WeibelThreshold.entropy_law_2 <;> assumption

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
  apply WeibelThreshold.threshold_1_nonrelativistic <;> assumption

/-- **Theorem 2(a), relativistic beams.** -/
theorem threshold_1_relativistic (hb : 0 < b) (hL : 0 < L) (hν : ∀ᵐ u ∂ν, |u| < 1) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyRel (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L lam I Φ ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  apply WeibelThreshold.threshold_1_relativistic <;> assumption

end OneDimension

/-! ### Proposition 3: the linear threshold, for nonrelativistic electrons also for every momentum distribution of mean zero and finite second moment -/

section Linear

variable (n : ℕ) {b lam : ℝ}

/-- **Linear threshold, nonrelativistic electrons with any distribution `g` of the canonical momentum** of mean zero and finite second moment.
For the beams of Theorem 2, `b E[P²] - 1 = b ⟨u²⟩`. For cold beams and for Theorem 19 it is `s - 1`. -/
theorem linear_threshold_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyNR b g lam k σ) ↔ (k * lam) ^ 2 < b * ∫ P, P ^ 2 ∂g - 1 := by
  apply WeibelThreshold.linear_threshold_nonrelativistic <;> assumption

/-- At and above the threshold for the smallest wavenumber `k₁` of the box no mode grows, for real or complex `σ`. -/
theorem linear_stable_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ P, P ^ 2 ∂g - 1 ≤ (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ} (hσ : 0 < σ.re) :
    ¬ HasMode n energyNR b g lam (j * k₁) σ := by
  apply WeibelThreshold.linear_stable_nonrelativistic <;> assumption

/-- For the nonrelativistic beams of Theorem 2 the last two theorems apply, and their threshold is `b ⟨u²⟩`. -/
theorem beams_mean_square {d : ℕ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧ Integrable (fun P => P ^ 2) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧
      ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 ∧
      b * ∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν - 1 = b * ∫ u, u ^ 2 ∂ν := by
  apply WeibelThreshold.beams_mean_square <;> assumption

/-- **Proposition 3, relativistic beams.** -/
theorem linear_threshold_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam k σ) ↔ (k * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν := by
  apply WeibelThreshold.linear_threshold_relativistic <;> assumption

theorem linear_stable_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ u, u ^ 2 ∂ν < (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ}
    (hσ : 0 < σ.re) : ¬ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam (j * k₁) σ := by
  exact WeibelThreshold.linear_stable_relativistic n hb hlam hδ hν hν0 hk₁ hthr j hσ

end Linear

/-- **The linear threshold in a rectangle,** for the beams of Theorems 10 and 24, and for those of Theorem 14 with `|u| ≤ 1 - δ₀`. The wave vectors of the box are `(2π m₁ / L₁, 2π m₂ / L₂)` with integers `m₁, m₂`.
A mode with real rate `σ > 0` exists if and only if `(k₁ λ)² < b ⟨u²⟩`, with `k₁ = 2π/ℓ` for the longest side `ℓ`. If `(k₁ λ)² ≥ b ⟨u²⟩`, then no mode grows, for real or complex `σ`. -/
theorem linear_threshold_2 {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ ℓ lam : ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂) (hlam : 0 < lam) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    ((∃ (m₁ m₂ : ℤ) (σ : ℝ), 0 < σ ∧ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) ↔ (2 * π / ℓ * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν) ∧
      (b * ∫ u, u ^ 2 ∂ν ≤ (2 * π / ℓ * lam) ^ 2 → ∀ (m₁ m₂ : ℤ) (σ : ℂ), 0 < σ.re →
        ¬ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) := by
  exact WeibelThreshold.linear_threshold_2 hb h₁ h₂ hℓ hlam hε hν0

/-- **Theorem 2(b), magnetic seed.** The electrons start with the kinetic momentum distribution of the uniform beams, `g(P) ρ_P(x,w) = f₀(w, P - A₀(x))`. -/
theorem threshold_1_seed {n : ℕ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hb : 0 < b) (hL : 0 < L) (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyNR (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) L lam I Φ ρ)
    (hstart : ∀ᵐ P ∂seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0), ∀ x w,
      ρ 0 (P, x, w) = uniformBeams energyNR b ν w (P - Φ.A 0 x) / seedDensity (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0) P)
    (hA0 : mean L (Φ.A 0) = 0)
    (hthr : b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ Φ.energy I L lam 0 / (1 - b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) / (2 * π / L * lam) ^ 2) := by
  apply WeibelThreshold.threshold_1_seed <;> assumption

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
  apply WeibelThreshold.bound_optimal <;> assumption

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
  exact WeibelThreshold.bound_optimal_exists hb hL hlam hε hc hexp hν0 hthr hδ

end Optimal

/-! ### Theorem 6: a bound at every wavelength -/

section EveryWavelength

variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {b lam : ℝ}

/-- **Theorem 6(a), one dimension.** -/
theorem every_wavelength_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L : ℝ} (hL : 0 < L)
    {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} (hsol : IsSolution1 ε g L lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) := by
  apply WeibelThreshold.every_wavelength_1 <;> assumption

/-- **Theorem 6(a), two dimensions.** -/
theorem every_wavelength_2 {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t ≤ boxBudget volume ε b g (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0) := by
  apply WeibelThreshold.every_wavelength_2 <;> assumption

omit [IsProbabilityMeasure g] in
/-- The condition in the nonrelativistic case: `E[exp (b a P)] ≤ exp (b a² / 2)`. -/
theorem every_wavelength_condition (d : ℕ) (hb : 0 < b) (a : ℝ) :
    ∫⁻ P, ENNReal.ofReal (partitionFn (volume : Measure (Mom d)) energyNR b (P - a) / partitionFn (volume : Measure (Mom d)) energyNR b P) ∂g ≤ 1 ↔
      ∫⁻ P, ENNReal.ofReal (Real.exp (b * a * P)) ∂g ≤ ENNReal.ofReal (Real.exp (b * a ^ 2 / 2)) := by
  apply WeibelThreshold.every_wavelength_condition <;> assumption

end EveryWavelength

/-- **Theorem 6(b), one dimension.** -/
theorem every_wavelength_sharp_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ),
      IsNeutralState1 ε g L A ρ ∧ budget volume ε b g L (magneticEnergy1 L lam A) A ρ < 0 := by
  apply WeibelThreshold.every_wavelength_sharp_1 <;> assumption

/-- **Theorem 6(b), two dimensions.** Either side may be the long one. -/
theorem every_wavelength_sharp_2 {ε : Mom 2 → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, 0 < L₁ → 0 < L₂ → L₀ ≤ max L₁ L₂ → ∃ (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ),
      IsNeutralState2 ε g L₁ L₂ A ρ ∧ boxBudget volume ε b g (rectMeasure L₁ L₂) (magneticEnergy2 L₁ L₂ lam A) A ρ < 0 := by
  apply WeibelThreshold.every_wavelength_sharp_2 <;> assumption

/-- **Theorem 6(c).** The condition of part (a) for two cold nonrelativistic beams with speeds `0 < u₁ ≤ u₂`. -/
theorem every_wavelength_two_beams {b u₁ u₂ : ℝ} (hb : 0 < b) (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) :
    (∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂ ≤ Real.exp (b * a ^ 2 / 2)) ↔
      (u₁ < u₂ → b / 2 * (u₂ ^ 2 - u₁ ^ 2) ≤ Real.log (u₂ / u₁)) ∧ (u₁ = u₂ → b * u₁ ^ 2 ≤ 1) := by
  apply WeibelThreshold.every_wavelength_two_beams <;> assumption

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
  apply WeibelThreshold.threshold_2_nonrelativistic <;> assumption

/-- **Theorem 10, the numerator.** For every state of finite energy and entropy with a continuous periodic potential, the mean of `e^{-h_P}` is finite. -/
theorem integrable_exp_neg_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g]
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀) :
    Integrable (fun P => Real.exp (-coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g := by
  apply WeibelThreshold.integrable_exp_neg_coldness <;> assumption

/-- **Theorem 10, the numerator.** `𝒩 ≤ B + (1/b) E[κ(h_P)]`. -/
theorem numerator_le (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g) (Em0 : ℝ) :
      numeratorNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀
        ≤ boxBudget volume energyNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀ + 1 / b * ∫ P, kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P) ∂g := by
  apply WeibelThreshold.numerator_le <;> assumption

/-- **Theorem 10, only the electric field disturbed:** `𝒩 = EM(0)`. -/
theorem numerator_undisturbed (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (Em0 : ℝ) :
    numeratorNR b g (rectMeasure L₁ L₂) Em0 (fun _ => 0) (fun z => Real.exp (-b * energyNR z.2.2 z.1) / partitionFn (volume : Measure (Mom 2)) energyNR b z.1) = Em0 := by
  apply WeibelThreshold.numerator_undisturbed <;> assumption

/-- **Theorem 10, the function `κ`:** it is `O(h^{3/2})` as `h ↓ 0`, and at most `C (1 + h²)` for all `h`. -/
theorem kappaNR_small : (fun h : ℝ => kappaNR h) =O[nhdsWithin 0 (Set.Ioi 0)] fun h : ℝ => h ^ (3 / 2 : ℝ) := by
  exact WeibelThreshold.kappaNR_small

theorem kappaNR_growth : ∃ C : ℝ, ∀ h : ℝ, kappaNR h ≤ C * (1 + h ^ 2) := by
  exact WeibelThreshold.kappaNR_growth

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
  apply WeibelThreshold.threshold_2_seed <;> assumption

/-- **Theorem 10, magnetic seed:** `|(ln f₁)'(p)| ≤ b (|p| + sup |u|)` for the density `f₁` of the kinetic momentum. -/
theorem seed_log_deriv (hb : 0 < b) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) (p : ℝ) :
    ∃ f' : ℝ, HasDerivAt (fun q => Real.log (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u q ∂ν)) f' p ∧ |f'| ≤ b * (|p| + R) := by
  apply WeibelThreshold.seed_log_deriv <;> assumption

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
  apply WeibelThreshold.seed_coldness_eq <;> assumption

/-- **Theorem 10, magnetic seed:** the logarithm of the ratio is at most `C (1 + |P|)` for a bounded potential and bounded drifts. -/
theorem seed_ratio_le (hb : 0 < b) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) {A₀ : ℝ × ℝ → ℝ} (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) (x x' : ℝ × ℝ) :
    Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / ∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x') ∂ν)
      ≤ 2 * b * M * (|P| + M + R) := by
  apply WeibelThreshold.seed_ratio_le <;> assumption

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a bounded continuous potential and bounded drifts, `0 ≤ h_P ≤ C (1 + |P|)` for almost every `P`. -/
theorem seed_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hM : ∀ x, |A₀ x| ≤ M) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, 0 ≤ coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ∧
      coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ≤ 2 * b * M * (|P| + M + R) := by
  apply WeibelThreshold.seed_coldness <;> assumption

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a continuous periodic potential and bounded drifts, the mean of `κ(h_P)` is finite. -/
theorem seed_kappa_finite (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) := by
  apply WeibelThreshold.seed_kappa_finite <;> assumption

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
  apply WeibelThreshold.threshold_2_relativistic <;> assumption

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
  apply WeibelThreshold.threshold_2_unsymmetric <;> assumption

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
  apply WeibelThreshold.threshold_cold <;> assumption

/-- The momentum distribution of the beams of Theorem 15 has mean zero and `E[P²] = ⟨u²⟩ + T_par`. So the linear threshold `b E[P²] - 1` of
`linear_threshold_nonrelativistic` and `linear_stable_nonrelativistic` applies to these beams. -/
theorem cold_beams_mean_square {Tpar : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (coldMomentum Tpar ν) ∧ Integrable (fun P => P ^ 2) (coldMomentum Tpar ν) ∧ ∫ P, P ∂coldMomentum Tpar ν = 0 ∧
      ∫ P, P ^ 2 ∂coldMomentum Tpar ν = ∫ u, u ^ 2 ∂ν + Tpar := by
  exact WeibelThreshold.cold_beams_mean_square hν2 hν0

/-- The maximum in `κ_*` is attained and positive. -/
theorem kappaStar_attained {s : ℝ} (hs : 0 < s) : (∃ j : ℕ, kappaStar s = (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2) ∧ 0 < kappaStar s := by
  apply WeibelThreshold.kappaStar_attained <;> assumption

/-- **Theorem 19(a).** -/
theorem threshold_every_g (hb : 0 < b) (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) (hpos : 0 < ∫ P, P ^ 2 ∂g) (hsol : IsSolution1 energyNR g L lam I Φ ρ)
    (hthr : kappaStar (b * ∫ P, P ^ 2 ∂g) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - kappaStar (b * ∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2) := by
  apply WeibelThreshold.threshold_every_g <;> assumption

/-- **Theorem 19(b).** With part (a) and `linear_threshold_nonrelativistic`, the linear threshold is exact for `s ≥ 3/2`. -/
theorem kappaStar_eq {s : ℝ} (hs : 3 / 2 ≤ s) : kappaStar s = s - 1 := by
  apply WeibelThreshold.kappaStar_eq <;> assumption

/-- **Theorem 19(c).** The number `3/2` is optimal. -/
theorem three_halves_optimal (n : ℕ) (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs0 : 0 < s) (hs : s < 3 / 2) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧ max (s - 1) 0 < (2 * π / L * lam) ^ 2 ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  apply WeibelThreshold.three_halves_optimal <;> assumption

end Cold

/-! ### Theorems 7 and 22: the entropy inequality on the torus -/

/-- **Theorem 7.** For every probability density on the torus with finite entropy `D`, the sum converges, and `½ ∑_{k ≠ 0} |p̂_k|² / |k|² ≤ D + D²/2`. -/
theorem torus_inequality {p : Circ × Circ → ℝ} (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
      1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ entropy torM p + entropy torM p ^ 2 / 2 := by
  exact WeibelThreshold.torus_entropy_inequality hp

/-- **Theorem 22, the inequality.** -/
theorem torus_sharp {p : Circ × Circ → ℝ} (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
      torusEnergy p ≤ entropy torM p + 5 / 12 * entropy torM p ^ 2 := by
  apply WeibelThreshold.torus_sharp <;> assumption

/-- **Theorem 22, optimality.** Neither coefficient can be lowered while the other one is kept. -/
theorem torus_sharp_optimal :
    (∀ c : ℝ, c < 1 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ c * entropy torM p + 5 / 12 * entropy torM p ^ 2 < torusEnergy p) ∧
      ∀ c : ℝ, c < 5 / 12 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ entropy torM p + c * entropy torM p ^ 2 < torusEnergy p := by
  exact WeibelThreshold.torus_sharp_optimal

/-! ### Fields that persist (Propositions 17 and 18) -/

/-- **Fields of negative budget persist.** For nonrelativistic electrons in one dimension and every distribution `g` of the canonical momentum with mean zero and finite second moment: if the
budget is negative, the magnetic energy stays above a positive number for as long as the solution exists. -/
theorem field_persists_1 {n : ℕ} {b L lam : ℝ} (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hsol : IsSolution1 energyNR g L lam I Φ ρ) (hB : budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) < 0) {t : ℝ} (ht : t ∈ I) :
    0 < b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1 ∧
      -budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) / (b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1)
        ≤ lam ^ 2 / 2 * mean L (fun x => dx Φ.A t x ^ 2) := by
  apply WeibelThreshold.field_persists_1 <;> assumption

/-- **Proposition 17, two beams.** For every `s > 0` there are two cold beams with `b E[P²] = s`, a wavelength, and a neutral state without electric field
that has the same distribution of canonical momentum and a negative budget. -/
theorem pinch_two_beams (n : ℕ) {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs : 0 < s) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  exact WeibelThreshold.pinch_two_beams n hb hlam hs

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
  apply WeibelThreshold.pinched_field_persists <;> assumption

/-! ### The definitions of a solution can be met -/

/-- Uniform beams with mean drift zero and without fields are a solution for all times, if `⟨u²⟩` is finite (nonrelativistic) or `|u| ≤ 1 - δ₀` (relativistic).
Here in one dimension. -/
theorem solution_1_exists {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L : ℝ} (lam : ℝ) (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution1 ε (beamMomentum volume ε b ν) L lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 := by
  apply WeibelThreshold.solution_1_exists <;> assumption

/-- The same in two dimensions. -/
theorem solution_2_exists {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution2 ε (beamMomentum volume ε b ν) L₁ L₂ lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 := by
  apply WeibelThreshold.solution_2_exists <;> assumption

end WeibelThreshold.Paper
