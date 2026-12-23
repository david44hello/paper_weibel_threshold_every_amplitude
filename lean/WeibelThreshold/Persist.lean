-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Persist.lean - states of negative budget keep their magnetic field: for solutions of the equations, and for the two beams of the example
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.PinchExample
public import WeibelThreshold.Bridge
public import WeibelThreshold.Linear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-- **Fields of negative budget persist.** For nonrelativistic electrons in one dimension and every distribution `g` of the canonical momentum with mean zero and finite second moment: if the
budget is negative, the magnetic energy stays above a positive number for as long as the solution exists. -/
theorem field_persists_1 {n : ℕ} {b L lam : ℝ} (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hsol : IsSolution1 energyNR g L lam I Φ ρ) (hB : budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) < 0) {t : ℝ} (ht : t ∈ I) :
    0 < b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1 ∧
      -budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) / (b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1)
        ≤ lam ^ 2 / 2 * mean L (fun x => dx Φ.A t x ^ 2) :=
  field_persists (n + 1) hb hL hlam.ne' hg2 hg0 (hsol.isEvolution (Or.inl rfl) hL) hB ht

/-- The budget depends on the density only for almost every canonical momentum. -/
theorem budget_congr {d : ℕ} {ε : Mom d → ℝ → ℝ} {b L Em : ℝ} {g : Measure ℝ} [SFinite g] {A : ℝ → ℝ} {ρ ρ' : ℝ × ℝ × Mom d → ℝ}
    (h : ∀ᵐ P ∂g, ∀ x w, ρ (P, x, w) = ρ' (P, x, w)) : budget volume ε b g L Em A ρ = budget volume ε b g L Em A ρ' := by
  have h1 : ∀ᵐ z ∂phaseMeasure (volume : Measure (Mom d)) g L, ρ z = ρ' z := by
    have h2 : ∀ᵐ z ∂phaseMeasure (volume : Measure (Mom d)) g L, ∀ x w, ρ (z.1, x, w) = ρ' (z.1, x, w) := Measure.quasiMeasurePreserving_fst.ae h
    exact h2.mono fun z hz => hz z.2.1 z.2.2
  have h3 : kineticEnergy volume ε g L A ρ = kineticEnergy volume ε g L A ρ' := integral_congr_ae (h1.mono fun z hz => by simp only [hz])
  have h4 : entropyIntegral volume g L ρ = entropyIntegral volume g L ρ' := integral_congr_ae (h1.mono fun z hz => by simp only [hz])
  rw [budget, budget, h3, h4]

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
  obtain ⟨hg, hm, hs⟩ := pinch_example_beams
  have hprob : IsProbabilityMeasure (twoColdBeams (3 / 10) 3) := by
    refine ⟨?_⟩
    rw [hg, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hg2 : Integrable (fun P => P ^ 2) (twoColdBeams (3 / 10) 3) := by
    by_contra h
    rw [integral_undef h] at hs
    norm_num at hs
  constructor
  · intro k σ hk0 hσ
    have h := linear_stable_nonrelativistic (n := n) (b := 1) one_pos hlam hg2 hm hk0 (by rw [hs]; nlinarith [sq_nonneg (k * lam)]) 1 hσ
    simpa using h
  · obtain ⟨A₀, f, hf, hst, hneg⟩ := pinch_example_form n hL hk
    refine ⟨A₀, f, _, hf, fun P x w => rfl, hst, hneg, fun I Φ ρ hsol hA hρ hE t ht => ?_⟩
    have hA' : Φ.A 0 = A₀ := funext hA
    have he : Φ.energy I L lam 0 = magneticEnergy1 L lam A₀ := by
      have h1 : ∀ x, dt I Φ.A 0 x ^ 2 + dx Φ.A 0 x ^ 2 + Φ.Ex 0 x ^ 2 + ∑ i, (Φ.Et i 0 x ^ 2 + Φ.Bt i 0 x ^ 2) = deriv A₀ x ^ 2 := fun x => by
        obtain ⟨h2, h3, h4⟩ := hE x
        simp [h2, h3, h4, dx, hA']
      simp only [Fields1.energy, h1, magneticEnergy1]
    have hB : budget volume energyNR 1 (twoColdBeams (3 / 10) 3) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) < -0.0047 := by
      rw [he, hA', budget_congr hρ]
      exact hneg
    have h := (field_persists_1 one_pos hL hlam hg2 hm hsol (hB.trans (by norm_num)) ht).2
    rw [hs, hk] at h
    refine le_trans ?_ h
    have h17 : (1 : ℝ) * (9 / 10) / (1 / 20) - 1 = 17 := by norm_num
    rw [h17]
    gcongr
    linarith

end WeibelThreshold
