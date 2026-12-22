-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Thresholds.lean - the threshold theorems for classical solutions of the Vlasov-Maxwell equations
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Bridge
public import WeibelThreshold.Elementary
public import WeibelThreshold.EveryG
public import WeibelThreshold.RelConsistency

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real NNReal

namespace WeibelThreshold

/-! ### The threshold theorems for solutions -/

section Thresholds

variable {n : ℕ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- **Theorem 2(a), nonrelativistic beams.** -/
theorem threshold_1_nonrelativistic (hb : 0 < b) (hL : 0 < L) (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyNR (beamMomentum (volume : Measure (Mom (n + 1))) energyNR b ν) L lam I Φ ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b (beamMomentum (volume : Measure (Mom (n + 1))) energyNR b ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  have := beamMomentum_isProbability (energyLaw_NR (n + 1) hb) (Eventually.of_forall (beamFinite_NR (n + 1) hb) : ∀ᵐ u ∂ν, _)
  exact weibel_threshold_nonrelativistic (n + 1) hb hL hν2 hν0 (hsol.isEvolution (Or.inl rfl) hL) hthr ht

/-- **Theorem 2(a), relativistic beams.** -/
theorem threshold_1_relativistic (hb : 0 < b) (hL : 0 < L) (hν : ∀ᵐ u ∂ν, |u| < 1) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyRel (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L lam I Φ ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  have := beamMomentum_isProbability (energyLaw_Rel (n + 1) hb) (hν.mono fun u hu => beamFinite_Rel (n + 1) hb hu)
  exact weibel_threshold_relativistic (n + 1) hb hL hν hν0 (hsol.isEvolution (Or.inr rfl) hL) hthr ht

/-- **Theorem 14.** `coldness … P` is `h_P = S_P(0) + ln Z_b(P) + b U_b(P)` and `coldPenalty` is `κ₁`. -/
theorem threshold_2_relativistic {L₁ L₂ ℓ : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hℓ : ℓ = max L₁ L₂) (hν : ∀ᵐ u ∂ν, |u| < 1) (hsym : Measure.map (fun u : ℝ => -u) ν = ν)
    (hsol : IsSolution2 energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P))
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          + (∫ P, coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P)
              ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν) / b)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have := beamMomentum_isProbability (energyLaw_Rel 2 hb) (hν.mono fun u hu => beamFinite_Rel 2 hb hu)
  exact square_threshold_relativistic hb h₁ h₂ (hℓ ▸ le_max_left _ _) (hℓ ▸ le_max_right _ _) hν hsym (hsol.isBoxEvolution (Or.inr rfl) h₁ h₂) hκ hthr ht

end Thresholds

/-! ### Beams colder along the drift, and every distribution of the momentum -/

section Cold

variable {n : ℕ} {b L lam : ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

theorem coldMomentum_isProbability (Tpar : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (coldMomentum Tpar ν) := by
  unfold coldMomentum
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- `E[P²] = ⟨u²⟩ + T_par` for beams with mean drift zero. -/
theorem integral_sq_coldMomentum {Tpar : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    ∫ P, P ^ 2 ∂coldMomentum Tpar ν = ∫ u, u ^ 2 ∂ν + Tpar := by
  have hG2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 Tpar) := (memLp_two_iff_integrable_sq (by fun_prop)).1 (memLp_id_gaussianReal 2)
  have hG1 : Integrable (fun y : ℝ => y) (gaussianReal 0 Tpar) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hν1 : Integrable (fun u : ℝ => u) ν := ((memLp_two_iff_integrable_sq (by fun_prop)).2 hν2).integrable one_le_two
  have hG0 : ∫ y, y ∂gaussianReal 0 Tpar = 0 := integral_id_gaussianReal
  have hGv : ∫ y, y ^ 2 ∂gaussianReal 0 Tpar = Tpar := by
    have h := variance_id_gaussianReal (μ := 0) (v := Tpar)
    rwa [variance_of_integral_eq_zero (by fun_prop) (by simpa using hG0)] at h
  unfold coldMomentum
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) (ν.prod (gaussianReal 0 Tpar)) := hν2.comp_fst _
  have h2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) (ν.prod (gaussianReal 0 Tpar)) := hG2.comp_snd _
  have h3 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (ν.prod (gaussianReal 0 Tpar)) := hν1.mul_prod hG1
  have h4 : (fun z : ℝ × ℝ => (z.1 + z.2) ^ 2) = fun z => (z.1 ^ 2 + z.2 ^ 2) + 2 * (z.1 * z.2) := by
    ext z
    ring
  have h5 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (ν.prod (gaussianReal 0 Tpar)) := h1.add h2
  rw [h4, integral_add h5 (h3.const_mul 2), integral_add h1 h2, integral_const_mul,
    integral_prod_mul (fun u : ℝ => u) (fun y : ℝ => y), hν0, zero_mul, mul_zero, add_zero]
  rw [integral_fun_fst (fun u : ℝ => u ^ 2), integral_fun_snd (fun y : ℝ => y ^ 2), hGv]
  simp

/-- **Theorem 15.** `T = 1/b`, and `E[P²] = ⟨u²⟩ + T_par`. -/
theorem threshold_cold (hb : 0 < b) (hL : 0 < L) {Tpar : ℝ≥0} (hT : (Tpar : ℝ) ≤ 1 / b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) (hslow : ∀ᵐ u ∂ν, √(1 / b - Tpar) ≤ |u|)
    (hsol : IsSolution1 energyNR (coldMomentum Tpar ν) L lam I Φ ρ)
    (hthr : b * (∫ P, P ^ 2 ∂coldMomentum Tpar ν) - 1 < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b (coldMomentum Tpar ν) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - (b * (∫ P, P ^ 2 ∂coldMomentum Tpar ν) - 1) / (2 * π / L * lam) ^ 2) := by
  have := coldMomentum_isProbability Tpar ν
  rw [integral_sq_coldMomentum hν2 hν0] at hthr ⊢
  refine weibel_threshold_cold (n + 1) hb hL hT hν2 hν0 (hslow.mono fun u hu => ?_) (hsol.isEvolution (Or.inl rfl) hL) hthr ht
  rw [← sq_abs]
  exact (Real.sqrt_le_left (abs_nonneg u)).1 hu

/-- **Theorem 19(a).** -/
theorem threshold_every_g (hb : 0 < b) (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) (hpos : 0 < ∫ P, P ^ 2 ∂g) (hsol : IsSolution1 energyNR g L lam I Φ ρ)
    (hthr : kappaStar (b * ∫ P, P ^ 2 ∂g) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume energyNR b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      / (1 - kappaStar (b * ∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2) := by
  have hs : 0 < b * ∫ P, P ^ 2 ∂g := mul_pos hb hpos
  refine weibel_threshold_every_g (n + 1) hb hL hg2 hg0 hpos (kappaStar_attained hs).2 (fun j hj => ?_) (hsol.isEvolution (Or.inl rfl) hL) hthr ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h : (b * (∫ P, P ^ 2 ∂g) * (m + 1 : ℝ) - 1) / (m + 1 : ℝ) ^ 2 ≤ kappaStar (b * ∫ P, P ^ 2 ∂g) := le_ciSup (kappaStar_bddAbove _) m
  have hm : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hm] at h
  push_cast
  linarith

end Cold

end WeibelThreshold
