-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinear.lean - the nonlinear estimate for the starts of small amplitude in a fixed direction
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearMain
public import WeibelThreshold.OptimalLinear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The threshold theorems for beams, in the form that the nonlinear estimate uses. -/
theorem controlled_beams (hb : 0 < b) (hL : 0 < L)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) :
    Controlled ε b (beamMomentum volume ε b ν) L lam (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  intro I Φ ρ hsol t ht
  rcases hε with ⟨rfl, hν2⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
  · exact threshold_1_nonrelativistic hb hL hν2 hν0 hsol hthr ht
  · exact threshold_1_relativistic hb hL (hu.mono fun u hu => by linarith) hν0 hsol hthr ht

end WeibelThreshold.OptNL

namespace WeibelThreshold

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The nonlinear estimate** for the starts of amplitude `κ` in a fixed direction `(y, ez)`. -/
theorem bound_optimal_small (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∃ (y : ℝ × ℝ × Mom (n + 1) → ℝ) (ez : ℝ → ℝ), IsPerturbation L y ez ∧ ∀ η : ℝ, 0 < η → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      0 < (startOf ε b (beamMomentum volume ε b ν) L lam (fun z => κ * y z) fun x => κ * ez x).budget ε b (beamMomentum volume ε b ν) L lam ∧
      (startOf ε b (beamMomentum volume ε b ν) L lam (fun z => κ * y z) fun x => κ * ez x).budget ε b (beamMomentum volume ε b ν) L lam < η ∧
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε (beamMomentum volume ε b ν) L lam I Φ ρ →
        (startOf ε b (beamMomentum volume ε b ν) L lam (fun z => κ * y z) fun x => κ * ez x).Continues (beamMomentum volume ε b ν) I Φ ρ →
        (1 - δ) * ((startOf ε b (beamMomentum volume ε b ν) L lam (fun z => κ * y z) fun x => κ * ez x).budget ε b (beamMomentum volume ε b ν) L lam
          / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2)) ≤ Φ.energy I L lam t₁ := by
  obtain ⟨h, k, hS⟩ := OptNL.exists_setting n hb hε hν0
  have hctl := OptNL.controlled_beams (n := n) hb hL hε hν0 hthr
  have hγ : 0 < 1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2 := by
    have hX : 0 < (2 * π / L * lam) ^ 2 := by have := Real.pi_pos; positivity
    rw [sub_pos, div_lt_one hX]
    exact hthr
  -- it is enough to treat `δ ≤ 1`
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  obtain ⟨t₁, ht₁, V, hV⟩ := exists_linearBack (n := n) hb hL hlam hε hν0 hthr (half_pos hδ₁0)
  have ha : V.a 0 ^ 2 ≤ δ₁ / 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (V.a 0)]
  obtain ⟨R, hR, c₀, hc₀, H⟩ := OptNL.optimal_of_linear hS V hL rfl hlam ht₁ hthr hctl hδ₁0 hδ₁1 ha
  have hdir : IsPerturbation L (OptNL.dirY V R) (OptNL.dirE V) := by simpa only [one_mul] using OptNL.isPerturbation_dir V hL rfl hR 1
  refine ⟨t₁, ht₁, OptNL.dirY V R, OptNL.dirE V, hdir, fun η hη => ?_⟩
  -- an amplitude with a budget below `η`
  set F := |OptNL.formZero V L| + 1 with hF
  have hF0 : 0 < F := by positivity
  refine ⟨min c₀ (min 1 (η / (2 * F))), by positivity, fun c hc0 hcle => ?_⟩
  have hc1 : c ≤ 1 := hcle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcη : c * F ≤ η / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hcle.trans ((min_le_right _ _).trans (min_le_right _ _)) : c ≤ η / (2 * F)) hF0.le
    calc _ ≤ η / (2 * F) * F := h1
      _ = _ := by field_simp
  obtain ⟨h1, h2, h3⟩ := H c hc0 (hcle.trans (min_le_left _ _))
  refine ⟨h1, h2.trans_lt ?_, fun I Φ ρ hmem hsol hs => ?_⟩
  · have h4 : OptNL.formZero V L * c ^ 2 ≤ F * c := by
      have h5 : OptNL.formZero V L ≤ F := by rw [hF]; linarith [le_abs_self (OptNL.formZero V L)]
      calc _ ≤ F * c ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg c)
        _ ≤ F * c := mul_le_mul_of_nonneg_left (by nlinarith) hF0.le
    linarith
  · refine le_trans ?_ (h3 I Φ ρ hmem hsol hs)
    refine mul_le_mul_of_nonneg_right ?_ (div_pos h1 hγ).le
    linarith [min_le_left δ 1]

end WeibelThreshold
