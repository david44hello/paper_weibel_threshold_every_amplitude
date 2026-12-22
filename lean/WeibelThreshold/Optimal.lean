-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Optimal.lean - the one-dimensional bound is optimal: the theorem from the nonlinear estimate and the existence of solutions
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinear
public import WeibelThreshold.OptimalExist21

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- A multiple of a perturbation is a perturbation. -/
theorem IsPerturbation.mul {y : ℝ × ℝ × Mom (n + 1) → ℝ} {ez : ℝ → ℝ} (hy : IsPerturbation L y ez) (κ : ℝ) :
    IsPerturbation L (fun z => κ * y z) fun x => κ * ez x where
  smooth_y := contDiff_const.mul hy.smooth_y
  smooth_ez := contDiff_const.mul hy.smooth_ez
  compact := by
    obtain ⟨R, hR⟩ := hy.compact
    exact ⟨R, fun P x w h => by rw [hR P x w h, mul_zero]⟩
  periodic_y P x w := by rw [hy.periodic_y]
  periodic_ez x := by simp only [hy.periodic_ez x]
  even_y P x w := by rw [hy.even_y]
  even_y_transverse i P x w := by rw [hy.even_y_transverse]
  even_ez x := by rw [hy.even_ez]

/-- **Theorem 4, first part.** -/
theorem bound_optimal (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ η : ℝ, 0 < η → ∃ s : Start1 n,
      (∃ y ez, IsPerturbation L y ez ∧ s = startOf ε b (beamMomentum volume ε b ν) L lam y ez) ∧ s.Admissible ε (beamMomentum volume ε b ν) L lam ∧
      0 < s.budget ε b (beamMomentum volume ε b ν) L lam ∧ s.budget ε b (beamMomentum volume ε b ν) L lam < η ∧
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε (beamMomentum volume ε b ν) L lam I Φ ρ →
        s.Continues (beamMomentum volume ε b ν) I Φ ρ →
        (1 - δ) * (s.budget ε b (beamMomentum volume ε b ν) L lam / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2)) ≤ Φ.energy I L lam t₁ := by
  obtain ⟨t₁, h1, y, ez, hy, H⟩ := bound_optimal_small (n := n) hb hL hlam hε hν0 hthr hδ
  refine ⟨t₁, h1, fun η hη => ?_⟩
  obtain ⟨κ₀, hκ₀, Hκ⟩ := H η hη
  obtain ⟨h0, h2, h3⟩ := Hκ κ₀ hκ₀ le_rfl
  exact ⟨_, ⟨_, _, hy.mul κ₀, rfl⟩, startOf_admissible hb hL hlam hε hν0 (hy.mul κ₀), h0, h2, h3⟩

/-- A finite exponential moment gives a finite second moment. -/
theorem integrable_sq_of_exp {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun u => Real.exp (c * |u|)) ν) : Integrable (fun u => u ^ 2) ν := by
  refine (hexp.const_mul (2 / c ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg u))
  have h2 : (c * |u|) ^ 2 / 2 ≤ Real.exp (c * |u|) := by nlinarith [mul_nonneg hc.le (abs_nonneg u)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_pow, sq_abs] at h2
  linarith

/-- **Theorem 4, second part.** -/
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
  have hε' : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀ := hε.imp_left fun h => ⟨h, integrable_sq_of_exp hc hexp⟩
  obtain ⟨t₁, h1, y, ez, hy, H⟩ := bound_optimal_small (n := n) hb hL hlam hε' hν0 hthr hδ
  refine ⟨t₁, h1, fun η hη => ?_⟩
  obtain ⟨κ₀, hκ₀, Hκ⟩ := H η hη
  obtain ⟨κ₁, hκ₁, Hs⟩ := solution_exists_small hb hL hlam hε hc hexp hν0 hy h1
  have hm : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  obtain ⟨h0, h2, h3⟩ := Hκ _ hm (min_le_left _ _)
  obtain ⟨Φ, ρ, hsol, hcont⟩ := Hs _ ((abs_of_pos hm).trans_le (min_le_right _ _))
  exact ⟨_, ⟨_, _, hy.mul _, rfl⟩, startOf_admissible hb hL hlam hε' hν0 (hy.mul _), h0, h2, h3, Φ, ρ, hsol, hcont⟩

end WeibelThreshold
