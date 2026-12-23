-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearMax.lean - the nonlinear estimate: the maximum of the density does not grow
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBasic

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold.OptNL

/-- A bounded `C¹` function that is zero up to `C` and positive above. -/
noncomputable def above (C r : ℝ) : ℝ := max 0 (r - C) ^ 2 / (1 + max 0 (r - C) ^ 2)

theorem above_nonneg (C r : ℝ) : 0 ≤ above C r := by unfold above; positivity

theorem above_le_one (C r : ℝ) : above C r ≤ 1 := by
  unfold above
  rw [div_le_one (by positivity)]
  linarith

theorem above_eq_zero {C r : ℝ} (h : r ≤ C) : above C r = 0 := by simp [above, max_eq_left (sub_nonpos.2 h)]

theorem le_of_above {C r : ℝ} (h : above C r = 0) : r ≤ C := by
  by_contra hcon
  have h1 : 0 < r - C := by linarith [not_le.1 hcon]
  have h2 : 0 < above C r := by
    unfold above
    rw [max_eq_right h1.le]
    positivity
  exact h2.ne' h

theorem hasDerivAt_above (C r : ℝ) : HasDerivAt (above C) (2 * max 0 (r - C) / (1 + max 0 (r - C) ^ 2) ^ 2) r := by
  have h1 : HasDerivAt (fun r : ℝ => max 0 (r - C) ^ 2) (2 * max 0 (r - C)) r :=
    (HasDerivAt.comp (h₂ := fun s : ℝ => max 0 s ^ 2) (h := fun r : ℝ => r - C) r (hasDerivAt_max_sq (r - C)) ((hasDerivAt_id r).sub_const C)).congr_deriv (mul_one _)
  have h2 : (1 : ℝ) + max 0 (r - C) ^ 2 ≠ 0 := by positivity
  exact (h1.div (h1.const_add 1) h2).congr_deriv (by field_simp; ring)

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} {I : Set ℝ} {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- **Maximum principle.** The density at one canonical momentum stays below the maximum of the start. -/
theorem density_le_max (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {P : ℝ} (hP : OneDim.RegularAt ε L I Φ ρ P) {C : ℝ}
    (hC : ∀ y, ρ 0 (P, y) ≤ C) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) : ∀ᵐ y ∂(boxMeasure L).prod volume, ρ t (P, y) ≤ C := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  have hab : Icc 0 t ⊆ I := hsol.interval.out hsol.zero_mem ht
  obtain ⟨C', hC'⟩ := OneDim.exists_force_growth hK hL hsol hab P
  have hD := OneDim.particleData_isDensity hL hK hsol hab hP hC'
  have hcd : Continuous fun r : ℝ => 2 * max 0 (r - C) / (1 + max 0 (r - C) ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  have h1 := hD.integral_comp_eq hL one_pos ht0 (h := above C) (fun r _ => hasDerivAt_above C r) hcd.continuousOn (C := 1)
    (fun r _ => by rw [abs_of_nonneg (above_nonneg C r)]; exact above_le_one C r) (Or.inl ⟨rfl, rfl⟩)
  have h2 : ∀ y : (ℝ × ℝ) × Mom (n + 1), above C (ρ 0 (P, y.1.1, y.2)) * ρ 0 (P, y.1.1, y.2) = 0 := fun y => by rw [above_eq_zero (hC _), zero_mul]
  have h3 : ∫ y : (ℝ × ℝ) × Mom (n + 1), above C (ρ t (P, y.1.1, y.2)) * ρ t (P, y.1.1, y.2) ∂rectPhase (n + 1) L 1 = 0 := by
    refine h1.trans ?_
    change ∫ y : (ℝ × ℝ) × Mom (n + 1), above C (ρ 0 (P, y.1.1, y.2)) * ρ 0 (P, y.1.1, y.2) ∂rectPhase (n + 1) L 1 = 0
    simp only [h2, integral_zero]
  have hac : Continuous (above C) := continuous_iff_continuousAt.2 fun r => (hasDerivAt_above C r).continuousAt
  have hρc : Continuous fun y : ℝ × Mom (n + 1) => ρ t (P, y) := OneDim.continuous_at_time hP.smooth ht
  have hfc : Continuous fun y : ℝ × Mom (n + 1) => above C (ρ t (P, y)) * ρ t (P, y) := (hac.comp hρc).mul hρc
  rw [OneDim.integral_drop hL (f := fun y : ℝ × Mom (n + 1) => above C (ρ t (P, y)) * ρ t (P, y)) hfc] at h3
  have hi : Integrable (fun y : ℝ × Mom (n + 1) => above C (ρ t (P, y)) * ρ t (P, y)) ((boxMeasure L).prod volume) := by
    have hρi : Integrable (fun y : ℝ × Mom (n + 1) => ρ t (P, y)) ((boxMeasure L).prod volume) := by
      by_contra hcon
      have := hP.mass t ht
      rw [integral_undef hcon] at this
      exact zero_ne_one this
    exact hρi.bdd_mul (c := 1) (hac.comp hρc).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (above_nonneg C _)]; exact above_le_one C _)
  have h4 := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (above_nonneg C _) (hsol.nonneg t ht _)) hi).1 h3
  have hC0 : 0 ≤ C := (hsol.nonneg 0 hsol.zero_mem _).trans (hC (0, 0))
  filter_upwards [h4] with y hy
  rcases mul_eq_zero.1 hy with h5 | h5
  · exact le_of_above h5
  · rw [h5]; exact hC0

end WeibelThreshold.OptNL
