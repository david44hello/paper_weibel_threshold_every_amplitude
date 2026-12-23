-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchProfile.lean - the budget of two cold beams as a functional of two profiles on the circle
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.PinchState

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.Pinch

/-- The budget in units of the temperature `1/b`, for beams with the drifts `-v₁`, `v₂`, densities `1 + P f` and potential `A` in units of `b^{-1/2}`,
as functions of `k x`. The number `K` stands for `(kλ)²`. -/
noncomputable def profileBudget (K v₁ v₂ : ℝ) (f A : ℝ → ℝ) : ℝ :=
  K / 2 * mean (2 * π) (fun x => deriv A x ^ 2) + 1 / 2 * mean (2 * π) (fun x => A x ^ 2) - v₁ * v₂ * mean (2 * π) (fun x => f x * A x)
    + (v₂ / (v₁ + v₂) * mean (2 * π) (fun x => ent (-v₁ * f x)) + v₁ / (v₁ + v₂) * mean (2 * π) (fun x => ent (v₂ * f x)))

theorem mean_comp_scale {L : ℝ} (hL : 0 < L) (G : ℝ → ℝ) : mean L (fun x => G (2 * π / L * x)) = mean (2 * π) G := by
  rw [← mean_rescale hL (fun x => G (2 * π / L * x))]
  congr 1
  funext t
  congr 1
  field_simp

theorem periodic_comp_scale {L : ℝ} (hL : 0 < L) {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) : Function.Periodic (fun x => G (2 * π / L * x)) L := by
  intro x
  have h : 2 * π / L * (x + L) = 2 * π / L * x + 2 * π := by field_simp
  simp only [h, hG _]

section

variable {b lam L v₁ v₂ K : ℝ} {f A : ℝ → ℝ}

theorem scale_mul (hb : 0 < b) (v y : ℝ) : v / √b * (√b * y) = v * y := by
  have : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  field_simp

/-- The budget of the scaled state is the functional of its profiles. -/
theorem budget_profile (d : ℕ) (hb : 0 < b) (hL : 0 < L) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hf : Continuous f) (hA : ContDiff ℝ 2 A)
    (hf0 : mean (2 * π) f = 0) (h₁ : ∀ x, 0 ≤ 1 + -v₁ * f x) (h₂ : ∀ x, 0 ≤ 1 + v₂ * f x) :
    b * budget (volume : Measure (Mom d)) energyNR b (twoColdBeams (v₁ / √b) (v₂ / √b)) L
        (magneticEnergy1 L lam fun x => A (2 * π / L * x) / √b) (fun x => A (2 * π / L * x) / √b) (pinchState d b fun x => √b * f (2 * π / L * x))
      = profileBudget ((2 * π / L * lam) ^ 2) v₁ v₂ f A := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsq : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hAc : Continuous A := hA.continuous
  have hf0' : mean L (fun x => √b * f (2 * π / L * x)) = 0 := by
    rw [mean_const_mul, mean_comp_scale hL, hf0, mul_zero]
  have hneg : ∀ y : ℝ, -(v₁ / √b) * (√b * y) = -v₁ * y := fun y => by rw [← neg_div, scale_mul hb]
  have hderiv : ∀ x, deriv (fun x => A (2 * π / L * x) / √b) x ^ 2 = (2 * π / L) ^ 2 / b * (fun t => deriv A t ^ 2) (2 * π / L * x) := by
    intro x
    have h : HasDerivAt (fun x => A (2 * π / L * x) / √b) (deriv A (2 * π / L * x) * (2 * π / L * 1) / √b) x :=
      (((hA.differentiable (by norm_num)) _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul (2 * π / L))).div_const _
    rw [h.deriv, div_pow, hsq]
    ring
  have hA2 : ∀ x, (A (2 * π / L * x) / √b) ^ 2 = 1 / b * (fun t => A t ^ 2) (2 * π / L * x) := by
    intro x
    rw [div_pow, hsq]
    ring
  have hfA : ∀ x, √b * f (2 * π / L * x) * (A (2 * π / L * x) / √b) = (fun t => f t * A t) (2 * π / L * x) := by
    intro x
    simp only
    field_simp
  have hu : v₁ / √b * (v₂ / √b) = v₁ * v₂ / b := by rw [div_mul_div_comm, ← sq, hsq]
  have hw₁ : v₂ / √b / (v₁ / √b + v₂ / √b) = v₂ / (v₁ + v₂) := by field_simp
  have hw₂ : v₁ / √b / (v₁ / √b + v₂ / √b) = v₁ / (v₁ + v₂) := by field_simp
  rw [budget_pinchState d hb hL (div_pos hv₁ hsb) (div_pos hv₂ hsb) (by fun_prop) (by fun_prop) hf0' (fun x => by rw [hneg]; exact h₁ _)
    (fun x => by rw [scale_mul hb]; exact h₂ _), magneticEnergy1, hu, hw₁, hw₂]
  simp_rw [hderiv, hA2, hfA, hneg, scale_mul hb]
  rw [mean_const_mul, mean_const_mul, mean_comp_scale hL (fun t => deriv A t ^ 2), mean_comp_scale hL (fun t => A t ^ 2), mean_comp_scale hL (fun t => f t * A t),
    mean_comp_scale hL (fun t => ent (-v₁ * f t)), mean_comp_scale hL (fun t => ent (v₂ * f t)), profileBudget]
  field_simp

/-- The scaled state is a neutral state. -/
theorem isNeutralState1_profile (d : ℕ) (hb : 0 < b) (hL : 0 < L) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hf : ContDiff ℝ 1 f) (hA : ContDiff ℝ 2 A)
    (hfp : Function.Periodic f (2 * π)) (hAp : Function.Periodic A (2 * π)) (hf0 : mean (2 * π) f = 0)
    (h₁ : ∀ x, 0 ≤ 1 + -v₁ * f x) (h₂ : ∀ x, 0 ≤ 1 + v₂ * f x) :
    IsNeutralState1 (energyNR (d := d)) (twoColdBeams (v₁ / √b) (v₂ / √b)) L (fun x => A (2 * π / L * x) / √b)
      (pinchState d b fun x => √b * f (2 * π / L * x)) := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  refine isNeutralState1_pinchState d hb hL (div_pos hv₁ hsb) (div_pos hv₂ hsb) (contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id)))
    ((hA.comp (contDiff_const.mul contDiff_id)).div_const _) (fun x => ?_) (fun x => ?_) ?_ (fun x => ?_) (fun x => ?_)
  · have := periodic_comp_scale hL hfp x
    simp only at this ⊢
    rw [this]
  · have := periodic_comp_scale hL hAp x
    simp only at this ⊢
    rw [this]
  · rw [mean_const_mul, mean_comp_scale hL, hf0, mul_zero]
  · rw [← neg_div, scale_mul hb]
    exact h₁ _
  · rw [scale_mul hb]
    exact h₂ _

/-- **Reduction to profiles.** If the functional is negative at `K ≥ 0`, there are a wavelength with `(kλ)² > K` and a neutral state of negative budget. -/
theorem exists_state_of_profile (d : ℕ) (hb : 0 < b) (hlam : 0 < lam) (hK : 0 ≤ K) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hf : ContDiff ℝ 1 f)
    (hA : ContDiff ℝ 2 A) (hfp : Function.Periodic f (2 * π)) (hAp : Function.Periodic A (2 * π)) (hf0 : mean (2 * π) f = 0)
    (h₁ : ∀ x, 0 ≤ 1 + -v₁ * f x) (h₂ : ∀ x, 0 ≤ 1 + v₂ * f x) (hneg : profileBudget K v₁ v₂ f A < 0) :
    ∃ L : ℝ, 0 < L ∧ K < (2 * π / L * lam) ^ 2 ∧ ∃ (A' : ℝ → ℝ) (ρ : ℝ × ℝ × Mom d → ℝ),
      IsNeutralState1 (energyNR (d := d)) (twoColdBeams (v₁ / √b) (v₂ / √b)) L A' ρ ∧
        budget volume energyNR b (twoColdBeams (v₁ / √b) (v₂ / √b)) L (magneticEnergy1 L lam A') A' ρ < 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = mean (2 * π) (fun x => deriv A x ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ mean_nonneg (by positivity) fun x => sq_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = -profileBudget K v₁ v₂ f A := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = m / (M + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδM : δ * M ≤ m := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hr : 0 < √(K + δ) := Real.sqrt_pos.2 (by linarith)
  have hL : 0 < 2 * π * lam / √(K + δ) := by positivity
  have hk : (2 * π / (2 * π * lam / √(K + δ)) * lam) ^ 2 = K + δ := by
    have : 2 * π / (2 * π * lam / √(K + δ)) * lam = √(K + δ) := by field_simp
    rw [this, Real.sq_sqrt (by linarith)]
  refine ⟨2 * π * lam / √(K + δ), hL, by rw [hk]; linarith, _, _, isNeutralState1_profile d hb hL hv₁ hv₂ hf hA hfp hAp hf0 h₁ h₂, ?_⟩
  refine neg_of_mul_neg_right (a := b) ?_ hb.le
  rw [budget_profile d hb hL hv₁ hv₂ hf.continuous hA hf0 h₁ h₂, hk]
  have h : profileBudget (K + δ) v₁ v₂ f A = profileBudget K v₁ v₂ f A + δ / 2 * M := by
    rw [hM]
    unfold profileBudget
    ring
  rw [h]
  linarith

end

end WeibelThreshold.Pinch
