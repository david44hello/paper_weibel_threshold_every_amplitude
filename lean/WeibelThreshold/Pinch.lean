-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Pinch.lean - the number 3/2 in the theorem for every momentum distribution is optimal
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.PinchSmall

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-- **Theorem 19(c).** The number `3/2` is optimal. -/
theorem three_halves_optimal (n : ℕ) {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs0 : 0 < s) (hs : s < 3 / 2) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧ max (s - 1) 0 < (2 * π / L * lam) ^ 2 ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  have h : Pinch.HasProfile (max (s - 1) 0) s := by
    rcases le_or_gt s 1 with h1 | h1
    · rw [max_eq_right (by linarith)]
      exact Pinch.hasProfile_zero hs0
    · rw [max_eq_left (by linarith)]
      exact Pinch.hasProfile_sub_one h1 hs
  obtain ⟨v₁, v₂, hv₁, hv₂, hv, f, A, hf, hA, hfp, hAp, hf0, h₁, h₂, hneg⟩ := h
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsq : √b ^ 2 = b := Real.sq_sqrt hb.le
  refine ⟨v₁ / √b, v₂ / √b, div_pos hv₁ hsb, div_pos hv₂ hsb, ?_,
    Pinch.exists_state_of_profile (n + 1) hb hlam (le_max_right _ _) hv₁ hv₂ hf hA hfp hAp hf0 h₁ h₂ hneg⟩
  rw [integral_twoColdBeams (div_pos hv₁ hsb) (div_pos hv₂ hsb), ← hv, neg_sq, div_pow, div_pow, hsq]
  field_simp

end WeibelThreshold
