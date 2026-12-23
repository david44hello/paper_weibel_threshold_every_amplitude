-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearNear.lean - the nonlinear estimate: solutions with a small budget stay close to the uniform state, in all norms that the pairing needs
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearRate
public import WeibelThreshold.OptimalNonlinearMax

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam t₁ L : ℝ} {g : Measure ℝ}

/-- The threshold theorem as a property of the energy law and of `g`: the field energy is at most the budget divided by `γ`. -/
def Controlled (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L lam γ : ℝ) : Prop :=
  ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), IsSolution1 ε g L lam I Φ ρ → ∀ t ∈ I,
    Φ.energy I L lam t ≤ budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) / γ

/-- **Uniform bounds.** With a budget of at most `C₀ c²` the deviation is at most `M c`, and `M` does not depend on the amplitude. -/
theorem exists_near (hS : Setting n ε h k b g S) (hL : 0 < L) (hlam : 0 < lam) (ht₁ : 0 < t₁) {γ : ℝ} (hγ : 0 < γ) (hctl : Controlled ε b g L lam γ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ, 0 < c → ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), IsSolution1 ε g L lam I Φ ρ → t₁ ∈ I →
      (∀ i, ∀ t ∈ I, ∀ x, Φ.Et i t x = 0) → (∀ i, ∀ t ∈ I, ∀ x, Φ.Bt i t x = 0) → (∀ x, Φ.A 0 x = 0) →
      budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) ≤ C₀ * c ^ 2 → (∀ᵐ P ∂g, ∀ y, ρ 0 (P, y) ≤ Real.exp 2 / partitionFn volume ε b P) →
      Near ε b g L lam I Φ ρ t₁ (M * c) := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have hb := hS.b_pos
  set N₁ := √(2 * C₀ / (γ * lam ^ 2)) with hN₁
  have hN₁0 : 0 < N₁ := Real.sqrt_pos.2 (by positivity)
  have hN₁s : N₁ ^ 2 = 2 * C₀ / (γ * lam ^ 2) := Real.sq_sqrt (by positivity)
  set D := 2 * b * C₀ + 4 * b ^ 2 * ((t₁ + L) * N₁) ^ 2 * msq g with hD
  have hD0 : 0 ≤ D := by have := msq_nonneg g; positivity
  set M := N₁ + (t₁ + L) * N₁ + √D with hM
  have hs0 := Real.sqrt_nonneg D
  have hTL : 0 ≤ (t₁ + L) * N₁ := by positivity
  refine ⟨M, by positivity, fun c hc I Φ ρ hsol hmem hEt hBt hA hB hmax => ?_⟩
  have hab : Icc 0 t₁ ⊆ I := hsol.interval.out hsol.zero_mem hmem
  have hE : ∀ t ∈ Icc 0 t₁, Φ.energy I L lam t ≤ lam ^ 2 / 2 * (N₁ * c) ^ 2 := fun t ht => by
    refine (hctl I Φ ρ hsol t (hab ht)).trans ((div_le_div_of_nonneg_right hB hγ.le).trans_eq ?_)
    rw [mul_pow, hN₁s]
    field_simp
  have hN0 : 0 ≤ N₁ * c := by positivity
  have hAle : ∀ t ∈ Icc 0 t₁, ∀ x, |Φ.A t x| ≤ (t₁ + L) * (N₁ * c) := fun t ht x => potential_le hL hlam hsol hmem hA hN0 hE ht x
  have hNM : (N₁ * c) ^ 2 ≤ (M * c) ^ 2 := pow_le_pow_left₀ hN0 (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hc.le) 2
  exact
    { sol := hsol
      mem := hmem
      no_Et := hEt
      no_Bt := hBt
      start_A := hA
      A_le := fun t ht x => (hAle t ht x).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hc.le)
      At_sq := fun t ht => (field_squares_le hL hlam hsol (hab ht) (hE t ht)).1.trans hNM
      Ax_sq := fun t ht => (field_squares_le hL hlam hsol (hab ht) (hE t ht)).2.1.trans hNM
      E_sq := fun t ht => (field_squares_le hL hlam hsol (hab ht) (hE t ht)).2.2.trans hNM
      dist := fun t ht => by
        obtain ⟨h1, h2⟩ := distance_le hS hL hsol (hab ht) hB (hAle t ht)
        refine ⟨h1, h2.trans ?_⟩
        have h3 : 2 * b * (C₀ * c ^ 2) + 4 * b ^ 2 * ((t₁ + L) * (N₁ * c)) ^ 2 * msq g = (√D * c) ^ 2 := by
          rw [mul_pow (√D), Real.sq_sqrt hD0, hD]
          ring
        rw [h3]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hc.le) 2
      top := fun t ht => by
        have hm : MeasurableSet {z : ℝ × ℝ × Mom (n + 1) | ρ t z ≤ Real.exp 2 / partitionFn volume ε b z.1} :=
          measurableSet_le (hsol.measurable.comp (measurable_const.prodMk measurable_id)) (measurable_const.div (hS.law.measurable_partitionFn.comp measurable_fst))
        refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
        filter_upwards [OneDim.ae_regularAt hsol, hmax] with P hP h1
        exact density_le_max hS.energy hL hsol hP h1 (hab ht) ht.1 }

end WeibelThreshold.OptNL
