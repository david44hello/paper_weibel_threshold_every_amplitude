-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorus.lean - the sharp entropy inequality on the square torus
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.SharpTorusAux3
public import WeibelThreshold.SharpTorusAux9
public import WeibelThreshold.SharpTorusAux10

@[expose] public section

open MeasureTheory
open scoped Real

namespace WeibelThreshold

theorem marg_entropy_le {p : Circ × Circ → ℝ} (hp : IsDensity torM p) : 0 ≤ entropy torM p - entropy circM (marg p) := by
  simpa using rows_dual hp 0

/-- **Theorem 22, the inequality.** -/
theorem torus_sharp {p : Circ × Circ → ℝ} (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
      torusEnergy p ≤ entropy torM p + 5 / 12 * entropy torM p ^ 2 := by
  refine ⟨(torus_entropy_inequality hp).1, ?_⟩
  have hd := entropy_nonneg (marg_isDensity hp)
  have ht := marg_entropy_le hp
  have hplain := fun (W : ℝ) (hW0 : 0 ≤ W) (hW : 4.1 * entropy circM (marg p) ≤ W ^ 2 + 2.05 * W) =>
    torus_sum_le hp (row_zero_le hp) (rows_plain hp hW0 hW)
  have hmid := fun (hd4 : entropy circM (marg p) ≤ 1 / 4) (W : ℝ) (hW0 : 0 ≤ W) (hW : 4.1 * entropy circM (marg p) ≤ W ^ 2 + 2.05 * W) =>
    torus_sum_le hp (row_zero_gain hp hd4) (rows_plain hp hW0 hW)
  have hgain := fun (W Λ l0 : ℝ) => rows_gain (W := W) (Λ := Λ) (l0 := l0) hp
  have hz := row_zero_gain hp
  have hD : entropy torM p = entropy circM (marg p) + (entropy torM p - entropy circM (marg p)) := by ring
  rw [torusEnergy, hD]
  set d := entropy circM (marg p) with hdd
  set t := entropy torM p - d with htd
  by_cases hfar : t ≤ 0.42 * d ∨ 2.38 * d ≤ t
  · have h1 := hplain (2 * d) (by linarith) (by nlinarith)
    have h2 := chain_far hd ht hfar
    linarith
  rw [not_or, not_le, not_le] at hfar
  obtain ⟨hf1, hf2⟩ := hfar
  have hd0 : 0 < d := by
    rcases hd.eq_or_lt with h | h
    · rw [← h] at hf1 hf2
      linarith
    · exact h
  rcases le_or_gt (1 / 4) d with h4 | h4
  · have h1 := hplain (5 / 3 * d) (by linarith) (by nlinarith)
    have h2 : 5 / 3 * d * t ≤ 5 / 12 * (d + t) ^ 2 := by nlinarith [sq_nonneg (d - t)]
    linarith
  rcases le_or_gt 0.15 d with h15 | h15
  · have h1 := hmid h4.le (1.771 * d) (by linarith) (by nlinarith)
    have h2 := chain_mid (d := d) (t := t) (g := 1.771) (κ := 1 / 6 - 0.13 * d) (by linarith)
    linarith
  rcases le_or_gt (1 / 8) d with h8 | h8
  · have h1 := hmid h4.le (1.8025 * d) (by linarith) (by nlinarith)
    have h2 := chain_mid (d := d) (t := t) (g := 1.8025) (κ := 1 / 6 - 0.13 * d) (by linarith)
    linarith
  rcases le_or_gt d 0.06 with h6 | h6
  · obtain ⟨α, hα, hα0, hrows⟩ := hgain (2 * d - 1.75 * d ^ 2) (1 / 4 + 3.16 * d) (1 + 1.89 * d) (by nlinarith)
      (by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 h6), pow_nonneg hd 4]) (by linarith) (by nlinarith) (by linarith) (by linarith)
      (by nlinarith) (by nlinarith [mul_nonneg hd (sub_nonneg.2 h6), pow_nonneg hd 3, pow_nonneg hd 4]) ht (by linarith)
    have h1 := torus_sum_le hp (hz h4.le) hrows
    refine h1.trans (chain_near hd0 h6 hf1.le hf2.le rfl (l0 := 1 + 1.89 * d) (σ := 1.2) (τ := 0.145) (by nlinarith) hα0
      (by rw [hα]; exact alpha_one hd h6) (by nlinarith [mul_nonneg hd (sub_nonneg.2 h6)]) fun ρ h1 h2 => poly_one h1 h2)
  · obtain ⟨α, hα, hα0, hrows⟩ := hgain (2 * d - 1.58 * d ^ 2) (0.2987 + 1.34 * d) (1 + 1.8 * d) (by nlinarith)
      (by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 h8.le), pow_nonneg hd 4]) (by linarith) (by nlinarith) (by linarith) (by linarith)
      (by nlinarith [sq_nonneg (d - 0.09)]) (by nlinarith [mul_nonneg hd (sub_nonneg.2 h8.le), pow_nonneg hd 3, pow_nonneg hd 4]) ht (by linarith)
    have h1 := torus_sum_le hp (hz h4.le) hrows
    refine h1.trans (chain_near hd0 h8.le hf1.le hf2.le rfl (l0 := 1 + 1.8 * d) (σ := 0.57) (τ := 0.16) (by nlinarith) hα0
      (by rw [hα]; exact alpha_two h6.le h8.le) (by nlinarith [mul_nonneg hd (sub_nonneg.2 h8.le)]) fun ρ h1 h2 => poly_two h1 h2)

/-- **Theorem 22, optimality.** Neither coefficient can be lowered while the other one is kept. -/
theorem torus_sharp_optimal :
    (∀ c : ℝ, c < 1 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ c * entropy torM p + 5 / 12 * entropy torM p ^ 2 < torusEnergy p) ∧
      ∀ c : ℝ, c < 5 / 12 → ∃ p : Circ × Circ → ℝ, IsDensity torM p ∧ entropy torM p + c * entropy torM p ^ 2 < torusEnergy p :=
  ⟨fun _ hc => optimal_linear hc, fun _ hc => optimal_square hc⟩

end WeibelThreshold
