-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux9.lean - the sum over the rows of a density on the torus
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux7
public import WeibelThreshold.SharpTorusAux8

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

variable {p : Circ × Circ → ℝ}

/-- `∑_k` from the row `n = 0` and the rows `n ≥ 1`. -/
theorem torus_sum_le (hp : IsDensity torM p) {H B : ℝ}
    (hH : ∀ N : ℕ, ∑ j ∈ range N, (1 : ℝ) / (((j : ℝ) + 1) ^ 2) * ‖coeff2 p ((j : ℤ) + 1) 0‖ ^ 2 ≤ H)
    (hB : ∀ N : ℕ, ∑ j ∈ range N, ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) * ‖coeff2 p m ((j + 1 : ℕ) : ℤ)‖ ^ 2 ≤ B) :
    1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ H + B := by
  set t : ℤ → ℤ → ℝ := fun n m => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2 with ht
  have ht0 : ∀ n m, 0 ≤ t n m := fun n m => by simp only [ht]; positivity
  have htneg : ∀ n m, t (-n) (-m) = t n m := by
    intro n m
    simp only [ht]
    rw [coeff2_neg, RCLike.norm_conj]
    push_cast
    ring
  -- row 0
  have hrow0 := sum_even_le (F := t 0) (ht0 0) (fun m => by simpa using htneg 0 m) (B := H) fun N => by
    have h := hH N
    simp only [ht]
    push_cast
    simpa using h
  have ht00 : t 0 0 = 0 := by simp [ht]
  -- rows n ≠ 0
  set U : ℤ → ℝ := fun n => ∑' m, t n m with hU
  have hUeven : ∀ n, U (-n) = U n := by
    intro n
    simp only [hU]
    rw [← (Equiv.neg ℤ).tsum_eq (t (-n))]
    exact tsum_congr fun m => htneg n m
  have hrows : ∀ N : ℕ, ∑ j ∈ range N, U ((j : ℤ) + 1) ≤ B := by
    intro N
    have h := hB N
    simp only [hU, ht]
    push_cast at h ⊢
    exact h
  have hUs := sum_even_le (F := U) (fun n => tsum_nonneg (ht0 n)) hUeven hrows
  have htsum : ∀ n, Summable (t n) := by
    intro n
    rcases lt_trichotomy n 0 with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      have h1 : Summable (t ((k + 1 : ℕ) : ℤ)) := row_summable hp (by omega)
      have h2 := (Equiv.neg ℤ).summable_iff.2 h1
      refine h2.congr fun m => ?_
      have := htneg ((k + 1 : ℕ) : ℤ) (-m)
      rw [neg_neg] at this
      exact this.symm
    · rw [h]
      exact hrow0.1
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      exact row_summable hp (by omega)
  have hS : Summable fun z : ℤ × ℤ => t z.1 z.2 := (summable_prod_of_nonneg fun z => ht0 _ _).2 ⟨htsum, hUs.1⟩
  have hS' : Summable fun z : ℤ × ℤ => t z.2 z.1 := (Equiv.prodComm ℤ ℤ).summable_iff.2 hS
  have hform : (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) = fun z : ℤ × ℤ => t z.2 z.1 := by
    ext z
    simp only [ht]
    ring
  rw [hform]
  have h1 : ∑' z : ℤ × ℤ, t z.2 z.1 = ∑' n, U n := by
    rw [← hS.tsum_prod' htsum]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq fun z : ℤ × ℤ => t z.1 z.2
  have h2 : U 0 ≤ 2 * H := by
    have := hrow0.2
    rw [ht00] at this
    linarith
  rw [h1]
  linarith [hUs.2]

/-- The sum over the rows with the weights `1/n`. -/
theorem rows_dual (hp : IsDensity torM p) (N : ℕ) :
    ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ∫ x, marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 ∂circM
      ≤ entropy torM p - entropy circM (marg p) := by
  have hq := marg_isDensity hp
  set f : ℕ → Circ → ℝ := fun j x => marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 with hf
  have hfi : ∀ j, Integrable (f j) circM := by
    intro j
    refine hq.integrable_mul (((measurable_part hp _).norm.div (measurable_marg hp)).pow_const 2) (K := 1 ^ 2) fun x => ?_
    rw [abs_pow, abs_of_nonneg (div_nonneg (norm_nonneg _) (marg_nonneg hp x))]
    have := div_le_one_of_le₀ (norm_part_le hp ((j : ℤ) + 1) x) (marg_nonneg hp x)
    have h0 := div_nonneg (norm_nonneg (part p ((j : ℤ) + 1) x)) (marg_nonneg hp x)
    gcongr
  have h2 : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ∫ x, f j x ∂circM = ∫ x, ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * f j x ∂circM := by
    rw [integral_finset_sum _ fun j _ => (hfi j).const_mul _]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul]
  have h3 : entropy torM p = ∫ x, ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM ∂circM := integral_prod _ hp.finite_entropy
  rw [h2, h3, entropy, ← integral_sub (fiber_entropy_integrable hp) hq.finite_entropy]
  refine integral_mono_ae (integrable_finset_sum _ fun j _ => (hfi j).const_mul _)
    ((fiber_entropy_integrable hp).sub hq.finite_entropy) ?_
  filter_upwards [fiber_bounds hp] with x hx
  exact hx.2 N

/-- The mean of `|r̂_n|²` with the weight `q`. -/
noncomputable def rowF (p : Circ × Circ → ℝ) (j : ℕ) : ℝ := ∫ x, marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 ∂circM

theorem rowF_nonneg (hp : IsDensity torM p) (j : ℕ) : 0 ≤ rowF p j :=
  integral_nonneg fun x => mul_nonneg (marg_nonneg hp x) (sq_nonneg _)

/-- The rows without a gain. -/
theorem rows_plain (hp : IsDensity torM p) {W : ℝ} (hW0 : 0 ≤ W) (hW : 4.1 * entropy circM (marg p) ≤ W ^ 2 + 2.05 * W) (N : ℕ) :
    ∑ j ∈ range N, ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) * ‖coeff2 p m ((j + 1 : ℕ) : ℤ)‖ ^ 2
      ≤ (1 + W) * (entropy torM p - entropy circM (marg p)) := by
  have hsp := spectral_one (marg_isDensity hp) hW0 hW
  have h := mul_le_mul_of_nonneg_left (rows_dual hp N) (by linarith : 0 ≤ 1 + W)
  refine le_trans ?_ h
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (row_le_one hp (n := j + 1) (by omega) (by linarith) hsp).trans (le_of_eq ?_)
  push_cast
  ring

/-- `Θ(t - κ t²) ≥ t` for `κ = α - 0.13 t`, `α = (1-c)/2 ≤ 1/6`. -/
theorem theta_gain {cc t : ℝ} (hc0 : 2 / 3 ≤ cc) (hc1 : cc < 1) (ht0 : 0 ≤ t) (hκ : 0.13 * t ≤ (1 - cc) / 2) (ht1 : t ≤ 1) :
    0 ≤ t - ((1 - cc) / 2 - 0.13 * t) * t ^ 2 ∧ t ≤ gainTheta cc (t - ((1 - cc) / 2 - 0.13 * t) * t ^ 2) := by
  set α := (1 - cc) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hα1 : α ≤ 1 / 6 := by rw [hα]; linarith
  set z := t - (α - 0.13 * t) * t ^ 2 with hz
  have hκ0 : 0 ≤ α - 0.13 * t := by linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hzt : z ≤ t := by
    have := mul_nonneg hκ0 ht2
    linarith
  have hzl : t - α * t ^ 2 ≤ z := by
    have : 0 ≤ 0.13 * t * t ^ 2 := by positivity
    rw [hz]
    linarith
  have hl0 : 0 ≤ t - α * t ^ 2 := by
    have h1 : α * t ≤ 1 := by nlinarith
    have h2 : 0 ≤ t * (1 - α * t) := mul_nonneg ht0 (by linarith)
    linarith
  have hz0 : 0 ≤ z := hl0.trans hzl
  refine ⟨hz0, ?_⟩
  have h := theta_lower (by linarith : 0 < cc) hc1 hz0
  have h1 : (1 - cc) = 2 * α := by rw [hα]; ring
  rw [← hα, h1] at h
  have hz2 : t ^ 2 - 2 * α * t ^ 3 ≤ z ^ 2 := by
    calc t ^ 2 - 2 * α * t ^ 3 ≤ (t - α * t ^ 2) ^ 2 := by nlinarith [sq_nonneg (α * t ^ 2)]
      _ ≤ z ^ 2 := by gcongr
  have hz3 : z ^ 3 ≤ t ^ 3 := by gcongr
  have h2 := mul_le_mul_of_nonneg_left hz2 hα0.le
  have h3 := mul_le_mul_of_nonneg_left hz3 (by positivity : 0 ≤ α * (1 + 2 * α) / 3)
  have h4 : 0 ≤ t ^ 3 * (0.13 - 2 * α ^ 2 - α * (1 + 2 * α) / 3) := mul_nonneg ht3 (by nlinarith)
  have h5 : z = t - α * t ^ 2 + 0.13 * t ^ 3 := by rw [hz]; ring
  refine le_trans ?_ h
  have h6 : z + α * z ^ 2 - α * (1 + 2 * α) / 3 * z ^ 3 ≥ t := by
    nlinarith
  exact h6

/-- The row `n = 0` with a gain, for `d = D(q) ≤ 1/4`. -/
theorem row_zero_gain (hp : IsDensity torM p) (hd : entropy circM (marg p) ≤ 1 / 4) (N : ℕ) :
    ∑ j ∈ range N, (1 : ℝ) / (((j : ℝ) + 1) ^ 2) * ‖coeff2 p ((j : ℤ) + 1) 0‖ ^ 2
      ≤ entropy circM (marg p) - (1 / 6 - 0.13 * entropy circM (marg p)) * entropy circM (marg p) ^ 2 := by
  have hq := marg_isDensity hp
  have hd0 := entropy_nonneg hq
  set d := entropy circM (marg p) with hdd
  have hg := theta_gain (cc := 2 / 3) (t := d) le_rfl (by norm_num) hd0 (by linarith) (by linarith)
  have e : ((1 : ℝ) - 2 / 3) / 2 = 1 / 6 := by norm_num
  rw [e] at hg
  refine le_trans (le_of_eq ?_) (dual_weight_le hq (by norm_num) (by norm_num) isWeight_sq hg.1 hg.2 N)
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∫ x, (marg p x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM = coeff2 p ((j : ℤ) + 1) 0 := by
    rw [← fourierCoeff_marg hp, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [← fourier_neg_nat (j + 1) x, mul_comm]
    push_cast
    rfl
  rw [h1]
  push_cast
  rfl

/-- The rows `n ≥ 1` with a gain. `Λ` bounds the norm of the second kernel, `l0 ≤ 1 + W`, and the weights are `1`, `Λ/l0`, `2/(3n)`. -/
theorem rows_gain (hp : IsDensity torM p) {W Λ l0 : ℝ} (hW0 : 0 ≤ W) (hW : 4.1 * entropy circM (marg p) ≤ W ^ 2 + 2.05 * W)
    (hl0 : 1 ≤ l0) (hlW : l0 ≤ 1 + W) (h1 : l0 / 4 ≤ Λ) (h2 : Λ ≤ 2 / 5 * l0) (hΛ : 3.1535 * entropy circM (marg p) ≤ Λ * (Λ * 4 - 1))
    (h3 : 9 * 3.1535 * entropy circM (marg p) ≤ 4 * (1 + W) ^ 2 - 2 * (1 + W))
    (ht0 : 0 ≤ entropy torM p - entropy circM (marg p)) (ht : entropy torM p - entropy circM (marg p) ≤ 3 / 10) :
    ∃ α : ℝ, l0 * α = l0 / 2 - l0 ^ 2 / (4 * (l0 - Λ)) ∧ 0 ≤ α ∧ ∀ N : ℕ,
      ∑ j ∈ range N, ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) * ‖coeff2 p m ((j + 1 : ℕ) : ℤ)‖ ^ 2
        ≤ (1 + W) * ((entropy torM p - entropy circM (marg p)) - (α - 0.13 * (entropy torM p - entropy circM (marg p)))
            * (entropy torM p - entropy circM (marg p)) ^ 2) := by
  have hq := marg_isDensity hp
  set d := entropy circM (marg p) with hd
  set t := entropy torM p - d with htd
  set w := Λ / l0 with hw
  have hl00 : 0 < l0 := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hw1 : 1 / 4 ≤ w := by rw [hw, le_div_iff₀ hl00]; linarith
  have hw2 : w ≤ 2 / 5 := by rw [hw, div_le_iff₀ hl00]; linarith
  have hlΛ : 0 < l0 - Λ := by linarith
  set cc := 1 / (2 * (1 - w)) with hcc
  have hw3 : 0 < 1 - w := by linarith
  have hc0 : 2 / 3 ≤ cc := by rw [hcc, le_div_iff₀ (by positivity)]; linarith
  have hc1 : cc ≤ 5 / 6 := by rw [hcc, div_le_iff₀ (by positivity)]; linarith
  have hg := theta_gain hc0 (by linarith : cc < 1) ht0 (by linarith) (by linarith)
  refine ⟨(1 - cc) / 2, ?_, by linarith, fun N => ?_⟩
  · rw [hcc, hw]
    have : l0 - Λ ≠ 0 := hlΛ.ne'
    have h4 : 1 - Λ / l0 = (l0 - Λ) / l0 := by field_simp
    rw [h4]
    field_simp
    ring
  have hrow := rows_weight hp (by linarith : 0 < cc) (by linarith) (isWeight_lin hw1 hw2) hg.1 hg.2 N
  have hL : 0 < 1 + W := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrow hL.le)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hF : 0 ≤ ∫ x, marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 ∂circM := rowF_nonneg hp j
  rw [← mul_assoc]
  rcases j with _ | _ | j
  · -- the first row
    have h := row_le_one hp (n := 1) le_rfl hL (spectral_one hq hW0 hW)
    simp only [linW]
    simpa using h
  · -- the second row
    have h := row_le_spec hp (n := 2) (by norm_num) hΛ0 (spectral_n hq (ν := ((2 : ℕ) : ℝ) ^ 2) hΛ0 (by push_cast; linarith) (by push_cast; linarith))
    refine h.trans ?_
    have e1 : linW w (0 + 1 + 1) = w := by simp [linW]
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hF
    calc Λ = l0 * w := by rw [hw]; field_simp
      _ ≤ (1 + W) * w := by gcongr
  · -- the rows from the third one on
    set n : ℕ := j + 1 + 1 + 1 with hn
    have hn3 : (3 : ℝ) ≤ n := by
      rw [hn]
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hn0 : (0 : ℝ) < n := by linarith
    have hlam : 0 < (1 + W) * (2 / (3 * (n : ℝ))) := by positivity
    have e2 : (1 + W) * (2 / (3 * (n : ℝ))) * (n : ℝ) ^ 2 = (1 + W) * (2 / 3) * n := by field_simp
    have h := row_le_spec hp (n := n) (by omega) hlam (spectral_n hq (ν := (n : ℝ) ^ 2) hlam (by rw [e2]; nlinarith) (by
      rw [e2]
      have e3 : (1 + W) * (2 / (3 * (n : ℝ))) * ((1 + W) * (2 / 3) * n - 1) = (4 * (1 + W) ^ 2 - 2 * (1 + W) * (3 / n)) / 9 := by
        field_simp
        ring
      rw [e3, le_div_iff₀ (by norm_num)]
      have h5 : 3 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn3
      nlinarith))
    refine h.trans (le_of_eq ?_)
    have e4 : linW w n = 2 / (3 * (n : ℝ)) := by
      rw [linW, if_neg (by omega), if_neg (by omega)]
    rw [e4]
    push_cast
    rfl

end WeibelThreshold
