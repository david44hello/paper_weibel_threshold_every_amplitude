-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux4.lean - the sharper bound for the Fourier coefficients of the square of a real function on the circle
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.DensitySqBound

@[expose] public section

open Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-! ### The constants `C_n` -/

/-- `∑_{k ≤ n} 1/k²`, with the term `k = 0` equal to zero. -/
noncomputable def zetaN (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), 1 / (k : ℝ) ^ 2

/-- `∑_{k ≤ n} 1/k`, with the term `k = 0` equal to zero. -/
noncomputable def harmN (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), 1 / (k : ℝ)

theorem hasSum_zeta_shift (n : ℕ) : HasSum (fun l : ℕ => 1 / ((n : ℝ) + l + 1) ^ 2) (π ^ 2 / 6 - zetaN n) := by
  have h := (hasSum_nat_add_iff' (n + 1)).2 hasSum_zeta_two
  refine h.congr_fun fun l => ?_
  push_cast
  congr 2
  ring

theorem hasSum_telescope (n : ℕ) : HasSum (fun l : ℕ => 1 / ((n : ℝ) + l + 1) - 1 / ((n : ℝ) + l + 2)) (1 / ((n : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h1 : ∀ N : ℕ, ∑ l ∈ range N, (1 / ((n : ℝ) + l + 1) - 1 / ((n : ℝ) + l + 2)) = 1 / ((n : ℝ) + 1) - 1 / (((n + N : ℕ) : ℝ) + 1) := by
      intro N
      have h := sum_range_sub' (fun l : ℕ => 1 / ((n : ℝ) + l + 1)) N
      simp only [Nat.cast_zero, add_zero] at h
      push_cast at h ⊢
      rw [← h]
      refine sum_congr rfl fun l _ => ?_
      congr 2
      ring
    simp_rw [h1]
    have h2 : Tendsto (fun N : ℕ => 1 / (((n + N : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have := (tendsto_add_atTop_iff_nat (f := fun N : ℕ => 1 / ((N : ℝ) + 1)) n).2 tendsto_one_div_add_atTop_nhds_zero_nat
      refine this.congr fun N => ?_
      rw [add_comm N n]
    simpa using h2.const_sub (1 / ((n : ℝ) + 1))
  · intro l
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem hasSum_harm (n : ℕ) : HasSum (fun l : ℕ => 1 / ((l : ℝ) + 1) - 1 / ((n : ℝ) + l + 1)) (harmN n) := by
  induction n with
  | zero => simpa [harmN] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  | succ n ih =>
    have h := ih.add (hasSum_telescope n)
    have e : harmN (n + 1) = harmN n + 1 / ((n : ℝ) + 1) := by
      rw [harmN, sum_range_succ]
      push_cast
      rfl
    rw [e]
    refine h.congr_fun fun l => ?_
    push_cast
    have : (n : ℝ) + 1 + l + 1 = n + l + 2 := by ring
    rw [this]
    ring

/-- The part of `C_n` with both indices positive. -/
theorem sigma_eq {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2
    = 2 / (n : ℝ) ^ 2 * zetaN n + 4 / (n : ℝ) ^ 3 * harmN n - 6 / (n : ℝ) ^ 4 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2
      = 1 / (n : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) ^ 2) + 2 / (n : ℝ) ^ 3 * (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ))
        - ((if k = 0 then 3 / (n : ℝ) ^ 4 else 0) + if k = n then 3 / (n : ℝ) ^ 4 else 0) := by
    intro k hk
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have : ¬ (0 = n) := by omega
      simp only [this, Nat.cast_zero, Nat.sub_zero, if_true, if_false]
      field_simp
      norm_num
    rcases Nat.eq_zero_or_pos (n - k) with h' | h'
    · have h2 : k = n := by omega
      subst h2
      have : ¬ (k = 0) := by omega
      simp only [this, Nat.sub_self, Nat.cast_zero, if_true, if_false]
      field_simp
      norm_num
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hl0 : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [if_neg (by omega), if_neg (by omega)]
    generalize ((n - k : ℕ) : ℝ) = l at *
    rw [hsum] at hn0 ⊢
    field_simp
    ring
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq']
  have h3 : ∑ k ∈ range (n + 1), 1 / ((n - k : ℕ) : ℝ) ^ 2 = zetaN n := by
    simpa only [zetaN, Nat.add_sub_cancel] using sum_range_reflect (fun k : ℕ => 1 / (k : ℝ) ^ 2) (n + 1)
  have h4 : ∑ k ∈ range (n + 1), 1 / ((n - k : ℕ) : ℝ) = harmN n := by
    simpa only [harmN, Nat.add_sub_cancel] using sum_range_reflect (fun k : ℕ => 1 / (k : ℝ)) (n + 1)
  rw [h3, h4, if_pos (by simp), if_pos (by simp)]
  simp only [zetaN, harmN]
  ring

/-- The part of `C_n` with indices of opposite sign. -/
theorem tau_hasSum {n : ℕ} (hn : 1 ≤ n) : HasSum (fun l : ℕ => (1 / ((l : ℝ) + 1) * (1 / ((n : ℝ) + l + 1))) ^ 2)
    (1 / (n : ℝ) ^ 2 * (π ^ 2 / 6 + (π ^ 2 / 6 - zetaN n)) - 2 / (n : ℝ) ^ 3 * harmN n) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 := hasSum_zeta_shift 0
  have h0 : zetaN 0 = 0 := by simp [zetaN]
  rw [h0, sub_zero] at h1
  refine (((h1.add (hasSum_zeta_shift n)).mul_left (1 / (n : ℝ) ^ 2)).sub ((hasSum_harm n).mul_left (2 / (n : ℝ) ^ 3))).congr_fun fun l => ?_
  have hl : (l : ℝ) + 1 ≠ 0 := by positivity
  have hnl : (n : ℝ) + l + 1 ≠ 0 := by positivity
  simp only [Nat.cast_zero, zero_add]
  field_simp
  ring

/-- `n C_n = (2π²/3 - 6/n²)/n`. -/
noncomputable def aC (n : ℕ) : ℝ := 1 / (n : ℝ) * (2 * π ^ 2 / 3 - 6 / (n : ℝ) ^ 2)

theorem aC_zero : aC 0 = 0 := by simp [aC]

theorem sigma_tau {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    (n : ℝ) * (∑ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2
      + 2 * ∑ l ∈ range M, (1 / ((l : ℝ) + 1) * (1 / ((n : ℝ) + l + 1))) ^ 2) ≤ aC n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h := sum_le_hasSum (range M) (fun l _ => by positivity) (tau_hasSum hn)
  rw [sigma_eq hn]
  calc _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 2 * zetaN n + 4 / (n : ℝ) ^ 3 * harmN n - 6 / (n : ℝ) ^ 4
        + 2 * (1 / (n : ℝ) ^ 2 * (π ^ 2 / 6 + (π ^ 2 / 6 - zetaN n)) - 2 / (n : ℝ) ^ 3 * harmN n)) := by gcongr
    _ = _ := by
        rw [aC]
        field_simp
        ring

theorem pi_sq_lt : π ^ 2 < 9.8697 := by nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem aC_le_div {n : ℕ} (hn : 1 ≤ n) : aC n ≤ 6.58 / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  rw [aC, one_div, ← div_eq_inv_mul]
  have : 0 ≤ 6 / (n : ℝ) ^ 2 := by positivity
  gcongr
  linarith [pi_sq_lt]

theorem aC_le_three {n : ℕ} (hn : 3 ≤ n) : aC n ≤ 2 := by
  rcases hn.eq_or_lt with h | h
  · rw [← h, aC]
    norm_num
    linarith [pi_sq_lt]
  · refine (aC_le_div (by omega)).trans ?_
    have : (4 : ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem aC_le_five {n : ℕ} (hn : 5 ≤ n) : aC n ≤ 1.4 := by
  refine (aC_le_div (by omega)).trans ?_
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem aC_le {n : ℕ} (hn : 1 ≤ n) : aC n ≤ 2.6 := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> (rw [aC]; norm_num; linarith [pi_sq_lt])
  · exact (aC_le_three h).trans (by norm_num)

/-- The count of pairs: the largest value of `(j+l) C_{j+l} + |j-l| C_{|j-l|}` is at `j+l = 4`, `|j-l| = 2`. -/
theorem aC_pair {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : aC (i + j) + aC ((i - j) + (j - i)) ≤ 168 / 41 := by
  rcases Nat.lt_or_ge ((i - j) + (j - i)) 3 with h | h
  · rcases Nat.lt_or_ge ((i - j) + (j - i)) 1 with h0 | h0
    · have : (i - j) + (j - i) = 0 := by omega
      rw [this, aC_zero]
      linarith [aC_le (n := i + j) (by omega)]
    rcases Nat.lt_or_ge ((i - j) + (j - i)) 2 with h1 | h1
    · have h2 := aC_le_three (n := i + j) (by omega)
      have h3 : aC 1 ≤ 1 := by
        rw [aC]
        norm_num
        linarith [pi_sq_lt]
      have : (i - j) + (j - i) = 1 := by omega
      rw [this]
      linarith
    · have h2 : (i - j) + (j - i) = 2 := by omega
      rw [h2]
      rcases Nat.lt_or_ge (i + j) 5 with h3 | h3
      · have : i + j = 4 := by omega
        rw [this, aC, aC]
        norm_num
        linarith [pi_sq_lt]
      · linarith [aC_le_five h3, aC_le (n := 2) (by norm_num)]
  · linarith [aC_le_three h, aC_le_five (n := i + j) (by omega)]

/-! ### The square term -/

/-- Two Cauchy-Schwarz estimates added. -/
theorem add_sq_le_mul {A B a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : A ^ 2 ≤ a * x) (h2 : B ^ 2 ≤ b * y) : (A + B) ^ 2 ≤ (a + b) * (x + y) := by
  have h3 : 2 * (A * B) ≤ a * y + b * x := by
    have h4 : (2 * (A * B)) ^ 2 ≤ (a * y + b * x) ^ 2 := by
      have h5 : A ^ 2 * B ^ 2 ≤ (a * x) * (b * y) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (a * y - b * x)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))
  nlinarith

section

variable {e : ℕ → ℂ} {M : ℕ}

/-- Sums over pairs `(i, j)` along `i + j = n` and along `i - j = n`. -/
theorem sum_pairs_diff {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f i j = f j i) (hM : ∀ i j, M < i → f i j = 0) :
    ∑ n ∈ range (2 * M + 1), 2 * ∑ l ∈ range (M + 1), f (n + l) l
      = ∑ i ∈ range (2 * M + 1), ∑ j ∈ range (2 * M + 1), f i j + ∑ i ∈ range (2 * M + 1), f i i := by
  set K := 2 * M + 1 with hK
  have h1 := sum_symm_eq hf K
  have h3 : ∑ i ∈ range K, ∑ j ∈ range (i + 1), f i j = ∑ n ∈ range K, ∑ k ∈ range (n + 1), (fun k m => f (m + k) k) k (n - k) := by
    refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    simp only
    rw [Nat.sub_add_cancel hkn]
  have h4 := sum_antidiag_eq (f := fun k m => f (m + k) k) K fun i j hij => hM _ _ (by omega)
  have h5 : ∑ i ∈ range K, ∑ j ∈ range K, f (j + i) i = ∑ n ∈ range K, ∑ l ∈ range (M + 1), f (n + l) l := by
    rw [sum_comm]
    refine sum_congr rfl fun n _ => (sum_subset (range_subset_range.2 (by omega)) fun l _ hl => ?_).symm
    exact hM _ _ (by have : M + 1 ≤ l := by simpa using hl
                     omega)
  rw [h1, h3, h4, h5, ← mul_sum]
  ring

/-- `n |s_n + 2 t_n|² ≤ n C_n (∑_{j+l=n} X_j X_l + 2 ∑_l X_{n+l} X_l)` with `X_j = j² |e_j|²`. -/
theorem st_bound (h0 : e 0 = 0) (n : ℕ) :
    (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ aC n * (∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2)
        + 2 * ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn, aC_zero]
  set X := ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2) with hX
  set Y := ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) with hY
  set σ := ∑ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2 with hσ
  set τ := ∑ l ∈ range M, (1 / ((l : ℝ) + 1) * (1 / ((n : ℝ) + l + 1))) ^ 2 with hτ
  have hX0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
  have hY0 : 0 ≤ Y := sum_nonneg fun l _ => by positivity
  have hσ0 : 0 ≤ σ := sum_nonneg fun k _ => by positivity
  have hτ0 : 0 ≤ τ := sum_nonneg fun l _ => by positivity
  have hfac : ∀ j : ℕ, ‖e j‖ = 1 / (j : ℝ) * ((j : ℝ) * ‖e j‖) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj, h0]
    · have : (j : ℝ) ≠ 0 := by positivity
      field_simp
  have hs : ‖sSeq e n‖ ^ 2 ≤ σ * X := by
    calc ‖sSeq e n‖ ^ 2 ≤ (∑ k ∈ range (n + 1), ‖e k * e (n - k)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ = (∑ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ)))
            * (((k : ℝ) * ‖e k‖) * (((n - k : ℕ) : ℝ) * ‖e (n - k)‖))) ^ 2 := by
          congr 1
          refine sum_congr rfl fun k _ => ?_
          rw [norm_mul]
          conv_lhs => rw [hfac k, hfac (n - k)]
          ring
      _ ≤ _ := by
          refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
          rw [hσ, hX]
          congr 1
          exact sum_congr rfl fun k _ => by ring
  have hYs : Y = ∑ l ∈ range M, (((n : ℝ) + l + 1) ^ 2 * ‖e (n + (l + 1))‖ ^ 2) * (((l : ℝ) + 1) ^ 2 * ‖e (l + 1)‖ ^ 2) := by
    rw [hY, sum_range_succ', h0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have ht : ‖tSeq e M n‖ ^ 2 ≤ τ * Y := by
    have h1 : tSeq e M n = ∑ l ∈ range M, e (n + (l + 1)) * conj (e (l + 1)) := by
      rw [tSeq, sum_range_succ', h0, map_zero, mul_zero, add_zero]
    calc ‖tSeq e M n‖ ^ 2 ≤ (∑ l ∈ range M, ‖e (n + (l + 1)) * conj (e (l + 1))‖) ^ 2 := by
          rw [h1]
          gcongr
          exact norm_sum_le _ _
      _ = (∑ l ∈ range M, (1 / ((l : ℝ) + 1) * (1 / ((n : ℝ) + l + 1)))
            * ((((n : ℝ) + l + 1) * ‖e (n + (l + 1))‖) * (((l : ℝ) + 1) * ‖e (l + 1)‖))) ^ 2 := by
          congr 1
          refine sum_congr rfl fun l _ => ?_
          rw [norm_mul, RCLike.norm_conj]
          have h2 : (l : ℝ) + 1 ≠ 0 := by positivity
          have h3 : (n : ℝ) + l + 1 ≠ 0 := by positivity
          field_simp
      _ ≤ _ := by
          refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
          rw [hτ, hYs]
          congr 1
          exact sum_congr rfl fun l _ => by ring
  have h2 : ‖sSeq e n + 2 * tSeq e M n‖ ≤ ‖sSeq e n‖ + 2 * ‖tSeq e M n‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_two]
  have h3 : (‖sSeq e n‖ + 2 * ‖tSeq e M n‖) ^ 2 ≤ (σ + 2 * τ) * (X + 2 * Y) :=
    add_sq_le_mul hσ0 (mul_nonneg two_pos.le hτ0) hX0 (mul_nonneg two_pos.le hY0) hs (by
      calc (2 * ‖tSeq e M n‖) ^ 2 = 4 * ‖tSeq e M n‖ ^ 2 := by ring
        _ ≤ 4 * (τ * Y) := mul_le_mul_of_nonneg_left ht (by norm_num)
        _ = 2 * τ * (2 * Y) := by ring)
  calc (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 ≤ n * ((σ + 2 * τ) * (X + 2 * Y)) := by
        gcongr
        calc _ ≤ (‖sSeq e n‖ + 2 * ‖tSeq e M n‖) ^ 2 := by gcongr
          _ ≤ _ := h3
    _ = (n * (σ + 2 * τ)) * (X + 2 * Y) := by ring
    _ ≤ _ := by
        gcongr
        exact sigma_tau hn M

/-- The sharper bound of the square term. -/
theorem st_sum_bound (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) :
    ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ 168 / 41 * (∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2) ^ 2 := by
  set K := 2 * M + 1 with hK
  set X : ℕ → ℝ := fun j => (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hX
  have hX0 : ∀ j, 0 ≤ X j := fun j => by simp only [hX]; positivity
  have hXM : ∀ j, M < j → X j = 0 := fun j hj => by simp only [hX]; rw [hM j hj]; simp
  have hX00 : X 0 = 0 := by simp [hX]
  have hXK : ∑ j ∈ range K, X j = ∑ j ∈ range (M + 1), X j := by
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => hXM j ?_).symm
    simpa using hj
  have h1 : ∑ n ∈ range K, aC n * ∑ k ∈ range (n + 1), X k * X (n - k) = ∑ i ∈ range K, ∑ j ∈ range K, aC (i + j) * (X i * X j) := by
    rw [← sum_antidiag_eq (f := fun i j => aC (i + j) * (X i * X j)) K]
    · refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      rw [Nat.add_sub_cancel' hkn]
    · intro i j hij
      rcases lt_or_ge M i with h | h
      · rw [hXM i h, zero_mul, mul_zero]
      · rw [hXM j (by omega), mul_zero, mul_zero]
  have h2 : ∑ n ∈ range K, aC n * (2 * ∑ l ∈ range (M + 1), X (n + l) * X l)
      = ∑ i ∈ range K, ∑ j ∈ range K, aC ((i - j) + (j - i)) * (X i * X j) := by
    have h := sum_pairs_diff (M := M) (f := fun i j => aC ((i - j) + (j - i)) * (X i * X j))
      (fun i j => by rw [add_comm (i - j), mul_comm (X i)]) (fun i j hi => by rw [hXM i hi, zero_mul, mul_zero])
    simp only [Nat.sub_self, add_zero, aC_zero, zero_mul, sum_const_zero] at h
    rw [← h]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    have : n + l - l + (l - (n + l)) = n := by omega
    rw [this]
  calc _ ≤ ∑ n ∈ range K, aC n * (∑ k ∈ range (n + 1), X k * X (n - k) + 2 * ∑ l ∈ range (M + 1), X (n + l) * X l) :=
        sum_le_sum fun n _ => st_bound h0 n
    _ = ∑ i ∈ range K, ∑ j ∈ range K, (aC (i + j) + aC ((i - j) + (j - i))) * (X i * X j) := by
        simp_rw [mul_add, add_mul, sum_add_distrib]
        rw [h1, h2]
    _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, 168 / 41 * (X i * X j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rcases Nat.eq_zero_or_pos i with hi | hi
        · rw [hi, hX00, zero_mul, mul_zero, mul_zero]
        rcases Nat.eq_zero_or_pos j with hj | hj
        · rw [hj, hX00, mul_zero, mul_zero, mul_zero]
        exact mul_le_mul_of_nonneg_right (aC_pair hi hj) (mul_nonneg (hX0 i) (hX0 j))
    _ = _ := by
        rw [← hXK, sq, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- The mean of `φ` and the cross term cost nothing beyond `4 P S`. -/
theorem sq_fourier_split (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) {T : ℝ}
    (hsq : ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 ≤ T) :
    ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ 4 * (∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2) * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) + T := by
  set K := 2 * M + 1 with hK
  set G := ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hG
  set B := ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hB
  have hG0 : 0 ≤ G := sum_nonneg fun j _ => by positivity
  have hB0 : 0 ≤ B := sum_nonneg fun j _ => by positivity
  -- sums over the longer range
  have hext : ∀ F : ℕ → ℝ, (∀ j, M < j → F j = 0) → ∑ j ∈ range K, F j = ∑ j ∈ range (M + 1), F j := by
    intro F hF
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => hF j ?_).symm
    simpa using hj
  have hGK : ∑ j ∈ range K, (j : ℝ) ^ 2 * ‖e j‖ ^ 2 = G := hext _ fun j hj => by simp [hM j hj]
  have hBK : ∑ j ∈ range K, ‖e j‖ ^ 2 = B := hext _ fun j hj => by simp [hM j hj]
  -- the cross term
  set R := (∑ n ∈ range K, (n : ℂ) * (conj (e n) * sSeq e n)).re with hR
  set A := ∑ n ∈ range K, ((n : ℝ) ^ 2 - n) * ‖e n‖ ^ 2 with hA
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => mul_nonneg (hnn n) (sq_nonneg _)
  have hRle : R ^ 2 ≤ A * (2 * G * B) := by
    have hdiv : ∀ n : ℕ, 0 ≤ (n : ℝ) / ((n : ℝ) - 1) * ‖sSeq e n‖ ^ 2 := by
      intro n
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
    have h1 : |R| ≤ ∑ n ∈ range K, (n : ℝ) * (‖e n‖ * ‖sSeq e n‖) := by
      calc |R| ≤ ‖∑ n ∈ range K, (n : ℂ) * (conj (e n) * sSeq e n)‖ := Complex.abs_re_le_norm _
        _ ≤ _ := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => by simp))
    have h2 : (∑ n ∈ range K, (n : ℝ) * (‖e n‖ * ‖sSeq e n‖)) ^ 2
        ≤ A * ∑ n ∈ range K, (n : ℝ) / ((n : ℝ) - 1) * ‖sSeq e n‖ ^ 2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun n _ => mul_nonneg (hnn n) (sq_nonneg _)) (fun n _ => hdiv n) fun n _ => ?_
      rcases n with _ | _ | n
      · simp
      · simp [sSeq, sum_range_succ, h0]
      · have h3 : (((n + 2 : ℕ) : ℝ)) - 1 ≠ 0 := by
          have : (((n + 2 : ℕ) : ℝ)) - 1 = (n : ℝ) + 1 := by push_cast; ring
          rw [this]
          positivity
        have h4 : (((n + 2 : ℕ) : ℝ)) ^ 2 - ((n + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) := by ring
        rw [h4]
        field_simp
    have h3 : ∑ n ∈ range K, (n : ℝ) / ((n : ℝ) - 1) * ‖sSeq e n‖ ^ 2 ≤ 2 * G * B := by
      calc _ ≤ ∑ n ∈ range K, (n : ℝ) * ∑ k ∈ range (n + 1), ‖e k‖ ^ 2 * ‖e (n - k)‖ ^ 2 := sum_le_sum fun n _ => sSeq_bound' h0 n
        _ = ∑ n ∈ range K, ∑ k ∈ range (n + 1), ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (‖e k‖ ^ 2 * ‖e (n - k)‖ ^ 2) := by
            refine sum_congr rfl fun n _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
            rw [← Nat.cast_add]
            congr 2
            omega
        _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, ((i : ℝ) + (j : ℝ)) * (‖e i‖ ^ 2 * ‖e j‖ ^ 2) :=
            sum_antidiag_le (f := fun i j => ((i : ℝ) + (j : ℝ)) * (‖e i‖ ^ 2 * ‖e j‖ ^ 2)) (fun i j => by positivity) K
        _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, (((i : ℝ) ^ 2 * ‖e i‖ ^ 2) * ‖e j‖ ^ 2 + ‖e i‖ ^ 2 * ((j : ℝ) ^ 2 * ‖e j‖ ^ 2)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            have h5 := hnn i
            have h6 := hnn j
            have h7 : 0 ≤ ‖e i‖ ^ 2 * ‖e j‖ ^ 2 := by positivity
            nlinarith
        _ = G * B + B * G := by
            simp_rw [sum_add_distrib]
            rw [← sum_mul_sum, ← sum_mul_sum, hGK, hBK]
        _ = _ := by ring
    calc R ^ 2 = |R| ^ 2 := (sq_abs R).symm
      _ ≤ (∑ n ∈ range K, (n : ℝ) * (‖e n‖ * ‖sSeq e n‖)) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ ≤ A * (2 * G * B) := by gcongr
  -- the cross term with `t` equals the one with `s`
  have hcross : ∑ n ∈ range K, (n : ℂ) * (e n * conj (2 * tSeq e M n)) = ∑ n ∈ range K, (n : ℂ) * (conj (e n) * sSeq e n) := by
    have h1 : ∑ n ∈ range K, (n : ℂ) * (conj (e n) * sSeq e n)
        = ∑ i ∈ range K, ∑ j ∈ range K, ((i : ℂ) + (j : ℂ)) * (conj (e (i + j)) * (e i * e j)) := by
      rw [← sum_antidiag_eq (f := fun i j => ((i : ℂ) + (j : ℂ)) * (conj (e (i + j)) * (e i * e j))) K
        fun i j hij => by simp [hM (i + j) (by omega)]]
      refine sum_congr rfl fun n _ => ?_
      rw [sSeq, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have h2 : k + (n - k) = n := by omega
      rw [← Nat.cast_add, h2]
    have h2 : ∑ n ∈ range K, (n : ℂ) * (e n * conj (2 * tSeq e M n))
        = 2 * ∑ i ∈ range K, ∑ j ∈ range K, (i : ℂ) * (conj (e (i + j)) * (e i * e j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have h3 : conj (tSeq e M n) = ∑ l ∈ range K, conj (e (n + l)) * e l := by
        rw [tSeq, map_sum]
        refine (sum_congr rfl fun l _ => by rw [map_mul, Complex.conj_conj]).trans
          (sum_subset (range_subset_range.2 (by omega)) fun l _ hl => ?_)
        rw [hM l (by simpa using hl), mul_zero]
      rw [map_mul, h3, map_ofNat, mul_sum, mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have h3 : ∑ i ∈ range K, ∑ j ∈ range K, (j : ℂ) * (conj (e (i + j)) * (e i * e j))
        = ∑ i ∈ range K, ∑ j ∈ range K, (i : ℂ) * (conj (e (i + j)) * (e i * e j)) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm j i]; ring
    rw [h1, h2]
    simp_rw [add_mul, sum_add_distrib]
    rw [h3]
    ring
  have hTR : ∑ n ∈ range K, (n : ℝ) * (e n * conj (sSeq e n + 2 * tSeq e M n)).re = 2 * R := by
    have h1 : ∑ n ∈ range K, (n : ℝ) * (e n * conj (sSeq e n + 2 * tSeq e M n)).re
        = (∑ n ∈ range K, (n : ℂ) * (e n * conj (sSeq e n))).re + (∑ n ∈ range K, (n : ℂ) * (e n * conj (2 * tSeq e M n))).re := by
      rw [Complex.re_sum, Complex.re_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [re_nat_mul, re_nat_mul, map_add, mul_add, Complex.add_re]
      ring
    have h2 : (∑ n ∈ range K, (n : ℂ) * (e n * conj (sSeq e n))).re = R := by
      rw [hR, Complex.re_sum, Complex.re_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [re_nat_mul, re_nat_mul]
      congr 1
      rw [← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [h1, h2, hcross]
    ring
  -- expansion of the square
  have hexp : ∀ n : ℕ, (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2
      = 4 * c ^ 2 * (n * ‖e n‖ ^ 2) + 4 * c * (n * (e n * conj (sSeq e n + 2 * tSeq e M n)).re)
        + n * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 := by
    intro n
    set h := sSeq e n + 2 * tSeq e M n
    have h1 : 2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n = ((2 * c : ℝ) : ℂ) * e n + h := by
      push_cast
      ring
    have h2 : (((2 * c : ℝ) : ℂ) * e n * conj h).re = 2 * c * (e n * conj h).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, h2, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  have hAG : ∑ n ∈ range K, (n : ℝ) * ‖e n‖ ^ 2 = G - A := by
    rw [hA, ← hGK, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hfin := quad_nonneg (c := c) hA0 hRle (by positivity)
  calc _ = 4 * c ^ 2 * ∑ n ∈ range K, (n : ℝ) * ‖e n‖ ^ 2
          + 4 * c * ∑ n ∈ range K, (n : ℝ) * (e n * conj (sSeq e n + 2 * tSeq e M n)).re
          + ∑ n ∈ range K, (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 := by
        simp_rw [hexp]
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 4 * c ^ 2 * (G - A) + 4 * c * (2 * R) + T := by
        rw [hAG, hTR]
        gcongr
    _ ≤ _ := by nlinarith [hfin]

/-- The sharper form of `sq_fourier_bound`. With `P = 2 ∑ j²|e_j|²` and `S = c² + 2 ∑ |e_j|²`, the positive-frequency coefficients of `φ²`
satisfy `∑ n |(φ²)_n|² ≤ 2 P S + (42/41) P²`. -/
theorem sq_fourier_bound_sharp (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) :
    ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ 2 * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2) * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2)
        + 42 / 41 * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2) ^ 2 := by
  refine (sq_fourier_split h0 hM c (st_sum_bound h0 hM)).trans (le_of_eq ?_)
  ring

end

end WeibelThreshold
