-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SqFourierBound.lean - bound for the Fourier coefficients of the square of a real function on the circle
-/
-- version 1.0, December 2026
module

public import Mathlib

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace WeibelThreshold

/-- `s_n = ∑_{j+l=n} e_j e_l`. -/
def sSeq (e : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ range (n + 1), e k * e (n - k)

/-- `t_n = ∑_l e_{n+l} conj(e_l)`. -/
def tSeq (e : ℕ → ℂ) (M n : ℕ) : ℂ := ∑ l ∈ range (M + 1), e (n + l) * conj (e l)

theorem re_nat_mul (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by simp

theorem sum_inv_sq_le (n : ℕ) : ∑ j ∈ range (n + 1), (1 / (j : ℝ)) ^ 2 ≤ 2 := by
  have h : ∀ m : ℕ, ∑ j ∈ range (m + 2), (1 / (j : ℝ)) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [sum_range_succ]
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : (1 / ((m + 2 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
        push_cast
        rw [div_sub_div _ _ hm.ne' (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [h2]
      linarith
  rcases n with _ | n
  · simp
  · have h1 := h n
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Sums along antidiagonals against the full square. -/
theorem sum_antidiag_le {f : ℕ → ℕ → ℝ} (hf : ∀ i j, 0 ≤ f i j) (K : ℕ) :
    ∑ n ∈ range K, ∑ k ∈ range (n + 1), f k (n - k) ≤ ∑ i ∈ range K, ∑ j ∈ range K, f i j := by
  rw [sum_range_diag_flip K f]
  refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hf i j
  exact range_subset_range.2 (Nat.sub_le _ _)

theorem sum_antidiag_eq {R : Type*} [AddCommMonoid R] {f : ℕ → ℕ → R} (K : ℕ) (hf : ∀ i j, K ≤ i + j → f i j = 0) :
    ∑ n ∈ range K, ∑ k ∈ range (n + 1), f k (n - k) = ∑ i ∈ range K, ∑ j ∈ range K, f i j := by
  rw [sum_range_diag_flip K f]
  refine sum_congr rfl fun i _ => sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun j _ hj => ?_
  have : K - i ≤ j := by simpa using hj
  exact hf i j (by omega)

theorem quad_nonneg {X Y R c : ℝ} (hX : 0 ≤ X) (hR : R ^ 2 ≤ X * Y) (hY : 0 ≤ Y) : 0 ≤ c ^ 2 * X - 2 * c * R + Y := by
  rcases hX.eq_or_lt with h | h
  · have : R = 0 := by
      rw [← h, zero_mul] at hR
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hR (sq_nonneg R))
    rw [← h, this]
    simpa using hY
  · have h1 : 0 ≤ X * (c ^ 2 * X - 2 * c * R + Y) := by nlinarith [sq_nonneg (c * X - R)]
    exact nonneg_of_mul_nonneg_right h1 h

section

variable {e : ℕ → ℂ} {M : ℕ}

/-- `n |s_n|² ≤ 2 ∑_{j+l=n} j²|e_j|² l²|e_l|²`. -/
theorem sSeq_bound (h0 : e 0 = 0) (n : ℕ) :
    (n : ℝ) * ‖sSeq e n‖ ^ 2 ≤ 2 * ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2) := by
  set X := ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2) with hX
  set σ := ∑ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2 with hσ
  have hX0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
  have hfac : ∀ j : ℕ, ‖e j‖ = 1 / (j : ℝ) * ((j : ℝ) * ‖e j‖) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj, h0]
    · have : (j : ℝ) ≠ 0 := by positivity
      field_simp
  have hcs : ‖sSeq e n‖ ^ 2 ≤ σ * X := by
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
  have hσn : (n : ℝ) * σ ≤ 2 := by
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [hσ, sum_range_succ]
    · have hn0 : (0 : ℝ) < n := by positivity
      have hterm : ∀ k ∈ range (n + 1), (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2
          ≤ 2 / (n : ℝ) ^ 2 * ((1 / (k : ℝ)) ^ 2 + (1 / ((n - k : ℕ) : ℝ)) ^ 2) := by
        intro k hk
        have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        rcases Nat.eq_zero_or_pos k with h | h
        · have hz : (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2 = 0 := by simp [h]
          rw [hz]
          positivity
        rcases Nat.eq_zero_or_pos (n - k) with h' | h'
        · have hz : (1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ))) ^ 2 = 0 := by simp [h']
          rw [hz]
          positivity
        have hk0 : (0 : ℝ) < k := by exact_mod_cast h
        have hl0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast h'
        have hsum : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          omega
        have h1 : 1 / (k : ℝ) * (1 / ((n - k : ℕ) : ℝ)) = 1 / (n : ℝ) * (1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by
          rw [hsum]
          field_simp
          ring
        rw [h1, mul_pow]
        have h2 := add_sq_le (a := 1 / (k : ℝ)) (b := 1 / ((n - k : ℕ) : ℝ))
        calc _ ≤ (1 / (n : ℝ)) ^ 2 * (2 * ((1 / (k : ℝ)) ^ 2 + (1 / ((n - k : ℕ) : ℝ)) ^ 2)) := by gcongr
          _ = _ := by ring
      have h3 : ∑ k ∈ range (n + 1), (1 / ((n - k : ℕ) : ℝ)) ^ 2 = ∑ k ∈ range (n + 1), (1 / (k : ℝ)) ^ 2 := by
        have := sum_range_reflect (fun k : ℕ => (1 / (k : ℝ)) ^ 2) (n + 1)
        simpa using this
      have h4 : σ ≤ 8 / (n : ℝ) ^ 2 := by
        calc σ ≤ ∑ k ∈ range (n + 1), 2 / (n : ℝ) ^ 2 * ((1 / (k : ℝ)) ^ 2 + (1 / ((n - k : ℕ) : ℝ)) ^ 2) := sum_le_sum hterm
          _ = 2 / (n : ℝ) ^ 2 * (∑ k ∈ range (n + 1), (1 / (k : ℝ)) ^ 2 + ∑ k ∈ range (n + 1), (1 / (k : ℝ)) ^ 2) := by
              rw [← mul_sum, sum_add_distrib, h3]
          _ ≤ 2 / (n : ℝ) ^ 2 * (2 + 2) := by
              gcongr <;> exact sum_inv_sq_le n
          _ = _ := by ring
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      calc (n : ℝ) * σ ≤ n * (8 / (n : ℝ) ^ 2) := by gcongr
        _ = 8 / n := by field_simp
        _ ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
  calc (n : ℝ) * ‖sSeq e n‖ ^ 2 ≤ n * (σ * X) := by gcongr
    _ = (n * σ) * X := by ring
    _ ≤ 2 * X := by gcongr

/-- `n |t_n|² ≤ (1/2) ∑_l (n+l)²|e_{n+l}|² l²|e_l|²`. -/
theorem tSeq_bound (h0 : e 0 = 0) (n : ℕ) :
    (n : ℝ) * ‖tSeq e M n‖ ^ 2
      ≤ 1 / 2 * ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) := by
  set Y := ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun l _ => by positivity
  have hfac : ∀ l : ℕ, ‖e (n + l) * conj (e l)‖
      = (1 / ((n : ℝ) + 1) * (1 / (l : ℝ))) * (((n : ℝ) + 1) * ‖e (n + l)‖ * ((l : ℝ) * ‖e l‖)) := by
    intro l
    rw [norm_mul, RCLike.norm_conj]
    rcases Nat.eq_zero_or_pos l with hl | hl
    · simp [hl, h0]
    · have : (l : ℝ) ≠ 0 := by positivity
      field_simp
  have hcs : ‖tSeq e M n‖ ^ 2 ≤ (2 / ((n : ℝ) + 1) ^ 2) * Y := by
    calc ‖tSeq e M n‖ ^ 2 ≤ (∑ l ∈ range (M + 1), ‖e (n + l) * conj (e l)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ = (∑ l ∈ range (M + 1), (1 / ((n : ℝ) + 1) * (1 / (l : ℝ)))
            * (((n : ℝ) + 1) * ‖e (n + l)‖ * ((l : ℝ) * ‖e l‖))) ^ 2 := by
          congr 1
          exact sum_congr rfl fun l _ => hfac l
      _ ≤ (∑ l ∈ range (M + 1), (1 / ((n : ℝ) + 1) * (1 / (l : ℝ))) ^ 2)
            * ∑ l ∈ range (M + 1), (((n : ℝ) + 1) * ‖e (n + l)‖ * ((l : ℝ) * ‖e l‖)) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (2 / ((n : ℝ) + 1) ^ 2) * Y := by
          have h1 : ∑ l ∈ range (M + 1), (1 / ((n : ℝ) + 1) * (1 / (l : ℝ))) ^ 2 ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
            simp_rw [mul_pow]
            rw [← mul_sum]
            calc _ ≤ (1 / ((n : ℝ) + 1)) ^ 2 * 2 := by
                  gcongr
                  exact sum_inv_sq_le M
              _ = _ := by rw [div_pow, one_pow]; ring
          have h2 : ∑ l ∈ range (M + 1), (((n : ℝ) + 1) * ‖e (n + l)‖ * ((l : ℝ) * ‖e l‖)) ^ 2 ≤ Y := by
            refine sum_le_sum fun l _ => ?_
            rcases Nat.eq_zero_or_pos l with hl | hl
            · simp [hl]
            · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
              push_cast
              calc (((n : ℝ) + 1) * ‖e (n + l)‖ * ((l : ℝ) * ‖e l‖)) ^ 2
                  = ((n : ℝ) + 1) ^ 2 * ‖e (n + l)‖ ^ 2 * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) := by ring
                _ ≤ _ := by gcongr
          exact mul_le_mul h1 h2 (sum_nonneg fun l _ => by positivity) (by positivity)
  have hn : (n : ℝ) * (2 / ((n : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  calc (n : ℝ) * ‖tSeq e M n‖ ^ 2 ≤ n * ((2 / ((n : ℝ) + 1) ^ 2) * Y) := by gcongr
    _ = (n * (2 / ((n : ℝ) + 1) ^ 2)) * Y := by ring
    _ ≤ 1 / 2 * Y := by gcongr

/-- The cross term: `(n) |s_n|² / (n-1) ≤ n ∑_{j+l=n} |e_j|² |e_l|²`. -/
theorem sSeq_bound' (h0 : e 0 = 0) (n : ℕ) :
    (n : ℝ) / ((n : ℝ) - 1) * ‖sSeq e n‖ ^ 2 ≤ n * ∑ k ∈ range (n + 1), ‖e k‖ ^ 2 * ‖e (n - k)‖ ^ 2 := by
  rcases n with _ | _ | n
  · simp
  · simp only [zero_add, Nat.cast_one, sub_self, div_zero, zero_mul, one_mul]
    positivity
  · have hs : sSeq e (n + 2) = ∑ k ∈ range (n + 1), e (k + 1) * e (n + 1 - k) := by
      rw [sSeq, sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero, sum_range_succ', h0, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      congr 2
      omega
    have h1 : ‖sSeq e (n + 2)‖ ^ 2 ≤ ((n : ℝ) + 1) * ∑ k ∈ range (n + 1), ‖e (k + 1)‖ ^ 2 * ‖e (n + 1 - k)‖ ^ 2 := by
      rw [hs]
      calc _ ≤ (∑ k ∈ range (n + 1), ‖e (k + 1) * e (n + 1 - k)‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ (range (n + 1)).card * ∑ k ∈ range (n + 1), ‖e (k + 1) * e (n + 1 - k)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = _ := by
            rw [card_range]
            push_cast
            congr 1
            exact sum_congr rfl fun k _ => by rw [norm_mul, mul_pow]
    have h2 : ∑ k ∈ range (n + 1), ‖e (k + 1)‖ ^ 2 * ‖e (n + 1 - k)‖ ^ 2
        = ∑ k ∈ range (n + 2 + 1), ‖e k‖ ^ 2 * ‖e (n + 2 - k)‖ ^ 2 := by
      rw [sum_range_succ _ (n + 2), Nat.sub_self, h0, sum_range_succ' _ (n + 1), h0]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hk : n + 2 - (k + 1) = n + 1 - k := by omega
      rw [hk]
    rw [← h2]
    have h3 : (((n + 2 : ℕ) : ℝ)) - 1 = (n : ℝ) + 1 := by push_cast; ring
    rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ ((n + 2 : ℕ) : ℝ) * (((n : ℝ) + 1) * ∑ k ∈ range (n + 1), ‖e (k + 1)‖ ^ 2 * ‖e (n + 1 - k)‖ ^ 2) := by gcongr
      _ = _ := by ring

/-- Bound for the Fourier coefficients of `φ²`. With `P = 2 ∑ j²|e_j|²` and `B = ∑ |e_j|²`, the positive-frequency coefficients
`2 c e_n + s_n + 2 t_n` of `φ²`, `φ = c + 2 Re ∑ e_j z^j`, satisfy `∑ n |(φ²)_n|² ≤ 2 P (P + c² + 2 B)`. -/
theorem sq_fourier_bound (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) :
    ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ 2 * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2)
        * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) := by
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
  -- the two parts of the square term
  have hSs : ∑ n ∈ range K, (n : ℝ) * ‖sSeq e n‖ ^ 2 ≤ 2 * G ^ 2 := by
    calc _ ≤ ∑ n ∈ range K, 2 * ∑ k ∈ range (n + 1),
            ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2) := sum_le_sum fun n _ => sSeq_bound h0 n
      _ = 2 * ∑ n ∈ range K, ∑ k ∈ range (n + 1),
            ((k : ℝ) ^ 2 * ‖e k‖ ^ 2) * (((n - k : ℕ) : ℝ) ^ 2 * ‖e (n - k)‖ ^ 2) := by rw [mul_sum]
      _ ≤ 2 * ∑ i ∈ range K, ∑ j ∈ range K, ((i : ℝ) ^ 2 * ‖e i‖ ^ 2) * ((j : ℝ) ^ 2 * ‖e j‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left (sum_antidiag_le
            (f := fun i j => ((i : ℝ) ^ 2 * ‖e i‖ ^ 2) * ((j : ℝ) ^ 2 * ‖e j‖ ^ 2)) (fun i j => by positivity) K) (by norm_num)
      _ = 2 * G ^ 2 := by rw [← sum_mul_sum, hGK, sq]
  have hSt : ∑ n ∈ range K, (n : ℝ) * ‖tSeq e M n‖ ^ 2 ≤ 1 / 2 * G ^ 2 := by
    calc _ ≤ ∑ n ∈ range K, 1 / 2 * ∑ l ∈ range (M + 1),
            (((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) := sum_le_sum fun n _ => tSeq_bound h0 n
      _ = 1 / 2 * ∑ l ∈ range (M + 1), (∑ n ∈ range K, ((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2) * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) := by
          rw [← mul_sum, sum_comm]
          congr 1
          exact sum_congr rfl fun l _ => by rw [sum_mul]
      _ ≤ 1 / 2 * ∑ l ∈ range (M + 1), G * ((l : ℝ) ^ 2 * ‖e l‖ ^ 2) := by
          gcongr with l _
          have h1 : ∑ n ∈ range K, ((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2
              ≤ ∑ j ∈ range (K + l), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 := by
            have h3 := sum_range_add (fun j : ℕ => (j : ℝ) ^ 2 * ‖e j‖ ^ 2) l K
            rw [add_comm K l, h3]
            have : 0 ≤ ∑ x ∈ range l, (x : ℝ) ^ 2 * ‖e x‖ ^ 2 := sum_nonneg fun j _ => by positivity
            have h2 : ∑ n ∈ range K, ((n + l : ℕ) : ℝ) ^ 2 * ‖e (n + l)‖ ^ 2
                = ∑ n ∈ range K, ((l + n : ℕ) : ℝ) ^ 2 * ‖e (l + n)‖ ^ 2 := sum_congr rfl fun n _ => by rw [add_comm n l]
            linarith
          refine h1.trans (le_of_eq ?_)
          refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
          rw [hM j (by simpa using hj)]
          simp
      _ = _ := by rw [← mul_sum, sq]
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
  have hsq : ∑ n ∈ range K, (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 ≤ 8 * G ^ 2 := by
    have h1 : ∀ n ∈ range K, (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2
        ≤ 2 * ((n : ℝ) * ‖sSeq e n‖ ^ 2) + 8 * ((n : ℝ) * ‖tSeq e M n‖ ^ 2) := by
      intro n _
      have h2 : ‖sSeq e n + 2 * tSeq e M n‖ ≤ ‖sSeq e n‖ + 2 * ‖tSeq e M n‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_two]
      have h3 : ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 ≤ 2 * ‖sSeq e n‖ ^ 2 + 8 * ‖tSeq e M n‖ ^ 2 := by
        calc _ ≤ (‖sSeq e n‖ + 2 * ‖tSeq e M n‖) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg (‖sSeq e n‖ - 2 * ‖tSeq e M n‖)]
      calc _ ≤ (n : ℝ) * (2 * ‖sSeq e n‖ ^ 2 + 8 * ‖tSeq e M n‖ ^ 2) := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := sum_le_sum h1
      _ = 2 * ∑ n ∈ range K, (n : ℝ) * ‖sSeq e n‖ ^ 2 + 8 * ∑ n ∈ range K, (n : ℝ) * ‖tSeq e M n‖ ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * (2 * G ^ 2) + 8 * (1 / 2 * G ^ 2) := by gcongr
      _ = _ := by ring
  have hAG : ∑ n ∈ range K, (n : ℝ) * ‖e n‖ ^ 2 = G - A := by
    rw [hA, ← hGK, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hfin := quad_nonneg (c := c) hA0 hRle (by positivity)
  calc _ = 4 * c ^ 2 * ∑ n ∈ range K, (n : ℝ) * ‖e n‖ ^ 2
          + 4 * c * ∑ n ∈ range K, (n : ℝ) * (e n * conj (sSeq e n + 2 * tSeq e M n)).re
          + ∑ n ∈ range K, (n : ℝ) * ‖sSeq e n + 2 * tSeq e M n‖ ^ 2 := by
        simp_rw [hexp]
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 4 * c ^ 2 * (G - A) + 4 * c * (2 * R) + 8 * G ^ 2 := by
        rw [hAG, hTR]
        gcongr
    _ ≤ _ := by nlinarith [hfin]

end

end WeibelThreshold
