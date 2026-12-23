-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux5.lean - the coefficients of the square of a real function on the circle, bounded by the product of its two norms
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux4
public import WeibelThreshold.Kernel

@[expose] public section

open Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-! ### The kernel sums -/

theorem exp_two_pi_ge : (530 : ℝ) ≤ Real.exp (2 * π) := by
  have h1 : (403.42 : ℝ) ≤ Real.exp 1 ^ 6 := by
    calc (403.42 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_d9.le
  have h2 : (1.3192 : ℝ) ≤ Real.exp 0.28 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 0.28) (by norm_num)
    norm_num at this ⊢
    linarith
  calc (530 : ℝ) ≤ 403.42 * 1.3192 := by norm_num
    _ ≤ Real.exp 1 ^ 6 * Real.exp 0.28 := by gcongr
    _ = Real.exp (6 + 0.28) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        linarith [Real.pi_gt_d6]

/-- `π coth x ≤ 3.1535` for `x ≥ π`. -/
theorem pi_cosh_le {x : ℝ} (hx : π ≤ x) : π * Real.cosh x ≤ 3.1535 * Real.sinh x := by
  have hE := Real.exp_pos x
  have h1 : 530 ≤ Real.exp x ^ 2 := by
    calc (530 : ℝ) ≤ Real.exp (2 * π) := exp_two_pi_ge
      _ ≤ Real.exp (2 * x) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have h2 : (3.1535 + π) * (Real.exp x)⁻¹ ≤ (3.1535 - π) * Real.exp x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    nlinarith [Real.pi_lt_d6]
  linarith

theorem ker_sum_zero {n : ℕ} (hn : 1 ≤ n) : HasSum (fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) (kerFun n 0) := by
  have h := ker_hasSum hn (((0 : ℝ)) : Circ)
  rw [ker_coe n ⟨le_rfl, zero_lt_one⟩] at h
  have h0 : (((0 : ℝ)) : Circ) = 0 := rfl
  simp only [h0, fourier_eval_zero, mul_one] at h
  exact_mod_cast h

theorem fourier_half (m : ℤ) : (fourier m (((1 / 2 : ℝ)) : Circ) : ℂ) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [fourier_coe_apply]
  have : 2 * (π : ℂ) * Complex.I * m * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) = m * (π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast
  rfl

theorem ker_sum_half {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (-1 : ℝ) ^ m) (kerFun n (1 / 2)) := by
  have h := ker_hasSum hn (((1 / 2 : ℝ)) : Circ)
  rw [ker_coe n ⟨by norm_num, by norm_num⟩] at h
  simp only [fourier_half] at h
  exact_mod_cast h

/-- The weight `1/(j² + (n-j)²)`. -/
noncomputable def pairW (n : ℕ) (j : ℤ) : ℝ := 1 / ((j : ℝ) ^ 2 + ((n : ℝ) - j) ^ 2)

/-- `n ∑_j 1/(j² + (n-j)²) ≤ π coth π`, with a rational bound. -/
theorem pairW_hasSum {n : ℕ} (hn : 1 ≤ n) : ∃ a : ℝ, HasSum (pairW n) a ∧ n * a ≤ 3.1535 := by
  have hpi := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by positivity
    refine ⟨1 / 2 * kerFun k 0, ?_, ?_⟩
    · have h := ((Equiv.subRight (k : ℤ)).hasSum_iff.2 (ker_sum_zero hk1)).mul_left (1 / 2)
      refine h.congr_fun fun j => ?_
      simp only [Function.comp, Equiv.subRight_apply, pairW, hk]
      push_cast
      have h1 : (0 : ℝ) < ((j : ℝ) - k) ^ 2 + (k : ℝ) ^ 2 := by positivity
      have h2 : (j : ℝ) ^ 2 + (2 * (k : ℝ) - j) ^ 2 = 2 * (((j : ℝ) - k) ^ 2 + (k : ℝ) ^ 2) := by ring
      rw [h2]
      field_simp
    · have hs := sinh_nat_pos hk1
      have hle : π ≤ k * π := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      have h := pi_cosh_le hle
      have h1 : (n : ℝ) * (1 / 2 * kerFun k 0) = π * Real.cosh (k * π) / Real.sinh (k * π) := by
        rw [hk, kerFun]
        push_cast
        rw [mul_zero, sub_zero, mul_one]
        field_simp
      rw [h1, div_le_iff₀ hs]
      exact h
  · have hn0 : (0 : ℝ) < n := by positivity
    have h := (ker_sum_zero hn).sub (ker_sum_half hn)
    refine ⟨kerFun n 0 - kerFun n (1 / 2), ?_, ?_⟩
    · have hinj : Function.Injective fun j : ℤ => 2 * j - n := fun i j hij => by
        have : 2 * i - (n : ℤ) = 2 * j - n := hij
        omega
      have hz : ∀ m ∉ Set.range (fun j : ℤ => 2 * j - n), (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) - 1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * (-1 : ℝ) ^ m = 0 := by
        intro m hm
        have he : Even m := by
          by_contra hcon
          rw [Int.not_even_iff_odd] at hcon
          obtain ⟨i, hi⟩ := hcon
          exact hm ⟨i + k + 1, by simp only; omega⟩
        rw [he.neg_one_zpow, mul_one, sub_self]
      refine ((hinj.hasSum_iff hz).2 h).congr_fun fun j => ?_
      have ho : Odd (2 * j - (n : ℤ)) := ⟨j - k - 1, by omega⟩
      simp only [Function.comp, ho.neg_one_zpow, pairW]
      push_cast
      have h2 : (0 : ℝ) < (j : ℝ) ^ 2 + ((n : ℝ) - j) ^ 2 := by
        rcases eq_or_ne j 0 with hj | hj
        · rw [hj, Int.cast_zero, sub_zero]
          positivity
        · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
          positivity
      have h3 : (2 * (j : ℝ) - n) ^ 2 + (n : ℝ) ^ 2 = 2 * ((j : ℝ) ^ 2 + ((n : ℝ) - j) ^ 2) := by ring
      rw [h3]
      field_simp
      norm_num
    · have hs := sinh_nat_pos hn
      have h1 : (n : ℝ) * (kerFun n 0 - kerFun n (1 / 2)) = π * (Real.cosh (n * π) - 1) / Real.sinh (n * π) := by
        have h2 : (n : ℝ) * π * (1 - 2 * (1 / 2)) = 0 := by ring
        rw [kerFun, kerFun, h2, Real.cosh_zero, mul_zero, sub_zero, mul_one]
        field_simp
      rw [h1, div_le_iff₀ hs]
      have h3 : Real.cosh (n * π) - 1 ≤ Real.sinh (n * π) := by
        have h4 := Real.cosh_sub_sinh (n * π)
        have h6 : 0 < (n : ℝ) * π := by positivity
        have h5 : Real.exp (-(n * π)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h6.le)
        linarith
      calc π * (Real.cosh (n * π) - 1) ≤ π * Real.sinh (n * π) := by gcongr
        _ ≤ _ := by
            gcongr
            linarith [Real.pi_lt_d6]

/-- The finite sums that occur in the Cauchy-Schwarz estimate. -/
theorem pairW_finite {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    (n : ℝ) * (∑ k ∈ range (n + 1), 1 / ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2)
      + 2 * ∑ l ∈ range M, 1 / (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2)) ≤ 3.1535 := by
  obtain ⟨a, ha, hle⟩ := pairW_hasSum hn
  have h0 : ∀ j, 0 ≤ pairW n j := fun j => by unfold pairW; positivity
  have hs1 : Summable fun j : ℕ => pairW n j := ha.summable.comp_injective Nat.cast_injective
  have hs2 : Summable fun j : ℕ => pairW n (-((j : ℤ) + 1)) :=
    ha.summable.comp_injective (i := fun j : ℕ => -((j : ℤ) + 1)) fun i j hij => by
      have : -((i : ℤ) + 1) = -((j : ℤ) + 1) := hij
      omega
  have h1 := tsum_of_nat_of_neg_add_one hs1 hs2
  rw [ha.tsum_eq] at h1
  have h2 := hs1.sum_le_tsum (range (n + 1 + M)) fun j _ => h0 _
  have h3 := hs2.sum_le_tsum (range M) fun j _ => h0 _
  rw [sum_range_add] at h2
  have e1 : ∑ k ∈ range (n + 1), pairW n (k : ℤ) = ∑ k ∈ range (n + 1), 1 / ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2) := by
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [pairW, Nat.cast_sub hkn]
    push_cast
    rfl
  have e2 : ∑ l ∈ range M, pairW n ((n + 1 + l : ℕ) : ℤ) = ∑ l ∈ range M, 1 / (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2) := by
    refine sum_congr rfl fun l _ => ?_
    rw [pairW]
    push_cast
    congr 1
    ring
  have e3 : ∑ l ∈ range M, pairW n (-((l : ℤ) + 1)) = ∑ l ∈ range M, 1 / (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2) := by
    refine sum_congr rfl fun l _ => ?_
    rw [pairW]
    push_cast
    congr 1
    ring
  rw [e1, e2] at h2
  rw [e3] at h3
  refine le_trans ?_ hle
  gcongr
  linarith

/-! ### The estimate -/

section

variable {e : ℕ → ℂ} {M : ℕ}

theorem sSeq_update (h0 : e 0 = 0) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sSeq (Function.update e 0 (c : ℂ)) n = 2 * (c : ℂ) * e n + sSeq e n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sSeq, sSeq, sum_range_succ, sum_range_succ', sum_range_succ _ (m + 1), sum_range_succ' (fun k => e k * e (m + 1 - k))]
  simp only [Nat.sub_self, Nat.sub_zero, Function.update_self, h0, zero_mul, mul_zero, add_zero]
  rw [Function.update_of_ne (Nat.succ_ne_zero m)]
  have h : ∑ k ∈ range m, Function.update e 0 (c : ℂ) (k + 1) * Function.update e 0 (c : ℂ) (m + 1 - (k + 1))
      = ∑ k ∈ range m, e (k + 1) * e (m + 1 - (k + 1)) := by
    refine sum_congr rfl fun k hk => ?_
    have : k < m := mem_range.1 hk
    rw [Function.update_of_ne (Nat.succ_ne_zero k), Function.update_of_ne (by omega)]
  rw [h]
  ring

/-- Cauchy-Schwarz with the weight `j² + l²`, sum part. -/
theorem sSeq_weight (g : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖sSeq g n‖ ^ 2 ≤ (∑ k ∈ range (n + 1), 1 / ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2))
      * ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2) * (‖g k‖ ^ 2 * ‖g (n - k)‖ ^ 2) := by
  calc ‖sSeq g n‖ ^ 2 ≤ (∑ k ∈ range (n + 1), ‖g k * g (n - k)‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ _ := by
        refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun k _ => by positivity) (fun k _ => by positivity) fun k hk => ?_
        have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        have hpos : (0 : ℝ) < (k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
            positivity
          · positivity
        rw [norm_mul, mul_pow]
        field_simp

/-- Cauchy-Schwarz with the weight `j² + l²`, difference part. -/
theorem tSeq_weight (h0 : e 0 = 0) (n : ℕ) :
    ‖tSeq e M n‖ ^ 2 ≤ (∑ l ∈ range M, 1 / (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2))
      * ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 + (l : ℝ) ^ 2) * (‖e (n + l)‖ ^ 2 * ‖e l‖ ^ 2) := by
  have h1 : tSeq e M n = ∑ l ∈ range M, e (n + (l + 1)) * conj (e (l + 1)) := by
    rw [tSeq, sum_range_succ', h0, map_zero, mul_zero, add_zero]
  have h2 : ∑ l ∈ range (M + 1), (((n + l : ℕ) : ℝ) ^ 2 + (l : ℝ) ^ 2) * (‖e (n + l)‖ ^ 2 * ‖e l‖ ^ 2)
      = ∑ l ∈ range M, (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2) * (‖e (n + (l + 1))‖ ^ 2 * ‖e (l + 1)‖ ^ 2) := by
    rw [sum_range_succ', h0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [h1, h2]
  calc _ ≤ (∑ l ∈ range M, ‖e (n + (l + 1)) * conj (e (l + 1))‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ _ := by
        refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun l _ => by positivity) (fun l _ => by positivity) fun l _ => ?_
        have hpos : (0 : ℝ) < ((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2 := by positivity
        rw [norm_mul, RCLike.norm_conj, mul_pow]
        field_simp

theorem sum_sq_add_sq (b : ℕ → ℝ) (K : ℕ) : ∑ i ∈ range K, ∑ j ∈ range K, ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * (b i * b j)
    = 2 * (∑ i ∈ range K, (i : ℝ) ^ 2 * b i) * ∑ i ∈ range K, b i := by
  have h : ∀ i j : ℕ, ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * (b i * b j) = ((i : ℝ) ^ 2 * b i) * b j + b i * ((j : ℝ) ^ 2 * b j) := fun i j => by ring
  simp_rw [h, sum_add_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum]
  ring

/-- `∑ n |(φ²)_n|² ≤ (π coth π) P S`, with a rational bound of the constant. -/
theorem sq_fourier_bound_prod (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) :
    ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2
      ≤ 3.1535 * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2) * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) := by
  set K := 2 * M + 1 with hK
  set G := ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hG
  set B := ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hB
  set g := Function.update e 0 (c : ℂ) with hg
  have hext : ∀ F : ℕ → ℝ, (∀ j, M < j → F j = 0) → ∑ j ∈ range K, F j = ∑ j ∈ range (M + 1), F j := by
    intro F hF
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => hF j ?_).symm
    simpa using hj
  have hGK : ∑ j ∈ range K, (j : ℝ) ^ 2 * ‖e j‖ ^ 2 = G := hext _ fun j hj => by rw [hM j hj]; simp
  have hBK : ∑ j ∈ range K, ‖e j‖ ^ 2 = B := hext _ fun j hj => by rw [hM j hj]; simp
  have hgG : ∑ j ∈ range K, (j : ℝ) ^ 2 * ‖g j‖ ^ 2 = G := by
    rw [← hGK]
    refine sum_congr rfl fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj]
    · rw [hg, Function.update_of_ne (by omega)]
  have hgB : ∑ j ∈ range K, ‖g j‖ ^ 2 = c ^ 2 + B := by
    rw [← hBK, hK, sum_range_succ', sum_range_succ' (fun j => ‖e j‖ ^ 2), h0, hg, Function.update_self, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have : ∑ k ∈ range (2 * M), ‖Function.update e 0 (c : ℂ) (k + 1)‖ ^ 2 = ∑ k ∈ range (2 * M), ‖e (k + 1)‖ ^ 2 :=
      sum_congr rfl fun k _ => by rw [Function.update_of_ne (Nat.succ_ne_zero k)]
    rw [this]
    simp
    ring
  set Q1 : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2) * (‖g k‖ ^ 2 * ‖g (n - k)‖ ^ 2) with hQ1
  set f : ℕ → ℕ → ℝ := fun i j => ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * (‖e i‖ ^ 2 * ‖e j‖ ^ 2) with hf
  set Q2 : ℕ → ℝ := fun n => 2 * ∑ l ∈ range (M + 1), f (n + l) l with hQ2
  have hQ10 : ∀ n, 0 ≤ Q1 n := fun n => sum_nonneg fun k _ => by positivity
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by simp only [hf]; positivity
  have hQ20 : ∀ n, 0 ≤ Q2 n := fun n => mul_nonneg two_pos.le (sum_nonneg fun l _ => hf0 _ _)
  -- one coefficient
  have hterm : ∀ n : ℕ, (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2 ≤ 3.1535 * (Q1 n + if n = 0 then 0 else Q2 n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [if_pos hn, hn, Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonneg (by norm_num) (hQ10 0)
    rw [if_neg (by omega), ← sSeq_update h0 c hn]
    set σ := ∑ k ∈ range (n + 1), 1 / ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2) with hσ
    set τ := ∑ l ∈ range M, 1 / (((n : ℝ) + l + 1) ^ 2 + ((l : ℝ) + 1) ^ 2) with hτ
    have hσ0 : 0 ≤ σ := sum_nonneg fun k _ => by positivity
    have hτ0 : 0 ≤ τ := sum_nonneg fun l _ => by positivity
    have h1 : ‖sSeq g n‖ ^ 2 ≤ σ * Q1 n := sSeq_weight g hn
    have h2 : (2 * ‖tSeq e M n‖) ^ 2 ≤ (2 * τ) * Q2 n := by
      have h3 : ‖tSeq e M n‖ ^ 2 ≤ τ * ∑ l ∈ range (M + 1), f (n + l) l := tSeq_weight h0 n
      calc (2 * ‖tSeq e M n‖) ^ 2 = 4 * ‖tSeq e M n‖ ^ 2 := by ring
        _ ≤ 4 * (τ * ∑ l ∈ range (M + 1), f (n + l) l) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = _ := by simp only [hQ2]; ring
    have h4 := add_sq_le_mul hσ0 (mul_nonneg two_pos.le hτ0) (hQ10 n) (hQ20 n) h1 h2
    have h5 : ‖sSeq g n + 2 * tSeq e M n‖ ≤ ‖sSeq g n‖ + 2 * ‖tSeq e M n‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_two]
    calc (n : ℝ) * ‖sSeq g n + 2 * tSeq e M n‖ ^ 2 ≤ n * ((σ + 2 * τ) * (Q1 n + Q2 n)) := by
          gcongr
          calc _ ≤ (‖sSeq g n‖ + 2 * ‖tSeq e M n‖) ^ 2 := by gcongr
            _ ≤ _ := h4
      _ = (n * (σ + 2 * τ)) * (Q1 n + Q2 n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pairW_finite hn M) (add_nonneg (hQ10 n) (hQ20 n))
  -- the sums over all coefficients
  have hS1 : ∑ n ∈ range K, Q1 n ≤ 2 * G * (c ^ 2 + B) := by
    calc _ ≤ ∑ i ∈ range K, ∑ j ∈ range K, ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * (‖g i‖ ^ 2 * ‖g j‖ ^ 2) :=
          sum_antidiag_le (f := fun i j => ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * (‖g i‖ ^ 2 * ‖g j‖ ^ 2)) (fun i j => by positivity) K
      _ = _ := by rw [sum_sq_add_sq (fun i => ‖g i‖ ^ 2) K, hgG, hgB]
  have hS2 : ∑ n ∈ range K, (if n = 0 then 0 else Q2 n) ≤ 2 * G * B := by
    have h1 := sum_pairs_diff (M := M) (f := f) (fun i j => by simp only [hf]; ring) (fun i j hi => by simp only [hf]; rw [hM i hi]; simp)
    have h2 : ∑ i ∈ range K, ∑ j ∈ range K, f i j = 2 * G * B := by
      have := sum_sq_add_sq (fun i => ‖e i‖ ^ 2) K
      rw [hGK, hBK] at this
      exact this
    have h3 : ∑ i ∈ range K, f i i = ∑ i ∈ range (M + 1), f i i := hext _ fun j hj => by simp only [hf]; rw [hM j hj]; simp
    have h4 : ∑ n ∈ range K, (if n = 0 then 0 else Q2 n) = ∑ n ∈ range K, Q2 n - Q2 0 := by
      rw [hK, sum_range_succ', sum_range_succ' Q2]
      simp
    have h5 : Q2 0 = 2 * ∑ i ∈ range (M + 1), f i i := by simp only [hQ2, zero_add]
    have h6 : ∑ i ∈ range (M + 1), f i i = ∑ i ∈ range K, f i i := h3.symm
    have h7 : Q2 0 = ∑ i ∈ range K, f i i + ∑ i ∈ range K, f i i := by rw [h5, h6]; ring
    have h8 : 0 ≤ ∑ i ∈ range K, f i i := sum_nonneg fun i _ => hf0 i i
    have h9 : ∑ n ∈ range K, Q2 n = 2 * G * B + ∑ i ∈ range K, f i i := by rw [← h2]; exact h1
    rw [h4, h9, h7]
    linarith
  calc _ ≤ ∑ n ∈ range K, 3.1535 * (Q1 n + if n = 0 then 0 else Q2 n) := sum_le_sum fun n _ => hterm n
    _ = 3.1535 * (∑ n ∈ range K, Q1 n + ∑ n ∈ range K, if n = 0 then 0 else Q2 n) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 3.1535 * (2 * G * (c ^ 2 + B) + 2 * G * B) := by
        gcongr
    _ = _ := by ring

end

end WeibelThreshold
