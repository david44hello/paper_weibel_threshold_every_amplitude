-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Fejer.lean - the operator with the multipliers min(|n|, N) on the circle of length 2π: positivity of the Fejér kernel and Parseval's formula
-/
-- version 1.4, December 2026
module

public import WeibelThreshold.Variance

@[expose] public section

open MeasureTheory Finset Filter
open scoped Real ComplexConjugate

namespace WeibelThreshold

/-! ### Means and Fourier coefficients on `[0, 2π]` -/

/-- `⟨f cos (n x)⟩`. -/
noncomputable def cosC (f : ℝ → ℝ) (n : ℕ) : ℝ := mean (2 * π) fun x => f x * Real.cos (n * x)

/-- `⟨f sin (n x)⟩`. -/
noncomputable def sinC (f : ℝ → ℝ) (n : ℕ) : ℝ := mean (2 * π) fun x => f x * Real.sin (n * x)

theorem mean_sub {L : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : mean L (fun x => f x - g x) = mean L f - mean L g := by
  unfold mean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_sub]

theorem mean_sum {L : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    mean L (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean L (f i) := by
  unfold mean
  rw [intervalIntegral.integral_finset_sum fun i _ => (hf i).intervalIntegrable _ _, mul_sum]

theorem mean_cos_nat {n : ℕ} (hn : n ≠ 0) : mean (2 * π) (fun x => Real.cos (n * x)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (n * x) / n) (Real.cos (n * x)) x := fun x => by
    have h := ((hasDerivAt_id x).const_mul (n : ℝ)).sin.div_const (n : ℝ)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((by fun_prop : Continuous fun x : ℝ => Real.cos (n * x)).intervalIntegrable _ _)]
  have h1 : Real.sin (n * (2 * π)) = 0 := by
    have := Real.sin_nat_mul_pi (n * 2)
    push_cast at this
    rw [← this]
    ring_nf
  rw [h1]
  simp

theorem mean_sin_nat (n : ℕ) : mean (2 * π) (fun x => Real.sin (n * x)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mean]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hd : ∀ x : ℝ, HasDerivAt (fun x => -(Real.cos (n * x) / n)) (Real.sin (n * x)) x := fun x => by
    have h := (((hasDerivAt_id x).const_mul (n : ℝ)).cos.div_const (n : ℝ)).neg
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((by fun_prop : Continuous fun x : ℝ => Real.sin (n * x)).intervalIntegrable _ _),
    Real.cos_nat_mul_two_pi]
  simp

theorem fourierCoeffOn_real {f : ℝ → ℝ} (hf : Continuous f) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun x => (f x : ℂ)) n
      = ((mean (2 * π) (fun x => f x * Real.cos (n * x)) : ℝ) : ℂ) - ((mean (2 * π) (fun x => f x * Real.sin (n * x)) : ℝ) : ℂ) * Complex.I := by
  rw [fourierCoeffOn_eq_integral]
  have h1 : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π - 0)) • (f x : ℂ)
      = ((f x * Real.cos (n * x) : ℝ) : ℂ) - ((f x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [fourier_coe_apply, smul_eq_mul]
    have h2 : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * π - 0 : ℝ) : ℂ) = ((-(n * x) : ℝ) : ℂ) * Complex.I := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => ((f x * Real.cos (n * x) : ℝ) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => ((f x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, Complex.real_smul]
  unfold mean
  push_cast
  simp only [sub_zero, one_div]
  ring

/-- Parseval's formula: `⟨f²⟩ - ⟨f⟩² = 2 ∑_{n ≥ 1} (⟨f cos n·⟩² + ⟨f sin n·⟩²)`. -/
theorem hasSum_sq {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun n : ℕ => 2 * (cosC f (n + 1) ^ 2 + sinC f (n + 1) ^ 2)) (mean (2 * π) (fun x => f x ^ 2) - mean (2 * π) f ^ 2) := by
  have hpars : HasSum (fun n : ℤ => ‖fourierCoeffOn Real.two_pi_pos (fun x => (f x : ℂ)) n‖ ^ 2) (mean (2 * π) fun x => f x ^ 2) := by
    have h1 : Continuous fun x => (f x : ℂ) := Complex.continuous_ofReal.comp hf
    have hmem : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Set.Ioc 0 (2 * π))) := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn h1.continuousOn
      refine MemLp.of_bound h1.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Set.Ioc_subset_Icc_self hx)
    have h := hasSum_sq_fourierCoeffOn Real.two_pi_pos hmem
    convert h using 1
    simp [mean]
  have hnorm : ∀ n : ℕ, ‖fourierCoeffOn Real.two_pi_pos (fun x => (f x : ℂ)) (n : ℤ)‖ ^ 2 = cosC f n ^ 2 + sinC f n ^ 2 := by
    intro n
    rw [fourierCoeffOn_real hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [cosC, sinC]
    ring
  have hnorm' : ∀ n : ℕ, ‖fourierCoeffOn Real.two_pi_pos (fun x => (f x : ℂ)) (-(n : ℤ))‖ ^ 2 = cosC f n ^ 2 + sinC f n ^ 2 := by
    intro n
    have h1 : mean (2 * π) (fun x => f x * Real.sin (((-(n : ℤ) : ℤ) : ℝ) * x)) = -sinC f n := by
      rw [show -sinC f n = (-1) * sinC f n by ring, sinC, ← mean_const_mul]
      congr 1
      ext x
      push_cast
      rw [neg_mul, Real.sin_neg]
      ring
    have h2 : mean (2 * π) (fun x => f x * Real.cos (((-(n : ℤ) : ℤ) : ℝ) * x)) = cosC f n := by
      rw [cosC]
      congr 1
      ext x
      push_cast
      rw [neg_mul, Real.cos_neg]
    rw [fourierCoeffOn_real hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
    simp
    ring
  have h := hpars.nat_add_neg
  simp only [hnorm, hnorm'] at h
  have h0 : ‖fourierCoeffOn Real.two_pi_pos (fun x => (f x : ℂ)) 0‖ ^ 2 = mean (2 * π) f ^ 2 := by
    have := hnorm 0
    simp only [Nat.cast_zero] at this
    rw [this]
    simp [cosC, sinC, mean]
  have h2 := (hasSum_nat_add_iff' 1).2 h
  rw [h0] at h2
  convert h2 using 1
  · ext n
    ring
  · simp [cosC, sinC, mean]

theorem cosC_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) : cosC (fun x => f x + g x) n = cosC f n + cosC g n := by
  unfold cosC
  rw [← mean_add (by fun_prop) (by fun_prop)]
  simp only [add_mul]

theorem sinC_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) : sinC (fun x => f x + g x) n = sinC f n + sinC g n := by
  unfold sinC
  rw [← mean_add (by fun_prop) (by fun_prop)]
  simp only [add_mul]

/-- Parseval's formula for two functions. -/
theorem hasSum_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : ℕ => 2 * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)))
      (mean (2 * π) (fun x => f x * g x) - mean (2 * π) f * mean (2 * π) g) := by
  have h := (((hasSum_sq (hf.add hg)).sub (hasSum_sq hf)).sub (hasSum_sq hg)).div_const 2
  convert h using 1
  · ext n
    simp only [Pi.add_def, cosC_add hf hg, sinC_add hf hg]
    ring
  · simp only [Pi.add_def]
    have h1 : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) := by
      ext x
      ring
    rw [h1, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_add hf hg]
    ring

/-! ### The Fejér kernel -/

theorem sum_dist (G : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, ∑ k ∈ range N, G (Nat.dist j k) = N * G 0 + 2 * ∑ n ∈ range N, ((N : ℝ) - (n + 1)) * G (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ j ∈ range N, G (Nat.dist j N) = ∑ n ∈ range N, G (n + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      congr 1
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have h2 : ∑ k ∈ range N, G (Nat.dist N k) = ∑ n ∈ range N, G (n + 1) := by
      rw [← h1]
      exact sum_congr rfl fun k _ => by rw [Nat.dist_comm]
    have h3 : ∑ n ∈ range N, (((N + 1 : ℕ) : ℝ) - (n + 1)) * G (n + 1) = ∑ n ∈ range N, ((N : ℝ) - (n + 1)) * G (n + 1) + ∑ n ∈ range N, G (n + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      push_cast
      ring
    rw [sum_range_succ]
    simp_rw [sum_range_succ _ N]
    rw [sum_add_distrib, ih, h1, h2, h3, Nat.dist_self]
    push_cast
    ring

/-- `N` times the Fejér kernel. -/
noncomputable def fejerK (N : ℕ) (t : ℝ) : ℝ := N + 2 * ∑ n ∈ range N, ((N : ℝ) - (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * t)

theorem fejerK_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerK N t := by
  have h := sum_dist (fun n => Real.cos ((n : ℝ) * t)) N
  have h1 : ∑ j ∈ range N, ∑ k ∈ range N, Real.cos ((Nat.dist j k : ℝ) * t)
      = (∑ j ∈ range N, Real.cos (j * t)) ^ 2 + (∑ j ∈ range N, Real.sin (j * t)) ^ 2 := by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← Real.cos_sub]
    rcases le_total j k with hjk | hjk
    · rw [Nat.dist_eq_sub_of_le hjk, Nat.cast_sub hjk, ← Real.cos_neg]
      congr 1
      ring
    · rw [Nat.dist_eq_sub_of_le_right hjk, Nat.cast_sub hjk]
      congr 1
      ring
  rw [h1] at h
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  unfold fejerK
  rw [← h]
  positivity

/-- The operator `N f - (N times the Fejér mean of f)`. Its multipliers are `min(|n|, N)`. -/
noncomputable def opA (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  N * f x - (N * mean (2 * π) f
    + ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)))

theorem continuous_opA (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (opA N f) := by
  unfold opA
  fun_prop

theorem periodic_opA (N : ℕ) {f : ℝ → ℝ} (hper : Function.Periodic f (2 * π)) : Function.Periodic (opA N f) (2 * π) := by
  intro x
  unfold opA
  have hc : ∀ n : ℕ, Real.cos (((n + 1 : ℕ) : ℝ) * (x + 2 * π)) = Real.cos (((n + 1 : ℕ) : ℝ) * x) := fun n => by
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hs : ∀ n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * (x + 2 * π)) = Real.sin (((n + 1 : ℕ) : ℝ) * x) := fun n => by
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  simp only [hper x, hc, hs]

theorem mean_mul_opA (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (2 * π) (fun x => g x * opA N f x) = N * mean (2 * π) (fun x => f x * g x) - (N * (mean (2 * π) f * mean (2 * π) g)
      + ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1))) := by
  have h1 : (fun x => g x * opA N f x) = fun x => N * (f x * g x) - (N * mean (2 * π) f * g x
      + ∑ n ∈ range N, (2 * ((N : ℝ) - (n + 1)) * cosC f (n + 1) * (g x * Real.cos (((n + 1 : ℕ) : ℝ) * x))
        + 2 * ((N : ℝ) - (n + 1)) * sinC f (n + 1) * (g x * Real.sin (((n + 1 : ℕ) : ℝ) * x)))) := by
    ext x
    unfold opA
    rw [mul_sub, mul_add, mul_sum]
    congr 1
    · ring
    · congr 1
      · ring
      · exact sum_congr rfl fun n _ => by ring
  rw [h1, mean_sub (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul,
    mean_sum _ fun n => by fun_prop]
  congr 2
  · ring
  · refine sum_congr rfl fun n _ => ?_
    rw [mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul]
    unfold cosC sinC
    ring

/-- `⟨g 𝒜 f⟩ = 2 ∑_{n ≥ 1} min(n, N) (…)`. -/
theorem hasSum_opA (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : ℕ => 2 * min ((n : ℝ) + 1) N * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)))
      (mean (2 * π) fun x => g x * opA N f x) := by
  have h1 := (hasSum_mul hf hg).mul_left (N : ℝ)
  have h2 : HasSum (fun n : ℕ => if n ∈ range N then 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)) else 0)
      (∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1))) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range N)
      (f := fun n : ℕ => if n ∈ range N then 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)) else 0)
      (fun n hn => if_neg hn)
    rwa [sum_congr rfl fun n hn => if_pos hn] at h
  rw [mean_mul_opA N hf hg]
  convert h1.sub h2 using 1
  · ext n
    by_cases hn : n ∈ range N
    · have h3 : ((n : ℝ) + 1) ≤ N := by exact_mod_cast mem_range.1 hn
      rw [if_pos hn, min_eq_left h3]
      ring
    · have h3 : (N : ℝ) ≤ (n : ℝ) + 1 := by
        have := not_lt.1 (mt mem_range.2 hn)
        exact_mod_cast this.trans n.le_succ
      rw [if_neg hn, min_eq_right h3]
      ring
  · ring

/-! ### Monotone pairing -/

/-- `⟨⟨cos (m (x - y)) (g x - g y) (f x - f y)⟩⟩ = -2 (…)` for `m ≥ 1`. -/
theorem mean_mean_cos {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {m : ℕ} (hm : m ≠ 0) :
    mean (2 * π) (fun y => mean (2 * π) fun x => Real.cos (m * (x - y)) * ((g x - g y) * (f x - f y)))
      = -2 * (cosC f m * cosC g m + sinC f m * sinC g m) := by
  have h1 : ∀ y, mean (2 * π) (fun x => Real.cos (m * (x - y)) * ((g x - g y) * (f x - f y)))
      = mean (2 * π) (fun x => g x * f x * Real.cos (m * x)) * Real.cos (m * y) + (mean (2 * π) (fun x => g x * f x * Real.sin (m * x)) * Real.sin (m * y)
        + (-(cosC g m * (f y * Real.cos (m * y)) + (sinC g m * (f y * Real.sin (m * y))
          + (cosC f m * (g y * Real.cos (m * y)) + sinC f m * (g y * Real.sin (m * y))))))) := by
    intro y
    have h2 : (fun x => Real.cos (m * (x - y)) * ((g x - g y) * (f x - f y)))
        = fun x => Real.cos (m * y) * (g x * f x * Real.cos (m * x)) + (Real.sin (m * y) * (g x * f x * Real.sin (m * x))
          + (-(f y * Real.cos (m * y)) * (g x * Real.cos (m * x)) + (-(f y * Real.sin (m * y)) * (g x * Real.sin (m * x))
          + (-(g y * Real.cos (m * y)) * (f x * Real.cos (m * x)) + (-(g y * Real.sin (m * y)) * (f x * Real.sin (m * x))
          + (g y * f y * Real.cos (m * y) * Real.cos (m * x) + g y * f y * Real.sin (m * y) * Real.sin (m * x))))))) := by
      ext x
      rw [mul_sub, Real.cos_sub]
      ring
    rw [h2, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
      mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
      mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_cos_nat hm, mean_sin_nat]
    unfold cosC sinC
    ring
  simp_rw [h1]
  rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_cos_nat hm, mean_sin_nat]
  have h3 : (fun y => -(cosC g m * (f y * Real.cos (m * y)) + (sinC g m * (f y * Real.sin (m * y))
      + (cosC f m * (g y * Real.cos (m * y)) + sinC f m * (g y * Real.sin (m * y))))))
      = fun y => -cosC g m * (f y * Real.cos (m * y)) + (-sinC g m * (f y * Real.sin (m * y))
        + (-cosC f m * (g y * Real.cos (m * y)) + -sinC f m * (g y * Real.sin (m * y)))) := by
    ext y
    ring
  rw [h3, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
    mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul]
  change _ + (_ + (-cosC g m * cosC f m + (-sinC g m * sinC f m + (-cosC f m * cosC g m + -sinC f m * sinC g m)))) = _
  ring

theorem continuous_mean_param {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u)) : Continuous fun y => mean (2 * π) (u y) := by
  unfold mean
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu _ _)

/-- **Monotone pairing**: `⟨g 𝒜 f⟩ ≥ 0` if `(g x - g y)(f x - f y) ≥ 0` for all `x`, `y`. -/
theorem mean_mul_opA_nonneg (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hmono : ∀ x y, 0 ≤ (g x - g y) * (f x - f y)) :
    0 ≤ mean (2 * π) fun x => g x * opA N f x := by
  have h2π := Real.two_pi_pos
  have h0 : 0 ≤ mean (2 * π) (fun y => mean (2 * π) fun x => fejerK N (x - y) * ((g x - g y) * (f x - f y))) :=
    mean_nonneg h2π fun y => mean_nonneg h2π fun x => mul_nonneg (fejerK_nonneg N _) (hmono x y)
  have h1 : ∀ y, mean (2 * π) (fun x => fejerK N (x - y) * ((g x - g y) * (f x - f y)))
      = N * mean (2 * π) (fun x => (g x - g y) * (f x - f y))
        + ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * mean (2 * π) (fun x => Real.cos (((n + 1 : ℕ) : ℝ) * (x - y)) * ((g x - g y) * (f x - f y))) := by
    intro y
    have h2 : (fun x => fejerK N (x - y) * ((g x - g y) * (f x - f y))) = fun x => N * ((g x - g y) * (f x - f y))
        + ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (Real.cos (((n + 1 : ℕ) : ℝ) * (x - y)) * ((g x - g y) * (f x - f y))) := by
      ext x
      unfold fejerK
      rw [add_mul, mul_assoc 2, sum_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    rw [h2, mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_sum _ fun n => by fun_prop]
    congr 1
    exact sum_congr rfl fun n _ => mean_const_mul _ _
  have h3 : mean (2 * π) (fun y => mean (2 * π) fun x => (g x - g y) * (f x - f y))
      = 2 * (mean (2 * π) (fun x => f x * g x) - mean (2 * π) f * mean (2 * π) g) := by
    have h4 : ∀ y, mean (2 * π) (fun x => (g x - g y) * (f x - f y))
        = mean (2 * π) (fun x => f x * g x) + (-mean (2 * π) g * f y + (-mean (2 * π) f * g y + f y * g y)) := by
      intro y
      have h5 : (fun x => (g x - g y) * (f x - f y)) = fun x => f x * g x + (-f y * g x + (-g y * f x + f y * g y)) := by
        ext x
        ring
      rw [h5, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
        mean_const_mul, mean_const_mul, mean_const h2π]
      ring
    simp_rw [h4]
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
      mean_const_mul, mean_const_mul, mean_const h2π]
    ring
  have hc : ∀ n : ℕ, Continuous fun y => mean (2 * π) (fun x => Real.cos (((n + 1 : ℕ) : ℝ) * (x - y)) * ((g x - g y) * (f x - f y))) := fun n =>
    continuous_mean_param (u := fun y x => Real.cos (((n + 1 : ℕ) : ℝ) * (x - y)) * ((g x - g y) * (f x - f y))) (by unfold Function.uncurry; fun_prop)
  have hc0 : Continuous fun y => mean (2 * π) (fun x => (g x - g y) * (f x - f y)) :=
    continuous_mean_param (u := fun y x => (g x - g y) * (f x - f y)) (by unfold Function.uncurry; fun_prop)
  simp_rw [h1] at h0
  rw [mean_add (hc0.const_mul _) (continuous_finset_sum _ fun n _ => (hc n).const_mul _), mean_const_mul, h3, mean_sum _ fun n => (hc n).const_mul _] at h0
  simp_rw [mean_const_mul, mean_mean_cos hf hg (Nat.succ_ne_zero _)] at h0
  rw [mean_mul_opA N hf hg]
  have h6 : ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (-2 * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)))
      = -2 * ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)) := by
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  rw [h6] at h0
  linarith

/-! ### Derivatives -/

section Deriv

variable {f f' : ℝ → ℝ}

theorem cosC_deriv (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (n : ℕ) : cosC f' n = n * sinC f n := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hg : ∀ x : ℝ, HasDerivAt (fun x => f x * Real.cos (n * x)) (f' x * Real.cos (n * x) + -(n * (f x * Real.sin (n * x)))) x := fun x => by
    have h := (hd x).mul (((hasDerivAt_id x).const_mul (n : ℝ)).cos)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h1 : mean (2 * π) (fun x => f' x * Real.cos (n * x) + -(n * (f x * Real.sin (n * x)))) = 0 := by
    unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      ((by fun_prop : Continuous fun x : ℝ => f' x * Real.cos (n * x) + -(n * (f x * Real.sin (n * x)))).intervalIntegrable _ _)]
    have h2 := hper 0
    rw [zero_add] at h2
    rw [h2, Real.cos_nat_mul_two_pi, mul_zero, Real.cos_zero, sub_self, mul_zero]
  have h3 : (fun x => f' x * Real.cos (n * x) + -(n * (f x * Real.sin (n * x)))) = fun x => f' x * Real.cos (n * x) - n * (f x * Real.sin (n * x)) := by
    ext x
    ring
  rw [h3, mean_sub (by fun_prop) (by fun_prop), mean_const_mul] at h1
  exact sub_eq_zero.1 h1

theorem sinC_deriv (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (n : ℕ) : sinC f' n = -(n * cosC f n) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hg : ∀ x : ℝ, HasDerivAt (fun x => f x * Real.sin (n * x)) (f' x * Real.sin (n * x) + n * (f x * Real.cos (n * x))) x := fun x => by
    have h := (hd x).mul (((hasDerivAt_id x).const_mul (n : ℝ)).sin)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h1 : mean (2 * π) (fun x => f' x * Real.sin (n * x) + n * (f x * Real.cos (n * x))) = 0 := by
    unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
      ((by fun_prop : Continuous fun x : ℝ => f' x * Real.sin (n * x) + n * (f x * Real.cos (n * x))).intervalIntegrable _ _)]
    have h2 : Real.sin (n * (2 * π)) = 0 := by
      have := Real.sin_nat_mul_pi (n * 2)
      push_cast at this
      rw [← this]
      ring_nf
    rw [h2]
    simp
  rw [mean_add (by fun_prop) (by fun_prop), mean_const_mul] at h1
  change sinC f' n + n * cosC f n = 0 at h1
  linarith

theorem mean_deriv (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') : mean (2 * π) f' = 0 := by
  have := cosC_deriv hper hd hc 0
  simpa [cosC] using this

/-- `(𝒜 f)' = 𝒜 (f')`. -/
theorem hasDerivAt_opA (N : ℕ) (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (x : ℝ) :
    HasDerivAt (opA N f) (opA N f' x) x := by
  have hs : HasDerivAt (fun x => ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)
      + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)))
      (∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f' (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) + sinC f' (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))) x := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    have h1 := ((hasDerivAt_id x).const_mul (((n + 1 : ℕ) : ℝ))).cos.const_mul (cosC f (n + 1))
    have h2 := ((hasDerivAt_id x).const_mul (((n + 1 : ℕ) : ℝ))).sin.const_mul (sinC f (n + 1))
    refine ((h1.add h2).const_mul (2 * ((N : ℝ) - (n + 1)))).congr_deriv ?_
    rw [cosC_deriv hper hd hc, sinC_deriv hper hd hc]
    simp only [id]
    ring
  have h := ((hd x).const_mul (N : ℝ)).sub (hs.const_add (N * mean (2 * π) f))
  refine h.congr_deriv ?_
  unfold opA
  rw [mean_deriv hper hd hc]
  ring

end Deriv

/-! ### The inequalities for the multipliers -/

section Bounds

variable {f f' g : ℝ → ℝ}

/-- `⟨f'²⟩` in terms of the coefficients of `f`. -/
theorem hasSum_deriv_sq (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    HasSum (fun n : ℕ => 2 * ((n : ℝ) + 1) ^ 2 * (cosC f (n + 1) ^ 2 + sinC f (n + 1) ^ 2)) (mean (2 * π) fun x => f' x ^ 2) := by
  have h := hasSum_sq hc
  rw [mean_deriv hper hd hc] at h
  convert h using 1
  · ext n
    rw [cosC_deriv hper hd hc, sinC_deriv hper hd hc]
    push_cast
    ring
  · ring

/-- `⟨g 𝒜 f⟩ ≤ (λ/2) ⟨g²⟩ + ⟨f'²⟩/(2 λ)`. -/
theorem mean_mul_opA_le (N : ℕ) (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (hg : Continuous g) {l : ℝ}
    (hl : 0 < l) : mean (2 * π) (fun x => g x * opA N f x) ≤ l / 2 * mean (2 * π) (fun x => g x ^ 2) + (2 * l)⁻¹ * mean (2 * π) (fun x => f' x ^ 2) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 := hasSum_opA N hf hg
  have h2 := ((hasSum_sq hg).mul_left (l / 2)).add ((hasSum_deriv_sq hper hd hc).mul_left (2 * l)⁻¹)
  have h3 := hasSum_le (fun n => ?_) h1 h2
  · refine h3.trans ?_
    have : 0 ≤ l / 2 * mean (2 * π) g ^ 2 := by positivity
    linarith
  · set a : ℝ := min ((n : ℝ) + 1) N with ha
    have ha0 : 0 ≤ a := le_min (by positivity) (Nat.cast_nonneg N)
    have ha1 : a ≤ (n : ℝ) + 1 := min_le_left _ _
    have ha2 : a ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    have key : ∀ p q : ℝ, 2 * a * (p * q) ≤ l * q ^ 2 + l⁻¹ * (((n : ℝ) + 1) ^ 2 * p ^ 2) := by
      intro p q
      have h4 : 0 ≤ l⁻¹ * (l * q - a * p) ^ 2 := by positivity
      have h5 : l⁻¹ * (l * q - a * p) ^ 2 = l * q ^ 2 + l⁻¹ * (a ^ 2 * p ^ 2) - 2 * a * (p * q) := by
        field_simp
        ring
      have h6 : l⁻¹ * (a ^ 2 * p ^ 2) ≤ l⁻¹ * (((n : ℝ) + 1) ^ 2 * p ^ 2) := by gcongr
      linarith
    have k1 := key (cosC f (n + 1)) (cosC g (n + 1))
    have k2 := key (sinC f (n + 1)) (sinC g (n + 1))
    have k3 : (2 * l)⁻¹ * (2 * ((n : ℝ) + 1) ^ 2 * (cosC f (n + 1) ^ 2 + sinC f (n + 1) ^ 2))
        = l⁻¹ * (((n : ℝ) + 1) ^ 2 * cosC f (n + 1) ^ 2) + l⁻¹ * (((n : ℝ) + 1) ^ 2 * sinC f (n + 1) ^ 2) := by
      field_simp
    rw [k3]
    linarith

/-- `⟨(𝒜 f)²⟩ ≤ ⟨f'²⟩`. -/
theorem mean_opA_sq_le (N : ℕ) (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    mean (2 * π) (fun x => opA N f x ^ 2) ≤ mean (2 * π) (fun x => f' x ^ 2) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h := mean_mul_opA_le N hper hd hc (continuous_opA N hf) one_pos
  have h1 : (fun x => opA N f x * opA N f x) = fun x => opA N f x ^ 2 := by
    ext x
    ring
  rw [h1] at h
  norm_num at h
  linarith

/-- `⟨(𝒜 f)²⟩ ≤ N² ⟨f²⟩`. -/
theorem mean_opA_sq_le' (N : ℕ) (hf : Continuous f) : mean (2 * π) (fun x => opA N f x ^ 2) ≤ (N : ℝ) ^ 2 * mean (2 * π) (fun x => f x ^ 2) := by
  have h1 := hasSum_opA N hf (continuous_opA N hf)
  have h2 := ((hasSum_sq (continuous_opA N hf)).mul_left (1 / 2 : ℝ)).add ((hasSum_sq hf).mul_left ((N : ℝ) ^ 2 / 2))
  have h3 := hasSum_le (fun n => ?_) h1 h2
  · have h4 : (fun x => opA N f x * opA N f x) = fun x => opA N f x ^ 2 := by
      ext x
      ring
    rw [h4] at h3
    have h5 : 0 ≤ (N : ℝ) ^ 2 / 2 * mean (2 * π) f ^ 2 := by positivity
    have h6 : 0 ≤ mean (2 * π) (opA N f) ^ 2 := sq_nonneg _
    linarith
  · set a : ℝ := min ((n : ℝ) + 1) N with ha
    have ha0 : 0 ≤ a := le_min (by positivity) (Nat.cast_nonneg N)
    have ha2 : a ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ ha0 (min_le_right _ _) 2
    have key : ∀ p q : ℝ, 2 * a * (p * q) ≤ q ^ 2 + (N : ℝ) ^ 2 * p ^ 2 := by
      intro p q
      nlinarith [sq_nonneg (q - a * p), mul_le_mul_of_nonneg_right ha2 (sq_nonneg p)]
    have k1 := key (cosC f (n + 1)) (cosC (opA N f) (n + 1))
    have k2 := key (sinC f (n + 1)) (sinC (opA N f) (n + 1))
    linarith

/-- `⟨f²⟩ - ⟨f⟩² ≤ ⟨f 𝒜 f⟩ ≤ N (⟨f²⟩ - ⟨f⟩²)` for `N ≥ 1`. -/
theorem variance_le_opA {N : ℕ} (hN : 1 ≤ N) (hf : Continuous f) :
    mean (2 * π) (fun x => f x ^ 2) - mean (2 * π) f ^ 2 ≤ mean (2 * π) fun x => f x * opA N f x := by
  refine hasSum_le (fun n => ?_) (hasSum_sq hf) (hasSum_opA N hf hf)
  have h1 : (1 : ℝ) ≤ min ((n : ℝ) + 1) N := le_min (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by exact_mod_cast hN)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sq_nonneg (cosC f (n + 1))) (sq_nonneg (sinC f (n + 1))))]

theorem opA_le_variance (N : ℕ) (hf : Continuous f) :
    mean (2 * π) (fun x => f x * opA N f x) ≤ N * (mean (2 * π) (fun x => f x ^ 2) - mean (2 * π) f ^ 2) := by
  refine hasSum_le (fun n => ?_) (hasSum_opA N hf hf) ((hasSum_sq hf).mul_left (N : ℝ))
  have h1 : min ((n : ℝ) + 1) N ≤ N := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sq_nonneg (cosC f (n + 1))) (sq_nonneg (sinC f (n + 1))))]

/-- The key inequality: `s ⟨f'²⟩ ≤ ⟨f 𝒜 f⟩ + κ ⟨f' 𝒜 f'⟩`, if `s n ≤ 1 + κ n²` for all `n ≥ 1` and `s ≤ κ N`. -/
theorem key_opA {N : ℕ} {s κ : ℝ} (hκ : 0 ≤ κ) (hsκ : ∀ n : ℕ, 1 ≤ n → s * n ≤ 1 + κ * n ^ 2) (hN : s ≤ κ * N)
    (hper : Function.Periodic f (2 * π)) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    s * mean (2 * π) (fun x => f' x ^ 2) ≤ mean (2 * π) (fun x => f x * opA N f x) + κ * mean (2 * π) (fun x => f' x * opA N f' x) := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine hasSum_le (fun n => ?_) ((hasSum_deriv_sq hper hd hc).mul_left s) ((hasSum_opA N hf hf).add ((hasSum_opA N hc hc).mul_left κ))
  rw [cosC_deriv hper hd hc, sinC_deriv hper hd hc]
  have h1 := hsκ (n + 1) (Nat.succ_pos n)
  push_cast at h1 ⊢
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  set E := cosC f (n + 1) ^ 2 + sinC f (n + 1) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have h2 : s * m ^ 2 ≤ min m N * (1 + κ * m ^ 2) := by
    rcases le_total m N with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg m), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h3 := mul_le_mul_of_nonneg_right h2 hE0
  have h4 : 2 * min m N * (cosC f (n + 1) * cosC f (n + 1) + sinC f (n + 1) * sinC f (n + 1))
      + κ * (2 * min m N * (m * sinC f (n + 1) * (m * sinC f (n + 1)) + -(m * cosC f (n + 1)) * -(m * cosC f (n + 1))))
      = 2 * (min m N * (1 + κ * m ^ 2) * E) := by
    rw [hE]
    ring
  rw [h4]
  linarith

/-- Lower bound by partial sums. -/
theorem partial_le_opA {M N : ℕ} (hMN : M ≤ N) (hf : Continuous f) :
    ∑ n ∈ range M, 2 * ((n : ℝ) + 1) * (cosC f (n + 1) ^ 2 + sinC f (n + 1) ^ 2) ≤ mean (2 * π) fun x => f x * opA N f x := by
  have h := sum_le_hasSum (range M) (fun n _ => ?_) (hasSum_opA N hf hf)
  · refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_)) h
    have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast (mem_range.1 hn).trans_le hMN
    rw [min_eq_left h1]
    ring
  · have h1 : (0 : ℝ) ≤ min ((n : ℝ) + 1) N := le_min (by positivity) (Nat.cast_nonneg N)
    have h2 : 0 ≤ cosC f (n + 1) * cosC f (n + 1) + sinC f (n + 1) * sinC f (n + 1) := by nlinarith [sq_nonneg (cosC f (n + 1)), sq_nonneg (sinC f (n + 1))]
    positivity

end Bounds

/-- A crude pointwise bound of `𝒜 f`. -/
theorem abs_opA_le (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : ℝ) : |opA N f x| ≤ (2 * N + 4 * N ^ 2) * B := by
  have h2π := Real.two_pi_pos
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmean : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x, |g x| ≤ B) → |mean (2 * π) g| ≤ B := by
    intro g hg hgB
    refine abs_le.2 ⟨?_, ?_⟩
    · have := mean_mono h2π (continuous_const (y := -B)) hg fun x => (abs_le.1 (hgB x)).1
      rwa [mean_const h2π] at this
    · have := mean_mono h2π hg (continuous_const (y := B)) fun x => (abs_le.1 (hgB x)).2
      rwa [mean_const h2π] at this
  have hc : ∀ n, |cosC f n| ≤ B := fun n => hmean (by fun_prop) fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB x)
  have hs : ∀ n, |sinC f n| ≤ B := fun n => hmean (by fun_prop) fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hB x)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsum : |∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x))|
      ≤ ∑ _n ∈ range N, 4 * N * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hn
    have h2 : |cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)| ≤ 2 * B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hc _))
        ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hs _))
    have h3 : |2 * ((N : ℝ) - (n + 1))| ≤ 2 * N := by
      rw [abs_of_nonneg (by linarith)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [abs_mul]
    calc _ ≤ 2 * N * (2 * B) := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have h4 : |(N : ℝ) * f x| ≤ N * B := by
    rw [abs_mul, abs_of_nonneg hN0]
    exact mul_le_mul_of_nonneg_left (hB x) hN0
  have h5 : |(N : ℝ) * mean (2 * π) f| ≤ N * B := by
    rw [abs_mul, abs_of_nonneg hN0]
    exact mul_le_mul_of_nonneg_left (hmean hf hB) hN0
  unfold opA
  refine (abs_sub _ _).trans ?_
  have h6 := abs_add_le (N * mean (2 * π) f) (∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)
    + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)))
  nlinarith

end WeibelThreshold
