-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
DensitySqBound.lean - mean of φ² against a density, bounded by entropy, for real trigonometric polynomials φ
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Gibbs
public import WeibelThreshold.SqFourierBound

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

theorem sum_symm_eq {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f i j = f j i) (K : ℕ) :
    ∑ i ∈ range K, ∑ j ∈ range K, f i j = 2 * ∑ i ∈ range K, ∑ j ∈ range (i + 1), f i j - ∑ i ∈ range K, f i i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), f i j
        = ∑ i ∈ range K, ∑ j ∈ range K, f i j + 2 * ∑ j ∈ range K, f K j + f K K := by
      rw [sum_range_succ]
      simp_rw [sum_range_succ (fun j => f _ j) K]
      rw [sum_add_distrib]
      have : ∑ i ∈ range K, f i K = ∑ j ∈ range K, f K j := sum_congr rfl fun i _ => hf i K
      rw [this]
      ring
    rw [h1, ih, sum_range_succ _ K, sum_range_succ (fun i => f i i) K, sum_range_succ (fun j => f K j) K]
    ring

variable {e : ℕ → ℂ} {M : ℕ}

/-- The analytic part `E = ∑ e_j z^j`. -/
noncomputable def anal (e : ℕ → ℂ) (M : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range (M + 1), e j * z ^ j

theorem anal_eq (hM : ∀ j, M < j → e j = 0) (z : ℂ) : anal e M z = ∑ j ∈ range (2 * M + 1), e j * z ^ j := by
  refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [hM j (by simpa using hj), zero_mul]

theorem anal_sq (hM : ∀ j, M < j → e j = 0) (z : ℂ) :
    anal e M z ^ 2 = ∑ n ∈ range (2 * M + 1), sSeq e n * z ^ n := by
  rw [anal_eq hM, sq, sum_mul_sum, ← sum_antidiag_eq (f := fun i j => e i * z ^ i * (e j * z ^ j)) (2 * M + 1)]
  · refine sum_congr rfl fun n _ => ?_
    rw [sSeq, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    have h : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add]; congr 1; omega
    rw [h]
    ring
  · intro i j hij
    rcases lt_or_ge M i with h | h
    · simp [hM i h]
    · simp [hM j (by omega)]

theorem norm_anal_sq (hM : ∀ j, M < j → e j = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖anal e M z‖ ^ 2 = 2 * (∑ n ∈ range (2 * M + 1), tSeq e M n * z ^ n).re - ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 := by
  set K := 2 * M + 1 with hK
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj']; simp [hz]
  set f : ℕ → ℕ → ℝ := fun i j => (e i * z ^ i * conj (e j * z ^ j)).re with hf
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [hf]
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  have h1 : ‖anal e M z‖ ^ 2 = ∑ i ∈ range K, ∑ j ∈ range K, f i j := by
    rw [anal_eq hM]
    have h2 : ((‖∑ j ∈ range K, e j * z ^ j‖ ^ 2 : ℝ) : ℂ)
        = ∑ i ∈ range K, ∑ j ∈ range K, e i * z ^ i * conj (e j * z ^ j) := by
      rw [← sum_mul_sum, ← map_sum, Complex.mul_conj']
      push_cast
      rfl
    have h3 := congrArg Complex.re h2
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [h3]
    exact sum_congr rfl fun i _ => by rw [Complex.re_sum]
  have h2 : ∑ i ∈ range K, ∑ j ∈ range (i + 1), f i j = (∑ n ∈ range K, tSeq e M n * z ^ n).re := by
    have h3 : ∑ i ∈ range K, ∑ j ∈ range (i + 1), f i j
        = ∑ n ∈ range K, ∑ k ∈ range (n + 1), (fun k m => f (m + k) k) k (n - k) := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      simp only
      rw [Nat.sub_add_cancel hkn]
    have h4 := sum_antidiag_eq (f := fun k m => f (m + k) k) K fun i j hij => by
      simp [hf, hM (j + i) (by omega)]
    rw [h3]
    refine h4.trans ?_
    rw [sum_comm, Complex.re_sum]
    · refine sum_congr rfl fun n _ => ?_
      rw [tSeq, sum_mul, Complex.re_sum]
      refine (sum_subset (range_subset_range.2 (by omega : M + 1 ≤ K)) fun l _ hl => ?_).symm.trans
        (sum_congr rfl fun l _ => ?_)
      · simp [hf, hM l (by simpa using hl)]
      · simp only [hf]
        congr 1
        rw [map_mul, map_pow, pow_add]
        have : z ^ l * conj z ^ l = 1 := by rw [← mul_pow, hzz, one_pow]
        linear_combination (e (n + l) * conj (e l) * z ^ n) * this
  have h3 : ∑ i ∈ range K, f i i = ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 := by
    have h4 : ∀ i, f i i = ‖e i‖ ^ 2 := by
      intro i
      simp only [hf]
      rw [Complex.mul_conj', norm_mul, norm_pow, hz, one_pow, mul_one]
      exact_mod_cast rfl
    simp_rw [h4]
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_).symm
    rw [hM j (by simpa using hj)]
    simp
  rw [h1, sum_symm_eq hsym, h2, h3]

/-- Fourier expansion of `φ²` for `φ = c + 2 Re E`. -/
theorem phi_sq (hM : ∀ j, M < j → e j = 0) (c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (c + 2 * (anal e M z).re) ^ 2 = c ^ 2 - 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2
      + 2 * (∑ n ∈ range (2 * M + 1), (2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n) * z ^ n).re := by
  have h1 : (∑ n ∈ range (2 * M + 1), (2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n) * z ^ n)
      = ((2 * c : ℝ) : ℂ) * anal e M z + anal e M z ^ 2 + ((2 : ℝ) : ℂ) * ∑ n ∈ range (2 * M + 1), tSeq e M n * z ^ n := by
    rw [anal_sq hM, anal_eq hM, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    ring
  have h2 := norm_anal_sq hM hz
  rw [h1, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h3 : (anal e M z ^ 2).re = 2 * (anal e M z).re ^ 2 - ‖anal e M z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq (anal e M z), Complex.mul_re]
    ring
  rw [h3]
  linarith

/-- `φ²/(2N)`, with `N = ⟨φ'² + φ²⟩ > 0` for `φ = c + 2 Re ∑_{j=1}^{M} e_j z^j`, is a real trigonometric polynomial
`u₀ + 2 Re ∑ c_j z^j` with `u₀ + ∑ j |c_j|² ≤ 1/2`. -/
theorem sq_expansion (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) {N : ℝ} (hNpos : 0 < N)
    (hN : N = 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) :
    ∃ (u0 : ℝ) (a : ℕ → ℂ),
      (∀ x : Circ, (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 / (2 * N) = u0 + 2 * (poly a (2 * M) (fourier 1 x)).re) ∧
      u0 + ∑ j ∈ range (2 * M), ((j : ℝ) + 1) * ‖a (j + 1)‖ ^ 2 ≤ 1 / 2 := by
  have h7 := sq_fourier_bound h0 hM c
  set P := 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hP
  set B := ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hB
  rw [← hN] at h7
  set h : ℕ → ℂ := fun n => 2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n with hh
  have hh0 : h 0 = ((2 * B : ℝ) : ℂ) := by
    simp only [hh, h0, sSeq, tSeq, hB]
    simp [h0, Complex.mul_conj']
  have hphi : ∀ x : Circ, (c + 2 * (anal e M (fourier 1 x)).re) ^ 2
      = c ^ 2 + 2 * B + 2 * (∑ j ∈ range (2 * M), h (j + 1) * (fourier 1 x : ℂ) ^ (j + 1)).re := by
    intro x
    rw [phi_sq hM c (norm_fourier_one x)]
    change _ + 2 * (∑ n ∈ range (2 * M + 1), h n * (fourier 1 x : ℂ) ^ n).re = _
    rw [sum_range_succ' (fun n => h n * (fourier 1 x : ℂ) ^ n) (2 * M), hh0, pow_zero, mul_one, Complex.add_re,
      Complex.ofReal_re]
    ring
  refine ⟨(c ^ 2 + 2 * B) / (2 * N), fun n => h n / ((2 * N : ℝ) : ℂ), fun x => ?_, ?_⟩
  · have h1 : poly (fun n => h n / ((2 * N : ℝ) : ℂ)) (2 * M) (fourier 1 x)
        = (∑ j ∈ range (2 * M), h (j + 1) * (fourier 1 x : ℂ) ^ (j + 1)) / ((2 * N : ℝ) : ℂ) := by
      rw [poly, sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [h1, Complex.div_ofReal_re, hphi]
    ring
  · have hsum : ∑ j ∈ range (2 * M), ((j : ℝ) + 1) * ‖h (j + 1) / ((2 * N : ℝ) : ℂ)‖ ^ 2 ≤ P / (2 * N) := by
      have h1 : ∑ j ∈ range (2 * M), ((j : ℝ) + 1) * ‖h (j + 1) / ((2 * N : ℝ) : ℂ)‖ ^ 2
          = (∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖h n‖ ^ 2) / (2 * N) ^ 2 := by
        rw [sum_range_succ' (fun n : ℕ => (n : ℝ) * ‖h n‖ ^ 2) (2 * M)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
        push_cast
        ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ 2 * P * N * (2 * N) := by gcongr
        _ = _ := by ring
    have h4 : (c ^ 2 + 2 * B) / (2 * N) + P / (2 * N) = 1 / 2 := by
      rw [← add_div, div_eq_div_iff (by positivity) (by norm_num), hN]
      ring
    linarith

/-- `⟨exp (φ²/(2N))⟩ ≤ exp (1/2)` with `N = ⟨φ'² + φ²⟩ > 0`, for real trigonometric polynomials `φ = c + 2 Re ∑_{j=1}^{M} e_j z^j`. -/
theorem exp_sq_bound (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) {N : ℝ} (hNpos : 0 < N)
    (hN : N = 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) :
    ∫ x : Circ, Real.exp ((c + 2 * (anal e M (fourier 1 x)).re) ^ 2 / (2 * N)) ∂circM ≤ Real.exp (1 / 2) := by
  obtain ⟨u0, a, hu, hle⟩ := sq_expansion h0 hM c hNpos hN
  simp_rw [hu]
  have h1 : ∫ x : Circ, Real.exp (u0 + 2 * (poly a (2 * M) (fourier 1 x)).re) ∂circM
      = Real.exp u0 * ∫ x : Circ, ‖Complex.exp (poly a (2 * M) (fourier 1 x))‖ ^ 2 ∂circM := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  calc _ = _ := h1
    _ ≤ Real.exp u0 * Real.exp (∑ j ∈ range (2 * M), ((j : ℝ) + 1) * ‖a (j + 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_norm_exp_poly_le (T := 1) a (2 * M)) (Real.exp_pos _).le
    _ = Real.exp (u0 + ∑ j ∈ range (2 * M), ((j : ℝ) + 1) * ‖a (j + 1)‖ ^ 2) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 hle

/-- Mean of `φ²` against a density: `∫ q φ² ≤ (1 + 2 D(q)) ⟨φ'² + φ²⟩` (derivative with respect to the angle), for real trigonometric
polynomials `φ = c + 2 Re ∑_{j=1}^{M} e_j z^j`. -/
theorem density_sq_bound {q : Circ → ℝ} (hq : IsDensity circM q) (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) :
    ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM
      ≤ (1 + 2 * entropy circM q)
        * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) := by
  set N := 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hN
  have hP0 : 0 ≤ ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 := by positivity
  have hB0 : 0 ≤ ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 := by positivity
  have hN0 : 0 ≤ N := by positivity
  rcases hN0.eq_or_lt with hz | hNpos
  · -- `φ = 0`
    have hc : c = 0 := by
      have : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hB' : ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 = 0 := by nlinarith [sq_nonneg c]
    have hej : ∀ j ∈ range (M + 1), e j = 0 := by
      intro j hj
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖e i‖).1 hB' j hj
      simpa using this
    have hE : ∀ z, anal e M z = 0 := fun z => sum_eq_zero fun j hj => by rw [hej j hj, zero_mul]
    simp only [hE, hc, ← hz]
    simp
  · obtain ⟨u0, a, hu, hle⟩ := sq_expansion h0 hM c hNpos hN
    have hg := gibbs_poly hq u0 a (2 * M)
    simp_rw [← hu] at hg
    have h2 : ∀ x : Circ, q x * ((c + 2 * (anal e M (fourier 1 x)).re) ^ 2 / (2 * N))
        = (2 * N)⁻¹ * (q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2) := fun x => by ring
    simp_rw [h2] at hg
    rw [integral_const_mul] at hg
    have h3 : (2 * N)⁻¹ * ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM ≤ entropy circM q + 1 / 2 := by linarith
    rw [inv_mul_le_iff₀ (by positivity)] at h3
    calc _ ≤ _ := h3
      _ = _ := by ring

theorem entropy_nonneg {q : Circ → ℝ} (hq : IsDensity circM q) : 0 ≤ entropy circM q := by
  simpa using dual_lebedev_milin hq 0

end WeibelThreshold
