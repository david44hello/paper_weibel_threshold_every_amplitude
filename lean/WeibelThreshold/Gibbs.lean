-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Gibbs.lean - the Gibbs variational inequality and the dual Lebedev-Milin inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.LebedevMilin

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

namespace IsDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : Ω → ℝ}

theorem integrable (hq : IsDensity μ q) : Integrable q μ := by
  by_contra hcon
  have h := hq.mass
  rw [integral_undef hcon] at h
  exact zero_ne_one h

theorem integrable_mul (hq : IsDensity μ q) {u : Ω → ℝ} (hu : Measurable u) {K : ℝ} (hK : ∀ x, |u x| ≤ K) :
    Integrable (fun x => q x * u x) μ := by
  refine (hq.integrable.mul_const K).mono' (hq.measurable.mul hu).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hq.nonneg x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hK x) (hq.nonneg x)

/-- **Gibbs inequality**: `∫ q u ≤ D(q) + ln ∫ exp u`. -/
theorem gibbs [IsProbabilityMeasure μ] (hq : IsDensity μ q) {u : Ω → ℝ} (hu : Measurable u) {K : ℝ} (hK : ∀ x, |u x| ≤ K) :
    ∫ x, q x * u x ∂μ ≤ entropy μ q + Real.log (∫ x, Real.exp (u x) ∂μ) := by
  have hei : Integrable (fun x => Real.exp (u x)) μ := by
    refine Integrable.of_bound (C := Real.exp K) hu.exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hK x))
  set J := ∫ x, Real.exp (u x) ∂μ with hJ
  have hJ0 : 0 < J := integral_exp_pos hei
  have hqu := hq.integrable_mul hu hK
  have hpt : ∀ x, q x * u x ≤ q x * Real.log (q x) + Real.log J * q x + (Real.exp (u x) / J - q x) := by
    intro x
    rcases (hq.nonneg x).eq_or_lt with h | h
    · rw [← h]
      simpa using (div_pos (Real.exp_pos (u x)) hJ0).le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (u x)) hJ0) h)
      rw [Real.log_div (div_pos (Real.exp_pos _) hJ0).ne' h.ne', Real.log_div (Real.exp_pos _).ne' hJ0.ne',
        Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : q x * (Real.exp (u x) / J / q x - 1) = Real.exp (u x) / J - q x := by field_simp
      rw [h3] at h2
      nlinarith
  have h1 : Integrable (fun x => q x * Real.log (q x) + Real.log J * q x) μ :=
    hq.finite_entropy.add (hq.integrable.const_mul _)
  have h2 : Integrable (fun x => Real.exp (u x) / J - q x) μ := (hei.div_const J).sub hq.integrable
  have h := integral_mono hqu (h1.add h2) hpt
  refine h.trans_eq ?_
  change ∫ x, ((q x * Real.log (q x) + Real.log J * q x) + (Real.exp (u x) / J - q x)) ∂μ = _
  rw [integral_add h1 h2, integral_add hq.finite_entropy (hq.integrable.const_mul _), integral_const_mul,
    integral_sub (hei.div_const J) hq.integrable, integral_div, ← hJ, hq.mass, div_self hJ0.ne', entropy]
  ring

end IsDensity

theorem norm_fourier_one (x : Circ) : ‖(fourier 1 x : ℂ)‖ = 1 := by simp

theorem fourier_nat (n : ℕ) (x : Circ) : (fourier (n : ℤ) x : ℂ) = (fourier 1 x) ^ n := by
  simp [fourier_apply, AddCircle.toCircle_nsmul]

theorem poly_bound (c : ℕ → ℂ) (N : ℕ) (x : Circ) : ‖poly c N (fourier 1 x)‖ ≤ ∑ j ∈ range N, ‖c (j + 1)‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  simp

theorem measurable_poly (c : ℕ → ℂ) (N : ℕ) : Measurable fun x : Circ => poly c N (fourier 1 x) := by
  have : Continuous (poly c N) := (poly_differentiable c N).continuous
  exact (this.comp (map_continuous _)).measurable

/-- Gibbs inequality combined with Lebedev-Milin: for `u = u₀ + 2 Re ∑_{j=1}^{N} c_j z^j`,
`∫ q u ≤ D(q) + u₀ + ∑ j |c_j|²`. -/
theorem gibbs_poly {q : Circ → ℝ} (hq : IsDensity circM q) (u0 : ℝ) (c : ℕ → ℂ) (N : ℕ) :
    ∫ x, q x * (u0 + 2 * (poly c N (fourier 1 x)).re) ∂circM
      ≤ entropy circM q + u0 + ∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2 := by
  set K := ∑ j ∈ range N, ‖c (j + 1)‖
  have hK : ∀ x : Circ, |u0 + 2 * (poly c N (fourier 1 x)).re| ≤ |u0| + 2 * K := by
    intro x
    calc _ ≤ |u0| + |2 * (poly c N (fourier 1 x)).re| := abs_add_le _ _
      _ ≤ |u0| + 2 * K := by
          rw [abs_mul, abs_two]
          gcongr
          exact (Complex.abs_re_le_norm _).trans (poly_bound c N x)
  have hm : Measurable fun x : Circ => u0 + 2 * (poly c N (fourier 1 x)).re :=
    measurable_const.add ((Complex.measurable_re.comp (measurable_poly c N)).const_mul 2)
  have h := hq.gibbs hm hK
  have h1 : ∫ x, Real.exp (u0 + 2 * (poly c N (fourier 1 x)).re) ∂circM
      = Real.exp u0 * ∫ x : Circ, ‖Complex.exp (poly c N (fourier 1 x))‖ ^ 2 ∂circM := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  have h2 := integral_norm_exp_poly_le (T := 1) c N
  have h3 : 0 < ∫ x, Real.exp (u0 + 2 * (poly c N (fourier 1 x)).re) ∂circM := by
    refine integral_exp_pos (Integrable.of_bound (C := Real.exp (|u0| + 2 * K)) hm.exp.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hK x))
  have h4 : Real.log (∫ x, Real.exp (u0 + 2 * (poly c N (fourier 1 x)).re) ∂circM)
      ≤ u0 + ∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2 := by
    rw [Real.log_le_iff_le_exp h3, h1, Real.exp_add]
    gcongr
  linarith

/-- **Dual Lebedev-Milin inequality**: `∑_{j=1}^{N} |q_j|²/j ≤ D(q)`. -/
theorem dual_lebedev_milin {q : Circ → ℝ} (hq : IsDensity circM q) (N : ℕ) :
    ∑ j ∈ range N, ‖∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM‖ ^ 2 / ((j : ℝ) + 1) ≤ entropy circM q := by
  set a : ℕ → ℂ := fun j => ∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ j) ∂circM with ha
  set c : ℕ → ℂ := fun j => a j / (j : ℂ) with hc
  have h := gibbs_poly hq 0 c N
  have hqc : Integrable (fun x => (q x : ℂ)) circM := hq.integrable.ofReal
  have hterm : ∀ j : ℕ, Integrable (fun x : Circ => (q x : ℂ) * (fourier 1 x : ℂ) ^ j) circM := by
    intro j
    refine hqc.mul_bdd (c := 1) (((map_continuous (fourier (T := 1) 1)).pow j).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    simp
  have hconj : ∀ j, ∫ x, (q x : ℂ) * (fourier 1 x : ℂ) ^ j ∂circM = conj (a j) := by
    intro j
    rw [ha, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  have hval : ∫ x, q x * (0 + 2 * (poly c N (fourier 1 x)).re) ∂circM
      = 2 * ∑ j ∈ range N, ‖a (j + 1)‖ ^ 2 / ((j : ℝ) + 1) := by
    have h1 : ∫ x, (q x : ℂ) * poly c N (fourier 1 x) ∂circM = ∑ j ∈ range N, c (j + 1) * conj (a (j + 1)) := by
      have h2 : ∀ x : Circ, (q x : ℂ) * poly c N (fourier 1 x)
          = ∑ j ∈ range N, c (j + 1) * ((q x : ℂ) * (fourier 1 x : ℂ) ^ (j + 1)) := by
        intro x
        rw [poly, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp_rw [h2]
      rw [integral_finset_sum _ fun j _ => (hterm (j + 1)).const_mul _]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul, hconj]
    have h3 : Integrable (fun x : Circ => (q x : ℂ) * poly c N (fourier 1 x)) circM :=
      hqc.mul_bdd (c := ∑ j ∈ range N, ‖c (j + 1)‖) (measurable_poly c N).aestronglyMeasurable
        (Eventually.of_forall (poly_bound c N))
    have h4 : ∀ x : Circ, q x * (0 + 2 * (poly c N (fourier 1 x)).re) = 2 * ((q x : ℂ) * poly c N (fourier 1 x)).re := by
      intro x
      rw [Complex.re_ofReal_mul]
      ring
    simp_rw [h4]
    rw [integral_const_mul]
    congr 1
    have h5 := integral_re h3
    simp only [RCLike.re_to_complex] at h5
    rw [h5, h1, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    have h6 : c (j + 1) * conj (a (j + 1)) = ((‖a (j + 1)‖ ^ 2 / ((j : ℝ) + 1) : ℝ) : ℂ) := by
      rw [hc]
      push_cast
      rw [div_mul_eq_mul_div, Complex.mul_conj']
    rw [h6, Complex.ofReal_re]
  have hsum : ∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2 = ∑ j ∈ range N, ‖a (j + 1)‖ ^ 2 / ((j : ℝ) + 1) := by
    refine sum_congr rfl fun j _ => ?_
    have h1 : ‖((j + 1 : ℕ) : ℂ)‖ = (j : ℝ) + 1 := by
      rw [Complex.norm_natCast]
      push_cast
      rfl
    have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [hc]
    simp only [norm_div, h1]
    field_simp
  rw [hval, hsum] at h
  linarith

end WeibelThreshold
