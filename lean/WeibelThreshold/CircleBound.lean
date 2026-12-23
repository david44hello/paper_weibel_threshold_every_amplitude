-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
CircleBound.lean - log-mean-exponential bound for periodic C¹ functions, from Lebedev-Milin
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.LebedevMilin

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

theorem fourierCoeff_neg_of_real {fc : AddCircle T → ℂ} (hreal : ∀ x, conj (fc x) = fc x) (n : ℤ) :
    fourierCoeff fc (-n) = conj (fourierCoeff fc n) := by
  unfold fourierCoeff
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, map_mul, hreal, neg_neg]
  rw [fourier_neg, Complex.conj_conj]

/-- **Lebedev-Milin inequality** for a real continuous function on the circle with summable Fourier
coefficients: `∫ exp f ≤ exp (∫ f + ∑_{j ≥ 1} j |f_j|²)`, with any bound `B` on the partial sums. -/
theorem integral_exp_le_of_summable (fc : C(AddCircle T, ℂ)) (f : AddCircle T → ℝ)
    (hfc : ∀ x, fc x = (f x : ℂ)) (hs : Summable (fourierCoeff fc)) {B : ℝ}
    (hB : ∀ N : ℕ, ∑ j ∈ range N, ((j : ℝ) + 1) * ‖fourierCoeff fc ((j + 1 : ℕ) : ℤ)‖ ^ 2 ≤ B) :
    ∫ x, Real.exp (f x) ∂(AddCircle.haarAddCircle (T := T))
      ≤ Real.exp (∫ x, f x ∂(AddCircle.haarAddCircle (T := T)) + B) := by
  set c : ℕ → ℂ := fun j => fourierCoeff fc (j : ℤ) with hc
  set m : ℝ := ∫ x, f x ∂(AddCircle.haarAddCircle (T := T)) with hm
  have hreal : ∀ x, conj (fc x) = fc x := fun x => by rw [hfc, Complex.conj_ofReal]
  have hc0 : fourierCoeff fc 0 = (m : ℂ) := by
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, hfc]
    rw [integral_complex_ofReal]
  have hpow : ∀ (n : ℕ) (x : AddCircle T), (fourier (n : ℤ) x : ℂ) = (fourier 1 x) ^ n := by
    intro n x
    simp [fourier_apply, AddCircle.toCircle_nsmul]
  set u : ℕ → AddCircle T → ℝ := fun N x => 2 * (poly c N (fourier 1 x)).re with hu
  -- pointwise convergence of the partial sums
  have hlim : ∀ x, Tendsto (fun N => u N x) atTop (nhds (f x - m)) := by
    intro x
    have h1 := (has_pointwise_sum_fourier_series_of_summable hs x).nat_add_neg
    have hterm : ∀ n : ℕ, fourierCoeff fc (n : ℤ) • (fourier (n : ℤ) x : ℂ)
        + fourierCoeff fc (-(n : ℤ)) • (fourier (-(n : ℤ)) x : ℂ)
        = ((2 * (c n * (fourier 1 x) ^ n).re : ℝ) : ℂ) := by
      intro n
      rw [fourierCoeff_neg_of_real hreal, fourier_neg, smul_eq_mul, smul_eq_mul, ← map_mul,
        Complex.add_conj, hpow]
    simp_rw [hterm] at h1
    have h2 : HasSum (fun n : ℕ => 2 * (c n * (fourier 1 x : ℂ) ^ n).re) (f x + m) := by
      have h3 : (fc x + fourierCoeff fc 0 • (fourier 0 x : ℂ)) = ((f x + m : ℝ) : ℂ) := by
        rw [hc0, hfc, fourier_zero, smul_eq_mul, mul_one]
        push_cast
        rfl
      rw [h3] at h1
      exact_mod_cast h1
    have h4 := (tendsto_add_atTop_iff_nat 1).2 h2.tendsto_sum_nat
    have h5 : ∀ N, ∑ n ∈ range (N + 1), 2 * (c n * (fourier 1 x : ℂ) ^ n).re = u N x + 2 * m := by
      intro N
      rw [sum_range_succ']
      have : (c 0 * (fourier 1 x : ℂ) ^ 0).re = m := by
        simp [hc, hc0]
      rw [this]
      simp only [hu, poly, Complex.re_sum, mul_sum]
    simp_rw [h5] at h4
    have h6 := h4.sub_const (2 * m)
    simp only [add_sub_cancel_right] at h6
    convert h6 using 2
    ring
  -- uniform bound
  have hcs : Summable (fun j : ℕ => ‖c (j + 1)‖) := by
    have h1 : Summable (fun n : ℕ => ‖fourierCoeff fc (n : ℤ)‖) :=
      hs.norm.comp_injective Nat.cast_injective
    exact (summable_nat_add_iff 1).2 h1
  set K : ℝ := ∑' j : ℕ, ‖c (j + 1)‖ with hK
  have hub : ∀ N x, u N x ≤ 2 * K := by
    intro N x
    have : (poly c N (fourier 1 x)).re ≤ K := by
      calc (poly c N (fourier 1 x)).re ≤ ‖poly c N (fourier 1 x)‖ := Complex.re_le_norm _
        _ ≤ ∑ j ∈ range N, ‖c (j + 1) * (fourier 1 x : ℂ) ^ (j + 1)‖ := norm_sum_le _ _
        _ = ∑ j ∈ range N, ‖c (j + 1)‖ := by
            refine sum_congr rfl fun j _ => ?_
            simp
        _ ≤ K := hcs.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    simp only [hu]
    linarith
  have hexp : ∀ N x, ‖Complex.exp (poly c N (fourier 1 x))‖ ^ 2 = Real.exp (u N x) := by
    intro N x
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    simp [hu]
  have hcont : ∀ N, Continuous (u N) := by
    intro N
    have : Continuous (poly c N) := (poly_differentiable c N).continuous
    simp only [hu]
    fun_prop
  have hconv : Tendsto (fun N => ∫ x, Real.exp (u N x) ∂(AddCircle.haarAddCircle (T := T))) atTop
      (nhds (∫ x, Real.exp (f x - m) ∂(AddCircle.haarAddCircle (T := T)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (2 * K))
      (fun N => ((hcont N).rexp).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro N
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hub N x)
    · exact Eventually.of_forall fun x => (Real.continuous_exp.tendsto _).comp (hlim x)
  have hle : ∫ x, Real.exp (f x - m) ∂(AddCircle.haarAddCircle (T := T)) ≤ Real.exp B := by
    refine le_of_tendsto' hconv fun N => ?_
    have h := integral_norm_exp_poly_le (T := T) c N
    simp_rw [hexp] at h
    exact h.trans (Real.exp_le_exp.2 (hB N))
  have hsplit : ∫ x, Real.exp (f x) ∂(AddCircle.haarAddCircle (T := T))
      = Real.exp m * ∫ x, Real.exp (f x - m) ∂(AddCircle.haarAddCircle (T := T)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, Real.exp_add]
  gcongr

end Circle

/-- For a real `L`-periodic `C¹` function `f`, with `k = 2π/L` and `⟨·⟩` the mean over a period,
`⟨exp f⟩ ≤ exp (⟨f⟩ + ⟨f'²⟩ / (2 k²))`. -/
theorem mean_exp_le {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ} (hper : Function.Periodic f L)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    L⁻¹ * ∫ x in (0 : ℝ)..L, Real.exp (f x)
      ≤ Real.exp ((L⁻¹ * ∫ x in (0 : ℝ)..L, f x)
          + (L / (2 * π)) ^ 2 / 2 * (L⁻¹ * ∫ x in (0 : ℝ)..L, f' x ^ 2)) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  -- the function on the circle
  have hliftc : Continuous (hper.lift : AddCircle L → ℝ) := continuous_coinduced_dom.2 hf
  set fr : AddCircle L → ℝ := hper.lift with hfr
  have hfrx : ∀ x : ℝ, fr (x : AddCircle L) = f x := fun x => hper.lift_coe x
  set fc : C(AddCircle L, ℂ) := ⟨fun x => (fr x : ℂ), Complex.continuous_ofReal.comp hliftc⟩ with hfcdef
  have hfc : ∀ x, fc x = (fr x : ℂ) := fun x => rfl
  -- coefficients of f and f'
  set d : ℤ → ℂ := fourierCoeffOn hL (fun x => (f' x : ℂ)) with hddef
  have hcoeff : ∀ n : ℤ, fourierCoeff fc n = fourierCoeffOn hL (fun x => (f x : ℂ)) n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral fc n 0]
    simp only [hfc, hfrx, fourier_coe_apply, zero_add, sub_zero]
  have hcd : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff fc n‖ = (L / (2 * π)) / |(n : ℝ)| * ‖d n‖ := by
    intro n hn
    rw [hcoeff, fourierCoeffOn_of_hasDerivAt hL hn (fun x _ => (hd x).ofReal_comp)
      ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)]
    have h0 : (f L : ℂ) - (f 0 : ℂ) = 0 := by
      have := hper 0
      rw [zero_add] at this
      rw [this, sub_self]
    rw [h0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero]
    simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Complex.norm_I,
      Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hL, Complex.norm_two]
    have hn' : |(n : ℝ)| ≠ 0 := by simpa using hn
    field_simp
    rfl
  have hdneg : ∀ n : ℤ, ‖d (-n)‖ = ‖d n‖ := by
    intro n
    have : d (-n) = conj (d n) := by
      simp only [hddef, fourierCoeffOn_eq_integral]
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
      congr 1
      simp only [intervalIntegral.integral_of_le hL.le]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, neg_neg]
      rw [fourier_neg, Complex.conj_conj]
    rw [this, RCLike.norm_conj]
  -- Parseval for f'
  set D : ℝ := L⁻¹ * ∫ x in (0 : ℝ)..L, f' x ^ 2 with hD
  have hpars : HasSum (fun n : ℤ => ‖d n‖ ^ 2) D := by
    have hmem : MemLp (fun x => (f' x : ℂ)) 2 (volume.restrict (Set.Ioc 0 L)) := by
      have h1 : Continuous fun x => (f' x : ℂ) := Complex.continuous_ofReal.comp hc
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn h1.continuousOn
      refine MemLp.of_bound h1.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Set.Ioc_subset_Icc_self hx)
    have h := hasSum_sq_fourierCoeffOn hL hmem
    convert h using 1
    simp [hD]
  have hD2 : ∀ N : ℕ, ∑ j ∈ range N, ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2 ≤ D / 2 := by
    intro N
    have h1 := hpars.nat_add_neg
    simp only [hdneg] at h1
    have h2 := sum_le_hasSum (range (N + 1)) (fun n _ => by positivity) h1
    rw [sum_range_succ'] at h2
    have h3 : ∑ j ∈ range N, (‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2 + ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2)
        = 2 * ∑ j ∈ range N, ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h3] at h2
    simp only [Nat.cast_zero] at h2
    linarith [sq_nonneg ‖d 0‖]
  -- summability of the coefficients of f
  have hs : Summable (fourierCoeff fc) := by
    have hg : Summable fun n : ℤ => (L / (2 * π)) ^ 2 * (1 / (n : ℝ) ^ 2) + ‖d n‖ ^ 2 :=
      ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left _).add hpars.summable
    refine Summable.of_norm_bounded_eventually hg ?_
    have hne : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
    filter_upwards [hne] with n hn
    rw [hcd n hn]
    have h1 : (L / (2 * π)) ^ 2 * (1 / (n : ℝ) ^ 2) = ((L / (2 * π)) / |(n : ℝ)|) ^ 2 := by
      rw [div_pow _ |(n : ℝ)|, sq_abs]
      ring
    rw [h1]
    nlinarith [sq_nonneg ((L / (2 * π)) / |(n : ℝ)| - ‖d n‖), sq_nonneg ((L / (2 * π)) / |(n : ℝ)|),
      sq_nonneg ‖d n‖]
  have hB : ∀ N : ℕ, ∑ j ∈ range N, ((j : ℝ) + 1) * ‖fourierCoeff fc ((j + 1 : ℕ) : ℤ)‖ ^ 2
      ≤ (L / (2 * π)) ^ 2 / 2 * D := by
    intro N
    calc _ ≤ ∑ j ∈ range N, (L / (2 * π)) ^ 2 * ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [hcd _ (by exact_mod_cast j.succ_ne_zero), mul_pow, div_pow]
          have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          have habs : |(((j + 1 : ℕ) : ℤ) : ℝ)| = (j : ℝ) + 1 := by
            push_cast
            exact abs_of_pos hj
          rw [habs]
          calc ((j : ℝ) + 1) * ((L / (2 * π)) ^ 2 / ((j : ℝ) + 1) ^ 2 * ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2)
              = ((L / (2 * π)) ^ 2 * ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2) / ((j : ℝ) + 1) := by
                field_simp
            _ ≤ _ := div_le_self (by positivity) hj1
      _ = (L / (2 * π)) ^ 2 * ∑ j ∈ range N, ‖d ((j + 1 : ℕ) : ℤ)‖ ^ 2 := by rw [mul_sum]
      _ ≤ (L / (2 * π)) ^ 2 * (D / 2) := by
          gcongr
          exact hD2 N
      _ = _ := by ring
  have hmain := integral_exp_le_of_summable fc fr hfc hs hB
  have hint : ∀ g : ℝ → ℝ, ∀ gc : AddCircle L → ℝ, (∀ x : ℝ, gc x = g x) →
      ∫ x, gc x ∂(AddCircle.haarAddCircle (T := L)) = L⁻¹ * ∫ x in (0 : ℝ)..L, g x := by
    intro g gc hg
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage L 0, zero_add, smul_eq_mul]
    simp only [hg]
  rw [hint (fun x => Real.exp (f x)) (fun x => Real.exp (fr x)) (fun x => by simp only [hfrx]),
    hint f fr hfrx] at hmain
  exact hmain

end WeibelThreshold
