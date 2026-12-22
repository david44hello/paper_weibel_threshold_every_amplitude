-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
LebedevMilin.lean - the Lebedev-Milin inequality on the circle, proved from Mathlib
-/
-- version 1.0, December 2026
module

public import Mathlib

@[expose] public section

open MeasureTheory Finset
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- Coefficient comparison: if `β` are the Taylor coefficients of `exp (∑ α_j z^j)` and `γ` those of
`exp (∑ j |α_j|² z^j)`, both given by their recursions, then `|β_n|² ≤ γ_n`. -/
theorem coeff_sq_le {α β : ℕ → ℂ} {γ : ℕ → ℝ} (h0 : ‖β 0‖ ^ 2 ≤ γ 0)
    (hβ : ∀ n : ℕ, ((n : ℂ) + 1) * β (n + 1)
      = ∑ j ∈ range (n + 1), ((j : ℂ) + 1) * α (j + 1) * β (n - j))
    (hγ : ∀ n : ℕ, ((n : ℝ) + 1) * γ (n + 1)
      = ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * (((j : ℝ) + 1) * ‖α (j + 1)‖ ^ 2) * γ (n - j)) :
    ∀ n, ‖β n‖ ^ 2 ≤ γ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact h0
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ‖((n : ℂ) + 1) * β (n + 1)‖ ^ 2 ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * γ (n + 1)) := by
      rw [hβ n, hγ n]
      calc ‖∑ j ∈ range (n + 1), ((j : ℂ) + 1) * α (j + 1) * β (n - j)‖ ^ 2
          ≤ (∑ j ∈ range (n + 1), ‖((j : ℂ) + 1) * α (j + 1) * β (n - j)‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ (range (n + 1)).card * ∑ j ∈ range (n + 1), ‖((j : ℂ) + 1) * α (j + 1) * β (n - j)‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ ((n : ℝ) + 1) * ∑ j ∈ range (n + 1),
              ((j : ℝ) + 1) * (((j : ℝ) + 1) * ‖α (j + 1)‖ ^ 2) * γ (n - j) := by
            rw [card_range]
            push_cast
            gcongr with j hj
            have hj' : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
              have := Complex.norm_natCast (j + 1)
              push_cast at this
              exact this
            rw [norm_mul, norm_mul, hj', mul_pow, mul_pow]
            have := ih (n - j) (by omega)
            calc ((j : ℝ) + 1) ^ 2 * ‖α (j + 1)‖ ^ 2 * ‖β (n - j)‖ ^ 2
                ≤ ((j : ℝ) + 1) ^ 2 * ‖α (j + 1)‖ ^ 2 * γ (n - j) := by gcongr
              _ = _ := by ring
    have hn' : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      have := Complex.norm_natCast (n + 1)
      push_cast at this
      exact this
    rw [norm_mul, hn', mul_pow] at h1
    have h2 : ((n : ℝ) + 1) ^ 2 * ‖β (n + 1)‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * γ (n + 1) := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)

/-- Taylor coefficient at the origin. -/
noncomputable def taylorCoeff (F : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n F 0 / (n.factorial : ℂ)

theorem taylorCoeff_exp_rec {p : ℂ → ℂ} (hp : Differentiable ℂ p) (n : ℕ) :
    ((n : ℂ) + 1) * taylorCoeff (fun z => Complex.exp (p z)) (n + 1)
      = ∑ j ∈ range (n + 1), ((j : ℂ) + 1) * taylorCoeff p (j + 1)
          * taylorCoeff (fun z => Complex.exp (p z)) (n - j) := by
  have hF : Differentiable ℂ (fun z => Complex.exp (p z)) := hp.cexp
  have hd : deriv (fun z => Complex.exp (p z)) = fun z => deriv p z * Complex.exp (p z) := by
    ext z
    rw [((hp z).hasDerivAt.cexp).deriv]
    ring
  have hp' : Differentiable ℂ (deriv p) := (hp.contDiff (n := 2)).differentiable_deriv_two
  unfold taylorCoeff
  rw [iteratedDeriv_succ', hd,
    iteratedDeriv_fun_mul (hp'.contDiff.contDiffAt) (hF.contDiff.contDiffAt), sum_div, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [← iteratedDeriv_succ', Nat.cast_choose ℂ hjn, Nat.factorial_succ, Nat.factorial_succ]
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h3 : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - j).factorial_ne_zero
  have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h5 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
  push_cast
  field_simp

/-- The polynomial `∑_{j=1}^{N} c_j z^j`. -/
noncomputable def poly (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range N, c (j + 1) * z ^ (j + 1)

theorem poly_differentiable (c : ℕ → ℂ) (N : ℕ) : Differentiable ℂ (poly c N) := by
  unfold poly
  fun_prop

theorem taylorCoeff_poly (c : ℕ → ℂ) (N j : ℕ) :
    taylorCoeff (poly c N) (j + 1) = if j < N then c (j + 1) else 0 := by
  have hfac : ((j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (j + 1).factorial_ne_zero
  unfold taylorCoeff poly
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · rw [sum_eq_single j]
    · simp [hfac]
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (mem_range.mpr h) hj
  · rw [sum_eq_zero, zero_div]
    intro i hi
    have : j ≠ i := fun hji => h (hji ▸ mem_range.mp hi)
    simp [this]

theorem poly_zero (c : ℕ → ℂ) (N : ℕ) : poly c N 0 = 0 := by simp [poly]

/-- Partial sums of `|β_n|²` for `exp (∑_{j ≤ N} c_j z^j)` are at most `exp (∑_{j ≤ N} j |c_j|²)`. -/
theorem sum_sq_taylorCoeff_le (c : ℕ → ℂ) (N M : ℕ) :
    ∑ n ∈ range M, ‖taylorCoeff (fun z => Complex.exp (poly c N z)) n‖ ^ 2
      ≤ Real.exp (∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2) := by
  set d : ℕ → ℂ := fun j => (((j : ℝ) * ‖c j‖ ^ 2 : ℝ) : ℂ) with hd
  set G : ℂ → ℂ := fun z => Complex.exp (poly d N z) with hG
  have hGd : Differentiable ℂ G := (poly_differentiable d N).cexp
  have hγsum : HasSum (fun n => (taylorCoeff G n).re)
      (Real.exp (∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2)) := by
    have h := Complex.hasSum_taylorSeries_of_entire hGd 0 1
    have h' := Complex.hasSum_re h
    convert h' using 1
    · ext n
      simp [taylorCoeff, div_eq_inv_mul]
    · have : poly d N 1 = ((∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
        simp [poly, hd]
      rw [hG]
      simp only [this]
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
  have hle : ∀ n, ‖taylorCoeff (fun z => Complex.exp (poly c N z)) n‖ ^ 2 ≤ (taylorCoeff G n).re := by
    refine coeff_sq_le (α := taylorCoeff (poly c N)) ?_
      (fun n => taylorCoeff_exp_rec (poly_differentiable c N) n) ?_
    · simp [taylorCoeff, hG, poly_zero]
    · intro n
      have h := congrArg Complex.re (taylorCoeff_exp_rec (poly_differentiable d N) n)
      have hl : (((n : ℂ) + 1) * taylorCoeff G (n + 1)).re = ((n : ℝ) + 1) * (taylorCoeff G (n + 1)).re := by
        have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.re_ofReal_mul]
      rw [hl, Complex.re_sum] at h
      rw [h]
      refine sum_congr rfl fun j _ => ?_
      rw [taylorCoeff_poly, taylorCoeff_poly]
      have hreal : ((j : ℂ) + 1) * (if j < N then d (j + 1) else 0)
          = (((j : ℝ) + 1) * (((j : ℝ) + 1) * ‖(if j < N then c (j + 1) else 0)‖ ^ 2) : ℝ) := by
        split_ifs <;> simp [hd]
      rw [hreal, Complex.re_ofReal_mul]
  calc _ ≤ ∑ n ∈ range M, (taylorCoeff G n).re := sum_le_sum fun n _ => hle n
    _ ≤ _ := sum_le_hasSum _ (fun n _ => (sq_nonneg _).trans (hle n)) hγsum

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Lebedev-Milin for trigonometric polynomials. -/
theorem integral_norm_exp_poly_le (c : ℕ → ℂ) (N : ℕ) :
    ∫ x : AddCircle T, ‖Complex.exp (poly c N (fourier 1 x))‖ ^ 2 ∂AddCircle.haarAddCircle
      ≤ Real.exp (∑ j ∈ range N, ((j : ℝ) + 1) * ‖c (j + 1)‖ ^ 2) := by
  set F : ℂ → ℂ := fun z => Complex.exp (poly c N z) with hF
  have hFd : Differentiable ℂ F := (poly_differentiable c N).cexp
  set b : ℕ → ℂ := taylorCoeff F with hb
  -- partial sums
  set S : ℕ → AddCircle T → ℂ := fun M x => ∑ n ∈ range M, b n * fourier (n : ℤ) x with hS
  have hnorm : ∀ x : AddCircle T, ‖(fourier 1 x : ℂ)‖ = 1 := fun x => by simp
  have hpow : ∀ (n : ℕ) (x : AddCircle T), (fourier (n : ℤ) x : ℂ) = (fourier 1 x) ^ n := by
    intro n x
    simp [fourier_apply, AddCircle.toCircle_nsmul]
  have hser : ∀ z : ℂ, HasSum (fun n => b n * z ^ n) (F z) := by
    intro z
    have h := Complex.hasSum_taylorSeries_of_entire hFd 0 z
    convert h using 1
    ext n
    simp only [hb, taylorCoeff, sub_zero, smul_eq_mul]
    ring
  have hbs : Summable (fun n => ‖b n‖) := by
    have := (hser 1).summable.norm
    simpa using this
  have hlim : ∀ x : AddCircle T, Filter.Tendsto (fun M => S M x) Filter.atTop (nhds (F (fourier 1 x))) := by
    intro x
    have := (hser (fourier 1 x)).tendsto_sum_nat
    simpa [hS, hpow] using this
  have hSb : ∀ M x, ‖S M x‖ ≤ ∑' n, ‖b n‖ := by
    intro M x
    calc ‖S M x‖ ≤ ∑ n ∈ range M, ‖b n * fourier (n : ℤ) x‖ := norm_sum_le _ _
      _ = ∑ n ∈ range M, ‖b n‖ := by
          refine sum_congr rfl fun n _ => ?_
          rw [hpow, norm_mul, norm_pow, hnorm, one_pow, mul_one]
      _ ≤ _ := hbs.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hScont : ∀ M, Continuous (S M) := fun M => by
    simp only [hS]
    fun_prop
  have hconv : Filter.Tendsto (fun M => ∫ x : AddCircle T, ‖S M x‖ ^ 2 ∂AddCircle.haarAddCircle)
      Filter.atTop (nhds (∫ x : AddCircle T, ‖F (fourier 1 x)‖ ^ 2 ∂AddCircle.haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (∑' n, ‖b n‖) ^ 2)
      (fun M => ((hScont M).norm.pow 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro M
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hSb M x
    · exact Filter.Eventually.of_forall fun x => ((hlim x).norm.pow 2)
  have hpars : ∀ M, ∫ x : AddCircle T, ‖S M x‖ ^ 2 ∂AddCircle.haarAddCircle = ∑ n ∈ range M, ‖b n‖ ^ 2 := by
    intro M
    have hon : Orthonormal ℂ (fun n : ℕ => fourierLp (T := T) 2 (n : ℤ)) :=
      orthonormal_fourier.comp _ Nat.cast_injective
    set g : C(AddCircle T, ℂ) := ∑ n ∈ range M, b n • fourier (n : ℤ) with hg
    have hgS : ∀ x, g x = S M x := by
      intro x
      simp [hg, hS, ContinuousMap.sum_apply]
    have h1 : ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g
        = ∑ n ∈ range M, b n • fourierLp (T := T) 2 (n : ℤ) := by
      simp [hg, map_sum, fourierLp]
    have h2 := ContinuousMap.inner_toLp (𝕜 := ℂ) (AddCircle.haarAddCircle (T := T)) g g
    rw [h1, hon.inner_sum] at h2
    have h3 : ∫ x : AddCircle T, g x * conj (g x) ∂AddCircle.haarAddCircle
        = ((∫ x : AddCircle T, ‖S M x‖ ^ 2 ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hgS, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h4 : ∑ n ∈ range M, conj (b n) * b n = ((∑ n ∈ range M, ‖b n‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.conj_mul']
    rw [h3, h4] at h2
    exact_mod_cast h2.symm
  refine le_of_tendsto' hconv fun M => ?_
  rw [hpars M]
  exact sum_sq_taylorCoeff_le c N M

end Circle

end WeibelThreshold
