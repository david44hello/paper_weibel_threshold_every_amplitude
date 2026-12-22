-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux6.lean - a gain in the dual Lebedev-Milin inequality from weights
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Gibbs

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-! ### Comparison of the Taylor coefficients -/

/-- Admissible weights: `ω₁ = 1`, `0 < ω_n < 1` for `n ≥ 2`, and `∑_{j < n} j ω_j ≤ c n (1 - ω_n)`. -/
structure IsWeight (ω : ℕ → ℝ) (cc : ℝ) : Prop where
  pos : ∀ n, 1 ≤ n → 0 < ω n
  one : ω 1 = 1
  lt_one : ∀ n, 2 ≤ n → ω n < 1
  gain : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ range n, ((j : ℝ) + 1) * ω (j + 1) ≤ cc * (((n : ℝ) + 1) * (1 - ω (n + 1)))

theorem norm_add_sq_le_weight {u v : ℂ} {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 / w + ‖v‖ ^ 2 / (1 - w) := by
  have h2 : 0 < 1 - w := by linarith
  have h3 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  refine h3.trans ?_
  rw [div_add_div _ _ h0.ne' h2.ne', le_div_iff₀ (mul_pos h0 h2)]
  nlinarith [sq_nonneg ((1 - w) * ‖u‖ - w * ‖v‖)]

/-- If `β` are the Taylor coefficients of `exp (∑ α_j z^j)` and `γ` those of `exp (c ∑ (|α_j|²/ω_j) z^j)`, both given by their recursions,
then `|β_n|² ≤ γ_n / c` for `n ≥ 1`. -/
theorem coeff_sq_le_weight {ω : ℕ → ℝ} {cc : ℝ} (hcc : 0 < cc) (hω : IsWeight ω cc) {α β : ℕ → ℂ} {γ : ℕ → ℝ} (hβ0 : β 0 = 1) (hγ0 : γ 0 = 1)
    (hβ : ∀ n : ℕ, ((n : ℂ) + 1) * β (n + 1) = ∑ j ∈ range (n + 1), ((j : ℂ) + 1) * α (j + 1) * β (n - j))
    (hγ : ∀ n : ℕ, ((n : ℝ) + 1) * γ (n + 1) = ∑ j ∈ range (n + 1), ((j : ℝ) + 1) * (cc * (‖α (j + 1)‖ ^ 2 / ω (j + 1))) * γ (n - j)) :
    ∀ n, ‖β (n + 1)‖ ^ 2 ≤ γ (n + 1) / cc := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hNc : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    set y : ℂ := ∑ j ∈ range n, ((j : ℂ) + 1) * α (j + 1) * β (n - j) with hy
    set W : ℝ := ∑ j ∈ range n, ((j : ℝ) + 1) * (‖α (j + 1)‖ ^ 2 / ω (j + 1)) * γ (n - j) with hW
    have hβn : β (n + 1) = α (n + 1) + y / ((n : ℂ) + 1) := by
      have h := hβ n
      rw [sum_range_succ, Nat.sub_self, hβ0, mul_one, ← hy] at h
      field_simp
      rw [mul_comm (β (n + 1)), h]
      ring
    have hγn : γ (n + 1) / cc = ‖α (n + 1)‖ ^ 2 / ω (n + 1) + W / ((n : ℝ) + 1) := by
      have h := hγ n
      rw [sum_range_succ, Nat.sub_self, hγ0, mul_one] at h
      have h1 : ∑ j ∈ range n, ((j : ℝ) + 1) * (cc * (‖α (j + 1)‖ ^ 2 / ω (j + 1))) * γ (n - j) = cc * W := by
        rw [hW, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [h1] at h
      have h2 : γ (n + 1) = (cc * W + ((n : ℝ) + 1) * (cc * (‖α (n + 1)‖ ^ 2 / ω (n + 1)))) / ((n : ℝ) + 1) := by
        rw [← h]
        field_simp
      rw [h2]
      field_simp
      ring
    rw [hγn]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hy0 : y = 0 := by rw [hy, hn, range_zero, sum_empty]
      have hW0 : W = 0 := by rw [hW, hn, range_zero, sum_empty]
      rw [hβn, hy0, hW0, hn]
      simp [hω.one]
    have hw0 := hω.pos (n + 1) (by omega)
    have hw1 := hω.lt_one (n + 1) (by omega)
    have h1 : 0 < 1 - ω (n + 1) := by linarith
    have hjc : ∀ j : ℕ, ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
      intro j
      have := Complex.norm_natCast (j + 1)
      push_cast at this
      exact this
    -- Cauchy-Schwarz
    have hcs : ‖y‖ ^ 2 ≤ (∑ j ∈ range n, ((j : ℝ) + 1) * ω (j + 1))
        * ∑ j ∈ range n, ((j : ℝ) + 1) * (‖α (j + 1)‖ ^ 2 / ω (j + 1)) * ‖β (n - j)‖ ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (∑ j ∈ range n, ‖((j : ℂ) + 1) * α (j + 1) * β (n - j)‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ _ := by
            refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun j _ => ?_) (fun j _ => ?_) fun j _ => ?_
            · have := hω.pos (j + 1) (by omega)
              positivity
            · have := hω.pos (j + 1) (by omega)
              positivity
            · have := (hω.pos (j + 1) (by omega)).ne'
              rw [norm_mul, norm_mul, hjc]
              field_simp
    have hle : ∑ j ∈ range n, ((j : ℝ) + 1) * (‖α (j + 1)‖ ^ 2 / ω (j + 1)) * ‖β (n - j)‖ ^ 2 ≤ W / cc := by
      rw [hW, sum_div]
      refine sum_le_sum fun j hj => ?_
      have hjn : j < n := mem_range.1 hj
      have h2 := ih (n - j - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n - j)] at h2
      have h3 := hω.pos (j + 1) (by omega)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hW0 : 0 ≤ W := by
      have h2 : 0 ≤ W / cc := le_trans (sum_nonneg fun j _ => by
        have h3 := hω.pos (j + 1) (by omega)
        positivity) hle
      have h3 := mul_nonneg h2 hcc.le
      rwa [div_mul_cancel₀ _ hcc.ne'] at h3
    have hy2 : ‖y‖ ^ 2 ≤ (((n : ℝ) + 1) * (1 - ω (n + 1))) * W := by
      calc ‖y‖ ^ 2 ≤ _ := hcs
        _ ≤ (cc * (((n : ℝ) + 1) * (1 - ω (n + 1)))) * (W / cc) := by
            refine mul_le_mul (hω.gain n hn) hle (sum_nonneg fun j _ => ?_) (by positivity)
            have h3 := hω.pos (j + 1) (by omega)
            positivity
        _ = _ := by field_simp
    calc ‖β (n + 1)‖ ^ 2 ≤ ‖α (n + 1)‖ ^ 2 / ω (n + 1) + ‖y / ((n : ℂ) + 1)‖ ^ 2 / (1 - ω (n + 1)) := by
          rw [hβn]
          exact norm_add_sq_le_weight hw0 hw1
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [norm_div, hjc, div_pow, div_div, div_le_div_iff₀ (by positivity) hN]
          calc ‖y‖ ^ 2 * ((n : ℝ) + 1) ≤ ((((n : ℝ) + 1) * (1 - ω (n + 1))) * W) * ((n : ℝ) + 1) := by gcongr
            _ = _ := by ring

/-- Partial sums of `|β_n|²` for `exp (∑_{j ≤ N} h_j z^j)`. -/
theorem sum_sq_taylorCoeff_le_weight {ω : ℕ → ℝ} {cc : ℝ} (hcc : 0 < cc) (hω : IsWeight ω cc) (h : ℕ → ℂ) (N M : ℕ) :
    ∑ n ∈ range M, ‖taylorCoeff (fun z => Complex.exp (poly h N z)) n‖ ^ 2
      ≤ 1 + (Real.exp (cc * ∑ j ∈ range N, ‖h (j + 1)‖ ^ 2 / ω (j + 1)) - 1) / cc := by
  set X : ℕ → ℝ := fun j => cc * (‖h j‖ ^ 2 / ω j) with hX
  set d : ℕ → ℂ := fun j => ((X j : ℝ) : ℂ) with hd
  set G : ℂ → ℂ := fun z => Complex.exp (poly d N z) with hG
  have hGd : Differentiable ℂ G := (poly_differentiable d N).cexp
  have hγsum : HasSum (fun n => (taylorCoeff G n).re) (Real.exp (cc * ∑ j ∈ range N, ‖h (j + 1)‖ ^ 2 / ω (j + 1))) := by
    have h1 := Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hGd 0 1)
    convert h1 using 1
    · ext n
      simp [taylorCoeff, div_eq_inv_mul]
    · have : poly d N 1 = ((cc * ∑ j ∈ range N, ‖h (j + 1)‖ ^ 2 / ω (j + 1) : ℝ) : ℂ) := by
        rw [mul_sum]
        simp [poly, hd, hX]
      rw [hG]
      simp only [this]
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
  have hγ0 : (taylorCoeff G 0).re = 1 := by simp [taylorCoeff, hG, poly_zero]
  have hβ0 : taylorCoeff (fun z => Complex.exp (poly h N z)) 0 = 1 := by simp [taylorCoeff, poly_zero]
  have hle : ∀ n, ‖taylorCoeff (fun z => Complex.exp (poly h N z)) (n + 1)‖ ^ 2 ≤ (taylorCoeff G (n + 1)).re / cc := by
    refine coeff_sq_le_weight hcc hω (α := taylorCoeff (poly h N)) (γ := fun n => (taylorCoeff G n).re) hβ0 hγ0
      (fun n => taylorCoeff_exp_rec (poly_differentiable h N) n) ?_
    intro n
    have h1 := congrArg Complex.re (taylorCoeff_exp_rec (poly_differentiable d N) n)
    have hl : (((n : ℂ) + 1) * taylorCoeff G (n + 1)).re = ((n : ℝ) + 1) * (taylorCoeff G (n + 1)).re := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hl, Complex.re_sum] at h1
    rw [h1]
    refine sum_congr rfl fun j _ => ?_
    rw [taylorCoeff_poly, taylorCoeff_poly]
    have hreal : ((j : ℂ) + 1) * (if j < N then d (j + 1) else 0)
        = (((j : ℝ) + 1) * (cc * (‖(if j < N then h (j + 1) else 0)‖ ^ 2 / ω (j + 1))) : ℝ) := by
      split_ifs <;> simp [hd, hX]
    rw [hreal, Complex.re_ofReal_mul]
  have hEpos : 0 ≤ (Real.exp (cc * ∑ j ∈ range N, ‖h (j + 1)‖ ^ 2 / ω (j + 1)) - 1) / cc := by
    refine div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hcc.le (sum_nonneg fun j _ => ?_)))) hcc.le
    have := hω.pos (j + 1) (by omega)
    positivity
  rcases M with _ | M
  · rw [range_zero, sum_empty]
    linarith
  rw [sum_range_succ', hβ0, norm_one, one_pow, add_comm]
  gcongr
  have h2 : ∀ n, 0 ≤ (taylorCoeff G (n + 1)).re := fun n => by
    have h3 := mul_nonneg ((sq_nonneg _).trans (hle n)) hcc.le
    rwa [div_mul_cancel₀ _ hcc.ne'] at h3
  have h4 := (hasSum_nat_add_iff' 1).2 hγsum
  rw [sum_range_one, hγ0] at h4
  calc _ ≤ ∑ n ∈ range M, (taylorCoeff G (n + 1)).re / cc := sum_le_sum fun n _ => hle n
    _ = (∑ n ∈ range M, (taylorCoeff G (n + 1)).re) / cc := by rw [sum_div]
    _ ≤ _ := by
        gcongr
        exact sum_le_hasSum _ (fun n _ => h2 n) h4

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Mean of `|exp (∑ c_j z^j)|²`, from any bound of the partial sums of the squared Taylor coefficients. -/
theorem integral_norm_exp_poly_le_of (c : ℕ → ℂ) (N : ℕ) {B : ℝ}
    (hB : ∀ M : ℕ, ∑ n ∈ range M, ‖taylorCoeff (fun z => Complex.exp (poly c N z)) n‖ ^ 2 ≤ B) :
    ∫ x : AddCircle T, ‖Complex.exp (poly c N (fourier 1 x))‖ ^ 2 ∂AddCircle.haarAddCircle ≤ B := by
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
  exact hB M

end Circle

/-! ### The function `Θ` -/

/-- `Θ(z) = 2 z - ln (1 + (exp (c z) - 1)/c)`. -/
noncomputable def gainTheta (cc z : ℝ) : ℝ := 2 * z - Real.log (1 + (Real.exp (cc * z) - 1) / cc)

theorem theta_arg {cc : ℝ} (hc0 : 0 < cc) (z : ℝ) : 1 + (Real.exp (cc * z) - 1) / cc = (Real.exp (cc * z) - (1 - cc)) / cc := by
  field_simp
  ring

/-- `Θ` lies above its tangents, and its slope is positive. -/
theorem theta_tangent {cc z0 : ℝ} (hc0 : 0 < cc) (hc1 : cc < 1) (hz0 : 0 ≤ z0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 ≤ x → gainTheta cc z0 + m * (x - z0) ≤ gainTheta cc x := by
  set E := Real.exp (cc * z0) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set a := 1 - cc with ha
  have ha0 : 0 < a := by linarith
  have hEa : 0 < E - a := by linarith
  refine ⟨2 - cc * E / (E - a), ?_, fun x hx => ?_⟩
  · have : cc * E / (E - a) ≤ 1 := by
      rw [div_le_one hEa]
      nlinarith
    linarith
  have hx1 : 1 ≤ Real.exp (cc * x) := Real.one_le_exp (by positivity)
  have hxa : 0 < Real.exp (cc * x) - a := by linarith
  have key : Real.exp (cc * x) - a ≤ (E - a) * Real.exp (cc * E / (E - a) * (x - z0)) := by
    set y := cc * E / (E - a) * (x - z0) with hy
    have h1 := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ 0) (show 0 ≤ 1 - a / E by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith) (show 0 ≤ a / E by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
    have h2 : (1 - a / E) * y = cc * x - cc * z0 := by
      rw [hy]
      have : E ≠ 0 := by linarith
      field_simp
    rw [h2, Real.exp_sub, ← hE] at h1
    have hE0 : 0 < E := by linarith
    rw [div_le_iff₀ hE0] at h1
    have h3 : ((1 - a / E) * Real.exp y + a / E) * E = (E - a) * Real.exp y + a := by field_simp
    rw [h3] at h1
    linarith
  have h4 : Real.log ((Real.exp (cc * x) - a) / cc) ≤ Real.log ((E - a) / cc) + cc * E / (E - a) * (x - z0) := by
    rw [Real.log_div hxa.ne' hc0.ne', Real.log_div hEa.ne' hc0.ne']
    have h5 := Real.log_le_log hxa key
    rw [Real.log_mul hEa.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
    linarith
  rw [gainTheta, gainTheta, theta_arg hc0, theta_arg hc0]
  change 2 * z0 - Real.log ((E - a) / cc) + _ ≤ 2 * x - Real.log ((Real.exp (cc * x) - a) / cc)
  linarith

/-- `Θ(z) ≥ z + α z² - α (1+2α) z³ / 3` for `z ≥ 0`, with `α = (1-c)/2`. -/
theorem theta_lower {cc z : ℝ} (hc0 : 0 < cc) (hc1 : cc < 1) (hz : 0 ≤ z) :
    z + (1 - cc) / 2 * z ^ 2 - (1 - cc) / 2 * (1 + (1 - cc)) / 3 * z ^ 3 ≤ gainTheta cc z := by
  set F : ℝ → ℝ := fun z => 2 * z - Real.log (1 + (Real.exp (cc * z) - 1) / cc)
    - (z + (1 - cc) / 2 * z ^ 2 - (1 - cc) / 2 * (1 + (1 - cc)) / 3 * z ^ 3) with hF
  have harg : ∀ z : ℝ, 0 ≤ z → 0 < 1 + (Real.exp (cc * z) - 1) / cc := by
    intro z hz
    have : 0 ≤ Real.exp (cc * z) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    positivity
  have hd : ∀ z : ℝ, 0 ≤ z → HasDerivAt F (2 - Real.exp (cc * z) / (1 + (Real.exp (cc * z) - 1) / cc)
      - (1 + (1 - cc) * z - (1 - cc) / 2 * (1 + (1 - cc)) * z ^ 2)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℝ => Real.exp (cc * z)) (Real.exp (cc * z) * cc) z := by
      simpa using ((hasDerivAt_id z).const_mul cc).exp
    have h2 : HasDerivAt (fun z : ℝ => 1 + (Real.exp (cc * z) - 1) / cc) (Real.exp (cc * z)) z := by
      have h3 := ((h1.sub_const 1).div_const cc).const_add 1
      rwa [mul_div_assoc, div_self hc0.ne', mul_one] at h3
    have h4 := h2.log (harg z hz).ne'
    have h5 := ((hasDerivAt_id z).const_mul 2).sub h4
    have h6 : HasDerivAt (fun z : ℝ => z + (1 - cc) / 2 * z ^ 2 - (1 - cc) / 2 * (1 + (1 - cc)) / 3 * z ^ 3)
        (1 + (1 - cc) * z - (1 - cc) / 2 * (1 + (1 - cc)) * z ^ 2) z := by
      refine HasDerivAt.congr_deriv (((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul ((1 - cc) / 2))).sub
        ((hasDerivAt_pow 3 z).const_mul ((1 - cc) / 2 * (1 + (1 - cc)) / 3))) ?_
      norm_num
      ring
    refine HasDerivAt.congr_deriv (h5.sub h6) ?_
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz => ?_
    have hz0 : 0 ≤ z := interior_subset hz
    rw [(hd z hz0).deriv]
    have hE : 1 + cc * z + (cc * z) ^ 2 / 2 ≤ Real.exp (cc * z) := Real.quadratic_le_exp_of_nonneg (by positivity)
    set E := Real.exp (cc * z)
    have hA := harg z hz0
    have h9 : 0 < E - (1 - cc) := by
      have : 0 ≤ cc * z + (cc * z) ^ 2 / 2 := by positivity
      linarith
    rw [theta_arg hc0, div_div_eq_mul_div, sub_sub, sub_nonneg, ← le_sub_iff_add_le, div_le_iff₀ h9]
    have h10 : 0 ≤ 1 - z + (1 + (1 - cc)) / 2 * z ^ 2 := by nlinarith [sq_nonneg (z - 1), sq_nonneg z]
    have h11 := mul_le_mul_of_nonneg_right hE h10
    have h12 : 0 ≤ (1 - cc) * cc * z ^ 3 := by
      have : 0 ≤ 1 - cc := by linarith
      positivity
    have h13 : 0 ≤ cc ^ 2 * (1 + (1 - cc)) * z ^ 4 := by
      have : 0 ≤ 1 - cc := by linarith
      positivity
    have h14 : 1 - (1 - cc) * z + (1 - cc) / 2 * (1 + (1 - cc)) * z ^ 2 ≤ E * (1 - z + (1 + (1 - cc)) / 2 * z ^ 2) := by
      refine le_trans ?_ h11
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : 0 ≤ 1 - cc)]
  have h0 : F 0 = 0 := by simp [hF]
  have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
  rw [h0] at h1
  simp only [hF] at h1
  rw [gainTheta]
  linarith

end WeibelThreshold
