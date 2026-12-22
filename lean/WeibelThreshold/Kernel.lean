-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Kernel.lean - the kernels K_n with Fourier coefficients 1/(m²+n²): positivity and n K_n ≤ K_1
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Gibbs

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- `k_n(θ) = (π/n) cosh (n π (1 - 2θ)) / sinh (n π)` on `[0,1]`. -/
noncomputable def kerFun (n : ℕ) (θ : ℝ) : ℝ := π / n * Real.cosh (n * π * (1 - 2 * θ)) / Real.sinh (n * π)

theorem kerFun_continuous (n : ℕ) : Continuous (kerFun n) := by
  unfold kerFun
  fun_prop

theorem kerFun_zero_one (n : ℕ) : kerFun n 0 = kerFun n 1 := by
  unfold kerFun
  have h : (n : ℝ) * π * (1 - 2 * 1) = -(n * π * (1 - 2 * 0)) := by ring
  rw [h, Real.cosh_neg]

/-- The kernel on the circle. -/
noncomputable def ker (n : ℕ) : C(Circ, ℂ) :=
  ⟨fun x => ((AddCircle.liftIco 1 0 (kerFun n) x : ℝ) : ℂ), Complex.continuous_ofReal.comp
    (AddCircle.liftIco_zero_continuous (kerFun_zero_one n) (kerFun_continuous n).continuousOn)⟩

theorem ker_coe (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : ker n (θ : Circ) = (kerFun n θ : ℂ) := by
  have h : AddCircle.liftIco 1 0 (kerFun n) (θ : Circ) = kerFun n θ :=
    AddCircle.liftIco_coe_apply (by simpa using hθ)
  simp [ker, h]

theorem exists_rep (x : Circ) : ∃ θ ∈ Set.Ico (0 : ℝ) 1, (θ : Circ) = x := by
  have h : x ∈ ((↑) : ℝ → Circ) '' Set.Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]
    trivial
  simpa using h

theorem sinh_nat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.sinh (n * π) :=
  Real.sinh_pos_iff.2 (by have := Real.pi_pos; positivity)

theorem kerFun_pos {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) : 0 < kerFun n θ := by
  have h1 := sinh_nat_pos hn
  have h2 := Real.cosh_pos (n * π * (1 - 2 * θ))
  have h3 := Real.pi_pos
  unfold kerFun
  positivity

/-- `cosh (n t) sinh a ≤ cosh t sinh (n a)` for `|t| ≤ a`. -/
theorem cosh_sinh_le {n : ℕ} (hn : 1 ≤ n) {t a : ℝ} (ha : 0 < a) (ht : |t| ≤ a) :
    Real.cosh (n * t) * Real.sinh a ≤ Real.cosh t * Real.sinh (n * a) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : Real.cosh (n * t) * Real.cosh a ≤ Real.cosh (n * a) * Real.cosh t := by
    have h1 : Real.cosh (n * |t| + a) ≤ Real.cosh (n * a + |t|) := by
      apply Real.cosh_le_cosh.2
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * |t| + a), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * a + |t|)]
      nlinarith [abs_nonneg t]
    have h2 : Real.cosh (n * |t| - a) ≤ Real.cosh (n * a - |t|) := by
      apply Real.cosh_le_cosh.2
      have h3 : 0 ≤ (n : ℝ) * a - |t| := by nlinarith
      rw [abs_of_nonneg h3, abs_le]
      constructor <;> nlinarith [abs_nonneg t]
    have h4 : Real.cosh (n * t) = Real.cosh (n * |t|) := by
      rw [← Real.cosh_abs (n * t), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
    rw [h4, ← Real.cosh_abs t]
    rw [Real.cosh_add, Real.cosh_add] at h1
    rw [Real.cosh_sub, Real.cosh_sub] at h2
    linarith
  have h5 : Real.cosh (n * a) * Real.sinh a ≤ Real.sinh (n * a) * Real.cosh a := by
    have h6 : 0 ≤ Real.sinh (n * a - a) := Real.sinh_nonneg_iff.2 (by nlinarith)
    rw [Real.sinh_sub] at h6
    linarith
  have hca := Real.cosh_pos a
  have hct := Real.cosh_pos t
  have hsa := Real.sinh_pos_iff.2 ha
  have h7 : (Real.cosh (n * t) * Real.sinh a) * Real.cosh a ≤ (Real.cosh t * Real.sinh (n * a)) * Real.cosh a := by
    calc (Real.cosh (n * t) * Real.sinh a) * Real.cosh a = (Real.cosh (n * t) * Real.cosh a) * Real.sinh a := by ring
      _ ≤ (Real.cosh (n * a) * Real.cosh t) * Real.sinh a := by gcongr
      _ = Real.cosh t * (Real.cosh (n * a) * Real.sinh a) := by ring
      _ ≤ Real.cosh t * (Real.sinh (n * a) * Real.cosh a) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h7 hca

theorem kerFun_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) : (n : ℝ) * kerFun n θ ≤ kerFun 1 θ := by
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : |π * (1 - 2 * θ)| ≤ π := by
    rw [abs_mul, abs_of_pos hpi]
    have : |1 - 2 * θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    nlinarith
  have h := cosh_sinh_le hn hpi ht
  have h1 := sinh_nat_pos hn
  have h2 : 0 < Real.sinh π := Real.sinh_pos_iff.2 hpi
  have h3 : (n : ℝ) * kerFun n θ = π * (Real.cosh (n * (π * (1 - 2 * θ))) / Real.sinh (n * π)) := by
    unfold kerFun
    rw [mul_assoc (n : ℝ) π]
    field_simp
  have h4 : kerFun 1 θ = π * (Real.cosh (π * (1 - 2 * θ)) / Real.sinh π) := by
    unfold kerFun
    simp only [Nat.cast_one, one_mul, div_one]
    ring
  rw [h3, h4]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ h1 h2).2 h) hpi.le

/-- Fourier coefficients of the kernel. -/
theorem fourierCoeff_ker {n : ℕ} (hn : 1 ≤ n) (m : ℤ) : fourierCoeff (ker n) m = 1 / ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℂ := Complex.exp (n * π) with ha
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hS : Complex.sinh (n * π) = (a - a⁻¹) / 2 := by rw [Complex.sinh, ha, Complex.exp_neg]
  have hSne : Complex.sinh (n * π) ≠ 0 := by
    have h := (sinh_nat_pos hn).ne'
    have h2 : ((Real.sinh (n * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    simpa using h2
  have hp : (n : ℂ) + m * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hnR.ne' (by exact_mod_cast this)
  have hq : (n : ℂ) - m * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hnR.ne' (by exact_mod_cast this)
  have h1 : fourierCoeff (ker n) m = ∫ θ in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * m * θ) * (kerFun n θ : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral _ m 0]
    simp only [zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun θ hθ => ?_
    rw [ker_coe n ⟨hθ.1.le, hθ.2⟩, fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have h2 : ∀ θ : ℝ, Complex.exp (-2 * π * Complex.I * m * θ) * (kerFun n θ : ℂ)
      = π / (2 * n * Complex.sinh (n * π)) * (a * Complex.exp (-(2 * π * (n + m * Complex.I)) * θ)
          + a⁻¹ * Complex.exp (2 * π * (n - m * Complex.I) * θ)) := by
    intro θ
    have h3 : (kerFun n θ : ℂ) = π / n * Complex.cosh (n * π * (1 - 2 * θ)) / Complex.sinh (n * π) := by
      unfold kerFun
      push_cast
      rfl
    rw [h3, Complex.cosh, ha, ← Complex.exp_neg]
    have h4 : Complex.exp (-2 * π * Complex.I * m * θ) * Complex.exp (n * π * (1 - 2 * θ))
        = Complex.exp (n * π) * Complex.exp (-(2 * π * (n + m * Complex.I)) * θ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    have h5 : Complex.exp (-2 * π * Complex.I * m * θ) * Complex.exp (-(n * π * (1 - 2 * θ)))
        = Complex.exp (-(n * π)) * Complex.exp (2 * π * (n - m * Complex.I) * θ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [← h4, ← h5]
    field_simp
  have hc1 : -(2 * π * (n + m * Complex.I)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hp)
  have hc2 : 2 * π * (n - m * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hq
  have he1 : Complex.exp (-(2 * π * (n + m * Complex.I)) * (1 : ℝ)) = a⁻¹ ^ 2 := by
    have h3 : -(2 * π * (n + m * Complex.I)) * (1 : ℝ) = (-(n * π) + -(n * π)) + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, Complex.exp_neg, ← ha, sq]
  have he2 : Complex.exp (2 * π * (n - m * Complex.I) * (1 : ℝ)) = a ^ 2 := by
    have h3 : 2 * π * (n - m * Complex.I) * (1 : ℝ) = (n * π + n * π) + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, ← ha, sq]
  have hi : ∀ cc : ℂ, IntervalIntegrable (fun θ : ℝ => Complex.exp (cc * θ)) volume 0 1 := fun cc =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h1]
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc1,
    integral_exp_mul_complex hc2, he1, he2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hprod : (m : ℂ) ^ 2 + (n : ℂ) ^ 2 = (n + m * Complex.I) * (n - m * Complex.I) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hfin : a * ((a⁻¹ ^ 2 - 1) / -(2 * π * (n + m * Complex.I))) + a⁻¹ * ((a ^ 2 - 1) / (2 * π * (n - m * Complex.I)))
      = Complex.sinh (n * π) * (2 * n) / (π * ((n + m * Complex.I) * (n - m * Complex.I))) := by
    rw [hS]
    field_simp
    ring
  rw [hfin, hprod]
  generalize Complex.sinh (n * π) = s at hSne ⊢
  field_simp

theorem summable_coeff {n : ℕ} (hn : 1 ≤ n) : Summable fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.2 one_lt_two) ?_
  have hne : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  filter_upwards [hne] with m hm
  have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hm' (by nlinarith)

theorem ker_hasSum {n : ℕ} (hn : 1 ≤ n) (x : Circ) :
    HasSum (fun m : ℤ => (((1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier m x) (ker n x) := by
  have hc : ∀ m : ℤ, fourierCoeff (ker n) m = (((1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_ker hn]
    push_cast
    rfl
  have hs : Summable (fourierCoeff (ker n)) := by
    have : fourierCoeff (ker n) = fun m : ℤ => (((1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) : ℝ) : ℂ) := funext hc
    rw [this]
    exact Complex.ofRealCLM.summable (summable_coeff hn)
  have h := has_pointwise_sum_fourier_series_of_summable hs x
  simpa only [hc, smul_eq_mul] using h

/-- The quadratic form of the kernel. -/
theorem form_hasSum {n : ℕ} (hn : 1 ≤ n) {G : Circ → ℂ} (hG : Integrable G circM) :
    HasSum (fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖fourierCoeff G m‖ ^ 2)
      (∫ z : Circ × Circ, conj (G z.1) * G z.2 * ker n (z.1 - z.2) ∂circM.prod circM).re := by
  set w : ℤ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) with hw
  have hGc : Integrable (fun x => conj (G x)) circM :=
    hG.mono (Complex.continuous_conj.comp_aestronglyMeasurable hG.1) (Eventually.of_forall fun x => by simp)
  have hGG : Integrable (fun z : Circ × Circ => conj (G z.1) * G z.2) (circM.prod circM) := hGc.mul_prod hG
  set F : ℤ → Circ × Circ → ℂ := fun m z => conj (G z.1) * G z.2 * ((w m : ℂ) * fourier m (z.1 - z.2)) with hF
  have hFi : ∀ m, Integrable (F m) (circM.prod circM) := by
    intro m
    refine hGG.mul_bdd (c := |w m|) ?_ (Eventually.of_forall fun z => ?_)
    · exact (continuous_const.mul ((map_continuous (fourier m)).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp
  have hFn : ∀ m, ∫ z, ‖F m z‖ ∂circM.prod circM = w m * ∫ z : Circ × Circ, ‖conj (G z.1) * G z.2‖ ∂circM.prod circM := by
    intro m
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hwm : 0 ≤ w m := by simp only [hw]; positivity
    simp only [hF]
    rw [norm_mul, norm_mul ((w m : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg hwm]
    have : ‖(fourier m (z.1 - z.2) : ℂ)‖ = 1 := by simp
    rw [this]
    ring
  have hsum : Summable fun m => ∫ z, ‖F m z‖ ∂circM.prod circM := by
    simp_rw [hFn]
    exact (summable_coeff hn).mul_right _
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have hval : ∀ m, ∫ z, F m z ∂circM.prod circM = ((w m * ‖fourierCoeff G m‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    have h1 : ∀ z : Circ × Circ, F m z = (w m : ℂ) * ((fourier m z.1 * conj (G z.1)) * (fourier (-m) z.2 * G z.2)) := by
      intro z
      simp only [hF]
      have h2 : (fourier m (z.1 - z.2) : ℂ) = fourier m z.1 * fourier (-m) z.2 := by
        rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add, smul_neg, neg_smul]
        push_cast
        rfl
      rw [h2]
      ring
    simp_rw [h1]
    rw [integral_const_mul, integral_prod_mul (fun x : Circ => (fourier m x : ℂ) * conj (G x)) (fun y : Circ => (fourier (-m) y : ℂ) * G y)]
    have h3 : ∫ y : Circ, (fourier (-m) y : ℂ) * G y ∂circM = fourierCoeff G m := by
      simp [fourierCoeff]
    have h4 : ∫ x : Circ, (fourier m x : ℂ) * conj (G x) ∂circM = conj (fourierCoeff G m) := by
      rw [← h3, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, fourier_neg, Complex.conj_conj]
    rw [h3, h4, Complex.conj_mul']
    push_cast
    ring
  have hker : ∀ z : Circ × Circ, ∑' m, F m z = conj (G z.1) * G z.2 * ker n (z.1 - z.2) := fun z =>
    ((ker_hasSum hn (z.1 - z.2)).mul_left _).tsum_eq
  simp_rw [hval, hker] at h
  have h5 := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h5
  exact h5

theorem ker_norm_le {n : ℕ} (hn : 1 ≤ n) (x : Circ) : ‖ker n x‖ ≤ 1 / (n : ℝ) * (ker 1 x).re := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rep x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ker_coe n hθ, ker_coe 1 hθ, Complex.norm_real, Real.norm_of_nonneg (kerFun_pos hn θ).le, Complex.ofReal_re,
    one_div, ← div_eq_inv_mul, le_div_iff₀ hn0, mul_comm]
  exact kerFun_le hn hθ

theorem ker_one_real (x : Circ) : ker 1 x = (((ker 1 x).re : ℝ) : ℂ) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rep x
  rw [ker_coe 1 hθ, Complex.ofReal_re]

/-- Comparison of the forms: `∑_m |Ĝ_m|²/(m²+n²) ≤ (1/n) ∑_m |(|G|)^_m|²/(m²+1)`. -/
theorem form_le {n : ℕ} (hn : 1 ≤ n) {G : Circ → ℂ} (hG : Integrable G circM) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖fourierCoeff G m‖ ^ 2
      ≤ 1 / (n : ℝ) * ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + 1) * ‖fourierCoeff (fun x => ((‖G x‖ : ℝ) : ℂ)) m‖ ^ 2 := by
  have hGa : Integrable (fun x => ((‖G x‖ : ℝ) : ℂ)) circM := hG.norm.ofReal
  have h1 := (form_hasSum hn hG).tsum_eq
  have h2 := (form_hasSum le_rfl hGa).tsum_eq
  simp only [Nat.cast_one, one_pow] at h2
  rw [h1, h2]
  have hcont : ∀ k : ℕ, Continuous fun z : Circ × Circ => ker k (z.1 - z.2) := fun k =>
    (map_continuous (ker k)).comp (continuous_fst.sub continuous_snd)
  have hnn : Integrable (fun z : Circ × Circ => ‖G z.1‖ * ‖G z.2‖) (circM.prod circM) := hG.norm.mul_prod hG.norm
  have hnk : Integrable (fun z : Circ × Circ => ‖G z.1‖ * ‖G z.2‖ * (ker 1 (z.1 - z.2)).re) (circM.prod circM) := by
    refine hnn.mul_bdd (c := ‖ker 1‖) (Complex.continuous_re.comp (hcont 1)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    exact (Complex.abs_re_le_norm _).trans ((ker 1).norm_coe_le_norm _)
  have h3 : (∫ z : Circ × Circ, conj ((‖G z.1‖ : ℝ) : ℂ) * ((‖G z.2‖ : ℝ) : ℂ) * ker 1 (z.1 - z.2) ∂circM.prod circM).re
      = ∫ z : Circ × Circ, ‖G z.1‖ * ‖G z.2‖ * (ker 1 (z.1 - z.2)).re ∂circM.prod circM := by
    rw [← Complex.ofReal_re (∫ z : Circ × Circ, ‖G z.1‖ * ‖G z.2‖ * (ker 1 (z.1 - z.2)).re ∂circM.prod circM),
      ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Complex.conj_ofReal]
    rw [ker_one_real]
    push_cast
    simp
  rw [h3, ← integral_const_mul]
  calc _ ≤ ‖∫ z : Circ × Circ, conj (G z.1) * G z.2 * ker n (z.1 - z.2) ∂circM.prod circM‖ := Complex.re_le_norm _
    _ ≤ ∫ z : Circ × Circ, ‖conj (G z.1) * G z.2 * ker n (z.1 - z.2)‖ ∂circM.prod circM := norm_integral_le_integral_norm _
    _ ≤ _ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) (hnk.const_mul _)
          (Eventually.of_forall fun z => ?_)
        simp only
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        calc _ ≤ ‖G z.1‖ * ‖G z.2‖ * (1 / (n : ℝ) * (ker 1 (z.1 - z.2)).re) := by
              gcongr
              exact ker_norm_le hn _
          _ = _ := by ring

end WeibelThreshold
