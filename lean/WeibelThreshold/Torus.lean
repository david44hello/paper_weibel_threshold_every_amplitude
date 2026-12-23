-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Torus.lean - the entropy inequality on the square torus
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.DensitySqBound
public import WeibelThreshold.Kernel
public import WeibelThreshold.CircleBound

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- A bound for sums over `ℤ` of an even nonnegative function. -/
theorem sum_even_le {F : ℤ → ℝ} (h0 : ∀ n, 0 ≤ F n) (heven : ∀ n, F (-n) = F n) {B : ℝ}
    (hB : ∀ N : ℕ, ∑ j ∈ range N, F ((j : ℤ) + 1) ≤ B) : Summable F ∧ ∑' n, F n ≤ F 0 + 2 * B := by
  have hs : Summable fun j : ℕ => F ((j : ℤ) + 1) := summable_of_sum_range_le (fun j => h0 _) hB
  have hle : ∑' j : ℕ, F ((j : ℤ) + 1) ≤ B := hs.tsum_le_of_sum_range_le hB
  have h1 := hs.hasSum
  have h2 : HasSum (fun j : ℕ => F (-((j : ℤ) + 1))) (∑' j : ℕ, F ((j : ℤ) + 1)) := by simpa only [heven] using h1
  have h := h1.of_add_one_of_neg_add_one h2
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  linarith

theorem fourier_neg_nat (n : ℕ) (x : Circ) : (fourier (-(n : ℤ)) x : ℂ) = conj ((fourier 1 x : ℂ) ^ n) := by
  rw [fourier_neg, fourier_nat]

section Circle

variable {q : Circ → ℝ}

theorem weighted_form_le (hq : IsDensity circM q) {g : Circ → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + 1) * ‖fourierCoeff (fun x => ((q x * g x : ℝ) : ℂ)) m‖ ^ 2
      ≤ (1 + 2 * entropy circM q) * ∫ x, q x * g x ^ 2 ∂circM := by
  set G : Circ → ℂ := fun x => ((q x * g x : ℝ) : ℂ) with hG
  set a : ℤ → ℂ := fourierCoeff G with ha
  set F : ℤ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) ^ 2 + 1) * ‖a m‖ ^ 2 with hF
  set Y := ∫ x, q x * g x ^ 2 ∂circM with hY
  set lam := 1 + 2 * entropy circM q with hlam
  have hlam0 : 0 < lam := by
    have := entropy_nonneg hq
    linarith
  have hqg : Integrable (fun x => q x * g x) circM := hq.integrable_mul hg hg1
  have hGi : Integrable G circM := hqg.ofReal
  have hreal : ∀ x, conj (G x) = G x := fun x => Complex.conj_ofReal _
  have haneg : ∀ m, a (-m) = conj (a m) := fourierCoeff_neg_of_real hreal
  have ha0 : a 0 = ((∫ x, q x * g x ∂circM : ℝ) : ℂ) := by
    simp only [ha, fourierCoeff, neg_zero, fourier_zero, one_smul, hG]
    rw [integral_complex_ofReal]
  have hak : ∀ j : ℕ, ∫ x, G x * (fourier 1 x : ℂ) ^ j ∂circM = conj (a j) := by
    intro j
    rw [← haneg, ha, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [neg_neg, smul_eq_mul]
    rw [fourier_nat, mul_comm]
  -- partial sums
  have hpart : ∀ M : ℕ, F 0 + 2 * ∑ j ∈ range M, F ((j : ℤ) + 1) ≤ lam * Y := by
    intro M
    set c : ℝ := ∫ x, q x * g x ∂circM with hc
    set e : ℕ → ℂ := fun j => if 1 ≤ j ∧ j ≤ M then a j / (((j : ℝ) ^ 2 + 1 : ℝ) : ℂ) else 0 with he
    have he0 : e 0 = 0 := by simp [he]
    have heM : ∀ j, M < j → e j = 0 := fun j hj => by simp [he, not_le.2 hj]
    have hesucc : ∀ j ∈ range M, e (j + 1) = a ((j + 1 : ℕ) : ℤ) / ((((j + 1 : ℕ) : ℝ) ^ 2 + 1 : ℝ) : ℂ) := by
      intro j hj
      have : j + 1 ≤ M := mem_range.1 hj
      simp [he, this]
    set S := F 0 + 2 * ∑ j ∈ range M, F ((j : ℤ) + 1) with hS
    have hF0 : F 0 = c ^ 2 := by
      simp only [hF, ha0]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp
    have hN : 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 = S := by
      have h1 : ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 = ∑ j ∈ range M, F ((j : ℤ) + 1) := by
        rw [← sum_add_distrib, sum_range_succ', he0]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        refine sum_congr rfl fun j hj => ?_
        rw [hesucc j hj, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp only [hF]
        push_cast
        have : ((j : ℝ) + 1) ^ 2 + 1 ≠ 0 := by positivity
        field_simp
      rw [hS, hF0, ← h1]
      ring
    have h8 := density_sq_bound hq he0 heM c
    rw [hN] at h8
    set φ : Circ → ℝ := fun x => c + 2 * (anal e M (fourier 1 x)).re with hφ
    have hEm : Measurable fun x : Circ => anal e M (fourier 1 x) := by
      have : Continuous fun x : Circ => anal e M (fourier 1 x) := by
        unfold anal
        fun_prop
      exact this.measurable
    have hEb : ∀ x : Circ, ‖anal e M (fourier 1 x)‖ ≤ ∑ j ∈ range (M + 1), ‖e j‖ := by
      intro x
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      simp
    set C := |c| + 2 * ∑ j ∈ range (M + 1), ‖e j‖ with hC
    have hφm : Measurable φ := measurable_const.add ((Complex.measurable_re.comp hEm).const_mul 2)
    have hφb : ∀ x, |φ x| ≤ C := by
      intro x
      calc _ ≤ |c| + |2 * (anal e M (fourier 1 x)).re| := abs_add_le _ _
        _ ≤ _ := by
            rw [abs_mul, abs_two, hC]
            have := (Complex.abs_re_le_norm _).trans (hEb x)
            linarith
    have hφ2i : Integrable (fun x => q x * φ x ^ 2) circM := by
      refine hq.integrable_mul (hφm.pow_const 2) (K := C ^ 2) fun x => ?_
      rw [abs_pow]
      have := hφb x
      gcongr
    have hg2i : Integrable (fun x => q x * g x ^ 2) circM := by
      refine hq.integrable_mul (hg.pow_const 2) (K := 1 ^ 2) fun x => ?_
      rw [abs_pow]
      have := hg1 x
      gcongr
    have hgφi : Integrable (fun x => q x * (g x * φ x)) circM := by
      refine hq.integrable_mul (hg.mul hφm) (K := 1 * C) fun x => ?_
      rw [abs_mul]
      exact mul_le_mul (hg1 x) (hφb x) (abs_nonneg _) zero_le_one
    have hval : ∫ x, q x * (g x * φ x) ∂circM = S := by
      have h1 : ∀ x : Circ, q x * (g x * φ x) = c * (q x * g x) + 2 * (G x * anal e M (fourier 1 x)).re := by
        intro x
        simp only [hφ, hG]
        rw [Complex.re_ofReal_mul]
        ring
      have hGE : Integrable (fun x : Circ => G x * anal e M (fourier 1 x)) circM :=
        hGi.mul_bdd hEm.aestronglyMeasurable (Eventually.of_forall hEb)
      have h2 : ∫ x, G x * anal e M (fourier 1 x) ∂circM = ∑ j ∈ range (M + 1), e j * conj (a j) := by
        have h3 : ∀ x : Circ, G x * anal e M (fourier 1 x) = ∑ j ∈ range (M + 1), e j * (G x * (fourier 1 x : ℂ) ^ j) := by
          intro x
          rw [anal, mul_sum]
          exact sum_congr rfl fun j _ => by ring
        simp_rw [h3]
        rw [integral_finset_sum]
        · exact sum_congr rfl fun j _ => by rw [integral_const_mul, hak]
        · intro j _
          refine (hGi.mul_bdd (c := 1) (((map_continuous (fourier (T := 1) 1)).pow j).aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)).const_mul _
          simp
      have h4 := integral_re hGE
      simp only [RCLike.re_to_complex] at h4
      simp_rw [h1]
      have hGEr : Integrable (fun x : Circ => (G x * anal e M (fourier 1 x)).re) circM := hGE.re
      rw [integral_add (hqg.const_mul c) (hGEr.const_mul 2), integral_const_mul, integral_const_mul, ← hc]
      rw [h4, h2, Complex.re_sum, hS, hF0, sum_range_succ', he0, zero_mul, Complex.zero_re, add_zero, ← sq]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      rw [hesucc j hj, div_mul_eq_mul_div, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [hF]
      push_cast
      ring
    have hpt : ∀ x, 2 * (q x * (g x * φ x)) ≤ lam * (q x * g x ^ 2) + lam⁻¹ * (q x * φ x ^ 2) := by
      intro x
      have h1 : 0 ≤ q x * (lam⁻¹ * (lam * g x - φ x) ^ 2) := mul_nonneg (hq.nonneg x) (by positivity)
      have h2 : q x * (lam⁻¹ * (lam * g x - φ x) ^ 2)
          = lam * (q x * g x ^ 2) + lam⁻¹ * (q x * φ x ^ 2) - 2 * (q x * (g x * φ x)) := by
        field_simp
        ring
      linarith
    have h := integral_mono (hgφi.const_mul 2) ((hg2i.const_mul lam).add (hφ2i.const_mul lam⁻¹)) hpt
    have h1 : ∫ x, (lam * (q x * g x ^ 2) + lam⁻¹ * (q x * φ x ^ 2)) ∂circM = lam * Y + lam⁻¹ * ∫ x, q x * φ x ^ 2 ∂circM := by
      rw [integral_add (hg2i.const_mul lam) (hφ2i.const_mul lam⁻¹), integral_const_mul, integral_const_mul]
    have h2 : 2 * S ≤ lam * Y + lam⁻¹ * ∫ x, q x * φ x ^ 2 ∂circM := by
      calc 2 * S = ∫ x, 2 * (q x * (g x * φ x)) ∂circM := by rw [integral_const_mul, hval]
        _ ≤ _ := h
        _ = _ := h1
    have h3 : lam⁻¹ * ∫ x, q x * φ x ^ 2 ∂circM ≤ S := by
      rw [inv_mul_le_iff₀ hlam0]
      exact h8
    linarith
  have hF0' : ∀ m, 0 ≤ F m := fun m => by simp only [hF]; positivity
  have hFeven : ∀ m, F (-m) = F m := by
    intro m
    simp only [hF]
    rw [haneg, RCLike.norm_conj]
    push_cast
    ring
  have h := (sum_even_le hF0' hFeven (B := (lam * Y - F 0) / 2) fun N => by linarith [hpart N]).2
  linarith

end Circle

/-! ### The torus -/

/-- Marginal density in the first variable. -/
noncomputable def marg (p : Circ × Circ → ℝ) (x : Circ) : ℝ := ∫ y, p (x, y) ∂circM

/-- Partial Fourier coefficient in the second variable. -/
noncomputable def part (p : Circ × Circ → ℝ) (n : ℤ) (x : Circ) : ℂ := ∫ y, (fourier (-n) y : ℂ) * (p (x, y) : ℂ) ∂circM

section Torus

variable {p : Circ × Circ → ℝ}

theorem marg_nonneg (hp : IsDensity torM p) (x : Circ) : 0 ≤ marg p x := integral_nonneg fun y => hp.nonneg _

theorem measurable_marg (hp : IsDensity torM p) : Measurable (marg p) :=
  hp.measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_part (hp : IsDensity torM p) (n : ℤ) : Measurable (part p n) := by
  have h : Measurable fun z : Circ × Circ => (fourier (-n) z.2 : ℂ) * (p z : ℂ) :=
    ((map_continuous (fourier (T := 1) (-n))).measurable.comp measurable_snd).mul
      (Complex.measurable_ofReal.comp hp.measurable)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem norm_part_le (hp : IsDensity torM p) (n : ℤ) (x : Circ) : ‖part p n x‖ ≤ marg p x := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.nonneg _)]
  simp

theorem coeff2_integrable (hp : IsDensity torM p) (m n : ℤ) :
    Integrable (fun z : Circ × Circ => (fourier (-m) z.1 : ℂ) * ((fourier (-n) z.2 : ℂ) * (p z : ℂ))) torM := by
  have h1 : Measurable fun z : Circ × Circ => (fourier (-m) z.1 : ℂ) * (fourier (-n) z.2 : ℂ) :=
    ((map_continuous (fourier (T := 1) (-m))).measurable.comp measurable_fst).mul
      ((map_continuous (fourier (T := 1) (-n))).measurable.comp measurable_snd)
  have h2 := hp.integrable.ofReal (𝕜 := ℂ) |>.bdd_mul (c := 1) h1.aestronglyMeasurable (Eventually.of_forall fun z => by simp)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [mul_assoc]
  rfl

theorem fourierCoeff_part (hp : IsDensity torM p) (m n : ℤ) : fourierCoeff (part p n) m = coeff2 p m n := by
  rw [coeff2, integral_prod _ (coeff2_integrable hp m n), fourierCoeff]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [part, smul_eq_mul]
  rw [integral_const_mul]

theorem coeff2_neg (m n : ℤ) : coeff2 p (-m) (-n) = conj (coeff2 p m n) := by
  rw [coeff2, coeff2, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal, neg_neg]
  rw [fourier_neg, fourier_neg, Complex.conj_conj, Complex.conj_conj]

/-- The fiber over almost every `x`: Jensen's inequality and the dual Lebedev-Milin inequality for `p(x,·)/q(x)`. -/
theorem fiber_bounds (hp : IsDensity torM p) : ∀ᵐ x ∂circM,
    marg p x * Real.log (marg p x) ≤ ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM ∧
    ∀ N : ℕ, ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * (marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2)
      ≤ ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM - marg p x * Real.log (marg p x) := by
  filter_upwards [hp.integrable.prod_right_ae, hp.finite_entropy.prod_right_ae] with x h1 h2
  set H := ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM with hH
  rcases (marg_nonneg hp x).eq_or_lt with hq0 | hqpos
  · have hz : (fun y => p (x, y)) =ᵐ[circM] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => hp.nonneg _) h1).1 hq0.symm
    have hHz : H = 0 := by
      rw [hH]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with y hy
      have hy' : p (x, y) = 0 := hy
      simp [hy']
    rw [← hq0, hHz]
    simp
  · set Q := marg p x with hQ
    have hr : IsDensity circM fun y => p (x, y) / Q := by
      have hpt : ∀ y, p (x, y) / Q * Real.log (p (x, y) / Q) = p (x, y) * Real.log (p (x, y)) / Q - Real.log Q / Q * p (x, y) := by
        intro y
        rcases (hp.nonneg (x, y)).eq_or_lt with h | h
        · rw [← h]
          simp
        · rw [Real.log_div h.ne' hqpos.ne']
          ring
      refine ⟨(hp.measurable.comp measurable_prodMk_left).div_const Q, fun y => div_nonneg (hp.nonneg _) hqpos.le, ?_, ?_⟩
      · rw [integral_div]
        exact div_self hqpos.ne'
      · simp_rw [hpt]
        exact (h2.div_const Q).sub (h1.const_mul _)
    have hent : entropy circM (fun y => p (x, y) / Q) = H / Q - Real.log Q := by
      have hpt : ∀ y, p (x, y) / Q * Real.log (p (x, y) / Q) = p (x, y) * Real.log (p (x, y)) / Q - Real.log Q / Q * p (x, y) := by
        intro y
        rcases (hp.nonneg (x, y)).eq_or_lt with h | h
        · rw [← h]
          simp
        · rw [Real.log_div h.ne' hqpos.ne']
          ring
      simp only [entropy]
      simp_rw [hpt]
      rw [integral_sub (h2.div_const Q) (h1.const_mul _), integral_div, integral_const_mul]
      change H / Q - Real.log Q / Q * Q = _
      field_simp
    have hdual := dual_lebedev_milin hr
    have hcoef : ∀ j : ℕ, ∫ y, ((p (x, y) / Q : ℝ) : ℂ) * conj ((fourier 1 y : ℂ) ^ (j + 1)) ∂circM = part p ((j : ℤ) + 1) x / (Q : ℂ) := by
      intro j
      rw [part, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← fourier_neg_nat (j + 1) y]
      push_cast
      ring
    have hmain : ∀ N : ℕ, ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * (Q * (‖part p ((j : ℤ) + 1) x‖ / Q) ^ 2) ≤ H - Q * Real.log Q := by
      intro N
      have h := mul_le_mul_of_nonneg_left (hdual N) hqpos.le
      rw [hent, mul_sum] at h
      have h3 : Q * (H / Q - Real.log Q) = H - Q * Real.log Q := by field_simp
      rw [h3] at h
      refine (le_of_eq (sum_congr rfl fun j _ => ?_)).trans h
      rw [hcoef, norm_div, Complex.norm_real, Real.norm_of_nonneg hqpos.le]
      ring
    refine ⟨?_, hmain⟩
    have := hmain 0
    simp only [range_zero, sum_empty] at this
    linarith

theorem fiber_entropy_integrable (hp : IsDensity torM p) :
    Integrable (fun x => ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM) circM := hp.finite_entropy.integral_prod_left

theorem marg_isDensity (hp : IsDensity torM p) : IsDensity circM (marg p) where
  measurable := measurable_marg hp
  nonneg := marg_nonneg hp
  mass := (integral_prod _ hp.integrable).symm.trans hp.mass
  finite_entropy := by
    have hqi : Integrable (marg p) circM := hp.integrable.integral_prod_left
    refine ((fiber_entropy_integrable hp).norm.add (hqi.add (integrable_const 1))).mono'
      ((measurable_marg hp).mul (measurable_marg hp).log).aestronglyMeasurable ?_
    filter_upwards [fiber_bounds hp] with x hx
    have h0 := marg_nonneg hp x
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    have h1 : marg p x - 1 ≤ marg p x * Real.log (marg p x) := by
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simp
      · have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
        rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at h2
        exact h2
    have h3 := le_abs_self (∫ y, p (x, y) * Real.log (p (x, y)) ∂circM)
    have h4 := abs_nonneg (∫ y, p (x, y) * Real.log (p (x, y)) ∂circM)
    rw [Real.norm_eq_abs]
    constructor <;> linarith [hx.1]

/-- The terms with a fixed second index `n ≥ 1`. -/
theorem row_le (hp : IsDensity torM p) {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2
      ≤ 1 / (n : ℝ) * ((1 + 2 * entropy circM (marg p)) * ∫ x, marg p x * (‖part p n x‖ / marg p x) ^ 2 ∂circM) := by
  have hq := marg_isDensity hp
  have hPi : Integrable (part p n) circM :=
    hq.integrable.mono' (measurable_part hp n).aestronglyMeasurable (Eventually.of_forall (norm_part_le hp n))
  have h1 := form_le hn hPi
  have hg : ∀ x, (fun x => ((‖part p n x‖ : ℝ) : ℂ)) x = ((marg p x * (‖part p n x‖ / marg p x) : ℝ) : ℂ) := by
    intro x
    simp only
    congr 1
    rcases (marg_nonneg hp x).eq_or_lt with h | h
    · have h2 := norm_part_le hp n x
      rw [← h] at h2 ⊢
      rw [zero_mul]
      exact le_antisymm h2 (norm_nonneg _)
    · field_simp
  rw [funext hg] at h1
  have h2 := weighted_form_le hq (g := fun x => ‖part p n x‖ / marg p x)
    ((measurable_part hp n).norm.div (measurable_marg hp)) fun x => by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (marg_nonneg hp x))]
      exact div_le_one_of_le₀ (norm_part_le hp n x) (marg_nonneg hp x)
  simp_rw [fourierCoeff_part hp] at h1
  refine h1.trans ?_
  gcongr

theorem row_summable (hp : IsDensity torM p) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun m : ℤ => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2 := by
  have hPi : Integrable (part p n) circM :=
    (marg_isDensity hp).integrable.mono' (measurable_part hp n).aestronglyMeasurable (Eventually.of_forall (norm_part_le hp n))
  have h := (form_hasSum hn hPi).summable
  simpa only [fourierCoeff_part hp] using h

/-- Sum over the rows `1 ≤ n ≤ N`. -/
theorem rows_le (hp : IsDensity torM p) (N : ℕ) :
    ∑ j ∈ range N, ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) * ‖coeff2 p m ((j + 1 : ℕ) : ℤ)‖ ^ 2
      ≤ (1 + 2 * entropy circM (marg p)) * (entropy torM p - entropy circM (marg p)) := by
  have hq := marg_isDensity hp
  have hd := entropy_nonneg hq
  set f : ℕ → Circ → ℝ := fun j x => marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 with hf
  have hfi : ∀ j, Integrable (f j) circM := by
    intro j
    refine hq.integrable_mul (((measurable_part hp _).norm.div (measurable_marg hp)).pow_const 2) (K := 1 ^ 2) fun x => ?_
    rw [abs_pow, abs_of_nonneg (div_nonneg (norm_nonneg _) (marg_nonneg hp x))]
    have := div_le_one_of_le₀ (norm_part_le hp ((j : ℤ) + 1) x) (marg_nonneg hp x)
    have h0 := div_nonneg (norm_nonneg (part p ((j : ℤ) + 1) x)) (marg_nonneg hp x)
    gcongr
  have h1 : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ∫ x, f j x ∂circM ≤ entropy torM p - entropy circM (marg p) := by
    have h2 : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ∫ x, f j x ∂circM = ∫ x, ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * f j x ∂circM := by
      rw [integral_finset_sum _ fun j _ => (hfi j).const_mul _]
      exact sum_congr rfl fun j _ => by rw [integral_const_mul]
    have h3 : entropy torM p = ∫ x, ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM ∂circM := integral_prod _ hp.finite_entropy
    rw [h2, h3, entropy, ← integral_sub (fiber_entropy_integrable hp) hq.finite_entropy]
    refine integral_mono_ae (integrable_finset_sum _ fun j _ => (hfi j).const_mul _)
      ((fiber_entropy_integrable hp).sub hq.finite_entropy) ?_
    filter_upwards [fiber_bounds hp] with x hx
    exact hx.2 N
  calc _ ≤ ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ((1 + 2 * entropy circM (marg p)) * ∫ x, f j x ∂circM) := by
        refine sum_le_sum fun j _ => ?_
        have h := row_le hp (n := j + 1) (by omega)
        simp only [hf]
        push_cast at h ⊢
        exact h
    _ = (1 + 2 * entropy circM (marg p)) * ∑ j ∈ range N, 1 / ((j : ℝ) + 1) * ∫ x, f j x ∂circM := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by gcongr

theorem fourierCoeff_marg (hp : IsDensity torM p) (m : ℤ) : fourierCoeff (fun x => (marg p x : ℂ)) m = coeff2 p m 0 := by
  rw [← fourierCoeff_part hp]
  congr 1
  ext x
  simp only [part, neg_zero, fourier_zero, one_mul, marg]
  rw [integral_complex_ofReal]

/-- The row `n = 0`. -/
theorem row_zero_le (hp : IsDensity torM p) (N : ℕ) :
    ∑ j ∈ range N, (1 : ℝ) / (((j : ℝ) + 1) ^ 2) * ‖coeff2 p ((j : ℤ) + 1) 0‖ ^ 2 ≤ entropy circM (marg p) := by
  refine le_trans (sum_le_sum fun j _ => ?_) (dual_lebedev_milin (marg_isDensity hp) N)
  have h1 : ∫ x, (marg p x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM = coeff2 p ((j : ℤ) + 1) 0 := by
    rw [← fourierCoeff_marg hp, fourierCoeff]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [← fourier_neg_nat (j + 1) x, mul_comm]
    push_cast
    rfl
  rw [h1, div_mul_eq_mul_div, one_mul]
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

/-- **Entropy inequality on the square torus.** For every probability density `p` on the torus with finite entropy `D`,
`(1/2) ∑_{k ≠ 0} |p̂_k|² / |k|² ≤ D + D²/2`. (The term `k = 0` is `0` by Lean's convention `x / 0 = 0`.) -/
theorem torus_entropy_inequality (hp : IsDensity torM p) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ∧
    1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
      ≤ entropy torM p + entropy torM p ^ 2 / 2 := by
  set D := entropy torM p with hD
  set d := entropy circM (marg p) with hd
  have hd0 : 0 ≤ d := entropy_nonneg (marg_isDensity hp)
  set t : ℤ → ℤ → ℝ := fun n m => (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2 with ht
  have ht0 : ∀ n m, 0 ≤ t n m := fun n m => by simp only [ht]; positivity
  have htneg : ∀ n m, t (-n) (-m) = t n m := by
    intro n m
    simp only [ht]
    rw [coeff2_neg, RCLike.norm_conj]
    push_cast
    ring
  -- row 0
  have hrow0 := sum_even_le (F := t 0) (ht0 0) (fun m => by simpa using htneg 0 m) (B := d) fun N => by
    have h := row_zero_le hp N
    simp only [ht]
    push_cast
    simpa using h
  have ht00 : t 0 0 = 0 := by simp [ht]
  -- rows n ≠ 0
  set U : ℤ → ℝ := fun n => ∑' m, t n m with hU
  have hUeven : ∀ n, U (-n) = U n := by
    intro n
    simp only [hU]
    rw [← (Equiv.neg ℤ).tsum_eq (t (-n))]
    exact tsum_congr fun m => htneg n m
  have hrows : ∀ N : ℕ, ∑ j ∈ range N, U ((j : ℤ) + 1) ≤ (1 + 2 * d) * (D - d) := by
    intro N
    have h := rows_le hp N
    simp only [hU, ht]
    push_cast at h ⊢
    exact h
  have hUs := sum_even_le (F := U) (fun n => tsum_nonneg (ht0 n)) hUeven hrows
  have htsum : ∀ n, Summable (t n) := by
    intro n
    rcases lt_trichotomy n 0 with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      have h1 : Summable (t ((k + 1 : ℕ) : ℤ)) := row_summable hp (by omega)
      have h2 := (Equiv.neg ℤ).summable_iff.2 h1
      refine h2.congr fun m => ?_
      have := htneg ((k + 1 : ℕ) : ℤ) (-m)
      rw [neg_neg] at this
      exact this.symm
    · rw [h]
      exact hrow0.1
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      exact row_summable hp (by omega)
  have hS : Summable fun z : ℤ × ℤ => t z.1 z.2 := (summable_prod_of_nonneg fun z => ht0 _ _).2 ⟨htsum, hUs.1⟩
  have hS' : Summable fun z : ℤ × ℤ => t z.2 z.1 := (Equiv.prodComm ℤ ℤ).summable_iff.2 hS
  have hform : (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) = fun z : ℤ × ℤ => t z.2 z.1 := by
    ext z
    simp only [ht]
    ring
  rw [hform]
  refine ⟨hS', ?_⟩
  have h1 : ∑' z : ℤ × ℤ, t z.2 z.1 = ∑' n, U n := by
    rw [← hS.tsum_prod' htsum]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq fun z : ℤ × ℤ => t z.1 z.2
  have h2 : U 0 ≤ 2 * d := by
    have := hrow0.2
    rw [ht00] at this
    linarith
  rw [h1]
  nlinarith [hUs.2, sq_nonneg (D - 2 * d)]

/-- The same bound on a rectangle: with the longest side as unit, the wavevector `(m, n)` has squared length
`m² + s² n²` with `s ≥ 1`. -/
theorem rectangle_entropy_inequality (hp : IsDensity torM p) {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun k : ℤ × ℤ => ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + s ^ 2 * (k.2 : ℝ) ^ 2)) ∧
    1 / 2 * ∑' k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + s ^ 2 * (k.2 : ℝ) ^ 2)
      ≤ entropy torM p + entropy torM p ^ 2 / 2 := by
  obtain ⟨hsum, hle⟩ := torus_entropy_inequality hp
  have hpt : ∀ k : ℤ × ℤ, ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + s ^ 2 * (k.2 : ℝ) ^ 2)
      ≤ ‖coeff2 p k.1 k.2‖ ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    intro k
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have h0 : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + s ^ 2 * (k.2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (k.2 : ℝ)]
    have h1 : 0 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by positivity
    rcases h1.eq_or_lt with h | h
    · have hk1 : (k.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      have hk2 : (k.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      rw [hk1, hk2, mul_zero]
    · exact div_le_div_of_nonneg_left (sq_nonneg _) h h0
  have hsum' := Summable.of_nonneg_of_le (fun k => by positivity) hpt hsum
  exact ⟨hsum', (mul_le_mul_of_nonneg_left (hsum'.tsum_le_tsum hpt hsum) (by norm_num)).trans hle⟩

end Torus

end WeibelThreshold
