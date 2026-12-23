-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux8.lean - sharper norms of the kernels weighted with a density, from its entropy
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux5
public import WeibelThreshold.Torus

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- `∫ q φ² ≤ lam ⟨φ'² + ν φ²⟩` for all real trigonometric polynomials `φ = c + 2 Re ∑ e_j z^j`. -/
def SpectralBound (q : Circ → ℝ) (ν lam : ℝ) : Prop :=
  ∀ (e : ℕ → ℂ) (M : ℕ), e 0 = 0 → (∀ j, M < j → e j = 0) → ∀ c : ℝ,
    ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM
      ≤ lam * (2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + ν * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2))

section Gibbs

variable {q : Circ → ℝ} {e : ℕ → ℂ} {M : ℕ}

/-- The inequalities of Gibbs and of Lebedev-Milin for `s φ²`. -/
theorem gibbs_sq (hq : IsDensity circM q) (h0 : e 0 = 0) (hM : ∀ j, M < j → e j = 0) (c : ℝ) {s : ℝ} (hs : 0 < s) :
    s * ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM
      ≤ entropy circM q + s * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2)
        + s ^ 2 * ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2 := by
  set B := ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hB
  set h : ℕ → ℂ := fun n => 2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n with hh
  have hh0 : h 0 = ((2 * B : ℝ) : ℂ) := by
    simp only [hh, h0, sSeq, tSeq, hB]
    simp [h0, Complex.mul_conj']
  have hphi : ∀ x : Circ, (c + 2 * (anal e M (fourier 1 x)).re) ^ 2
      = c ^ 2 + 2 * B + 2 * (poly h (2 * M) (fourier 1 x)).re := by
    intro x
    rw [phi_sq hM c (norm_fourier_one x)]
    change _ + 2 * (∑ n ∈ range (2 * M + 1), h n * (fourier 1 x : ℂ) ^ n).re = _
    rw [sum_range_succ' (fun n => h n * (fourier 1 x : ℂ) ^ n) (2 * M), hh0, pow_zero, mul_one, Complex.add_re,
      Complex.ofReal_re, poly]
    ring
  have hg := gibbs_poly hq (s * (c ^ 2 + 2 * B)) (fun n => (s : ℂ) * h n) (2 * M)
  have h1 : ∀ x : Circ, poly (fun n => (s : ℂ) * h n) (2 * M) (fourier 1 x) = (s : ℂ) * poly h (2 * M) (fourier 1 x) := by
    intro x
    rw [poly, poly, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∀ x : Circ, q x * (s * (c ^ 2 + 2 * B) + 2 * (poly (fun n => (s : ℂ) * h n) (2 * M) (fourier 1 x)).re)
      = s * (q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2) := by
    intro x
    rw [h1, Complex.re_ofReal_mul, hphi]
    ring
  simp_rw [h2] at hg
  rw [integral_const_mul] at hg
  refine hg.trans (le_of_eq ?_)
  congr 1
  rw [sum_range_succ' (fun n : ℕ => (n : ℝ) * ‖h n‖ ^ 2) (2 * M), Nat.cast_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  push_cast
  ring

/-- The first kernel. With `K = 41/40`, any `W ≥ 0` with `W² + 2 K W ≥ 4 K D(q)` gives the bound `1 + W`. -/
theorem spectral_one (hq : IsDensity circM q) {W : ℝ} (hW0 : 0 ≤ W) (hW : 4.1 * entropy circM q ≤ W ^ 2 + 2.05 * W) :
    SpectralBound q 1 (1 + W) := by
  intro e M h0 hM c
  have hR := sq_fourier_bound_sharp h0 hM c
  have hd := entropy_nonneg hq
  set P := 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hP
  set S := c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hS
  set R := ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2 with hRd
  set I := ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM with hI
  set d := entropy circM q with hdd
  have hP0 : 0 ≤ P := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hg : ∀ s : ℝ, 0 < s → s * I ≤ d + s * S + s ^ 2 * R := fun s hs => gibbs_sq hq h0 hM c hs
  rw [one_mul]
  rcases (add_nonneg hP0 hS0).eq_or_lt with hz | hN
  · have hP' : P = 0 := by linarith
    have hS' : S = 0 := by linarith
    have hB' : ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 = 0 := by nlinarith [sq_nonneg c, (by positivity : 0 ≤ ∑ j ∈ range (M + 1), ‖e j‖ ^ 2)]
    have hc : c = 0 := by
      have : c ^ 2 = 0 := by rw [hB'] at hS; linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hej : ∀ j ∈ range (M + 1), e j = 0 := by
      intro j hj
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖e i‖).1 hB' j hj
      simpa using this
    have hE : ∀ z, anal e M z = 0 := fun z => sum_eq_zero fun j hj => by rw [hej j hj, zero_mul]
    rw [← hz, mul_zero, hI]
    simp only [hE, hc]
    simp
  · set N := P + S with hNd
    set s0 := (W + 1.025) / 2.05 with hs0
    have hs00 : 0 < s0 := by positivity
    have h1 := hg (s0 / N) (by positivity)
    have h2 : s0 * I ≤ d * N + s0 * S + s0 ^ 2 * (R / N) := by
      have h3 := mul_le_mul_of_nonneg_right h1 hN.le
      calc s0 * I = s0 / N * I * N := by field_simp
        _ ≤ _ := h3
        _ = _ := by field_simp
    have h4 : R / N ≤ 2 * P - 40 / 41 * (P ^ 2 / N) := by
      rw [div_le_iff₀ hN]
      have : (2 * P - 40 / 41 * (P ^ 2 / N)) * N = 2 * P * N - 40 / 41 * P ^ 2 := by field_simp
      rw [this, hNd]
      linarith
    have h5 : s0 ^ 2 * (R / N) ≤ s0 ^ 2 * (2 * P - 40 / 41 * (P ^ 2 / N)) := by gcongr
    -- complete the square
    have h6 : W * s0 * P ≤ s0 ^ 2 * (P ^ 2 / N) + W ^ 2 * N / 4 := by
      have h7 : 0 ≤ (2 * s0 * P - W * N) ^ 2 / N := by positivity
      have h8 : (2 * s0 * P - W * N) ^ 2 / N = 4 * (s0 ^ 2 * (P ^ 2 / N)) - 4 * (W * s0 * P) + W ^ 2 * N := by
        field_simp
        ring
      linarith
    have h9 : 2 * s0 - 1 = 40 / 41 * W := by rw [hs0]; ring
    have h10 : d + 10 / 41 * W ^ 2 ≤ s0 * W := by
      have : s0 * W = (W ^ 2 + 1.025 * W) / 2.05 := by rw [hs0]; ring
      rw [this, le_div_iff₀ (by norm_num)]
      linarith
    have h11 := mul_le_mul_of_nonneg_right h10 hN.le
    have h12 : s0 * P * (2 * s0 - 1) = 40 / 41 * (W * s0 * P) := by rw [h9]; ring
    have hS' : S = N - P := by rw [hNd]; ring
    refine le_of_mul_le_mul_left ?_ hs00
    rw [hS'] at h2
    linarith

/-- The kernels with `n ≥ 2`: any `lam` with `lam ν ≥ 1` and `lam (lam ν - 1) ≥ (π coth π) D(q)`. -/
theorem spectral_n (hq : IsDensity circM q) {ν lam : ℝ} (hlam : 0 < lam) (h1 : 1 ≤ lam * ν) (hd : 3.1535 * entropy circM q ≤ lam * (lam * ν - 1)) :
    SpectralBound q ν lam := by
  intro e M h0 hM c
  have hR := sq_fourier_bound_prod h0 hM c
  have hd0 := entropy_nonneg hq
  set P := 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 with hP
  set S := c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 with hS
  set R := ∑ n ∈ range (2 * M + 1), (n : ℝ) * ‖2 * (c : ℂ) * e n + sSeq e n + 2 * tSeq e M n‖ ^ 2 with hRd
  set I := ∫ x, q x * (c + 2 * (anal e M (fourier 1 x)).re) ^ 2 ∂circM with hI
  set d := entropy circM q with hdd
  have hP0 : 0 ≤ P := by positivity
  have hS0 : 0 ≤ S := by positivity
  have key : ∀ ε : ℝ, 0 < ε → I ≤ lam * (P + ν * S) + ε * (1 + 3.1535 * S / lam) := by
    intro ε hε
    have hA : 0 < lam * P + ε := by positivity
    have hs : 0 < (d + ε) / (lam * P + ε) := by positivity
    set s := (d + ε) / (lam * P + ε) with hsd
    have hg : s * I ≤ d + s * S + s ^ 2 * R := gibbs_sq hq h0 hM c hs
    have h2 : I ≤ d / s + S + s * R := by
      have h3 : I = s * I / s := by field_simp
      rw [h3, div_le_iff₀ hs]
      calc s * I ≤ _ := hg
        _ = _ := by field_simp
    have h4 : d / s ≤ lam * P + ε := by
      rw [div_le_iff₀ hs, hsd, mul_div_cancel₀ _ hA.ne']
      linarith
    have h5 : s * R ≤ (d + ε) / lam * (3.1535 * S) := by
      calc s * R ≤ s * (3.1535 * P * S) := by gcongr
        _ = (d + ε) * (P / (lam * P + ε)) * (3.1535 * S) := by rw [hsd]; ring
        _ ≤ (d + ε) * (1 / lam) * (3.1535 * S) := by
            have h7 : P / (lam * P + ε) ≤ 1 / lam := by
              rw [div_le_div_iff₀ hA hlam]
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by linarith)) (by positivity)
        _ = _ := by ring
    have h6 : 3.1535 * d / lam ≤ lam * ν - 1 := by
      rw [div_le_iff₀ hlam]
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hS0
    have h8 : (d + ε) / lam * (3.1535 * S) = 3.1535 * d / lam * S + ε * (3.1535 * S / lam) := by ring
    rw [h8] at h5
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hC : 0 < 1 + 3.1535 * S / lam := by positivity
  have h := key (δ / (1 + 3.1535 * S / lam)) (by positivity)
  rwa [div_mul_cancel₀ _ hC.ne'] at h

end Gibbs

/-! ### The quadratic form of the kernel -/

/-- From the bound for `φ²` to the bound for the quadratic form with the weights `1/(m² + ν)`. -/
theorem weighted_form_le_of {q : Circ → ℝ} (hq : IsDensity circM q) {ν lam : ℝ} (hν : 0 < ν) (hlam0 : 0 < lam) (hspec : SpectralBound q ν lam)
    {g : Circ → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + ν) * ‖fourierCoeff (fun x => ((q x * g x : ℝ) : ℂ)) m‖ ^ 2 ≤ lam * ∫ x, q x * g x ^ 2 ∂circM := by
  set G : Circ → ℂ := fun x => ((q x * g x : ℝ) : ℂ) with hG
  set a : ℤ → ℂ := fourierCoeff G with ha
  set F : ℤ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) ^ 2 + ν) * ‖a m‖ ^ 2 with hF
  set Y := ∫ x, q x * g x ^ 2 ∂circM with hY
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
    set c0 : ℝ := ∫ x, q x * g x ∂circM with hc0
    set c : ℝ := c0 / ν with hc
    set e : ℕ → ℂ := fun j => if 1 ≤ j ∧ j ≤ M then a j / (((j : ℝ) ^ 2 + ν : ℝ) : ℂ) else 0 with he
    have he0 : e 0 = 0 := by simp [he]
    have heM : ∀ j, M < j → e j = 0 := fun j hj => by simp [he, not_le.2 hj]
    have hesucc : ∀ j ∈ range M, e (j + 1) = a ((j + 1 : ℕ) : ℤ) / ((((j + 1 : ℕ) : ℝ) ^ 2 + ν : ℝ) : ℂ) := by
      intro j hj
      have : j + 1 ≤ M := mem_range.1 hj
      simp [he, this]
    set S := F 0 + 2 * ∑ j ∈ range M, F ((j : ℤ) + 1) with hS
    have hF0 : F 0 = ν * c ^ 2 := by
      simp only [hF, ha0]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hc]
      field_simp
      simp
    have hN : 2 * ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + ν * (c ^ 2 + 2 * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2) = S := by
      have h1 : ∑ j ∈ range (M + 1), (j : ℝ) ^ 2 * ‖e j‖ ^ 2 + ν * ∑ j ∈ range (M + 1), ‖e j‖ ^ 2 = ∑ j ∈ range M, F ((j : ℤ) + 1) := by
        rw [mul_sum, ← sum_add_distrib, sum_range_succ', he0]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        refine sum_congr rfl fun j hj => ?_
        rw [hesucc j hj, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp only [hF]
        push_cast
        have : ((j : ℝ) + 1) ^ 2 + ν ≠ 0 := by positivity
        field_simp
      rw [hS, hF0, ← h1]
      ring
    have h8 := hspec e M he0 heM c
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
      rw [integral_add (hqg.const_mul c) (hGEr.const_mul 2), integral_const_mul, integral_const_mul, ← hc0]
      have hcc : c * c0 = ν * c ^ 2 := by
        rw [hc]
        field_simp
      rw [h4, h2, Complex.re_sum, hS, hF0, sum_range_succ', he0, zero_mul, Complex.zero_re, add_zero, hcc]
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


theorem ker_real {n : ℕ} (hn : 1 ≤ n) (x : Circ) : ker n x = (((ker n x).re : ℝ) : ℂ) := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rep x
  rw [ker_coe n hθ, Complex.ofReal_re]

theorem ker_norm_eq {n : ℕ} (hn : 1 ≤ n) (x : Circ) : ‖ker n x‖ = (ker n x).re := by
  obtain ⟨θ, hθ, rfl⟩ := exists_rep x
  rw [ker_coe n hθ, Complex.norm_real, Real.norm_of_nonneg (kerFun_pos hn θ).le, Complex.ofReal_re]

/-- The form does not decrease if `G` is replaced by `|G|`. -/
theorem form_le_abs {n : ℕ} (hn : 1 ≤ n) {G : Circ → ℂ} (hG : Integrable G circM) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖fourierCoeff G m‖ ^ 2
      ≤ ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖fourierCoeff (fun x => ((‖G x‖ : ℝ) : ℂ)) m‖ ^ 2 := by
  have hGa : Integrable (fun x => ((‖G x‖ : ℝ) : ℂ)) circM := hG.norm.ofReal
  have h1 := (form_hasSum hn hG).tsum_eq
  have h2 := (form_hasSum hn hGa).tsum_eq
  rw [h1, h2]
  have hcont : ∀ k : ℕ, Continuous fun z : Circ × Circ => ker k (z.1 - z.2) := fun k =>
    (map_continuous (ker k)).comp (continuous_fst.sub continuous_snd)
  have hnn : Integrable (fun z : Circ × Circ => ‖G z.1‖ * ‖G z.2‖) (circM.prod circM) := hG.norm.mul_prod hG.norm
  have hnk : Integrable (fun z : Circ × Circ => ‖G z.1‖ * ‖G z.2‖ * (ker n (z.1 - z.2)).re) (circM.prod circM) := by
    refine hnn.mul_bdd (c := ‖ker n‖) (Complex.continuous_re.comp (hcont n)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    exact (Complex.abs_re_le_norm _).trans ((ker n).norm_coe_le_norm _)
  have h3 : (∫ z : Circ × Circ, conj ((‖G z.1‖ : ℝ) : ℂ) * ((‖G z.2‖ : ℝ) : ℂ) * ker n (z.1 - z.2) ∂circM.prod circM).re
      = ∫ z : Circ × Circ, ‖G z.1‖ * ‖G z.2‖ * (ker n (z.1 - z.2)).re ∂circM.prod circM := by
    rw [← Complex.ofReal_re (∫ z : Circ × Circ, ‖G z.1‖ * ‖G z.2‖ * (ker n (z.1 - z.2)).re ∂circM.prod circM),
      ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Complex.conj_ofReal]
    rw [ker_real hn]
    push_cast
    simp
  rw [h3]
  calc _ ≤ ‖∫ z : Circ × Circ, conj (G z.1) * G z.2 * ker n (z.1 - z.2) ∂circM.prod circM‖ := Complex.re_le_norm _
    _ ≤ ∫ z : Circ × Circ, ‖conj (G z.1) * G z.2 * ker n (z.1 - z.2)‖ ∂circM.prod circM := norm_integral_le_integral_norm _
    _ ≤ _ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hnk
          (Eventually.of_forall fun z => ?_)
        simp only
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        exact le_of_eq (by rw [ker_norm_eq hn])


/-! ### The rows of a density on the torus -/

section Rows

variable {p : Circ × Circ → ℝ}

theorem part_eq_mul (hp : IsDensity torM p) (n : ℕ) :
    (fun x => ((‖part p n x‖ : ℝ) : ℂ)) = fun x => ((marg p x * (‖part p n x‖ / marg p x) : ℝ) : ℂ) := by
  funext x
  congr 1
  rcases (marg_nonneg hp x).eq_or_lt with h | h
  · have h2 := norm_part_le hp n x
    rw [← h] at h2 ⊢
    rw [zero_mul]
    exact le_antisymm h2 (norm_nonneg _)
  · field_simp

theorem part_integrable (hp : IsDensity torM p) (n : ℕ) : Integrable (part p n) circM :=
  (marg_isDensity hp).integrable.mono' (measurable_part hp n).aestronglyMeasurable (Eventually.of_forall (norm_part_le hp n))

theorem part_ratio_le (hp : IsDensity torM p) (n : ℕ) (x : Circ) : |‖part p n x‖ / marg p x| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (marg_nonneg hp x))]
  exact div_le_one_of_le₀ (norm_part_le hp n x) (marg_nonneg hp x)

/-- Row `n`, with the bound for the kernel `K_n` itself. -/
theorem row_le_spec (hp : IsDensity torM p) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam0 : 0 < lam) (hspec : SpectralBound (marg p) ((n : ℝ) ^ 2) lam) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2
      ≤ lam * ∫ x, marg p x * (‖part p n x‖ / marg p x) ^ 2 ∂circM := by
  have h1 := form_le_abs hn (part_integrable hp n)
  rw [part_eq_mul hp n] at h1
  have h2 := weighted_form_le_of (marg_isDensity hp) (by positivity) hlam0 hspec
    ((measurable_part hp n).norm.div (measurable_marg hp)) (part_ratio_le hp n)
  simp_rw [fourierCoeff_part hp] at h1
  exact h1.trans h2

/-- Row `n`, with the bound for the kernel `K_1` and `n K_n ≤ K_1`. -/
theorem row_le_one (hp : IsDensity torM p) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam0 : 0 < lam) (hspec : SpectralBound (marg p) 1 lam) :
    ∑' m : ℤ, (1 : ℝ) / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * ‖coeff2 p m n‖ ^ 2
      ≤ lam / n * ∫ x, marg p x * (‖part p n x‖ / marg p x) ^ 2 ∂circM := by
  have h1 := form_le hn (part_integrable hp n)
  rw [part_eq_mul hp n] at h1
  have h2 := weighted_form_le_of (marg_isDensity hp) one_pos hlam0 hspec
    ((measurable_part hp n).norm.div (measurable_marg hp)) (part_ratio_le hp n)
  simp_rw [fourierCoeff_part hp] at h1
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
  gcongr
  exact h2

end Rows

end WeibelThreshold
