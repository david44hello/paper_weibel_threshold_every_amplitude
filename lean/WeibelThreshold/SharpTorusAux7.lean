-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux7.lean - the weighted dual Lebedev-Milin inequality for densities on the circle and for the rows of a density on the torus
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux6
public import WeibelThreshold.Torus

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- **Dual Lebedev-Milin inequality with weights**: `Θ(∑ ω_n |q_n|²) ≤ D(q)`. -/
theorem dual_weight {q : Circ → ℝ} (hq : IsDensity circM q) {ω : ℕ → ℝ} {cc : ℝ} (hcc : 0 < cc) (hω : IsWeight ω cc) (N : ℕ) :
    gainTheta cc (∑ j ∈ range N, ω (j + 1) * ‖∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM‖ ^ 2) ≤ entropy circM q := by
  set a : ℕ → ℂ := fun j => ∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ j) ∂circM with ha
  set c : ℕ → ℂ := fun j => (ω j : ℂ) * a j with hc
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
      = 2 * ∑ j ∈ range N, ω (j + 1) * ‖a (j + 1)‖ ^ 2 := by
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
    have h6 : c (j + 1) * conj (a (j + 1)) = ((ω (j + 1) * ‖a (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hc]
      simp only
      rw [mul_assoc, Complex.mul_conj']
      push_cast
      ring
    rw [h6, Complex.ofReal_re]
  set K := ∑ j ∈ range N, ‖c (j + 1)‖
  have hK : ∀ x : Circ, |0 + 2 * (poly c N (fourier 1 x)).re| ≤ 2 * K := by
    intro x
    rw [zero_add, abs_mul, abs_two]
    gcongr
    exact (Complex.abs_re_le_norm _).trans (poly_bound c N x)
  have hm : Measurable fun x : Circ => 0 + 2 * (poly c N (fourier 1 x)).re :=
    measurable_const.add ((Complex.measurable_re.comp (measurable_poly c N)).const_mul 2)
  have h := hq.gibbs hm hK
  have h1 : ∫ x, Real.exp (0 + 2 * (poly c N (fourier 1 x)).re) ∂circM = ∫ x : Circ, ‖Complex.exp (poly c N (fourier 1 x))‖ ^ 2 ∂circM := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [Complex.norm_exp, ← Real.exp_nat_mul, zero_add]
    simp
  have h2 := integral_norm_exp_poly_le_of (T := 1) c N (sum_sq_taylorCoeff_le_weight hcc hω c N)
  have h3 : 0 < ∫ x, Real.exp (0 + 2 * (poly c N (fourier 1 x)).re) ∂circM := by
    refine integral_exp_pos (Integrable.of_bound (C := Real.exp (2 * K)) hm.exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hK x))
  have hX : ∑ j ∈ range N, ‖c (j + 1)‖ ^ 2 / ω (j + 1) = ∑ j ∈ range N, ω (j + 1) * ‖a (j + 1)‖ ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    have h0 := hω.pos (j + 1) (by omega)
    rw [hc]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    field_simp
  rw [hX] at h2
  have h4 := Real.log_le_log h3 (h1.trans_le h2)
  rw [hval] at h
  rw [gainTheta]
  linarith

/-- If `D(q) ≤ Θ(z)`, the weighted sum is at most `z`. -/
theorem dual_weight_le {q : Circ → ℝ} (hq : IsDensity circM q) {ω : ℕ → ℝ} {cc : ℝ} (hcc : 0 < cc) (hcc1 : cc < 1) (hω : IsWeight ω cc)
    {z0 : ℝ} (hz0 : 0 ≤ z0) (hD : entropy circM q ≤ gainTheta cc z0) (N : ℕ) :
    ∑ j ∈ range N, ω (j + 1) * ‖∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM‖ ^ 2 ≤ z0 := by
  obtain ⟨m, hm, ht⟩ := theta_tangent hcc hcc1 hz0
  have h1 := ht _ (sum_nonneg fun j (_ : j ∈ range N) => mul_nonneg (hω.pos (j + 1) (by omega)).le
    (sq_nonneg ‖∫ x, (q x : ℂ) * conj ((fourier 1 x : ℂ) ^ (j + 1)) ∂circM‖))
  have h2 := dual_weight hq hcc hω N
  by_contra hcon
  have h3 := mul_pos hm (sub_pos.2 (not_le.1 hcon))
  linarith

section Torus

variable {p : Circ × Circ → ℝ}

/-- The fiber over almost every `x` is empty, or a density `r` with `q(x) D(r) = ∫ p ln p - q ln q` and coefficients `p̂_n(x)/q(x)`. -/
theorem fiber_density (hp : IsDensity torM p) : ∀ᵐ x ∂circM,
    (marg p x = 0 ∧ ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM = 0) ∨
      (0 < marg p x ∧ ∃ r : Circ → ℝ, IsDensity circM r ∧
        marg p x * entropy circM r = ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM - marg p x * Real.log (marg p x) ∧
        ∀ j : ℕ, ∫ y, (r y : ℂ) * conj ((fourier 1 y : ℂ) ^ (j + 1)) ∂circM = part p ((j : ℤ) + 1) x / (marg p x : ℂ)) := by
  filter_upwards [hp.integrable.prod_right_ae, hp.finite_entropy.prod_right_ae] with x h1 h2
  set H := ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM with hH
  rcases (marg_nonneg hp x).eq_or_lt with hq0 | hqpos
  · left
    have hz : (fun y => p (x, y)) =ᵐ[circM] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => hp.nonneg _) h1).1 hq0.symm
    refine ⟨hq0.symm, ?_⟩
    rw [hH]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with y hy
    have hy' : p (x, y) = 0 := hy
    simp [hy']
  · right
    set Q := marg p x with hQ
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
    have hcoef : ∀ j : ℕ, ∫ y, ((p (x, y) / Q : ℝ) : ℂ) * conj ((fourier 1 y : ℂ) ^ (j + 1)) ∂circM = part p ((j : ℤ) + 1) x / (Q : ℂ) := by
      intro j
      rw [part, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← fourier_neg_nat (j + 1) y]
      push_cast
      ring
    refine ⟨hqpos, _, hr, ?_, hcoef⟩
    rw [hent]
    field_simp

/-- The rows of a density on the torus: if `D(p) - D(q) ≤ Θ(z)`, then `∑_n ω_n ⟨q |r̂_n|²⟩ ≤ z`. -/
theorem rows_weight (hp : IsDensity torM p) {ω : ℕ → ℝ} {cc : ℝ} (hcc : 0 < cc) (hcc1 : cc < 1) (hω : IsWeight ω cc)
    {z0 : ℝ} (hz0 : 0 ≤ z0) (hD : entropy torM p - entropy circM (marg p) ≤ gainTheta cc z0) (N : ℕ) :
    ∑ j ∈ range N, ω (j + 1) * ∫ x, marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 ∂circM ≤ z0 := by
  obtain ⟨m, hm, ht⟩ := theta_tangent hcc hcc1 hz0
  have hq := marg_isDensity hp
  set f : ℕ → Circ → ℝ := fun j x => marg p x * (‖part p ((j : ℤ) + 1) x‖ / marg p x) ^ 2 with hf
  have hfi : ∀ j, Integrable (f j) circM := by
    intro j
    refine hq.integrable_mul (((measurable_part hp _).norm.div (measurable_marg hp)).pow_const 2) (K := 1 ^ 2) fun x => ?_
    rw [abs_pow, abs_of_nonneg (div_nonneg (norm_nonneg _) (marg_nonneg hp x))]
    have := div_le_one_of_le₀ (norm_part_le hp ((j : ℤ) + 1) x) (marg_nonneg hp x)
    have h0 := div_nonneg (norm_nonneg (part p ((j : ℤ) + 1) x)) (marg_nonneg hp x)
    gcongr
  have hpt : ∀ᵐ x ∂circM, (gainTheta cc z0 - m * z0) * marg p x + m * ∑ j ∈ range N, ω (j + 1) * f j x
      ≤ ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM - marg p x * Real.log (marg p x) := by
    filter_upwards [fiber_density hp] with x hx
    rcases hx with ⟨h0, hH⟩ | ⟨hpos, r, hr, hent, hco⟩
    · have : ∑ j ∈ range N, ω (j + 1) * f j x = 0 := sum_eq_zero fun j _ => by simp only [hf]; rw [h0, zero_mul, mul_zero]
      rw [this, hH, h0]
      simp
    · have h1 := dual_weight hr hcc hω N
      simp_rw [hco] at h1
      have h2 := ht _ (sum_nonneg fun j (_ : j ∈ range N) => mul_nonneg (hω.pos (j + 1) (by omega)).le
        (sq_nonneg ‖part p ((j : ℤ) + 1) x / (marg p x : ℂ)‖))
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hpos.le
      rw [hent] at h3
      refine le_trans (le_of_eq ?_) h3
      have h4 : ∑ j ∈ range N, ω (j + 1) * f j x = marg p x * ∑ j ∈ range N, ω (j + 1) * ‖part p ((j : ℤ) + 1) x / (marg p x : ℂ)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [hf]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        ring
      rw [h4]
      ring
  have hsi : Integrable (fun x => ∑ j ∈ range N, ω (j + 1) * f j x) circM := integrable_finset_sum _ fun j _ => (hfi j).const_mul _
  have h := integral_mono_ae ((hq.integrable.const_mul _).add (hsi.const_mul m)) ((fiber_entropy_integrable hp).sub hq.finite_entropy) hpt
  have h3 : entropy torM p = ∫ x, ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM ∂circM := integral_prod _ hp.finite_entropy
  have h4 : ∫ x, ((fun x => (gainTheta cc z0 - m * z0) * marg p x) + fun x => m * ∑ j ∈ range N, ω (j + 1) * f j x) x ∂circM
      = (gainTheta cc z0 - m * z0) + m * ∑ j ∈ range N, ω (j + 1) * ∫ x, f j x ∂circM := by
    simp only [Pi.add_apply]
    rw [integral_add (hq.integrable.const_mul _) (hsi.const_mul m), integral_const_mul, integral_const_mul, hq.mass, mul_one,
      integral_finset_sum _ fun j _ => (hfi j).const_mul _]
    congr 2
    exact sum_congr rfl fun j _ => by rw [integral_const_mul]
  have h5 : ∫ x, ((fun x => ∫ y, p (x, y) * Real.log (p (x, y)) ∂circM) - fun x => marg p x * Real.log (marg p x)) x ∂circM
      = entropy torM p - entropy circM (marg p) := by
    simp only [Pi.sub_apply]
    rw [integral_sub (fiber_entropy_integrable hp) hq.finite_entropy, h3, entropy]
  rw [h4, h5] at h
  by_contra hcon
  have h6 := mul_pos hm (sub_pos.2 (not_le.1 hcon))
  linarith

end Torus

/-! ### Two families of weights -/

/-- The weights `1/n²`, with the constant `2/3`. -/
theorem isWeight_sq : IsWeight (fun n => 1 / (n : ℝ) ^ 2) (2 / 3) where
  pos := fun n hn => by positivity
  one := by simp
  lt_one := fun n hn => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_one (by positivity)]
    nlinarith
  gain := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [sum_range_succ]
      have hn0 : (0 : ℝ) < n := by positivity
      refine (add_le_add_left ih _).trans ?_
      push_cast
      rw [← sub_nonneg]
      have h1 : (2 : ℝ) / 3 * (((n : ℝ) + 1 + 1) * (1 - 1 / ((n : ℝ) + 1 + 1) ^ 2))
          - (2 / 3 * (((n : ℝ) + 1) * (1 - 1 / ((n : ℝ) + 1) ^ 2)) + ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2))
          = (2 * (n : ℝ) + 3) * n / (3 * (n + 1) * (n + 2)) := by
        field_simp
        ring
      rw [h1]
      positivity

/-- The weights `1`, `w`, `2/(3n)`. -/
noncomputable def linW (w : ℝ) (n : ℕ) : ℝ := if n = 1 then 1 else if n = 2 then w else 2 / (3 * (n : ℝ))

theorem linW_sum (w : ℝ) {n : ℕ} (hn : 2 ≤ n) : ∑ j ∈ range n, ((j : ℝ) + 1) * linW w (j + 1) = 1 + 2 * w + 2 / 3 * ((n : ℝ) - 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [sum_range_succ, linW]
    norm_num
  | succ n hn ih =>
    rw [sum_range_succ, ih, linW, if_neg (by omega), if_neg (by omega)]
    push_cast
    field_simp
    ring

/-- They are admissible with `c = 1/(2(1-w))`. -/
theorem isWeight_lin {w : ℝ} (h1 : 1 / 4 ≤ w) (h2 : w ≤ 2 / 5) : IsWeight (linW w) (1 / (2 * (1 - w))) where
  pos := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold linW
    split_ifs
    · norm_num
    · linarith
    · positivity
  one := by simp [linW]
  lt_one := fun n hn => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold linW
    rw [if_neg (by omega)]
    split_ifs
    · linarith
    · rw [div_lt_one (by positivity)]
      linarith
  gain := by
    intro n hn
    have hw : 0 < 1 - w := by linarith
    rcases hn.eq_or_lt with h | h
    · subst h
      simp only [range_one, sum_singleton, linW]
      norm_num
      field_simp
      norm_num
    · rw [linW_sum w h, linW, if_neg (by omega), if_neg (by omega)]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have h3 : 1 / (2 * (1 - w)) * (((n : ℝ) + 1) * (1 - 2 / (3 * ((n + 1 : ℕ) : ℝ)))) = ((n : ℝ) + 1 / 3) / (2 * (1 - w)) := by
        push_cast
        field_simp
        ring
      rw [h3, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hn2) (sub_nonneg.2 h1), sq_nonneg (w - 1 / 4)]

end WeibelThreshold
