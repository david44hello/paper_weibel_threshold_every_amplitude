-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearSeed.lean - the nonlinear estimate: the start along the linear solution, and its density to first order in the amplitude
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearForm
public import WeibelThreshold.OptimalNonlinearTails

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}

/-- The direction of the start: `χ Y` at time zero. -/
noncomputable def dirY (V : LinearBack ε b g lam κ t₁) (R : ℝ) (z : ℝ × ℝ × Mom (n + 1)) : ℝ := cut R (z.1, z.2.2) * V.Y 0 z.2.1 (z.1, z.2.2)

/-- The direction of the start: the field `E_z`. -/
noncomputable def dirE (V : LinearBack ε b g lam κ t₁) (x : ℝ) : ℝ := V.ad 0 * Real.cos (κ * x)

section Direction

variable (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) {R : ℝ} (hR : 0 < R)

theorem contDiff_dirY (R : ℝ) : ContDiff ℝ ∞ (dirY V R) := ((contDiff_cut R).comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2))).mul V.smooth_Y

include hR in
theorem dirY_zero {P : ℝ} (x : ℝ) {w : Mom (n + 1)} (hz : 2 * R < |P| ∨ 2 * R < ‖w‖) : dirY V R (P, x, w) = 0 := by
  rw [dirY, cut_eq_zero (q := (P, w)) hR hz, zero_mul]

include hL hκ in
theorem dirY_per (P x : ℝ) (w : Mom (n + 1)) : dirY V R (P, x + L, w) = dirY V R (P, x, w) := by
  have h1 := V.periodic 0 x (P, w)
  rw [(box_wave hL hκ).2.2] at h1
  simp only [dirY, h1]

include hL hκ hR in
/-- The start is a smooth perturbation with all symmetries. -/
theorem isPerturbation_dir (c : ℝ) : IsPerturbation L (fun z => c * dirY V R z) (fun x => c * dirE V x) where
  smooth_y := contDiff_const.mul (contDiff_dirY V R)
  smooth_ez := contDiff_const.mul (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  compact := ⟨2 * R, fun P x w hz => by rw [dirY_zero V hR x hz, mul_zero]⟩
  periodic_y P x w := by simp only [dirY_per V hL hκ]
  periodic_ez x := by
    have h2 : κ * (x + L) = κ * x + 2 * π := by rw [mul_add, (box_wave hL hκ).2.1]
    simp only [dirE, h2, Real.cos_add_two_pi]
  even_y P x w := by simp only [dirY, cut_flip, V.even]
  even_y_transverse i P x w := by simp only [dirY, cut_flip, V.even_transverse]
  even_ez x := by simp only [dirE, mul_neg, Real.cos_neg]

include hR in
/-- The direction is bounded. -/
theorem exists_dir_bound (ht₁ : 0 ≤ t₁) : ∃ K : ℝ, 0 < K ∧ ∀ z, |dirY V R z| ≤ K := by
  have hc := con_nonneg V
  refine ⟨con V * ((1 + 2 * R) * (1 + 2 * R)) + 1, by positivity, fun z => ?_⟩
  by_cases hz : 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖
  · have h1 : dirY V R z = 0 := dirY_zero V hR z.2.1 hz
    rw [h1, abs_zero]
    positivity
  · push Not at hz
    rw [dirY, abs_mul, abs_of_nonneg (cut_nonneg _ _)]
    have h1 := Y_le V (left_mem_Icc.2 ht₁) z.2.1 z.1 z.2.2
    have h2 : con V * ((1 + |z.1|) * (1 + ‖z.2.2‖)) ≤ con V * ((1 + 2 * R) * (1 + 2 * R)) := by
      have := hz.1
      have := hz.2
      gcongr
    have h3 := mul_le_of_le_one_left (abs_nonneg (V.Y 0 z.2.1 (z.1, z.2.2))) (cut_le_one R (z.1, z.2.2))
    linarith

end Direction

/-! ### The density of the start -/

/-- Expansion of a quotient, for real numbers. -/
theorem quotient_expand {E s M Z s₀ : ℝ} (hE : 0 < E) (hZ : 0 < Z) (hs : |s| ≤ s₀) (hs₀ : s₀ ≤ 1 / 2) (hM : |M - Z| ≤ s₀ ^ 2 * Z) :
    0 < M ∧ |E * Real.exp s / M - E / Z * (1 + s)| ≤ 4 * s₀ ^ 2 * (E / Z) := by
  have h0 : 0 ≤ s₀ := (abs_nonneg s).trans hs
  have h1 : s₀ ^ 2 ≤ 1 / 4 := by nlinarith
  have hM1 : 3 / 4 * Z ≤ M := by nlinarith [(abs_le.1 hM).1, mul_le_mul_of_nonneg_right h1 hZ.le]
  have hM0 : 0 < M := by nlinarith
  refine ⟨hM0, ?_⟩
  have h2 : |Real.exp s - 1 - s| ≤ s₀ ^ 2 := (Real.abs_exp_sub_one_sub_id_le (by linarith)).trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2)
  have h3 : |1 + s| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h4 : |Real.exp s * Z - M * (1 + s)| ≤ 5 / 2 * s₀ ^ 2 * Z := by
    have h5 : Real.exp s * Z - M * (1 + s) = (Real.exp s - 1 - s) * Z - (M - Z) * (1 + s) := by ring
    rw [h5]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hZ]
    have h6 := mul_le_mul_of_nonneg_right h2 hZ.le
    have h7 := mul_le_mul hM h3 (abs_nonneg _) (by positivity)
    linarith
  have h8 : E * Real.exp s / M - E / Z * (1 + s) = E / Z * ((Real.exp s * Z - M * (1 + s)) / M) := by field_simp
  rw [h8, abs_mul, abs_of_pos (div_pos hE hZ), mul_comm (4 * s₀ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hE hZ).le
  rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 4 * s₀ ^ 2), mul_nonneg (sq_nonneg s₀) hZ.le]

section Density

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) {R : ℝ} (hR : 0 < R) {K c : ℝ} (hK : ∀ z, |dirY V R z| ≤ K)

include hS hL hκ hR hK in
/-- The perturbation satisfies the assumptions of the file on starts. -/
theorem pert_dir (hc : 0 ≤ c) : OptStart.Pert ε b L (2 * R) (c * K) fun z => c * dirY V R z :=
  ⟨hS.energy, hS.b_pos, hL, (isPerturbation_dir V hL hκ hR c).smooth_y, fun P x w hz => by rw [dirY_zero V hR x hz, mul_zero],
    (isPerturbation_dir V hL hκ hR c).periodic_y, fun z => by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hK z) hc⟩

include hS hL hκ hR hK in
/-- At every canonical momentum the first-order change of the mass is zero. -/
theorem mass_sub_le (ht₁ : 0 ≤ t₁) (hc : 0 ≤ c) (hcK : c * K ≤ 1 / 2) (P : ℝ) :
    |OptStart.massOf ε b L (fun z => c * dirY V R z) P - partitionFn volume ε b P| ≤ (c * K) ^ 2 * partitionFn volume ε b P := by
  have := boxMeasure_isProbability hL
  have hp := pert_dir hS V hL hκ hR hK hc
  have hu : Continuous fun q : ℝ × Mom (n + 1) => dirY V R (P, q) := (contDiff_dirY V R).continuous.comp (by fun_prop)
  have he : Continuous fun q : ℝ × Mom (n + 1) => Real.exp (-b * ε q.2 P) := hp.smooth_exp0.continuous.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (P, q))
  have i0 := hp.integrable_exp0 P
  have i1 : Integrable (fun q : ℝ × Mom (n + 1) => dirY V R (P, q) * Real.exp (-b * ε q.2 P)) ((boxMeasure L).prod volume) :=
    i0.bdd_mul (c := K) hu.aestronglyMeasurable (Eventually.of_forall fun q => hK (P, q))
  have e1 : ∫ q : ℝ × Mom (n + 1), dirY V R (P, q) * Real.exp (-b * ε q.2 P) ∂(boxMeasure L).prod volume = 0 := by
    rw [integral_prod_symm _ i1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    have h1 : ∀ x, dirY V R (P, x, w) * Real.exp (-b * ε w P) = cut R (P, w) * Real.exp (-b * ε w P) * V.Y 0 x (P, w) := fun x => by simp only [dirY]; ring
    simp only [h1]
    rw [integral_const_mul, mean_Y_zero V hL hκ ht₁, mul_zero]
    rfl
  have i2 := hp.integrable_exp P
  have h2 : OptStart.massOf ε b L (fun z => c * dirY V R z) P - partitionFn volume ε b P
      = ∫ q : ℝ × Mom (n + 1), (Real.exp (-b * ε q.2 P + c * dirY V R (P, q)) - (Real.exp (-b * ε q.2 P) + c * (dirY V R (P, q) * Real.exp (-b * ε q.2 P)))) ∂(boxMeasure L).prod volume := by
    have h3 := integral_sub' i2 (i0.add (i1.const_mul c))
    rw [integral_add' i0 (i1.const_mul c), integral_const_mul, e1, mul_zero, add_zero, hp.integral_exp0 P] at h3
    exact h3.symm
  rw [h2, ← hp.integral_exp0 P, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (i2.sub (i0.add (i1.const_mul c))).abs (i0.const_mul _) fun q => ?_)
  have hs : |c * dirY V R (P, q)| ≤ c * K := hp.bound (P, q)
  have h4 : |Real.exp (c * dirY V R (P, q)) - 1 - c * dirY V R (P, q)| ≤ (c * K) ^ 2 :=
    (Real.abs_exp_sub_one_sub_id_le (by linarith)).trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2)
  have h5 : Real.exp (-b * ε q.2 P + c * dirY V R (P, q)) - (Real.exp (-b * ε q.2 P) + c * (dirY V R (P, q) * Real.exp (-b * ε q.2 P)))
      = (Real.exp (c * dirY V R (P, q)) - 1 - c * dirY V R (P, q)) * Real.exp (-b * ε q.2 P) := by rw [Real.exp_add]; ring
  change |_ - (_ + _)| ≤ (c * K) ^ 2 * Real.exp (-b * ε q.2 P)
  rw [h5, abs_mul, abs_of_pos (Real.exp_pos (-b * ε q.2 P))]
  exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

include hS hL hκ hR hK in
/-- **The density of the start** is `ρ⁰ (1 + c χ Y)` up to second order, relative to `ρ⁰`. -/
theorem density_expand (ht₁ : 0 ≤ t₁) (hc : 0 ≤ c) (hcK : c * K ≤ 1 / 2) (z : ℝ × ℝ × Mom (n + 1)) :
    |perturbedDensity ε b L (fun z => c * dirY V R z) z - ref ε b z * (1 + c * dirY V R z)| ≤ 4 * (c * K) ^ 2 * ref ε b z := by
  have hp := pert_dir hS V hL hκ hR hK hc
  have h1 := (quotient_expand (Real.exp_pos (-b * ε z.2.2 z.1)) (hS.law.partitionFn_pos z.1) (hp.bound z) hcK (mass_sub_le hS V hL hκ hR hK ht₁ hc hcK z.1)).2
  rw [OptStart.perturbedDensity_eq, Real.exp_add]
  exact h1

include hS hL hκ hR hK in
theorem dens_start (hc : 0 ≤ c) : Dens g L (perturbedDensity ε b L fun z => c * dirY V R z) := by
  have hp := pert_dir hS V hL hκ hR hK hc
  exact ⟨hp.smooth_density.continuous.measurable, fun z => (hp.density_pos z).le, Eventually.of_forall hp.density_mass⟩

end Density

/-! ### The entropy of a density close to the uniform one -/

/-- Third-order expansion of `(1 + v) log (1 + v)`. -/
theorem entropy_expand {v : ℝ} (hv : |v| ≤ 1 / 2) : |(1 + v) * Real.log (1 + v) - v - v ^ 2 / 2| ≤ 4 * |v| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1
  norm_num at h1
  have h2 : |v| ^ 3 / (1 - |v|) ≤ 2 * |v| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg v) 3]
  have h3 := h1.trans h2
  have h4 : (1 + v) * Real.log (1 + v) - v - v ^ 2 / 2 = (1 + v) * (-v + v ^ 2 / 2 + Real.log (1 + v)) - v ^ 3 / 2 := by ring
  rw [h4]
  refine (abs_sub _ _).trans ?_
  have h5 : |1 + v| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h6 : |v ^ 3 / 2| = |v| ^ 3 / 2 := by rw [abs_div, abs_pow, abs_two]
  rw [abs_mul, h6]
  have h7 := mul_le_mul h5 h3 (abs_nonneg _) (by norm_num)
  linarith [pow_nonneg (abs_nonneg v) 3]

/-- The entropy of `r = r₀ (1 + s) + O(s₀²)` relative to `r₀`, up to third order. -/
theorem entropy_point {r r₀ s s₀ : ℝ} (hr₀ : 0 < r₀) (hs : |s| ≤ s₀) (hs₀ : s₀ ≤ 1 / 8) (hr : |r - r₀ * (1 + s)| ≤ 4 * s₀ ^ 2 * r₀) :
    |r * Real.log (r / r₀) - (r - r₀) - r₀ * s ^ 2 / 2| ≤ 19 * s₀ ^ 3 * r₀ := by
  have h0 : 0 ≤ s₀ := (abs_nonneg s).trans hs
  set v := r / r₀ - 1 with hv
  have h1 : |v - s| ≤ 4 * s₀ ^ 2 := by
    have h2 : v - s = (r - r₀ * (1 + s)) / r₀ := by rw [hv]; field_simp; ring
    rw [h2, abs_div, abs_of_pos hr₀, div_le_iff₀ hr₀]
    exact hr
  have h3 : 4 * s₀ ^ 2 ≤ s₀ / 2 := by nlinarith
  have h4 : |v| ≤ 3 / 2 * s₀ := by
    have h5 := abs_add_le (v - s) s
    rw [sub_add_cancel] at h5
    linarith
  have h5 := entropy_expand (v := v) (by linarith)
  have h6 : r = r₀ * (1 + v) := by rw [hv]; field_simp; ring
  have h7 : r / r₀ = 1 + v := by rw [hv]; ring
  have h8 : r * Real.log (r / r₀) - (r - r₀) - r₀ * s ^ 2 / 2 = r₀ * (((1 + v) * Real.log (1 + v) - v - v ^ 2 / 2) + (v - s) * (v + s) / 2) := by
    rw [h7, h6]
    ring
  rw [h8, abs_mul, abs_of_pos hr₀, mul_comm]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hr₀.le
  have h9 : |v| ^ 3 ≤ (3 / 2 * s₀) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h4 3
  have h10 : |(v - s) * (v + s) / 2| ≤ 4 * s₀ ^ 2 * (5 / 2 * s₀) / 2 := by
    rw [abs_div, abs_mul, abs_two]
    refine div_le_div_of_nonneg_right (mul_le_mul h1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)) (by norm_num)
  have h11 : 0 ≤ s₀ ^ 3 := by positivity
  nlinarith

end WeibelThreshold.OptNL
