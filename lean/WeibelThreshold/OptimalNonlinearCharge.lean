-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearCharge.lean - the nonlinear estimate: charge and currents of the linear solution
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearLinear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ : ℝ} {g : Measure ℝ}

/-- Derivative under the integral sign, with a bound that holds everywhere. -/
theorem deriv_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {F F' : ℝ → α → ℝ} {s : Set ℝ} {r₀ : ℝ} {B : α → ℝ} (hs : s ∈ 𝓝 r₀)
    (hm : ∀ r, AEStronglyMeasurable (F r) μ) (hi : Integrable (F r₀) μ) (hm' : AEStronglyMeasurable (F' r₀) μ) (hb : ∀ r ∈ s, ∀ q, |F' r q| ≤ B q)
    (hB : Integrable B μ) (hd : ∀ r ∈ s, ∀ q, HasDerivAt (fun r => F r q) (F' r q) r) : HasDerivAt (fun r => ∫ q, F r q ∂μ) (∫ q, F' r₀ q ∂μ) r₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hm) hi hm' (Eventually.of_forall fun q r hr => hb r hr q) hB
    (Eventually.of_forall fun q r hr => hd r hr q)).2

/-- `(1 + |P|)(1 + |w|)²` and all smaller products are at most the weight. -/
theorem small_le_wt {d : ℕ} (P : ℝ) (w : Mom d) :
    (1 + |P|) * (1 + ‖w‖) ^ 2 ≤ wt (P, w) ∧ (1 + |P|) * (1 + ‖w‖) ≤ wt (P, w) ∧ |P| * ((1 + |P|) * (1 + ‖w‖)) ≤ wt (P, w) ∧ ‖w‖ * ((1 + |P|) * (1 + ‖w‖)) ≤ wt (P, w)
      ∧ ((1 + |P|) * (1 + ‖w‖)) * ((1 + |P|) * (1 + ‖w‖) ^ 2) ≤ wt (P, w) ∧ P ^ 2 ≤ wt (P, w) ∧ |P| ≤ wt (P, w) ∧ ‖w‖ ≤ wt (P, w) := by
  have hP := abs_nonneg P
  have hw := norm_nonneg w
  have h1 : 1 ≤ 1 + |P| := by linarith
  have h2 : 1 ≤ 1 + ‖w‖ := by linarith
  have h3 : 1 ≤ (1 + ‖w‖) ^ 2 := one_le_pow₀ h2
  have h4 : 1 ≤ (1 + ‖w‖) ^ 3 := one_le_pow₀ h2
  have h5 : 1 ≤ (1 + ‖w‖) ^ 4 := one_le_pow₀ h2
  have h6 : (1 + ‖w‖) ≤ (1 + ‖w‖) ^ 4 := le_self_pow₀ h2 (by norm_num)
  have h7 : (1 + ‖w‖) ^ 2 ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ h2 (by norm_num)
  have h8 : (1 + ‖w‖) ^ 3 ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ h2 (by norm_num)
  have h9 : 1 + |P| ≤ (1 + |P|) ^ 2 := le_self_pow₀ h1 (by norm_num)
  have h10 : 0 ≤ (1 + |P|) ^ 2 := sq_nonneg _
  have hPs : |P| * (1 + |P|) ≤ (1 + |P|) ^ 2 := by nlinarith
  have hws : ‖w‖ * (1 + ‖w‖) ≤ (1 + ‖w‖) ^ 2 := by nlinarith
  simp only [wt]
  refine ⟨mul_le_mul h9 h7 (by positivity) h10, mul_le_mul h9 h6 (by positivity) h10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul hPs h6 (by positivity) h10
  · calc _ = (1 + |P|) * (‖w‖ * (1 + ‖w‖)) := by ring
      _ ≤ _ := mul_le_mul h9 (hws.trans h7) (by positivity) h10
  · calc _ = (1 + |P|) ^ 2 * (1 + ‖w‖) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 h10
  · calc P ^ 2 = |P| ^ 2 * 1 := by rw [sq_abs, mul_one]
      _ ≤ _ := mul_le_mul (by gcongr; linarith) h5 zero_le_one h10
  · calc |P| = |P| * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (by linarith) h5 zero_le_one h10
  · calc ‖w‖ = 1 * ‖w‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul (h1.trans h9) (by linarith) hw h10

section

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁)

/-- The growth constant of the linear solution. -/
noncomputable def con (V : LinearBack ε b g lam κ t₁) : ℝ := |V.C|

include V in
theorem con_nonneg : 0 ≤ con V := abs_nonneg _

theorem Y_le {t : ℝ} (ht : t ∈ Icc 0 t₁) (x P : ℝ) (w : Mom (n + 1)) : |V.Y t x (P, w)| ≤ con V * ((1 + |P|) * (1 + ‖w‖)) :=
  (V.growth t ht x P w).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem Yt_le {t : ℝ} (ht : t ∈ Icc 0 t₁) (x P : ℝ) (w : Mom (n + 1)) : |V.Yt t x (P, w)| ≤ con V * ((1 + |P|) * (1 + ‖w‖) ^ 2) :=
  (V.growth t ht x P w).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem Yx_le {t : ℝ} (ht : t ∈ Icc 0 t₁) (x P : ℝ) (w : Mom (n + 1)) : |V.Yx t x (P, w)| ≤ con V * ((1 + |P|) * (1 + ‖w‖)) :=
  (V.growth t ht x P w).2.2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem Y_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |V.Y t x q| ≤ con V * wt q :=
  (Y_le V ht x q.1 q.2).trans (mul_le_mul_of_nonneg_left (small_le_wt q.1 q.2).2.1 (con_nonneg V))

theorem Yt_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |V.Yt t x q| ≤ con V * wt q :=
  (Yt_le V ht x q.1 q.2).trans (mul_le_mul_of_nonneg_left (small_le_wt q.1 q.2).1 (con_nonneg V))

theorem mul_bound {A B M C W : ℝ} (hA : |A| ≤ M) (hB : |B| ≤ C * W) (hM : 0 ≤ M) : |A * B| ≤ C * (M * W) := by
  rw [abs_mul]
  calc _ ≤ M * (C * W) := mul_le_mul hA hB (abs_nonneg _) hM
    _ = _ := by ring

include hS in
theorem v0Y_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |velW ε 0 q.2 q.1 * V.Y t x q| ≤ con V * wt q :=
  (mul_bound (hS.velW_le 0 q.2 q.1) (Y_le V ht x q.1 q.2) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (small_le_wt q.1 q.2).2.2.2.1 (con_nonneg V))

include hS in
theorem v0Yx_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |velW ε 0 q.2 q.1 * V.Yx t x q| ≤ con V * wt q :=
  (mul_bound (hS.velW_le 0 q.2 q.1) (Yx_le V ht x q.1 q.2) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (small_le_wt q.1 q.2).2.2.2.1 (con_nonneg V))

include hS in
theorem vzY_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |velZ ε q.2 q.1 * V.Y t x q| ≤ con V * wt q :=
  (mul_bound (hS.velZ_le q.2 q.1) (Y_le V ht x q.1 q.2) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (small_le_wt q.1 q.2).2.2.1 (con_nonneg V))

/-! ### Continuity -/

theorem cont_Y_slice (t x : ℝ) : Continuous (V.Y t x) := V.cont_Y.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, x, q))
theorem cont_Yt_slice (t x : ℝ) : Continuous (V.Yt t x) := V.cont_Yt.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, x, q))
theorem cont_Yx_slice (t x : ℝ) : Continuous (V.Yx t x) := V.cont_Yx.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, x, q))

include hS in
theorem int_Y {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : Integrable (V.Y t x) (uniformState ε b g) := hS.dom (cont_Y_slice V t x) (Y_wt V ht x)

include hS in
theorem int_v0Y {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : Integrable (fun q => velW ε 0 q.2 q.1 * V.Y t x q) (uniformState ε b g) :=
  hS.dom ((hS.kin.continuous_velW_prod 0).mul (cont_Y_slice V t x)) (v0Y_wt hS V ht x)

include hS in
theorem int_v0Yx {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : Integrable (fun q => velW ε 0 q.2 q.1 * V.Yx t x q) (uniformState ε b g) :=
  hS.dom ((hS.kin.continuous_velW_prod 0).mul (cont_Yx_slice V t x)) (v0Yx_wt hS V ht x)

include hS in
theorem int_vzY {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : Integrable (fun q => velZ ε q.2 q.1 * V.Y t x q) (uniformState ε b g) :=
  hS.dom (hS.kin.continuous_velZ_prod.mul (cont_Y_slice V t x)) (vzY_wt hS V ht x)

/-! ### Charge and current along `z` -/

include hS in
theorem charge_eq {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : ∫ q, V.Y t x q ∂uniformState ε b g = -(lam ^ 2 * κ * V.e t * Real.cos (κ * x)) := by
  have h1 := V.gauss t x
  have h2 : Integrable (fun q : ℝ × Mom (n + 1) => b * velZ ε q.2 q.1 * (V.a t * Real.cos (κ * x))) (uniformState ε b g) := by
    have := hS.facts.prob
    exact ((hS.facts.mem_z.integrable one_le_two).const_mul b).mul_const _
  rw [integral_add (int_Y hS V ht x) h2, integral_mul_const, integral_const_mul, hS.facts.mean_z] at h1
  linarith

include hS in
theorem currentZ_eq {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) :
    ∫ q, velZ ε q.2 q.1 * V.Y t x q ∂uniformState ε b g = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * Real.cos (κ * x) := by
  have h1 := V.ampere t x
  have h2 : ∀ q : ℝ × Mom (n + 1), velZ ε q.2 q.1 * (V.Y t x q + b * velZ ε q.2 q.1 * (V.a t * Real.cos (κ * x)))
      = velZ ε q.2 q.1 * V.Y t x q + b * (V.a t * Real.cos (κ * x)) * velZ ε q.2 q.1 ^ 2 := fun q => by ring
  simp only [h2] at h1
  rw [integral_add (int_vzY hS V ht x) (hS.facts.mem_z.integrable_sq.const_mul _), integral_const_mul] at h1
  have h3 := hS.facts.source
  linear_combination -h1 - V.a t * Real.cos (κ * x) * h3

/-! ### The current along `x`, and the derivative of `e` -/

/-- The current `∫ v₀ Y f₀`. -/
noncomputable def cur (V : LinearBack ε b g lam κ t₁) (t x : ℝ) : ℝ := ∫ q, velW ε 0 q.2 q.1 * V.Y t x q ∂uniformState ε b g

/-- The derivative of `e`, from Ampère's law along `x`. -/
noncomputable def edot (V : LinearBack ε b g lam κ t₁) (t : ℝ) : ℝ := cur V t (π / (2 * κ)) / lam ^ 2

include hS in
theorem continuousOn_cur (x : ℝ) : ContinuousOn (fun t => cur V t x) (Icc 0 t₁) := by
  refine continuousOn_of_dominated (bound := fun q => con V * wt q) (fun t ht => (int_v0Y hS V ht x).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall (v0Y_wt hS V ht x)) (hS.weight.const_mul _) (Eventually.of_forall fun q => Continuous.continuousOn ?_)
  exact continuous_const.mul (V.cont_Y.comp (by fun_prop : Continuous fun t : ℝ => (t, x, q)))

include hS in
theorem continuousOn_edot : ContinuousOn (edot V) (Icc 0 t₁) := (continuousOn_cur hS V _).div_const _

include hS in
theorem cur_zero (t : ℝ) : cur V t 0 = 0 := by
  refine hS.integral_odd ((hS.kin.continuous_velW_prod 0).mul (cont_Y_slice V t 0)).measurable fun P w => ?_
  have h1 := V.even t 0 P w
  rw [neg_zero] at h1
  simp only
  rw [h1, hS.velW_flip]
  ring

include hS in
theorem hasDerivAt_cur {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : HasDerivAt (cur V t) (∫ q, velW ε 0 q.2 q.1 * V.Yx t x q ∂uniformState ε b g) x :=
  deriv_integral (F := fun r q => velW ε 0 q.2 q.1 * V.Y t r q) (F' := fun r q => velW ε 0 q.2 q.1 * V.Yx t r q) (B := fun q => con V * wt q) univ_mem
    (fun r => (int_v0Y hS V ht r).aestronglyMeasurable) (int_v0Y hS V ht x) (int_v0Yx hS V ht x).aestronglyMeasurable
    (fun r _ q => v0Yx_wt hS V ht r q) (hS.weight.const_mul _) fun r _ q => (V.deriv_Yx t r q).const_mul _

include hS in
theorem hasDerivAt_charge {t : ℝ} (ht : t ∈ Ioo 0 t₁) (x : ℝ) :
    HasDerivAt (fun s => ∫ q, V.Y s x q ∂uniformState ε b g) (∫ q, V.Yt t x q ∂uniformState ε b g) t :=
  deriv_integral (F := fun r q => V.Y r x q) (F' := fun r q => V.Yt r x q) (B := fun q => con V * wt q) (Ioo_mem_nhds ht.1 ht.2)
    (fun r => (cont_Y_slice V r x).aestronglyMeasurable) (int_Y hS V (Ioo_subset_Icc_self ht) x) (cont_Yt_slice V t x).aestronglyMeasurable
    (fun r hr q => Yt_wt V (Ioo_subset_Icc_self hr) x q) (hS.weight.const_mul _) fun r _ q => V.deriv_Yt r x q

include hS in
theorem integral_Yt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) : ∫ q, V.Yt t x q ∂uniformState ε b g = -∫ q, velW ε 0 q.2 q.1 * V.Yx t x q ∂uniformState ε b g := by
  have := hS.facts.prob
  have h1 : ∀ q : ℝ × Mom (n + 1), V.Yt t x q = -(velW ε 0 q.2 q.1 * V.Yx t x q)
      + (-b * (V.e t * Real.sin (κ * x)) * velW ε 0 q.2 q.1 + -b * (V.ad t * Real.cos (κ * x)) * velZ ε q.2 q.1) := fun q => by
    linear_combination V.vlasov t x q.1 q.2
  have i0 := ((hS.facts.mem_w 0).integrable one_le_two).const_mul (-b * (V.e t * Real.sin (κ * x)))
  have iz := (hS.facts.mem_z.integrable one_le_two).const_mul (-b * (V.ad t * Real.cos (κ * x)))
  have in0 : Integrable (fun q : ℝ × Mom (n + 1) => -(velW ε 0 q.2 q.1 * V.Yx t x q)) (uniformState ε b g) := (int_v0Yx hS V ht x).neg
  have i2 : Integrable (fun q : ℝ × Mom (n + 1) => -b * (V.e t * Real.sin (κ * x)) * velW ε 0 q.2 q.1 + -b * (V.ad t * Real.cos (κ * x)) * velZ ε q.2 q.1)
      (uniformState ε b g) := i0.add iz
  simp only [h1]
  rw [integral_add in0 i2, integral_add i0 iz, integral_neg, integral_const_mul, integral_const_mul, hS.integral_velW, hS.facts.mean_z]
  ring

include hS in
/-- Inside the time interval `e` is differentiable, and the current along `x` is `λ² ė sin κx`. -/
theorem deriv_e (hκ : 0 < κ) (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Ioo 0 t₁) : HasDerivAt V.e (edot V t) t ∧ ∀ x, cur V t x = lam ^ 2 * edot V t * Real.sin (κ * x) := by
  have htc := Ioo_subset_Icc_self ht
  set D : ℝ → ℝ := fun x => ∫ q, velW ε 0 q.2 q.1 * V.Yx t x q ∂uniformState ε b g with hD
  have hne : lam ^ 2 * κ ≠ 0 := by positivity
  -- the charge in two ways
  have h1 : ∀ x, HasDerivAt (fun s => -(lam ^ 2 * κ * V.e s * Real.cos (κ * x))) (-D x) t := fun x => by
    have h2 := hasDerivAt_charge hS V ht x
    rw [integral_Yt hS V htc x] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (charge_eq hS V (Ioo_subset_Icc_self hs) x).symm
  set e' := D 0 / (lam ^ 2 * κ) with he'
  have h3 : HasDerivAt V.e e' t := by
    have h4 := (h1 0).neg.div_const (lam ^ 2 * κ)
    simp only [mul_zero, Real.cos_zero, mul_one, neg_neg] at h4
    refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv he'.symm
    simp only [Pi.neg_apply, neg_neg]
    field_simp
  have h5 : ∀ x, D x = lam ^ 2 * κ * e' * Real.cos (κ * x) := fun x => by
    have h6 := ((h3.const_mul (lam ^ 2 * κ)).mul_const (Real.cos (κ * x))).neg
    have h7 := (h1 x).unique h6
    linarith
  have h8 : ∀ x, HasDerivAt (fun x => cur V t x - lam ^ 2 * e' * Real.sin (κ * x)) 0 x := fun x => by
    have h9 : HasDerivAt (fun x : ℝ => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
    refine ((hasDerivAt_cur hS V htc x).sub (h9.sin.const_mul (lam ^ 2 * e'))).congr_deriv ?_
    change D x - _ = 0
    rw [h5 x]
    ring
  have h10 : ∀ x, cur V t x = lam ^ 2 * e' * Real.sin (κ * x) := fun x => by
    have h11 := is_const_of_deriv_eq_zero (fun x => (h8 x).differentiableAt) (fun x => (h8 x).deriv) x 0
    simp only [mul_zero, Real.sin_zero, cur_zero hS V t, sub_self] at h11
    linarith
  have h12 : edot V t = e' := by
    have h13 : κ * (π / (2 * κ)) = π / 2 := by field_simp
    rw [edot, h10, h13, Real.sin_pi_div_two]
    field_simp
  rw [h12]
  exact ⟨h3, h10⟩

end

end WeibelThreshold.OptNL
