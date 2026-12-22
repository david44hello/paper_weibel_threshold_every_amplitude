-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Shift.lean - Chebyshev's integral inequality and the shift inequality for log-concave weights
-/
-- version 1.2, December 2026
module

public import Mathlib

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

/-- Chebyshev's inequality for a weight `w ≥ 0`: if `f` and `g` vary in the same direction, `∫ w f ∫ w g ≤ ∫ w ∫ w f g`. -/
theorem chebyshev_integral {w f g : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x y, 0 ≤ (f x - f y) * (g x - g y))
    (hwi : Integrable w) (hf : Integrable fun x => w x * f x) (hg : Integrable fun x => w x * g x)
    (hfg : Integrable fun x => w x * (f x * g x)) :
    (∫ x, w x * f x) * (∫ x, w x * g x) ≤ (∫ x, w x) * ∫ x, w x * (f x * g x) := by
  set I1 := ∫ x, w x with hI1
  set If := ∫ x, w x * f x with hIf
  set Ig := ∫ x, w x * g x with hIg
  set Ifg := ∫ x, w x * (f x * g x) with hIfg
  have h1 : ∀ y, 0 ≤ Ifg - g y * If - f y * Ig + f y * g y * I1 := by
    intro y
    have h2 : 0 ≤ ∫ x, w x * ((f x - f y) * (g x - g y)) := integral_nonneg fun x => mul_nonneg (hw x) (h x y)
    have h3 : (fun x => w x * ((f x - f y) * (g x - g y)))
        = fun x => w x * (f x * g x) - g y * (w x * f x) - f y * (w x * g x) + f y * g y * w x := by
      ext x
      ring
    have i1 : Integrable fun x => w x * (f x * g x) - g y * (w x * f x) := hfg.sub (hf.const_mul _)
    have i2 : Integrable fun x => w x * (f x * g x) - g y * (w x * f x) - f y * (w x * g x) := i1.sub (hg.const_mul _)
    rw [h3, integral_add i2 (hwi.const_mul _), integral_sub i1 (hg.const_mul _), integral_sub hfg (hf.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at h2
    exact h2
  have h4 : 0 ≤ ∫ y, w y * (Ifg - g y * If - f y * Ig + f y * g y * I1) := integral_nonneg fun y => mul_nonneg (hw y) (h1 y)
  have h5 : (fun y => w y * (Ifg - g y * If - f y * Ig + f y * g y * I1))
      = fun y => Ifg * w y - If * (w y * g y) - Ig * (w y * f y) + I1 * (w y * (f y * g y)) := by
    ext y
    ring
  have j1 : Integrable fun y => Ifg * w y - If * (w y * g y) := (hwi.const_mul _).sub (hg.const_mul _)
  have j2 : Integrable fun y => Ifg * w y - If * (w y * g y) - Ig * (w y * f y) := j1.sub (hf.const_mul _)
  rw [h5, integral_add j2 (hfg.const_mul _), integral_sub j1 (hf.const_mul _), integral_sub (hwi.const_mul _) (hg.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h4
  simp only [← hI1, ← hIf, ← hIg, ← hIfg] at h4
  linarith

/-- A probability density `exp (G - φ)` with `φ` convex (`φ'` increasing, `|φ'| ≤ β`) and `G` concave (`G'` decreasing). -/
structure ShiftData (φ φ' G G' : ℝ → ℝ) (β : ℝ) : Prop where
  dφ : ∀ P, HasDerivAt φ (φ' P) P
  dG : ∀ P, HasDerivAt G (G' P) P
  mono : Monotone φ'
  anti : Antitone G'
  bound : ∀ P, |φ' P| ≤ β
  int : Integrable fun P => Real.exp (G P - φ P)
  one : ∫ P, Real.exp (G P - φ P) = 1

/-- `R(a) = ∫ exp (G(P) - φ(P - a)) dP`. -/
noncomputable def shiftMean (G φ : ℝ → ℝ) (a : ℝ) : ℝ := ∫ P, Real.exp (G P - φ (P - a))

namespace ShiftData

variable {φ φ' G G' : ℝ → ℝ} {β : ℝ} (hd : ShiftData φ φ' G G' β)
include hd

theorem cont_φ : Continuous φ := continuous_iff_continuousAt.2 fun P => (hd.dφ P).continuousAt

theorem cont_G : Continuous G := continuous_iff_continuousAt.2 fun P => (hd.dG P).continuousAt

theorem lip (P a : ℝ) : |φ P - φ (P - a)| ≤ β * |a| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := β) (x := P - a) (y := P)
    (fun x _ => (hd.dφ x).hasDerivWithinAt) (fun x _ => hd.bound x) (Set.mem_univ _) (Set.mem_univ _)
  simpa [Real.norm_eq_abs] using h

theorem integrable_shift (a : ℝ) : Integrable fun P => Real.exp (G P - φ (P - a)) := by
  have h1 := hd.cont_φ
  have h2 := hd.cont_G
  refine (hd.int.const_mul (Real.exp (β * |a|))).mono' (by fun_prop) (Eventually.of_forall fun P => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith [(abs_le.1 (hd.lip P a)).2]

theorem shiftMean_zero : shiftMean G φ 0 = 1 := by simpa [shiftMean] using hd.one

theorem shiftMean_nonneg (a : ℝ) : 0 ≤ shiftMean G φ a := integral_nonneg fun _ => (Real.exp_pos _).le

theorem mono_diff {h : ℝ} (hh : 0 ≤ h) : Monotone fun Q => φ Q - φ (Q - h) := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun Q => φ' Q - φ' (Q - h)) (fun Q => ?_) fun Q => ?_
  · have h1 : HasDerivAt (fun Q => φ (Q - h)) (φ' (Q - h)) Q := (hd.dφ (Q - h)).comp_sub_const Q h
    exact (hd.dφ Q).sub h1
  · exact sub_nonneg.2 (hd.mono (by linarith))

theorem anti_diff {a : ℝ} (ha : 0 ≤ a) : Antitone fun Q => G (Q + a) - G Q := by
  refine antitone_of_hasDerivAt_nonpos (f' := fun Q => G' (Q + a) - G' Q) (fun Q => ?_) fun Q => ?_
  · have h1 : HasDerivAt (fun Q => G (Q + a)) (G' (Q + a)) Q := (hd.dG (Q + a)).comp_add_const Q a
    exact h1.sub (hd.dG Q)
  · exact sub_nonpos.2 (hd.anti (by linarith))

/-- `R(a + h) ≤ R(a) R(h)` for `a, h ≥ 0`, by Chebyshev's inequality. -/
theorem submul {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) : shiftMean G φ (a + h) ≤ shiftMean G φ a * shiftMean G φ h := by
  have e1 : ∀ Q, Real.exp (G Q - φ Q) * -Real.exp (G (Q + a) - G Q) = -Real.exp (G (Q + a) - φ (Q + a - a)) := fun Q => by
    rw [mul_neg, ← Real.exp_add, add_sub_cancel_right]
    congr 2
    ring
  have e2 : ∀ Q, Real.exp (G Q - φ Q) * Real.exp (φ Q - φ (Q - h)) = Real.exp (G Q - φ (Q - h)) := fun Q => by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : ∀ Q, Real.exp (G Q - φ Q) * (-Real.exp (G (Q + a) - G Q) * Real.exp (φ Q - φ (Q - h)))
      = -Real.exp (G (Q + a) - φ (Q + a - (a + h))) := fun Q => by
    rw [neg_mul, mul_neg, ← Real.exp_add, ← Real.exp_add, show Q + a - (a + h) = Q - h by ring]
    congr 2
    ring
  have i1 := ((hd.integrable_shift a).comp_add_right a).neg
  have i3 := ((hd.integrable_shift (a + h)).comp_add_right a).neg
  have key := chebyshev_integral (w := fun Q => Real.exp (G Q - φ Q)) (f := fun Q => -Real.exp (G (Q + a) - G Q))
    (g := fun Q => Real.exp (φ Q - φ (Q - h))) (fun _ => (Real.exp_pos _).le) (fun x y => by
      rcases le_total x y with hxy | hxy
      · have h1 := Real.exp_le_exp.2 (hd.anti_diff ha hxy)
        have h2 := Real.exp_le_exp.2 (hd.mono_diff hh hxy)
        simp only at h1 h2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h1 := Real.exp_le_exp.2 (hd.anti_diff ha hxy)
        have h2 := Real.exp_le_exp.2 (hd.mono_diff hh hxy)
        simp only at h1 h2
        exact mul_nonneg (by linarith) (by linarith)) hd.int
    (by simp_rw [e1]; exact i1) (by simp_rw [e2]; exact hd.integrable_shift h) (by simp_rw [e3]; exact i3)
  simp_rw [e1, e2, e3] at key
  rw [hd.one, integral_neg, integral_neg, integral_add_right_eq_self (fun P => Real.exp (G P - φ (P - a))) a,
    integral_add_right_eq_self (fun P => Real.exp (G P - φ (P - (a + h)))) a] at key
  unfold shiftMean
  linarith

theorem pow_le {h : ℝ} (hh : 0 ≤ h) (n : ℕ) : shiftMean G φ (n * h) ≤ shiftMean G φ h ^ n := by
  induction n with
  | zero => simp [hd.shiftMean_zero]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
    rw [h1, pow_succ]
    exact (hd.submul (by positivity) hh).trans (mul_le_mul_of_nonneg_right ih (hd.shiftMean_nonneg h))

theorem tangent {h : ℝ} (hh : 0 ≤ h) (Q : ℝ) : φ Q - φ (Q - h) ≤ h * φ' Q := by
  have h1 := (convex_Iic Q).image_sub_le_mul_sub_of_deriv_le (f := φ) (C := φ' Q) hd.cont_φ.continuousOn
    (fun x _ => (hd.dφ x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd.dφ x).deriv]
      exact hd.mono (Set.mem_Iic.1 (interior_subset hx))) (Q - h) (by simpa using hh) Q (Set.mem_Iic.2 le_rfl) (by linarith)
  linarith

theorem integrable_deriv : Integrable fun P => Real.exp (G P - φ P) * φ' P := by
  have h1 := hd.cont_φ
  have h2 := hd.cont_G
  refine (hd.int.const_mul β).mono' (AEStronglyMeasurable.mul (by fun_prop) hd.mono.measurable.aestronglyMeasurable) (Eventually.of_forall fun P => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd.bound P) (Real.exp_pos _).le

/-- One small step. -/
theorem small_step {h : ℝ} (hh : 0 ≤ h) (hβ : β * h ≤ 1) :
    shiftMean G φ h ≤ Real.exp (h * (∫ P, Real.exp (G P - φ P) * φ' P) + β ^ 2 * h ^ 2) := by
  have h0 := hd.integrable_deriv
  have hpt : ∀ P, Real.exp (G P - φ (P - h))
      ≤ (1 + β ^ 2 * h ^ 2) * Real.exp (G P - φ P) + h * (Real.exp (G P - φ P) * φ' P) := by
    intro P
    have h1 : Real.exp (G P - φ (P - h)) = Real.exp (G P - φ P) * Real.exp (φ P - φ (P - h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hb := abs_le.1 (hd.bound P)
    have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hd.bound P)
    have h2 : |h * φ' P| ≤ β * h := by
      rw [abs_mul, abs_of_nonneg hh, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd.bound P) hh
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h2.trans hβ))).2
    have h4 : (h * φ' P) ^ 2 ≤ β ^ 2 * h ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h5 : Real.exp (φ P - φ (P - h)) ≤ 1 + h * φ' P + β ^ 2 * h ^ 2 := by
      have := Real.exp_le_exp.2 (hd.tangent hh P)
      linarith
    rw [h1]
    calc _ ≤ Real.exp (G P - φ P) * (1 + h * φ' P + β ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = _ := by ring
  have h6 := integral_mono (hd.integrable_shift h) ((hd.int.const_mul _).add (h0.const_mul h)) hpt
  simp only [Pi.add_apply] at h6
  rw [integral_add (hd.int.const_mul _) (h0.const_mul h), integral_const_mul, integral_const_mul, hd.one] at h6
  have h7 := Real.add_one_le_exp (h * (∫ P, Real.exp (G P - φ P) * φ' P) + β ^ 2 * h ^ 2)
  unfold shiftMean
  linarith

theorem shift_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) : shiftMean G φ a ≤ Real.exp (a * ∫ P, Real.exp (G P - φ P) * φ' P) := by
  set m := ∫ P, Real.exp (G P - φ P) * φ' P with hm
  have hlim : Tendsto (fun n : ℕ => Real.exp (a * m + β ^ 2 * a ^ 2 / n)) atTop (𝓝 (Real.exp (a * m))) := by
    have h1 : Tendsto (fun n : ℕ => a * m + β ^ 2 * a ^ 2 / (n : ℝ)) atTop (𝓝 (a * m + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at h1
    exact (Real.continuous_exp.tendsto _).comp h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈β * a⌉₊)] with n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : β * a ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h2 := hd.pow_le (div_nonneg ha hn0.le) n
  have h3 := hd.small_step (div_nonneg ha hn0.le) (by rw [← mul_div_assoc, div_le_one hn0]; exact hn2)
  rw [mul_div_cancel₀ _ hn0.ne'] at h2
  refine h2.trans ((pow_le_pow_left₀ (hd.shiftMean_nonneg _) h3 n).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul, ← hm]
  congr 1
  field_simp

theorem reflect : ShiftData (fun P => φ (-P)) (fun P => -φ' (-P)) (fun P => G (-P)) (fun P => -G' (-P)) β where
  dφ P := ((hd.dφ (-P)).comp P (hasDerivAt_neg P)).congr_deriv (by ring)
  dG P := ((hd.dG (-P)).comp P (hasDerivAt_neg P)).congr_deriv (by ring)
  mono x y hxy := neg_le_neg (hd.mono (neg_le_neg hxy))
  anti x y hxy := neg_le_neg (hd.anti (neg_le_neg hxy))
  bound P := by rw [abs_neg]; exact hd.bound _
  int := hd.int.comp_neg
  one := (integral_neg_eq_self (fun P => Real.exp (G P - φ P)) volume).trans hd.one

/-- **The shift inequality**: `∫ exp (G(P) - φ(P - a)) dP ≤ exp (a ∫ φ' exp (G - φ))` for all real `a`. -/
theorem shift_le (a : ℝ) : shiftMean G φ a ≤ Real.exp (a * ∫ P, Real.exp (G P - φ P) * φ' P) := by
  rcases le_total 0 a with ha | ha
  · exact hd.shift_le_of_nonneg ha
  · have h := hd.reflect.shift_le_of_nonneg (neg_nonneg.2 ha)
    have h1 : shiftMean (fun P => G (-P)) (fun P => φ (-P)) (-a) = shiftMean G φ a := by
      unfold shiftMean
      rw [← integral_neg_eq_self (fun P => Real.exp (G P - φ (P - a))) volume]
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      simp only
      congr 3
      ring
    have h2 : ∫ P, Real.exp (G (-P) - φ (-P)) * -φ' (-P) = -∫ P, Real.exp (G P - φ P) * φ' P := by
      rw [← integral_neg_eq_self (fun P => Real.exp (G P - φ P) * φ' P) volume, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun P => ?_)
      simp only
      ring
    rw [h1, h2] at h
    simpa using h

end ShiftData

end WeibelThreshold
