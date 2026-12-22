-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchLarge.lean - a pinched fast beam has a negative budget at long wavelengths, for every positive mean square momentum
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.PinchTrig

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.Pinch

/-- There are two beams with drifts `-v₁`, `v₂` (in units of the thermal momentum), `v₁ v₂ = s`, and two smooth profiles `f`, `A` on the circle for which the
functional `profileBudget` is negative at `(kλ)² = K`. -/
def HasProfile (K s : ℝ) : Prop :=
  ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ 0 < v₂ ∧ v₁ * v₂ = s ∧ ∃ f A : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 2 A ∧ Function.Periodic f (2 * π) ∧
    Function.Periodic A (2 * π) ∧ mean (2 * π) f = 0 ∧ (∀ x, 0 ≤ 1 + -v₁ * f x) ∧ (∀ x, 0 ≤ 1 + v₂ * f x) ∧ profileBudget K v₁ v₂ f A < 0

/-- `log R < s (R - 1) / 2` for large `R`. -/
theorem log_lt_of_large {s R : ℝ} (hs : 0 < s) (hR1 : 1 < R) (hR : (4 / s) ^ 2 ≤ R) : Real.log R < s / 2 * (R - 1) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √R := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  have hr2 : r ^ 2 = R := by rw [hr, Real.sq_sqrt hR0.le]
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hR0
  have hr1 : 1 < r := by nlinarith
  have h1 : 4 / s ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le hR
  have h2 : 4 ≤ r * s := (div_le_iff₀ hs).1 h1
  have h3 : Real.log R ≤ 2 * (r - 1) := by
    rw [← hr2, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hr0]
  rw [← hr2] at h3 ⊢
  nlinarith

section

variable {h : ℝ → ℝ} {R q s : ℝ}

theorem mean_sub_one_sq (hh : Continuous h) (h1 : mean (2 * π) h = 1) (hR : mean (2 * π) (fun x => h x ^ 2) = R) :
    mean (2 * π) (fun x => (h x - 1) ^ 2) = R - 1 := by
  have h2 : (fun x => (h x - 1) ^ 2) = fun x => h x ^ 2 + (1 + -2 * h x) := by
    funext x
    ring
  rw [h2, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const (by positivity), mean_const_mul, hR, h1]
  ring

theorem mean_ent_fast (hh : Continuous h) (h0 : ∀ x, 0 ≤ h x) (h1 : mean (2 * π) h = 1) (hR : mean (2 * π) (fun x => h x ^ 2) = R) (hR0 : 0 < R) :
    mean (2 * π) (fun x => ent (h x - 1)) ≤ Real.log R := by
  have h2 : ∀ x, ent (h x - 1) ≤ 1 / R * h x ^ 2 + (Real.log R - 1) * h x := by
    intro x
    unfold ent
    rw [add_sub_cancel]
    exact mul_log_le hR0 (h0 x)
  refine (mean_mono (by positivity) (by fun_prop) (by fun_prop) h2).trans (le_of_eq ?_)
  rw [mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, hR, h1]
  field_simp
  ring

theorem mean_ent_slow (hh : Continuous h) (h1 : mean (2 * π) h = 1) (hR : mean (2 * π) (fun x => h x ^ 2) = R) (hq : ∀ x, 0 ≤ 1 + -(q * (h x - 1))) :
    mean (2 * π) (fun x => ent (-(q * (h x - 1)))) ≤ q ^ 2 * (R - 1) := by
  refine (mean_mono (by positivity) (by fun_prop) (by fun_prop) fun x => ent_le_sq (hq x)).trans (le_of_eq ?_)
  have h2 : (fun x => -(q * (h x - 1)) + (-(q * (h x - 1))) ^ 2) = fun x => (q + -q * h x) + q ^ 2 * (h x - 1) ^ 2 := by
    funext x
    ring
  rw [h2, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const (by positivity), mean_const_mul, mean_const_mul,
    mean_sub_one_sq hh h1 hR, h1]
  ring

/-- The budget of the pinched state, divided by the density `q` of the fast beam. -/
theorem profileBudget_pinch_le (hs : 0 < s) (hq0 : 0 < q) (hh : Continuous h) (h0 : ∀ x, 0 ≤ h x) (h1 : mean (2 * π) h = 1)
    (hR : mean (2 * π) (fun x => h x ^ 2) = R) (hR1 : 1 ≤ R) (hq : ∀ x, 0 ≤ 1 + -(q * (h x - 1))) :
    profileBudget 0 (√(q * s)) (√(q * s) / q) (fun x => q / √(q * s) * (h x - 1)) (fun x => s * (q / √(q * s) * (h x - 1)))
      ≤ q * (Real.log R - s / 2 * (R - 1) + q * (R - 1)) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = √(q * s) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = q * s := by rw [hv, Real.sq_sqrt (by positivity)]
  rw [← hv]
  have e1 : ∀ x, -v * (q / v * (h x - 1)) = -(q * (h x - 1)) := fun x => by field_simp
  have e2 : ∀ x, v / q * (q / v * (h x - 1)) = h x - 1 := fun x => by field_simp
  have e3 : (fun x => (s * (q / v * (h x - 1))) ^ 2) = fun x => s * q * (h x - 1) ^ 2 := by
    funext x
    have : (s * (q / v * (h x - 1))) ^ 2 = s ^ 2 * q ^ 2 / v ^ 2 * (h x - 1) ^ 2 := by ring
    rw [this, hv2]
    field_simp
  have e4 : (fun x => q / v * (h x - 1) * (s * (q / v * (h x - 1)))) = fun x => q * (h x - 1) ^ 2 := by
    funext x
    have : q / v * (h x - 1) * (s * (q / v * (h x - 1))) = s * q ^ 2 / v ^ 2 * (h x - 1) ^ 2 := by ring
    rw [this, hv2]
    field_simp
  have e5 : v * (v / q) = s := by
    rw [← mul_div_assoc, ← sq, hv2]
    field_simp
  have e6 : v / q / (v + v / q) = 1 / (1 + q) := by field_simp; ring
  have e7 : v / (v + v / q) = q / (1 + q) := by field_simp; ring
  unfold profileBudget
  simp_rw [e1, e2]
  rw [e3, e4, e5, e6, e7, mean_const_mul, mean_const_mul, mean_sub_one_sq hh h1 hR]
  have b1 := mean_ent_slow hh h1 hR hq
  have b2 := mean_ent_fast hh h0 h1 hR (by linarith)
  have hl : 0 ≤ Real.log R := Real.log_nonneg hR1
  have c1 : 1 / (1 + q) * mean (2 * π) (fun x => ent (-(q * (h x - 1)))) ≤ q ^ 2 * (R - 1) := by
    refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_
    refine mul_le_of_le_one_left (mul_nonneg (by positivity) (by linarith)) ?_
    rw [div_le_one (by positivity)]
    linarith
  have c2 : q / (1 + q) * mean (2 * π) (fun x => ent (h x - 1)) ≤ q * Real.log R := by
    refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hl)
    exact div_le_self hq0.le (by linarith)
  linarith

end

/-- **Pinched states.** For every `s > 0` there are two beams with `v₁ v₂ = s` and a profile whose budget is negative in the limit of long wavelengths. -/
theorem hasProfile_zero {s : ℝ} (hs : 0 < s) : HasProfile 0 s := by
  obtain ⟨h, hsm, hper, h0, h1, hC, H, hH0, hH⟩ := exists_peak ((4 / s) ^ 2 + 2)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, mean (2 * π) (fun x => h x ^ 2) = R := ⟨_, rfl⟩
  rw [hR] at hC
  have hc : Continuous h := hsm.continuous
  have hR1 : 1 < R := by nlinarith [sq_nonneg (4 / s)]
  have hlog : Real.log R < s / 2 * (R - 1) := log_lt_of_large hs hR1 (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = s / 2 * (R - 1) - Real.log R := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (1 / H) (m / (2 * R)) := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by rw [hq]; exact lt_min (by positivity) (by positivity)
  have hqH : q * H ≤ 1 := by
    have : q ≤ 1 / H := by rw [hq]; exact min_le_left _ _
    rwa [le_div_iff₀ hH0] at this
  have hqR : q * (2 * R) ≤ m := by
    have : q ≤ m / (2 * R) := by rw [hq]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hpos : ∀ x, 0 ≤ 1 + -(q * (h x - 1)) := by
    intro x
    nlinarith [mul_le_mul_of_nonneg_left (hH x) hq0.le]
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = √(q * s) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = q * s := by rw [hv, Real.sq_sqrt (by positivity)]
  have hb := profileBudget_pinch_le hs hq0 hc h0 h1 hR hR1.le hpos
  rw [← hv] at hb
  refine ⟨v, v / q, hv0, by positivity, ?_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb.trans_lt ?_⟩
  · rw [← mul_div_assoc, ← sq, hv2]
    field_simp
  · exact contDiff_const.mul ((hsm.of_le (by norm_num)).sub contDiff_const)
  · exact contDiff_const.mul (contDiff_const.mul (hsm.sub contDiff_const))
  · intro x
    simp only [hper x]
  · intro x
    simp only [hper x]
  · rw [mean_const_mul, mean_sub hc continuous_const, h1, mean_const (by positivity)]
    ring
  · intro x
    have : -v * (q / v * (h x - 1)) = -(q * (h x - 1)) := by field_simp
    rw [this]
    exact hpos x
  · intro x
    have : v / q * (q / v * (h x - 1)) = h x - 1 := by field_simp
    rw [this]
    linarith [h0 x]
  · refine mul_neg_of_pos_of_neg hq0 ?_
    nlinarith

end WeibelThreshold.Pinch
