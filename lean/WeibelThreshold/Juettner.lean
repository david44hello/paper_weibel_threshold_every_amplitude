-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Juettner.lean - relativistic thermal beams with two momentum components in the plane of the box: partition function and density in closed form
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.SquareNonrel

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

/-! ### `M = √(1 + P²)` -/

theorem one_le_relMass (P : ℝ) : 1 ≤ relMass P := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg P])

theorem relMass_pos (P : ℝ) : 0 < relMass P := zero_lt_one.trans_le (one_le_relMass P)

theorem relMass_sq (P : ℝ) : relMass P ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)

theorem abs_le_relMass (P : ℝ) : |P| ≤ relMass P := Real.abs_le_sqrt (by linarith)

theorem relMass_neg (P : ℝ) : relMass (-P) = relMass P := by simp [relMass]

theorem relMass_le (P : ℝ) : relMass P ≤ 1 + |P| := by
  apply Real.sqrt_le_iff.2
  exact ⟨by positivity, by nlinarith [abs_nonneg P, sq_abs P]⟩

theorem continuous_relMass : Continuous relMass := by unfold relMass; fun_prop

theorem hasDerivAt_relMass (P : ℝ) : HasDerivAt relMass (P / relMass P) P := by
  have h1 : HasDerivAt (fun P : ℝ => 1 + P ^ 2) (2 * P) P := by
    have := (hasDerivAt_pow 2 P).const_add 1
    refine this.congr_deriv ?_
    norm_num
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  unfold relMass
  field_simp

/-! ### The partition function -/

theorem hasDerivAt_radial {β : ℝ} (hβ : 0 < β) (P r : ℝ) :
    HasDerivAt (fun r : ℝ => -(1 / β ^ 2) * ((1 + β * √(1 + r ^ 2 + P ^ 2)) * Real.exp (-β * (√(1 + r ^ 2 + P ^ 2) - 1))))
      (r * Real.exp (-β * (√(1 + r ^ 2 + P ^ 2) - 1))) r := by
  have h0 : 0 < 1 + r ^ 2 + P ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 + P ^ 2) (2 * r) r := by
    have := ((hasDerivAt_pow 2 r).const_add 1).add_const (P ^ 2)
    refine this.congr_deriv ?_
    norm_num
  have h2 := h1.sqrt h0.ne'
  have h3 := ((h2.const_mul β).const_add 1).mul (((h2.sub_const 1).const_mul (-β)).exp)
  refine (h3.const_mul (-(1 / β ^ 2))).congr_deriv ?_
  have hs : 0 < √(1 + r ^ 2 + P ^ 2) := Real.sqrt_pos.2 h0
  field_simp
  ring

theorem tendsto_radial {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    Tendsto (fun r : ℝ => -(1 / β ^ 2) * ((1 + β * √(1 + r ^ 2 + P ^ 2)) * Real.exp (-β * (√(1 + r ^ 2 + P ^ 2) - 1)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => β * √(1 + r ^ 2 + P ^ 2)) atTop atTop := by
    refine Tendsto.const_mul_atTop hβ (tendsto_atTop_mono (fun r => ?_) tendsto_id)
    exact (le_abs_self r).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg P]))
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1
  have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
  have h4 := ((h2.add h3).const_mul (Real.exp β)).const_mul (-(1 / β ^ 2))
  simp only [add_zero, mul_zero] at h4
  refine h4.congr fun r => ?_
  simp only [Function.comp, pow_zero, pow_one, one_mul]
  have h5 : Real.exp (-β * (√(1 + r ^ 2 + P ^ 2) - 1)) = Real.exp β * Real.exp (-(β * √(1 + r ^ 2 + P ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5]
  ring

/-- `∫ exp (-β ε(w,P)) d²w = (2π/β²) (1 + β M) exp (-β (M - 1))`. -/
theorem partitionFn_Rel_two {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    partitionFn (volume : Measure (Mom 2)) energyRel β P = 2 * π / β ^ 2 * (1 + β * relMass P) * Real.exp (-β * (relMass P - 1)) := by
  have hball : (volume : Measure (Mom 2)).real (Metric.ball 0 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have h := integral_fun_norm_addHaar (volume : Measure (Mom 2)) fun r => Real.exp (-β * (√(1 + r ^ 2 + P ^ 2) - 1))
  rw [hball] at h
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun r _ => hasDerivAt_radial hβ P r)
    (fun r hr => mul_nonneg (le_of_lt hr) (Real.exp_pos _).le) (tendsto_radial hβ P)
  have h3 : partitionFn (volume : Measure (Mom 2)) energyRel β P = ∫ w : Mom 2, Real.exp (-β * (√(1 + ‖w‖ ^ 2 + P ^ 2) - 1)) := rfl
  rw [h3, h]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h2]
  unfold relMass
  norm_num
  field_simp

/-- `T + M` with `T = 1/β`: the partition function is `(2π T e^β) (T + M) exp (-β M)`. -/
theorem partitionFn_Rel_two' {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    partitionFn (volume : Measure (Mom 2)) energyRel β P = 2 * π / β * Real.exp β * ((1 / β + relMass P) * Real.exp (-β * relMass P)) := by
  have h : Real.exp (-β * (relMass P - 1)) = Real.exp β * Real.exp (-β * relMass P) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [partitionFn_Rel_two hβ, h]
  field_simp

/-! ### The density of a beam -/

/-- `exp (-b (M - u P))`. -/
noncomputable def jexp (b u P : ℝ) : ℝ := Real.exp (-b * (relMass P - u * P))

theorem jexp_pos (b u P : ℝ) : 0 < jexp b u P := Real.exp_pos _

theorem continuous_jexp (b u : ℝ) : Continuous (jexp b u) := by
  have := continuous_relMass
  unfold jexp
  fun_prop

theorem jexp_neg (b u P : ℝ) : jexp b u (-P) = jexp b (-u) P := by
  unfold jexp
  rw [relMass_neg]
  congr 1
  ring

theorem hasDerivAt_jexp (b u P : ℝ) : HasDerivAt (jexp b u) (-b * (P / relMass P - u) * jexp b u P) P := by
  have h := (((hasDerivAt_relMass P).sub ((hasDerivAt_id P).const_mul u)).const_mul (-b)).exp
  refine h.congr_deriv ?_
  simp only [jexp, Pi.sub_apply, id]
  ring

/-- Everything of the size of `M²` is integrable against `exp (-b (M - u P))` if `|u| < 1`. -/
theorem integrable_sq_jexp {b u : ℝ} (hb : 0 < b) (hu : |u| < 1) : Integrable fun P => relMass P ^ 2 * jexp b u P := by
  set δ : ℝ := b * (1 - |u|) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < 1 - |u| := by linarith
    positivity
  refine ((integrable_exp_neg_norm (volume : Measure ℝ) hδ0).const_mul (2 / δ ^ 2 * Real.exp δ)).mono'
    ((continuous_relMass.pow 2).mul (continuous_jexp b u)).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
  have hM := relMass_pos P
  have hP := abs_nonneg P
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (jexp_pos _ _ _).le), Real.norm_eq_abs]
  have h1 := Real.pow_div_factorial_le_exp (δ * (1 + |P|)) (by positivity) 2
  have h2 : relMass P ^ 2 ≤ 2 / δ ^ 2 * Real.exp (δ * (1 + |P|)) := by
    have h3 : relMass P ^ 2 ≤ (1 + |P|) ^ 2 := pow_le_pow_left₀ hM.le (relMass_le P) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 : (δ * (1 + |P|)) ^ 2 ≤ 2 * Real.exp (δ * (1 + |P|)) := by
      have : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [this, div_le_iff₀ (by norm_num)] at h1
      linarith
    nlinarith [sq_nonneg δ]
  have h5 : jexp b u P ≤ Real.exp (-(2 * δ) * |P|) := by
    apply Real.exp_le_exp.2
    have h6 : u * P ≤ |u| * |P| := by rw [← abs_mul]; exact le_abs_self _
    have h7 := abs_le_relMass P
    have h8 : (1 - |u|) * |P| ≤ relMass P - u * P := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 hb.le
    rw [hδ]
    linarith
  calc relMass P ^ 2 * jexp b u P ≤ 2 / δ ^ 2 * Real.exp (δ * (1 + |P|)) * Real.exp (-(2 * δ) * |P|) :=
        mul_le_mul h2 h5 (jexp_pos _ _ _).le (by positivity)
    _ = 2 / δ ^ 2 * Real.exp δ * Real.exp (-δ * |P|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- A continuous function bounded by `C M²` is integrable against `exp (-b (M - u P))`. -/
theorem integrable_mul_jexp {b u : ℝ} (hb : 0 < b) (hu : |u| < 1) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ P, |f P| ≤ C * relMass P ^ 2) : Integrable fun P => f P * jexp b u P := by
  refine ((integrable_sq_jexp hb hu).const_mul C).mono' (hf.mul (continuous_jexp b u)).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
  rw [norm_mul, Real.norm_of_nonneg (jexp_pos _ _ _).le, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC P) (jexp_pos _ _ _).le

/-- `N(u) = ∫ (T + M) exp (-b (M - u P)) dP`. -/
noncomputable def jnorm (b u : ℝ) : ℝ := ∫ P, (1 / b + relMass P) * jexp b u P

theorem beamDensity_Rel {b : ℝ} (hb : 0 < b) (u P : ℝ) :
    beamDensity (volume : Measure (Mom 2)) energyRel b u P = (1 / b + relMass P) * jexp b u P / jnorm b u := by
  have hpi := Real.pi_pos
  have h : ∀ p, partitionFn (volume : Measure (Mom 2)) energyRel b p * Real.exp (b * u * p)
      = 2 * π / b * Real.exp b * ((1 / b + relMass p) * jexp b u p) := by
    intro p
    have h1 : jexp b u p = Real.exp (-b * relMass p) * Real.exp (b * u * p) := by
      rw [jexp, ← Real.exp_add]
      congr 1
      ring
    rw [partitionFn_Rel_two' hb, h1]
    ring
  rw [beamDensity, beamNorm]
  simp_rw [h]
  rw [integral_const_mul, mul_div_mul_left _ _ (by positivity)]
  rfl

end WeibelThreshold
