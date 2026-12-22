-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearVolterra.lean - integrals over the past with the kernels cos and sin, and causal fixed-point equations on the real line
-/
-- version 2.0, December 2026
module

public import Mathlib

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff BoundedContinuousFunction

namespace WeibelThreshold.OptLinear

/-! ### Integrals over the past -/

/-- `∫₀ˢ φ(r) cos (v (s - r)) dr`. -/
noncomputable def pastCos (φ : ℝ → ℝ) (s v : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, φ r * Real.cos (v * (s - r))

/-- `∫₀ˢ φ(r) sin (v (s - r)) dr`. -/
noncomputable def pastSin (φ : ℝ → ℝ) (s v : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, φ r * Real.sin (v * (s - r))

variable {φ ψ : ℝ → ℝ}

theorem continuous_pastCos (hφ : Continuous φ) : Continuous fun z : ℝ × ℝ => pastCos φ z.1 z.2 := by
  unfold pastCos
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (z : ℝ × ℝ) (r : ℝ) => φ r * Real.cos (z.2 * (z.1 - r)))
    (by unfold Function.uncurry; fun_prop) continuous_fst

theorem continuous_pastSin (hφ : Continuous φ) : Continuous fun z : ℝ × ℝ => pastSin φ z.1 z.2 := by
  unfold pastSin
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (z : ℝ × ℝ) (r : ℝ) => φ r * Real.sin (z.2 * (z.1 - r)))
    (by unfold Function.uncurry; fun_prop) continuous_fst

theorem pastCos_zero (φ : ℝ → ℝ) (v : ℝ) : pastCos φ 0 v = 0 := by simp [pastCos]

theorem pastSin_zero (φ : ℝ → ℝ) (v : ℝ) : pastSin φ 0 v = 0 := by simp [pastSin]

theorem pastCos_neg (φ : ℝ → ℝ) (s v : ℝ) : pastCos φ s (-v) = pastCos φ s v := by
  simp only [pastCos, neg_mul, Real.cos_neg]

theorem pastSin_neg (φ : ℝ → ℝ) (s v : ℝ) : pastSin φ s (-v) = -pastSin φ s v := by
  simp only [pastSin, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]

theorem pastCos_sub (hφ : Continuous φ) (hψ : Continuous ψ) (s v : ℝ) : pastCos (fun r => φ r - ψ r) s v = pastCos φ s v - pastCos ψ s v := by
  unfold pastCos
  rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [sub_mul]

theorem pastSin_sub (hφ : Continuous φ) (hψ : Continuous ψ) (s v : ℝ) : pastSin (fun r => φ r - ψ r) s v = pastSin φ s v - pastSin ψ s v := by
  unfold pastSin
  rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [sub_mul]

theorem abs_integral_le_of_abs_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ r, |f r| ≤ g r) (s : ℝ) :
    |∫ r in (0 : ℝ)..s, f r| ≤ |∫ r in (0 : ℝ)..s, g r| := by
  have h0 : ∀ r, 0 ≤ g r := fun r => (abs_nonneg _).trans (h r)
  have h1 : |∫ r in (0 : ℝ)..s, f r| ≤ ∫ r in uIoc (0 : ℝ) s, |f r| :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f) (μ := volume)
  have h2 : |∫ r in (0 : ℝ)..s, g r| = ∫ r in uIoc (0 : ℝ) s, g r := by
    rw [intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg (integral_nonneg h0)]
  rw [h2]
  refine h1.trans (integral_mono ?_ ?_ h)
  · exact (hf.abs.intervalIntegrable 0 s).def'
  · exact (hg.intervalIntegrable 0 s).def'

theorem abs_pastCos_le (hφ : Continuous φ) (s v : ℝ) : |pastCos φ s v| ≤ |∫ r in (0 : ℝ)..s, (|φ r|)| := by
  refine abs_integral_le_of_abs_le (by fun_prop) hφ.abs (fun r => ?_) s
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem abs_pastSin_le (hφ : Continuous φ) (s v : ℝ) : |pastSin φ s v| ≤ |∫ r in (0 : ℝ)..s, (|φ r|)| := by
  refine abs_integral_le_of_abs_le (by fun_prop) hφ.abs (fun r => ?_) s
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- A continuous function is bounded on `[-T, T]`, and so are its integrals over the past. -/
theorem exists_past_bound (hφ : Continuous φ) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |s| ≤ T → |φ s| ≤ M ∧ ∀ v, |pastCos φ s v| ≤ M ∧ |pastSin φ s v| ≤ M := by
  have h1 : Continuous fun s : ℝ => |φ s| + |∫ r in (0 : ℝ)..s, (|φ r|)| :=
    hφ.abs.add (intervalIntegral.continuous_primitive (fun a b => hφ.abs.intervalIntegrable a b) 0).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn h1.continuousOn
  refine ⟨|M|, abs_nonneg _, fun s hs => ?_⟩
  have h2 := (Real.norm_eq_abs _ ▸ hM s (abs_le.1 hs)).trans (le_abs_self M)
  rw [abs_of_nonneg (by positivity)] at h2
  have h3 := abs_nonneg (φ s)
  have h4 := abs_nonneg (∫ r in (0 : ℝ)..s, |φ r|)
  exact ⟨by linarith, fun v => ⟨(abs_pastCos_le hφ s v).trans (by linarith), (abs_pastSin_le hφ s v).trans (by linarith)⟩⟩

theorem past_expand (hφ : Continuous φ) (s v : ℝ) :
    pastCos φ s v = Real.cos (v * s) * (∫ r in (0 : ℝ)..s, φ r * Real.cos (v * r)) + Real.sin (v * s) * ∫ r in (0 : ℝ)..s, φ r * Real.sin (v * r) ∧
    pastSin φ s v = Real.sin (v * s) * (∫ r in (0 : ℝ)..s, φ r * Real.cos (v * r)) - Real.cos (v * s) * ∫ r in (0 : ℝ)..s, φ r * Real.sin (v * r) := by
  constructor
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [mul_sub, Real.cos_sub]
    ring
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [mul_sub, Real.sin_sub]
    ring

theorem hasDerivAt_primitive (hφ : Continuous φ) (s : ℝ) : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, φ r) (φ s) s :=
  intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _) (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt

theorem hasDerivAt_pastCos (hφ : Continuous φ) (s v : ℝ) : HasDerivAt (fun s => pastCos φ s v) (φ s - v * pastSin φ s v) s := by
  have h1 := hasDerivAt_primitive (φ := fun r => φ r * Real.cos (v * r)) (by fun_prop) s
  have h2 := hasDerivAt_primitive (φ := fun r => φ r * Real.sin (v * r)) (by fun_prop) s
  have h3 : HasDerivAt (fun s => v * s) v s := by simpa using (hasDerivAt_id s).const_mul v
  have h4 := (h3.cos.mul h1).add (h3.sin.mul h2)
  have h5 : (fun s => pastCos φ s v) = _ := funext fun s => (past_expand hφ s v).1
  rw [h5]
  refine h4.congr_deriv ?_
  rw [(past_expand hφ s v).2]
  linear_combination φ s * Real.sin_sq_add_cos_sq (v * s)

theorem hasDerivAt_pastSin (hφ : Continuous φ) (s v : ℝ) : HasDerivAt (fun s => pastSin φ s v) (v * pastCos φ s v) s := by
  have h1 := hasDerivAt_primitive (φ := fun r => φ r * Real.cos (v * r)) (by fun_prop) s
  have h2 := hasDerivAt_primitive (φ := fun r => φ r * Real.sin (v * r)) (by fun_prop) s
  have h3 : HasDerivAt (fun s => v * s) v s := by simpa using (hasDerivAt_id s).const_mul v
  have h4 := (h3.sin.mul h1).sub (h3.cos.mul h2)
  have h5 : (fun s => pastSin φ s v) = _ := funext fun s => (past_expand hφ s v).2
  rw [h5]
  refine h4.congr_deriv ?_
  rw [(past_expand hφ s v).1]
  ring

/-! ### Dependence on the frequency -/

theorem hasDerivAt_pastCos_freq (hφ : Continuous φ) (s v : ℝ) :
    HasDerivAt (pastCos φ s) (-(s * pastSin φ s v - pastSin (fun r => r * φ r) s v)) v := by
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := s) (s := univ) (x₀ := v)
    (F := fun v r => φ r * Real.cos (v * (s - r))) (F' := fun v r => -(φ r * (s - r) * Real.sin (v * (s - r)))) (bound := fun r => |φ r * (s - r)|)
    univ_mem (Eventually.of_forall fun v => (by fun_prop : Continuous _).aestronglyMeasurable) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun r _ v _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (Eventually.of_forall fun r _ v _ => by
      have h3 : HasDerivAt (fun v => v * (s - r)) (s - r) v := by simpa using (hasDerivAt_id v).mul_const (s - r)
      exact (h3.cos.const_mul (φ r)).congr_deriv (by ring))).2
  refine h1.congr_deriv ?_
  unfold pastSin
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

theorem hasDerivAt_pastSin_freq (hφ : Continuous φ) (s v : ℝ) :
    HasDerivAt (pastSin φ s) (s * pastCos φ s v - pastCos (fun r => r * φ r) s v) v := by
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := s) (s := univ) (x₀ := v)
    (F := fun v r => φ r * Real.sin (v * (s - r))) (F' := fun v r => φ r * (s - r) * Real.cos (v * (s - r))) (bound := fun r => |φ r * (s - r)|)
    univ_mem (Eventually.of_forall fun v => (by fun_prop : Continuous _).aestronglyMeasurable) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun r _ v _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (Eventually.of_forall fun r _ v _ => by
      have h3 : HasDerivAt (fun v => v * (s - r)) (s - r) v := by simpa using (hasDerivAt_id v).mul_const (s - r)
      exact (h3.sin.const_mul (φ r)).congr_deriv (by ring))).2
  refine h1.congr_deriv ?_
  unfold pastCos
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

theorem contDiff_past_nat (s : ℝ) (m : ℕ) : ∀ φ : ℝ → ℝ, Continuous φ → ContDiff ℝ m (pastCos φ s) ∧ ContDiff ℝ m (pastSin φ s) := by
  induction m with
  | zero =>
    intro φ hφ
    have h1 : Continuous (pastCos φ s) := continuous_iff_continuousAt.2 fun v => (hasDerivAt_pastCos_freq hφ s v).continuousAt
    have h2 : Continuous (pastSin φ s) := continuous_iff_continuousAt.2 fun v => (hasDerivAt_pastSin_freq hφ s v).continuousAt
    exact ⟨contDiff_zero.2 h1, contDiff_zero.2 h2⟩
  | succ m ih =>
    intro φ hφ
    have h1 := ih φ hφ
    have h2 := ih (fun r => r * φ r) (by fun_prop)
    push_cast
    rw [contDiff_succ_iff_deriv, contDiff_succ_iff_deriv]
    refine ⟨⟨fun v => (hasDerivAt_pastCos_freq hφ s v).differentiableAt, by simp, ?_⟩, ⟨fun v => (hasDerivAt_pastSin_freq hφ s v).differentiableAt, by simp, ?_⟩⟩
    · rw [show deriv (pastCos φ s) = _ from funext fun v => (hasDerivAt_pastCos_freq hφ s v).deriv]
      exact ((contDiff_const.mul h1.2).sub h2.2).neg
    · rw [show deriv (pastSin φ s) = _ from funext fun v => (hasDerivAt_pastSin_freq hφ s v).deriv]
      exact (contDiff_const.mul h1.1).sub h2.1

theorem contDiff_pastCos (hφ : Continuous φ) (s : ℝ) : ContDiff ℝ ∞ (pastCos φ s) := contDiff_infty.2 fun m => (contDiff_past_nat s m φ hφ).1

theorem contDiff_pastSin (hφ : Continuous φ) (s : ℝ) : ContDiff ℝ ∞ (pastSin φ s) := contDiff_infty.2 fun m => (contDiff_past_nat s m φ hφ).2

/-! ### Causal equations -/

theorem abs_integral_exp_le {μ : ℝ} (hμ : 0 < μ) (s : ℝ) : |∫ r in (0 : ℝ)..s, Real.exp (μ * |r|)| ≤ Real.exp (μ * |s|) / μ := by
  have key : ∀ s : ℝ, 0 ≤ s → |∫ r in (0 : ℝ)..s, Real.exp (μ * |r|)| ≤ Real.exp (μ * |s|) / μ := fun s hs => by
    have h1 : ∫ r in (0 : ℝ)..s, Real.exp (μ * |r|) = ∫ r in (0 : ℝ)..s, Real.exp (μ * r) :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hs] at hr
        simp only [abs_of_nonneg hr.1]
    have h2 : ∫ r in (0 : ℝ)..s, Real.exp (μ * r) = Real.exp (μ * s) / μ - 1 / μ := by
      have h3 : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r => Real.exp (μ * r) / μ) (Real.exp (μ * r)) r := fun r _ => by
        have h4 : HasDerivAt (fun r => μ * r) μ r := by simpa using (hasDerivAt_id r).const_mul μ
        exact (h4.exp.div_const μ).congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      simp
    have h5 : 1 ≤ Real.exp (μ * s) := Real.one_le_exp (by positivity)
    have h6 : 1 / μ ≤ Real.exp (μ * s) / μ := by gcongr
    have h7 : 0 < 1 / μ := by positivity
    rw [h1, h2, abs_of_nonneg hs, abs_of_nonneg (by linarith)]
    linarith
  rcases le_total 0 s with hs | hs
  · exact key s hs
  · have h1 := key (-s) (by linarith)
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := s) fun r => Real.exp (μ * |r|)
    simp only [abs_neg, neg_zero] at h2
    rw [h2, intervalIntegral.integral_symm, abs_neg]
    simpa only [abs_neg] using h1

/-- **Causal fixed points.** If the difference of `V u` and `V w` at `s` is controlled by the integral of `u - w` from `0` to `s`, then `V` has a continuous fixed point on the whole line. -/
theorem exists_causal_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (V : (ℝ → E) → ℝ → E)
    (hc : ∀ u, Continuous u → Continuous (V u)) {M B : ℝ} (hM : 0 ≤ M) (h0 : ∀ s, ‖V 0 s‖ ≤ B)
    (hV : ∀ u w, Continuous u → Continuous w → ∀ s, ‖V u s - V w s‖ ≤ M * |∫ r in (0 : ℝ)..s, ‖u r - w r‖|) :
    ∃ u, Continuous u ∧ V u = u := by
  set μ : ℝ := 2 * M + 1
  have hμ : 0 < μ := by positivity
  -- multiplication by the weight
  let up : (ℝ → E) → ℝ → E := fun U s => Real.exp (μ * |s|) • U s
  have hup : ∀ U : ℝ → E, Continuous U → Continuous (up U) := fun U hU => by
    have : Continuous fun s : ℝ => Real.exp (μ * |s|) := by fun_prop
    exact this.smul hU
  have hest : ∀ (U W : ℝ → E) (δ : ℝ), Continuous U → Continuous W → (∀ s, ‖U s - W s‖ ≤ δ) → ∀ s,
      ‖Real.exp (-(μ * |s|)) • V (up U) s - Real.exp (-(μ * |s|)) • V (up W) s‖ ≤ 1 / 2 * δ := fun U W δ hU hW hδ s => by
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
    have h1 := hV (up U) (up W) (hup U hU) (hup W hW) s
    have h2 : |∫ r in (0 : ℝ)..s, ‖up U r - up W r‖| ≤ |∫ r in (0 : ℝ)..s, δ * Real.exp (μ * |r|)| := by
      refine abs_integral_le_of_abs_le ((hup U hU).sub (hup W hW)).norm (by fun_prop) (fun r => ?_) s
      rw [abs_norm]
      change ‖Real.exp (μ * |r|) • U r - Real.exp (μ * |r|) • W r‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hδ r) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hδ0] at h2
    have h3 := abs_integral_exp_le hμ s
    have h4 : M / μ ≤ 1 / 2 := by
      rw [div_le_iff₀ hμ]
      simp only [μ]
      linarith
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(μ * |s|)) * ‖V (up U) s - V (up W) s‖ ≤ Real.exp (-(μ * |s|)) * (M * (δ * (Real.exp (μ * |s|) / μ))) := by
          gcongr
          exact h1.trans (by gcongr; exact h2.trans (by gcongr))
      _ = (Real.exp (-(μ * |s|)) * Real.exp (μ * |s|)) * (M / μ * δ) := by ring
      _ = M / μ * δ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ 1 / 2 * δ := by gcongr
  have hdown : ∀ U : ℝ →ᵇ E, Continuous fun s => Real.exp (-(μ * |s|)) • V (up U) s := fun U => by
    have : Continuous fun s : ℝ => Real.exp (-(μ * |s|)) := by fun_prop
    exact this.smul (hc _ (hup _ U.continuous))
  have hup0 : up 0 = 0 := by
    funext s
    simp [up]
  have hB : ∀ (U : ℝ →ᵇ E) (s : ℝ), ‖Real.exp (-(μ * |s|)) • V (up U) s‖ ≤ 1 / 2 * ‖U‖ + B := fun U s => by
    have h1 := hest U 0 ‖U‖ U.continuous continuous_zero (fun r => by simpa using U.norm_coe_le_norm r) s
    have h2 : ‖Real.exp (-(μ * |s|)) • V (up 0) s‖ ≤ B := by
      rw [hup0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h3 : Real.exp (-(μ * |s|)) ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg s; nlinarith)
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h0 s)
    calc _ = ‖(Real.exp (-(μ * |s|)) • V (up U) s - Real.exp (-(μ * |s|)) • V (up 0) s) + Real.exp (-(μ * |s|)) • V (up 0) s‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  let Ψ : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun U => BoundedContinuousFunction.ofNormedAddCommGroup _ (hdown U) _ (hB U)
  have hΨ : ContractingWith (1 / 2) Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun U W => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro s
    rw [dist_eq_norm]
    have h1 := hest U W (dist U W) U.continuous W.continuous (fun r => by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist r) s
    simpa [Ψ] using h1
  have hfix : Ψ hΨ.fixedPoint = hΨ.fixedPoint := hΨ.fixedPoint_isFixedPt
  set U := hΨ.fixedPoint
  refine ⟨up U, hup _ U.continuous, funext fun s => ?_⟩
  have h1 : Real.exp (-(μ * |s|)) • V (up U) s = U s := congrArg (fun G : ℝ →ᵇ E => G s) hfix
  simp only [up]
  rw [← h1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

end WeibelThreshold.OptLinear
