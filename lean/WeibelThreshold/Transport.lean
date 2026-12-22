-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Transport.lean - conservation for a transport equation with a divergence-free field, without any decay condition on derivatives
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Instances
public import WeibelThreshold.Rectangle

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace WeibelThreshold

/-- A transport problem on the time interval `[t₀, t₁]`, in a rectangle with periods `L₁, L₂` and with momenta `w` in `Mom d`.
A point of phase space is `y = ((x₁, x₂), w)`. The function `U` is `C¹`, with the partial derivatives `Ut`, `U1`, `U2`, `Uw i`. It satisfies
`∂ₜU + a₁ ∂₁U + a₂ ∂₂U + ∑ᵢ Fᵢ ∂U/∂wᵢ = S`. The velocity field `(a₁, a₂, F)` has divergence zero, and `F` grows at most linearly in `w`. -/
structure TransportData (d : ℕ) (L₁ L₂ t₀ t₁ : ℝ) where
  (U Ut U1 U2 S a1 a2 Da1 Da2 : ℝ → (ℝ × ℝ) × Mom d → ℝ)
  (Uw F DF : Fin d → ℝ → (ℝ × ℝ) × Mom d → ℝ)
  /-- growth constant of the force -/
  C : ℝ
  cont_U : ContinuousOn (Function.uncurry U) (Icc t₀ t₁ ×ˢ univ)
  cont_Ut : ContinuousOn (Function.uncurry Ut) (Icc t₀ t₁ ×ˢ univ)
  cont_U1 : ContinuousOn (Function.uncurry U1) (Icc t₀ t₁ ×ˢ univ)
  cont_U2 : ContinuousOn (Function.uncurry U2) (Icc t₀ t₁ ×ˢ univ)
  cont_Uw : ∀ i, ContinuousOn (Function.uncurry (Uw i)) (Icc t₀ t₁ ×ˢ univ)
  cont_S : ContinuousOn (Function.uncurry S) (Icc t₀ t₁ ×ˢ univ)
  cont_a1 : ContinuousOn (Function.uncurry a1) (Icc t₀ t₁ ×ˢ univ)
  cont_a2 : ContinuousOn (Function.uncurry a2) (Icc t₀ t₁ ×ˢ univ)
  cont_Da1 : ContinuousOn (Function.uncurry Da1) (Icc t₀ t₁ ×ˢ univ)
  cont_Da2 : ContinuousOn (Function.uncurry Da2) (Icc t₀ t₁ ×ˢ univ)
  cont_F : ∀ i, ContinuousOn (Function.uncurry (F i)) (Icc t₀ t₁ ×ˢ univ)
  cont_DF : ∀ i, ContinuousOn (Function.uncurry (DF i)) (Icc t₀ t₁ ×ˢ univ)
  deriv_t : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => U s y) (Ut t y) t
  deriv_1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => U t ((r, x₂), w)) (U1 t ((x₁, x₂), w)) x₁
  deriv_2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => U t ((x₁, r), w)) (U2 t ((x₁, x₂), w)) x₂
  deriv_w : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x w, HasLineDerivAt ℝ (fun w' => U t (x, w')) (Uw i t (x, w)) w (EuclideanSpace.single i 1)
  deriv_a1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => a1 t ((r, x₂), w)) (Da1 t ((x₁, x₂), w)) x₁
  deriv_a2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => a2 t ((x₁, r), w)) (Da2 t ((x₁, x₂), w)) x₂
  deriv_F : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x w, HasLineDerivAt ℝ (fun w' => F i t (x, w')) (DF i t (x, w)) w (EuclideanSpace.single i 1)
  per_U1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, U t ((x₁ + L₁, x₂), w) = U t ((x₁, x₂), w)
  per_U2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, U t ((x₁, x₂ + L₂), w) = U t ((x₁, x₂), w)
  per_a1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, a1 t ((x₁ + L₁, x₂), w) = a1 t ((x₁, x₂), w)
  per_a2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, a2 t ((x₁, x₂ + L₂), w) = a2 t ((x₁, x₂), w)
  div_free : ∀ t ∈ Icc t₀ t₁, ∀ y, Da1 t y + Da2 t y + ∑ i, DF i t y = 0
  growth : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x w, |F i t (x, w)| ≤ C * (1 + ‖w‖)
  equation : ∀ t ∈ Icc t₀ t₁, ∀ y, Ut t y + a1 t y * U1 t y + a2 t y * U2 t y + ∑ i, F i t y * Uw i t y = S t y

/-- Normalized phase-space measure at fixed canonical momentum, `dx dw` in a rectangle. -/
noncomputable def rectPhase (d : ℕ) (L₁ L₂ : ℝ) : Measure ((ℝ × ℝ) × Mom d) := (rectMeasure L₁ L₂).prod volume

/-! ### The cutoff in momentum -/

theorem hasDerivAt_max_sq (r : ℝ) : HasDerivAt (fun s : ℝ => (max 0 s) ^ 2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [max_eq_left (le_of_lt (mem_Iio.1 hs))]
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    rcases le_total s 0 with hs | hs
    · simp [max_eq_left hs, sq_nonneg]
    · simp [max_eq_right hs]
  · rw [max_eq_right h.le]
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [max_eq_right (le_of_lt (mem_Ioi.1 hs))]

/-- A `C¹` cutoff in momentum: it is zero for `‖w‖ ≥ R` and tends to one as `R → ∞`. -/
noncomputable def cutoff {d : ℕ} (R : ℝ) (w : Mom d) : ℝ := (max 0 (1 - ‖w‖ ^ 2 / R ^ 2)) ^ 2

/-- The derivative of `cutoff R` in the direction of the coordinate `i`. -/
noncomputable def cutoffD {d : ℕ} (R : ℝ) (i : Fin d) (w : Mom d) : ℝ :=
  -4 * max 0 (1 - ‖w‖ ^ 2 / R ^ 2) * w i / R ^ 2

theorem continuous_cutoff {d : ℕ} (R : ℝ) : Continuous (cutoff R : Mom d → ℝ) := by
  unfold cutoff
  fun_prop

theorem continuous_cutoffD {d : ℕ} (R : ℝ) (i : Fin d) : Continuous (cutoffD R i : Mom d → ℝ) := by
  unfold cutoffD
  fun_prop

theorem cutoff_base_le_one {d : ℕ} (R : ℝ) (w : Mom d) : max 0 (1 - ‖w‖ ^ 2 / R ^ 2) ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ ‖w‖ ^ 2 / R ^ 2 := by positivity
                         linarith)

theorem cutoff_base_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R) {w : Mom d} (hw : R ≤ ‖w‖) : max 0 (1 - ‖w‖ ^ 2 / R ^ 2) = 0 := by
  refine max_eq_left ?_
  have : 1 ≤ ‖w‖ ^ 2 / R ^ 2 := by
    rw [one_le_div (by positivity)]
    exact pow_le_pow_left₀ hR.le hw 2
  linarith

theorem abs_cutoff_le_one {d : ℕ} (R : ℝ) (w : Mom d) : |cutoff R w| ≤ 1 := by
  unfold cutoff
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (le_max_left _ _) (cutoff_base_le_one R w)

theorem cutoff_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R) {w : Mom d} (hw : R ≤ ‖w‖) : cutoff R w = 0 := by
  simp [cutoff, cutoff_base_eq_zero hR hw]

theorem cutoffD_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin d) {w : Mom d} (hw : R ≤ ‖w‖) : cutoffD R i w = 0 := by
  simp [cutoffD, cutoff_base_eq_zero hR hw]

theorem hasLineDerivAt_cutoff {d : ℕ} (R : ℝ) (i : Fin d) (w : Mom d) :
    HasLineDerivAt ℝ (cutoff R) (cutoffD R i w) w (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt
  have hn : ∀ s : ℝ, ‖w + s • (EuclideanSpace.single i (1 : ℝ) : Mom d)‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * w i + s ^ 2 := by
    intro s
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
    simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => 1 - (‖w‖ ^ 2 + 2 * s * w i + s ^ 2) / R ^ 2) (-(2 * w i) / R ^ 2) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 + 2 * s * w i + s ^ 2) (2 * w i) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (w i)).const_add (‖w‖ ^ 2)
      have h4 := h3.add (hasDerivAt_pow 2 (0 : ℝ))
      convert! h4 using 1
      simp
    convert! (h2.div_const (R ^ 2)).const_sub 1 using 1
    ring
  have h5 := (hasDerivAt_max_sq (1 - (‖w‖ ^ 2 + 2 * 0 * w i + 0 ^ 2) / R ^ 2)).comp (0 : ℝ) h1
  convert! h5 using 1
  · funext s
    simp only [cutoff, hn, Function.comp]
  · simp only [cutoffD, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring

theorem abs_cutoffD_mul_le {d : ℕ} {R : ℝ} (hR : 1 ≤ R) (i : Fin d) (w : Mom d) : |cutoffD R i w| * (1 + ‖w‖) ≤ 8 := by
  have hR0 : 0 < R := by linarith
  rcases le_total R ‖w‖ with h | h
  · simp [cutoffD_eq_zero hR0 i h]
  · have hwi : |w i| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w i
    have hm0 : 0 ≤ max 0 (1 - ‖w‖ ^ 2 / R ^ 2) := le_max_left _ _
    have hm1 := cutoff_base_le_one R w
    unfold cutoffD
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg (sq_nonneg R), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h6 : max 0 (1 - ‖w‖ ^ 2 / R ^ 2) * |w i| ≤ 1 * R := mul_le_mul hm1 (hwi.trans h) (abs_nonneg _) zero_le_one
    have h7 : max 0 (1 - ‖w‖ ^ 2 / R ^ 2) * |w i| * (1 + ‖w‖) ≤ 1 * R * (2 * R) :=
      mul_le_mul h6 (by linarith) (by positivity) (by positivity)
    nlinarith

theorem tendsto_cutoff {d : ℕ} (w : Mom d) : Tendsto (fun n : ℕ => cutoff ((n : ℝ) + 1) w) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => ‖w‖ ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := h1.const_div_atTop _
  have h3 : Tendsto (fun n : ℕ => (max 0 (1 - ‖w‖ ^ 2 / ((n : ℝ) + 1) ^ 2)) ^ 2) atTop (𝓝 ((max 0 (1 - 0)) ^ 2)) :=
    (tendsto_const_nhds.max (tendsto_const_nhds.sub h2)).pow 2
  simpa [cutoff] using h3

theorem tendsto_cutoffD {d : ℕ} (i : Fin d) (w : Mom d) : Tendsto (fun n : ℕ => cutoffD ((n : ℝ) + 1) i w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (a := fun n : ℕ => 4 * |w i| / ((n : ℝ) + 1) ^ 2) (fun n => ?_) (h1.const_div_atTop _)
  have hm0 : 0 ≤ max 0 (1 - ‖w‖ ^ 2 / ((n : ℝ) + 1) ^ 2) := le_max_left _ _
  have hm1 := cutoff_base_le_one ((n : ℝ) + 1) w
  unfold cutoffD
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  gcongr
  linarith

/-! ### Integrability of continuous functions with bounded momenta -/

theorem rectPhase_eq (d : ℕ) (L₁ L₂ : ℝ) :
    rectPhase d L₁ L₂ = (ENNReal.ofReal L₁⁻¹ * ENNReal.ofReal L₂⁻¹) • volume.restrict ((Ioc 0 L₁ ×ˢ Ioc 0 L₂) ×ˢ (univ : Set (Mom d))) := by
  rw [rectPhase, rectMeasure, boxMeasure, boxMeasure, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_smul_left,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure (Mom d))), Measure.prod_restrict, ← Measure.volume_eq_prod]

instance (d : ℕ) (L₁ L₂ : ℝ) : SFinite (rectPhase d L₁ L₂) := by
  rw [rectPhase_eq]
  infer_instance

/-- A continuous function on phase space that is zero for large momenta is integrable. -/
theorem integrable_rectPhase {d : ℕ} (L₁ L₂ : ℝ) {R : ℝ} {g : (ℝ × ℝ) × Mom d → ℝ} (hg : Continuous g)
    (h0 : ∀ x w, R ≤ ‖w‖ → g (x, w) = 0) : Integrable g (rectPhase d L₁ L₂) := by
  rw [rectPhase_eq]
  refine Integrable.smul_measure ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK : IsCompact ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Metric.closedBall (0 : Mom d) R) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  refine IntegrableOn.of_forall_sdiff_eq_zero (hg.continuousOn.integrableOn_compact hK)
    ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ) ?_
  rintro ⟨⟨x₁, x₂⟩, w⟩ ⟨⟨⟨hx₁, hx₂⟩, -⟩, hy⟩
  refine h0 _ _ ?_
  by_contra hlt
  exact hy ⟨⟨Ioc_subset_Icc_self hx₁, Ioc_subset_Icc_self hx₂⟩, by simpa using (not_le.1 hlt).le⟩

/-- The same statement with the time interval as a further factor. -/
theorem integrable_time_rectPhase {d : ℕ} (L₁ L₂ t₀ t₁ : ℝ) {R : ℝ} {g : ℝ → (ℝ × ℝ) × Mom d → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ univ)) (h0 : ∀ t x w, R ≤ ‖w‖ → g t (x, w) = 0) :
    Integrable (Function.uncurry g) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)) := by
  rw [rectPhase_eq, Measure.prod_smul_right, Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine Integrable.smul_measure ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK : IsCompact (Icc t₀ t₁ ×ˢ ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Metric.closedBall (0 : Mom d) R)) :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
  refine IntegrableOn.of_forall_sdiff_eq_zero
    ((hg.mono (prod_mono_right (subset_univ _))).integrableOn_compact hK)
    (measurableSet_Icc.prod ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ)) ?_
  rintro ⟨t, ⟨x₁, x₂⟩, w⟩ ⟨⟨ht, ⟨hx₁, hx₂⟩, -⟩, hy⟩
  refine h0 _ _ _ ?_
  by_contra hlt
  exact hy ⟨ht, ⟨Ioc_subset_Icc_self hx₁, Ioc_subset_Icc_self hx₂⟩, by simpa using (not_le.1 hlt).le⟩

/-! ### Integrals of derivatives are zero -/

/-- The integral of the derivative of a periodic function over one period is zero. -/
theorem integral_box_deriv_eq_zero {L : ℝ} (hL : 0 < L) {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
    (hper : g L = g 0) : ∫ x, g' x ∂boxMeasure L = 0 := by
  rw [boxMeasure, integral_smul_measure, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x) (hg'.intervalIntegrable _ _), hper, sub_self, smul_zero]

theorem integral_deriv1_eq_zero {d : ℕ} {L₁ L₂ R : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {G G' : (ℝ × ℝ) × Mom d → ℝ} (hG' : Continuous G')
    (h0 : ∀ x w, R ≤ ‖w‖ → G' (x, w) = 0) (hd : ∀ x₁ x₂ w, HasDerivAt (fun r => G ((r, x₂), w)) (G' ((x₁, x₂), w)) x₁)
    (hper : ∀ x₂ w, G ((L₁, x₂), w) = G ((0, x₂), w)) : ∫ y, G' y ∂rectPhase d L₁ L₂ = 0 := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have := rectMeasure_isProbability h₁ h₂
  have hi : Integrable G' ((rectMeasure L₁ L₂).prod volume) := integrable_rectPhase L₁ L₂ hG' h0
  rw [rectPhase, integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae] with w hw
  unfold rectMeasure at hw ⊢
  rw [integral_prod_symm _ hw]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x₂ => ?_)
  exact integral_box_deriv_eq_zero h₁ (fun x₁ => hd x₁ x₂ w) (by fun_prop) (hper x₂ w)

theorem integral_deriv2_eq_zero {d : ℕ} {L₁ L₂ R : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {G G' : (ℝ × ℝ) × Mom d → ℝ} (hG' : Continuous G')
    (h0 : ∀ x w, R ≤ ‖w‖ → G' (x, w) = 0) (hd : ∀ x₁ x₂ w, HasDerivAt (fun r => G ((x₁, r), w)) (G' ((x₁, x₂), w)) x₂)
    (hper : ∀ x₁ w, G ((x₁, L₂), w) = G ((x₁, 0), w)) : ∫ y, G' y ∂rectPhase d L₁ L₂ = 0 := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have := rectMeasure_isProbability h₁ h₂
  have hi : Integrable G' ((rectMeasure L₁ L₂).prod volume) := integrable_rectPhase L₁ L₂ hG' h0
  rw [rectPhase, integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae] with w hw
  unfold rectMeasure at hw ⊢
  rw [integral_prod _ hw]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x₁ => ?_)
  exact integral_box_deriv_eq_zero h₂ (fun x₂ => hd x₁ x₂ w) (by fun_prop) (hper x₁ w)

theorem integrable_of_zero_outside {d : ℕ} {R : ℝ} {g : Mom d → ℝ} (hg : Continuous g) (h0 : ∀ w, R ≤ ‖w‖ → g w = 0) : Integrable g := by
  refine hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Mom d) R) fun w hw => h0 w ?_)
  simpa using (not_le.1 (fun h => hw (by simpa using h))).le

theorem integral_derivW_eq_zero {d : ℕ} {L₁ L₂ R : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (i : Fin d) {G G' : (ℝ × ℝ) × Mom d → ℝ}
    (hG : Continuous G) (hG' : Continuous G') (h0 : ∀ x w, R ≤ ‖w‖ → G (x, w) = 0) (h0' : ∀ x w, R ≤ ‖w‖ → G' (x, w) = 0)
    (hd : ∀ x w, HasLineDerivAt ℝ (fun w' => G (x, w')) (G' (x, w)) w (EuclideanSpace.single i 1)) :
    ∫ y, G' y ∂rectPhase d L₁ L₂ = 0 := by
  have := rectMeasure_isProbability h₁ h₂
  have hi : Integrable G' ((rectMeasure L₁ L₂).prod volume) := integrable_rectPhase L₁ L₂ hG' h0'
  rw [rectPhase, integral_prod _ hi]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have hx : Integrable fun w => G (x, w) := integrable_of_zero_outside (by fun_prop) (h0 x)
  have hx' : Integrable fun w => G' (x, w) := integrable_of_zero_outside (by fun_prop) (h0' x)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Mom d)))
    (f := fun w => G (x, w)) (f' := fun w => G' (x, w)) (g := fun _ => (1 : ℝ)) (g' := fun _ => (0 : ℝ))
    (v := EuclideanSpace.single i 1) (B := ContinuousLinearMap.mul ℝ ℝ) (by simpa using hx') (by simp) (by simpa using hx)
    (fun w _ => hd x w) (fun w _ => hasDerivAt_const _ _)
  simpa using h.symm

/-! ### The identity with a cutoff -/

theorem slice_continuous {d : ℕ} {t₀ t₁ t : ℝ} {g : ℝ → (ℝ × ℝ) × Mom d → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ univ)) (ht : t ∈ Icc t₀ t₁) : Continuous (g t) :=
  hg.comp_continuous (f := fun y => (t, y)) (by fun_prop) fun y => ⟨ht, mem_univ y⟩

section Cutoff

variable {d : ℕ} {L₁ L₂ t₀ t₁ : ℝ} (D : TransportData d L₁ L₂ t₀ t₁)

/-- The source term after multiplication with the cutoff and integration by parts. -/
noncomputable def TransportData.flux (R t : ℝ) (y : (ℝ × ℝ) × Mom d) : ℝ :=
  cutoff R y.2 * D.S t y + D.U t y * ∑ i, D.F i t y * cutoffD R i y.2

theorem TransportData.integral_x1 (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc t₀ t₁) :
    ∫ y, cutoff R y.2 * (D.Da1 t y * D.U t y + D.a1 t y * D.U1 t y) ∂rectPhase d L₁ L₂ = 0 := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have c1 := slice_continuous D.cont_U ht
  have c2 := slice_continuous D.cont_U1 ht
  have c3 := slice_continuous D.cont_a1 ht
  have c4 := slice_continuous D.cont_Da1 ht
  refine integral_deriv1_eq_zero (R := R) h₁ h₂ (G := fun y => cutoff R y.2 * (D.a1 t y * D.U t y)) (by fun_prop)
    (fun x w hw => by simp [cutoff_eq_zero hR hw])
    (fun x₁ x₂ w => ((D.deriv_a1 t ht x₁ x₂ w).fun_mul (D.deriv_1 t ht x₁ x₂ w)).const_mul (cutoff R w)) (fun x₂ w => ?_)
  have hU := D.per_U1 t ht 0 x₂ w
  have ha := D.per_a1 t ht 0 x₂ w
  rw [zero_add] at hU ha
  simp only [hU, ha]

theorem TransportData.integral_x2 (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc t₀ t₁) :
    ∫ y, cutoff R y.2 * (D.Da2 t y * D.U t y + D.a2 t y * D.U2 t y) ∂rectPhase d L₁ L₂ = 0 := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have c1 := slice_continuous D.cont_U ht
  have c2 := slice_continuous D.cont_U2 ht
  have c3 := slice_continuous D.cont_a2 ht
  have c4 := slice_continuous D.cont_Da2 ht
  refine integral_deriv2_eq_zero (R := R) h₁ h₂ (G := fun y => cutoff R y.2 * (D.a2 t y * D.U t y)) (by fun_prop)
    (fun x w hw => by simp [cutoff_eq_zero hR hw])
    (fun x₁ x₂ w => ((D.deriv_a2 t ht x₁ x₂ w).fun_mul (D.deriv_2 t ht x₁ x₂ w)).const_mul (cutoff R w)) (fun x₁ w => ?_)
  have hU := D.per_U2 t ht x₁ 0 w
  have ha := D.per_a2 t ht x₁ 0 w
  rw [zero_add] at hU ha
  simp only [hU, ha]

theorem TransportData.integral_w (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc t₀ t₁) (i : Fin d) :
    ∫ y, (cutoffD R i y.2 * (D.F i t y * D.U t y) + cutoff R y.2 * (D.DF i t y * D.U t y + D.F i t y * D.Uw i t y)) ∂rectPhase d L₁ L₂ = 0 := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have cχ' : Continuous (cutoffD R i : Mom d → ℝ) := continuous_cutoffD R i
  have c1 := slice_continuous D.cont_U ht
  have c2 := slice_continuous (D.cont_Uw i) ht
  have c3 := slice_continuous (D.cont_F i) ht
  have c4 := slice_continuous (D.cont_DF i) ht
  refine integral_derivW_eq_zero (R := R) h₁ h₂ i (G := fun y => cutoff R y.2 * (D.F i t y * D.U t y)) (by fun_prop) (by fun_prop)
    (fun x w hw => by simp [cutoff_eq_zero hR hw]) (fun x w hw => by simp [cutoff_eq_zero hR hw, cutoffD_eq_zero hR i hw])
    (fun x w => ?_)
  have h := HasDerivAt.fun_mul (hasLineDerivAt_cutoff R i w) (HasDerivAt.fun_mul (D.deriv_F i t ht x w) (D.deriv_w i t ht x w))
  simp only [zero_smul, add_zero] at h
  exact h

/-- For a fixed time, all terms with derivatives of `U` in space and momentum drop out. -/
theorem TransportData.integral_cutoff_Ut (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc t₀ t₁) :
    ∫ y, cutoff R y.2 * D.Ut t y ∂rectPhase d L₁ L₂ = ∫ y, D.flux R t y ∂rectPhase d L₁ L₂ := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have cχ' : ∀ i, Continuous (cutoffD R i : Mom d → ℝ) := continuous_cutoffD R
  have cU := slice_continuous D.cont_U ht
  have cUt := slice_continuous D.cont_Ut ht
  have cU1 := slice_continuous D.cont_U1 ht
  have cU2 := slice_continuous D.cont_U2 ht
  have ca1 := slice_continuous D.cont_a1 ht
  have ca2 := slice_continuous D.cont_a2 ht
  have cDa1 := slice_continuous D.cont_Da1 ht
  have cDa2 := slice_continuous D.cont_Da2 ht
  have cUw := fun i => slice_continuous (D.cont_Uw i) ht
  have cF := fun i => slice_continuous (D.cont_F i) ht
  have cDF := fun i => slice_continuous (D.cont_DF i) ht
  have j0 : Integrable (fun y => cutoff R y.2 * D.Ut t y) (rectPhase d L₁ L₂) :=
    integrable_rectPhase L₁ L₂ (R := R) (by fun_prop) fun x w hw => by simp [cutoff_eq_zero hR hw]
  have j1 : Integrable (fun y => cutoff R y.2 * (D.Da1 t y * D.U t y + D.a1 t y * D.U1 t y)) (rectPhase d L₁ L₂) :=
    integrable_rectPhase L₁ L₂ (R := R) (by fun_prop) fun x w hw => by simp [cutoff_eq_zero hR hw]
  have j2 : Integrable (fun y => cutoff R y.2 * (D.Da2 t y * D.U t y + D.a2 t y * D.U2 t y)) (rectPhase d L₁ L₂) :=
    integrable_rectPhase L₁ L₂ (R := R) (by fun_prop) fun x w hw => by simp [cutoff_eq_zero hR hw]
  have j3 : ∀ i, Integrable (fun y => cutoffD R i y.2 * (D.F i t y * D.U t y)
      + cutoff R y.2 * (D.DF i t y * D.U t y + D.F i t y * D.Uw i t y)) (rectPhase d L₁ L₂) := fun i => by
    have a1 := cχ' i
    have a2 := cF i
    have a3 := cDF i
    have a4 := cUw i
    exact integrable_rectPhase L₁ L₂ (R := R) (by fun_prop) fun x w hw => by simp [cutoff_eq_zero hR hw, cutoffD_eq_zero hR i hw]
  have hpt : ∀ y, D.flux R t y = cutoff R y.2 * D.Ut t y + cutoff R y.2 * (D.Da1 t y * D.U t y + D.a1 t y * D.U1 t y)
      + cutoff R y.2 * (D.Da2 t y * D.U t y + D.a2 t y * D.U2 t y)
      + ∑ i, (cutoffD R i y.2 * (D.F i t y * D.U t y) + cutoff R y.2 * (D.DF i t y * D.U t y + D.F i t y * D.Uw i t y)) := by
    intro y
    have hs : ∑ i, (cutoffD R i y.2 * (D.F i t y * D.U t y) + cutoff R y.2 * (D.DF i t y * D.U t y + D.F i t y * D.Uw i t y))
        = D.U t y * ∑ i, D.F i t y * cutoffD R i y.2
          + cutoff R y.2 * (D.U t y * ∑ i, D.DF i t y + ∑ i, D.F i t y * D.Uw i t y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, TransportData.flux]
    linear_combination -cutoff R y.2 * D.equation t ht y - cutoff R y.2 * D.U t y * D.div_free t ht y
  simp only [hpt]
  have j01 : Integrable (fun y => cutoff R y.2 * D.Ut t y + cutoff R y.2 * (D.Da1 t y * D.U t y + D.a1 t y * D.U1 t y))
      (rectPhase d L₁ L₂) := j0.add j1
  have j012 : Integrable (fun y => cutoff R y.2 * D.Ut t y + cutoff R y.2 * (D.Da1 t y * D.U t y + D.a1 t y * D.U1 t y)
      + cutoff R y.2 * (D.Da2 t y * D.U t y + D.a2 t y * D.U2 t y)) (rectPhase d L₁ L₂) := j01.add j2
  rw [integral_add j012 (integrable_finsetSum _ fun i _ => j3 i), integral_add j01 j2, integral_add j0 j1,
    integral_finsetSum _ fun i _ => j3 i, D.integral_x1 h₁ h₂ hR ht, D.integral_x2 h₁ h₂ hR ht,
    Finset.sum_eq_zero fun i _ => D.integral_w h₁ h₂ hR ht i]
  ring

/-- The change of the cut-off integral of `U` in time. -/
theorem TransportData.integral_cutoff_sub (ht : t₀ ≤ t₁) {R : ℝ} (hR : 0 < R) :
    ∫ y, cutoff R y.2 * (D.U t₁ y - D.U t₀ y) ∂rectPhase d L₁ L₂
      = ∫ t in Icc t₀ t₁, ∫ y, cutoff R y.2 * D.Ut t y ∂rectPhase d L₁ L₂ := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have hi : Integrable (Function.uncurry fun t y => cutoff R y.2 * D.Ut t y)
      ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)) :=
    integrable_time_rectPhase L₁ L₂ t₀ t₁ (R := R)
      ((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) × Mom d => cutoff R z.2.2).continuousOn.mul D.cont_Ut)
      fun t x w hw => by simp [cutoff_eq_zero hR hw]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ {g : ℝ → (ℝ × ℝ) × Mom d → ℝ}, ContinuousOn (Function.uncurry g) (Icc t₀ t₁ ×ˢ univ) →
      ContinuousOn (fun s => g s y) (Icc t₀ t₁) := fun hg =>
    hg.comp (f := fun s => (s, y)) (by fun_prop) fun s hs => ⟨hs, mem_univ y⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hslice D.cont_U) (fun s hs => D.deriv_t s hs y)
    ((hslice D.cont_Ut).intervalIntegrable_of_Icc ht)
  simp only
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, hftc]

theorem TransportData.integrable_flux {R : ℝ} (hR : 0 < R) :
    Integrable (Function.uncurry (D.flux R)) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)) := by
  have cχ : Continuous (cutoff R : Mom d → ℝ) := continuous_cutoff R
  have cχ' : ∀ i, Continuous (cutoffD R i : Mom d → ℝ) := continuous_cutoffD R
  refine integrable_time_rectPhase L₁ L₂ t₀ t₁ (R := R) ?_ fun t x w hw => by
    simp [TransportData.flux, cutoff_eq_zero hR hw, cutoffD_eq_zero hR _ hw]
  refine ContinuousOn.add
    ((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) × Mom d => cutoff R z.2.2).continuousOn.mul D.cont_S)
    (D.cont_U.mul (continuousOn_finsetSum _ fun i _ => (D.cont_F i).mul ?_))
  have := cχ' i
  exact (by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) × Mom d => cutoffD R i z.2.2).continuousOn

/-- The transport identity with a cutoff in momentum. -/
theorem TransportData.integral_cutoff (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁) {R : ℝ} (hR : 0 < R) :
    ∫ y, cutoff R y.2 * (D.U t₁ y - D.U t₀ y) ∂rectPhase d L₁ L₂
      = ∫ z, Function.uncurry (D.flux R) z ∂(volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂) := by
  rw [D.integral_cutoff_sub ht hR, integral_prod _ (D.integrable_flux hR)]
  exact setIntegral_congr_fun measurableSet_Icc fun t hm => D.integral_cutoff_Ut h₁ h₂ hR hm

/-- The error term of the cutoff is bounded by a multiple of `|U|`, uniformly in the cutoff radius. -/
theorem TransportData.abs_flux_le {R t : ℝ} (hR : 1 ≤ R) (ht : t ∈ Icc t₀ t₁) (y : (ℝ × ℝ) × Mom d) :
    |D.flux R t y| ≤ |D.S t y| + |D.U t y| * (d * (8 * |D.C|)) := by
  have hsum : |∑ i, D.F i t y * cutoffD R i y.2| ≤ d * (8 * |D.C|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (8 * |D.C|) fun i _ => ?_).trans (by simp)
    have hF : |D.F i t y| ≤ |D.C| * (1 + ‖y.2‖) :=
      (D.growth i t ht y.1 y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc |D.F i t y * cutoffD R i y.2| = |D.F i t y| * |cutoffD R i y.2| := abs_mul _ _
      _ ≤ |D.C| * (1 + ‖y.2‖) * |cutoffD R i y.2| := mul_le_mul_of_nonneg_right hF (abs_nonneg _)
      _ = |D.C| * (|cutoffD R i y.2| * (1 + ‖y.2‖)) := by ring
      _ ≤ |D.C| * 8 := mul_le_mul_of_nonneg_left (abs_cutoffD_mul_le hR i y.2) (abs_nonneg _)
      _ = 8 * |D.C| := mul_comm _ _
  unfold TransportData.flux
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_le_one R y.2)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

theorem TransportData.tendsto_flux (t : ℝ) (y : (ℝ × ℝ) × Mom d) :
    Tendsto (fun n : ℕ => D.flux ((n : ℝ) + 1) t y) atTop (𝓝 (D.S t y)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ i, D.F i t y * cutoffD ((n : ℝ) + 1) i y.2) atTop (𝓝 (∑ i : Fin d, D.F i t y * 0)) :=
    tendsto_finsetSum _ fun i _ => (tendsto_cutoffD i y.2).const_mul _
  simpa [TransportData.flux] using ((tendsto_cutoff y.2).mul_const (D.S t y)).add (h1.const_mul (D.U t y))

theorem TransportData.tendsto_integral_flux
    (hU : Integrable (Function.uncurry D.U) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)))
    (hS : Integrable (Function.uncurry D.S) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂))) :
    Tendsto (fun n : ℕ => ∫ z, Function.uncurry (D.flux ((n : ℝ) + 1)) z ∂(volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)) atTop
      (𝓝 (∫ z, Function.uncurry D.S z ∂(volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂))) := by
  have hmem : ∀ᵐ z ∂(volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂), z.1 ∈ Icc t₀ t₁ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine tendsto_integral_of_dominated_convergence
    (fun z => |Function.uncurry D.S z| + |Function.uncurry D.U z| * (d * (8 * |D.C|)))
    (fun n => (D.integrable_flux (by positivity)).aestronglyMeasurable) (hS.abs.add (hU.abs.mul_const _)) (fun n => ?_)
    (Eventually.of_forall fun z => D.tendsto_flux z.1 z.2)
  filter_upwards [hmem] with z hz
  exact D.abs_flux_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hz z.2

theorem TransportData.tendsto_integral_cutoff_sub (hU0 : Integrable (D.U t₀) (rectPhase d L₁ L₂))
    (hU1 : Integrable (D.U t₁) (rectPhase d L₁ L₂)) :
    Tendsto (fun n : ℕ => ∫ y, cutoff ((n : ℝ) + 1) y.2 * (D.U t₁ y - D.U t₀ y) ∂rectPhase d L₁ L₂) atTop
      (𝓝 (∫ y, (D.U t₁ y - D.U t₀ y) ∂rectPhase d L₁ L₂)) := by
  have hd : Integrable (fun y => D.U t₁ y - D.U t₀ y) (rectPhase d L₁ L₂) := hU1.sub hU0
  refine tendsto_integral_of_dominated_convergence (fun y => |D.U t₁ y - D.U t₀ y|) (fun n => ?_) hd.abs
    (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · exact ((continuous_cutoff _).comp continuous_snd).aestronglyMeasurable.mul hd.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_le_one _ y.2)
  · simpa using (tendsto_cutoff y.2).mul_const (D.U t₁ y - D.U t₀ y)

end Cutoff

/-- **Transport identity.** If `U` and `S` are integrable over the time interval and phase space, and `U` is integrable at both ends, then
the integral of `U` changes by the integral of the source `S`. Nothing is assumed about the size of derivatives of `U`. -/
theorem TransportData.integral_sub {d : ℕ} {L₁ L₂ t₀ t₁ : ℝ} (D : TransportData d L₁ L₂ t₀ t₁) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁)
    (hU : Integrable (Function.uncurry D.U) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)))
    (hS : Integrable (Function.uncurry D.S) ((volume.restrict (Icc t₀ t₁)).prod (rectPhase d L₁ L₂)))
    (hU0 : Integrable (D.U t₀) (rectPhase d L₁ L₂)) (hU1 : Integrable (D.U t₁) (rectPhase d L₁ L₂)) :
    ∫ y, D.U t₁ y ∂rectPhase d L₁ L₂ - ∫ y, D.U t₀ y ∂rectPhase d L₁ L₂
      = ∫ t in t₀..t₁, ∫ y, D.S t y ∂rectPhase d L₁ L₂ := by
  have hlim := D.tendsto_integral_flux hU hS
  simp only [← fun n : ℕ => D.integral_cutoff h₁ h₂ ht (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hlim
  rw [← MeasureTheory.integral_sub hU1 hU0, tendsto_nhds_unique (D.tendsto_integral_cutoff_sub hU0 hU1) hlim, integral_prod _ hS,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  rfl

end WeibelThreshold
