-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearChange.lean - the nonlinear estimate: the pairing changes by less than any given multiple of the amplitude
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearPairing

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L m : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

section Field

variable (V : LinearBack ε b g lam κ t₁) (hsol : IsSolution1 ε g L lam I Φ ρ)

theorem c1On_time {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') : C1On I fun t (_ : ℝ) => f t := by
  have h1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.2 ⟨fun t => (hf t).differentiableAt, by rw [show deriv f = f' from funext fun t => (hf t).deriv]; exact hc⟩
  exact (h1.comp contDiff_fst).contDiffOn

include hsol in
/-- The integrand of the field part is `C¹` in time and space. -/
theorem c1On_field (S : ℝ) : C1On I fun t x => (lam ^ 2 * V.ad t * dt I Φ.A t x + ((κ * lam) ^ 2 - S) * V.a t * Φ.A t x) * Real.cos (κ * x) := by
  have cad : Continuous V.ad := continuous_iff_continuousAt.2 fun t => (V.deriv_ad t).continuousAt
  have h1 : C1On I fun t (_ : ℝ) => lam ^ 2 * V.ad t := c1On_time (fun t => (V.deriv_ad t).const_mul (lam ^ 2)) (continuous_const.mul V.cont_add)
  have h2 : C1On I fun t (_ : ℝ) => ((κ * lam) ^ 2 - S) * V.a t := c1On_time (fun t => (V.deriv_a t).const_mul _) (continuous_const.mul cad)
  have h3 : C1On I fun (_ : ℝ) (x : ℝ) => Real.cos (κ * x) := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn
  exact ((h1.mul hsol.smooth_Ez).add (h2.mul hsol.smooth_A)).mul h3

include hsol in
theorem dt_field (S : ℝ) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt I (fun t x => (lam ^ 2 * V.ad t * dt I Φ.A t x + ((κ * lam) ^ 2 - S) * V.a t * Φ.A t x) * Real.cos (κ * x)) t x
      = (lam ^ 2 * (V.add t * dt I Φ.A t x + V.ad t * dt I (dt I Φ.A) t x) + ((κ * lam) ^ 2 - S) * (V.ad t * Φ.A t x + V.a t * dt I Φ.A t x)) * Real.cos (κ * x) := by
  have hu := interval_uniqueDiffOn hsol.interval hsol.nontrivial
  refine HasDerivWithinAt.derivWithin ?_ (hu t ht)
  have h1 := (((V.deriv_ad t).const_mul (lam ^ 2)).hasDerivWithinAt (s := I)).mul (hsol.smooth_Ez.hasDerivWithinAt_dt hu ht x)
  have h2 := (((V.deriv_a t).const_mul ((κ * lam) ^ 2 - S)).hasDerivWithinAt (s := I)).mul (hsol.smooth_A.hasDerivWithinAt_dt hu ht x)
  exact ((h1.add h2).mul_const (Real.cos (κ * x))).congr_deriv (by ring)

include hsol in
/-- The field part changes by the time integral of its rate. -/
theorem fieldF_change (S : ℝ) (ht₁ : t₁ ∈ I) : IntervalIntegrable (fieldR V S L I Φ) volume 0 t₁ ∧
    fieldF V S L I Φ t₁ - fieldF V S L I Φ 0 = ∫ t in (0 : ℝ)..t₁, fieldR V S L I Φ t := by
  have hfin : IsFiniteMeasure (boxMeasure L) := by
    unfold boxMeasure
    refine Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hc := c1On_field (κ := κ) V hsol S
  have h1 := integral_sub_eq_integral_dt isCompact_Icc (boxMeasure_restrict_Icc L) hsol.interval hsol.nontrivial hc hsol.zero_mem ht₁
  have h2 := integrable_slab isCompact_Icc (boxMeasure_restrict_Icc L) hsol.interval (hc.continuousOn_dt_slab hsol.interval hsol.nontrivial) hsol.zero_mem ht₁
  have hsub := hsol.interval.uIcc_subset hsol.zero_mem ht₁
  have h3 : ∀ t ∈ uIcc 0 t₁, ∫ x, dt I (fun t x => (lam ^ 2 * V.ad t * dt I Φ.A t x + ((κ * lam) ^ 2 - S) * V.a t * Φ.A t x) * Real.cos (κ * x)) t x ∂boxMeasure L
      = fieldR V S L I Φ t := fun t ht => integral_congr_ae (Eventually.of_forall fun x => dt_field V hsol S (hsub ht) x)
  constructor
  · rw [intervalIntegrable_iff]
    refine h2.integral_prod_left.congr ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => h3 t (uIoc_subset_uIcc ht))
  · exact h1.trans (intervalIntegral.integral_congr h3)

end Field

/-- The whole pairing. -/
noncomputable def pairN (V : LinearBack ε b g lam κ t₁) (S L R : ℝ) (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ) : ℝ :=
  fieldF V S L I Φ t + 1 / b * ∫ z, pairU V R Φ ρ t z ∂phaseMeasure volume g L

section Total

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam)
include hS hL hκ hlam

/-- The change of the pairing, with a bound for the rate that holds inside the time interval. -/
theorem pairN_change_le (hN : Near ε b g L lam I Φ ρ t₁ m) (ht₁ : 0 ≤ t₁) {R : ℝ} (hR : 0 < R) {Bd : ℝ}
    (hB : ∀ t ∈ Ioo 0 t₁, Integrable (pairS k V R Φ I ρ t) (phaseMeasure volume g L) → |fieldR V S L I Φ t + 1 / b * ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L| ≤ Bd) :
    |pairN V S L R I Φ ρ t₁ - pairN V S L R I Φ ρ 0| ≤ Bd * t₁ := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have hsf : SFinite (phaseMeasure (volume : Measure (Mom (n + 1))) g L) := by unfold phaseMeasure; infer_instance
  obtain ⟨i1, e1⟩ := fieldF_change V hN.sol S hN.mem
  have e2 := pairU_change hS V hL hκ hlam hN ht₁ hR
  have hF := integrable_source hS V hL hN hR
  have i2 : IntervalIntegrable (fun t => ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L) volume 0 t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁]
    exact hF.integral_prod_left
  have h1 : pairN V S L R I Φ ρ t₁ - pairN V S L R I Φ ρ 0 = ∫ t in (0 : ℝ)..t₁, (fieldR V S L I Φ t + 1 / b * ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L) := by
    rw [intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul, ← e1, ← e2, pairN, pairN]
    ring
  rw [h1]
  have hae : ∀ᵐ t, t ∈ uIoc 0 t₁ → ‖fieldR V S L I Φ t + 1 / b * ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L‖ ≤ Bd := by
    have h2 : ∀ᵐ t, t ∈ Icc 0 t₁ → Integrable (pairS k V R Φ I ρ t) (phaseMeasure volume g L) := (ae_restrict_iff' measurableSet_Icc).1 hF.prod_right_ae
    have h3 : ∀ᵐ t : ℝ, t ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [h2, h3] with t h4 h5 h6
    rw [uIoc_of_le ht₁] at h6
    exact hB t ⟨h6.1, lt_of_le_of_ne h6.2 h5⟩ (h4 ⟨h6.1.le, h6.2⟩)
  have h7 := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rwa [sub_zero, abs_of_nonneg ht₁] at h7

omit hS hL hκ hlam in
/-- The choice of the parameters: first `θ`, then the cutoff radius, then the amplitude. -/
theorem exists_small_rate {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hτ0 : ∀ R, 0 ≤ τ R) {C : ℝ → ℝ} {G ϵ : ℝ} (hb : 0 < b) (hG : 1 ≤ G) (hϵ : 0 < ϵ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ ∀ m, 0 < m → m ≤ m₀ → ∃ θ, 0 < θ ∧
      2 * (G * τ R * m) + G * ((θ / 2 * m ^ 2 + (4 * τ R + 2 * (1 + R ^ 2) * m ^ 2) / θ + b * m * τ R) + 9 * m ^ 2)
        + G * (θ / 2 * m ^ 2 + (4 * τ R + 2 * (1 + R ^ 2) * m ^ 2) / θ + b * m * τ R) + |C R| * m ^ 2 ≤ ϵ * m := by
  have hG0 : 0 < G := by linarith
  set ϑ := ϵ / (4 * G) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  set K := 2 * G + 8 * G / ϑ + 2 * G * b with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.1 hτ) (ϵ / (4 * K)) (by positivity)
  refine ⟨max R₁ 1, by positivity, fun R hR => ?_⟩
  have hτR : τ R ≤ ϵ / (4 * K) := by
    have h1 := hR₁ R ((le_max_left _ _).trans hR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hτ0 R)] at h1
    exact h1.le
  set Q := 4 * G * (1 + R ^ 2) / ϑ + 9 * G + |C R| with hQ
  have hQ0 : 0 < Q := by have := abs_nonneg (C R); positivity
  refine ⟨min 1 (ϵ / (4 * Q)), by positivity, min_le_left _ _, fun m hm hm0 => ⟨ϑ / m, by positivity, ?_⟩⟩
  have hm1 : m ≤ 1 := hm0.trans (min_le_left _ _)
  have hmQ : m * Q ≤ ϵ / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (hm0.trans (min_le_right _ _)) hQ0.le
    calc _ ≤ ϵ / (4 * Q) * Q := h1
      _ = _ := by field_simp
  have hτK : K * τ R ≤ ϵ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hτR hK0.le
    calc _ ≤ K * (ϵ / (4 * K)) := h1
      _ = _ := by field_simp
  have hGϑ : G * ϑ = ϵ / 4 := by rw [hϑ]; field_simp
  have e1 : ϑ / m / 2 * m ^ 2 + (4 * τ R + 2 * (1 + R ^ 2) * m ^ 2) / (ϑ / m) + b * m * τ R
      = m * (ϑ / 2 + 4 * τ R / ϑ + 2 * (1 + R ^ 2) * m ^ 2 / ϑ + b * τ R) := by
    field_simp
    ring
  rw [e1]
  have e2 : 2 * (G * τ R * m) + G * (m * (ϑ / 2 + 4 * τ R / ϑ + 2 * (1 + R ^ 2) * m ^ 2 / ϑ + b * τ R) + 9 * m ^ 2)
        + G * (m * (ϑ / 2 + 4 * τ R / ϑ + 2 * (1 + R ^ 2) * m ^ 2 / ϑ + b * τ R)) + |C R| * m ^ 2
      = m * (G * ϑ + K * τ R + (4 * G * (1 + R ^ 2) / ϑ * m ^ 2 + 9 * G * m + |C R| * m)) := by
    rw [hK]
    field_simp
    ring
  rw [e2, mul_comm ϵ m]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  have h3 : 4 * G * (1 + R ^ 2) / ϑ * m ^ 2 ≤ 4 * G * (1 + R ^ 2) / ϑ * m := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h4 : 4 * G * (1 + R ^ 2) / ϑ * m + 9 * G * m + |C R| * m = m * Q := by rw [hQ]; ring
  linarith

/-- **The change of the pairing is of smaller order than the amplitude.** -/
theorem exists_small_change (ht₁ : 0 < t₁) {ϵ : ℝ} (hϵ : 0 < ϵ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 ∧ ∀ m, 0 < m → m ≤ m₀ →
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), Near ε b g L lam I Φ ρ t₁ m → |pairN V S L R I Φ ρ t₁ - pairN V S L R I Φ ρ 0| ≤ ϵ * m := by
  have hκ0 := (box_wave hL hκ).1
  have hb := hS.b_pos
  obtain ⟨G, hG1, hG⟩ := exists_coeff_bound hκ0 hS V
  choose! C hC0 hC using fun (R : ℝ) (hR : 0 < R) => exists_remainder_integral (t₁ := t₁) hS V hL hκ0 hR
  obtain ⟨R₀, hR₀, H⟩ := exists_small_rate (τ := tail ε b g) (C := fun R => C R / b) (tendsto_tail hS.weight) tail_nonneg hb hG1 (div_pos hϵ ht₁)
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  have hR0 : 0 < R := hR₀.trans_le hR
  obtain ⟨m₀, hm₀, hm₁, H1⟩ := H R hR
  refine ⟨m₀, hm₀, hm₁, fun m hm hmm I Φ ρ hN => ?_⟩
  obtain ⟨θ, hθ, H2⟩ := H1 m hm hmm
  have h1 := pairN_change_le hS V hL hκ hlam hN ht₁.le hR0 (Bd := ϵ / t₁ * m) fun t ht iS => by
    obtain ⟨iL, h2⟩ := lin_rate_le hS V hL hκ hlam hN hG ht hm hR0 hθ
    have h3 := hC R hR0 I Φ ρ m (hmm.trans hm₁) hN t (Ioo_subset_Icc_self ht) iS iL
    have h4 : fieldR V S L I Φ t + 1 / b * ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L
        = (fieldR V S L I Φ t + 1 / b * ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L)
          + 1 / b * (∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L - ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L) := by ring
    have h5 : |1 / b * (∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L - ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L)| ≤ |C R / b| * m ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / b), abs_of_nonneg (div_nonneg (hC0 R hR0) hb.le)]
      calc _ ≤ 1 / b * (C R * m ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    rw [h4]
    refine (abs_add_le _ _).trans ((add_le_add h2 h5).trans ?_)
    simp only [tailBound]
    exact H2
  refine h1.trans_eq ?_
  field_simp

end Total

end WeibelThreshold.OptNL
