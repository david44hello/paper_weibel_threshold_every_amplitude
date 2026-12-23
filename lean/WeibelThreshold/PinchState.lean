-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchState.lean - neutral states of two cold beams with the densities 1 + P f(x), and their budget
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.States
public import WeibelThreshold.Elementary
public import WeibelThreshold.Consistency
public import WeibelThreshold.EveryG

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.Pinch

/-! ### Integrals over two beams -/

section TwoBeams

variable {u₁ u₂ : ℝ} {X : Type*} [MeasurableSpace X] {κ : Measure X} [SFinite κ]

theorem twoColdBeams_prod (u₁ u₂ : ℝ) (κ : Measure X) [SFinite κ] :
    (twoColdBeams u₁ u₂).prod κ = ENNReal.ofReal (u₂ / (u₁ + u₂)) • κ.map (Prod.mk (-u₁)) + ENNReal.ofReal (u₁ / (u₁ + u₂)) • κ.map (Prod.mk u₂) := by
  unfold twoColdBeams
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod]

theorem integrable_twoColdBeams_prod {F : ℝ × X → ℝ} (h₁ : Integrable (fun y => F (-u₁, y)) κ) (h₂ : Integrable (fun y => F (u₂, y)) κ) :
    Integrable F ((twoColdBeams u₁ u₂).prod κ) := by
  rw [twoColdBeams_prod]
  exact (((measurableEmbedding_prodMk_left _).integrable_map_iff.2 h₁).smul_measure ENNReal.ofReal_ne_top).add_measure
    (((measurableEmbedding_prodMk_left _).integrable_map_iff.2 h₂).smul_measure ENNReal.ofReal_ne_top)

theorem integral_twoColdBeams_prod (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) {F : ℝ × X → ℝ} (h₁ : Integrable (fun y => F (-u₁, y)) κ)
    (h₂ : Integrable (fun y => F (u₂, y)) κ) :
    ∫ z, F z ∂(twoColdBeams u₁ u₂).prod κ = u₂ / (u₁ + u₂) * ∫ y, F (-u₁, y) ∂κ + u₁ / (u₁ + u₂) * ∫ y, F (u₂, y) ∂κ := by
  rw [twoColdBeams_prod, integral_add_measure (((measurableEmbedding_prodMk_left _).integrable_map_iff.2 h₁).smul_measure ENNReal.ofReal_ne_top)
      (((measurableEmbedding_prodMk_left _).integrable_map_iff.2 h₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, (measurableEmbedding_prodMk_left _).integral_map, (measurableEmbedding_prodMk_left _).integral_map,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

theorem ae_twoColdBeams {p : ℝ → Prop} (h₁ : p (-u₁)) (h₂ : p u₂) : ∀ᵐ P ∂twoColdBeams u₁ u₂, p P := by
  unfold twoColdBeams
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h₁) _, Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h₂) _⟩

end TwoBeams

/-! ### The Maxwellian in the momenta `w` -/

/-- Maxwellian of temperature `1/b`, normalized. -/
noncomputable def maxwellian (d : ℕ) (b : ℝ) (w : Mom d) : ℝ :=
  Real.exp (-(b / 2) * ‖w‖ ^ 2) / partitionFn (volume : Measure (Mom d)) energyNR b 0

section Maxwellian

variable {d : ℕ} {b : ℝ}

theorem partitionFn_NR_zero (d : ℕ) (b : ℝ) : partitionFn (volume : Measure (Mom d)) energyNR b 0 = ∫ w : Mom d, Real.exp (-(b / 2) * ‖w‖ ^ 2) := by
  unfold partitionFn
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [energyNR]
  congr 1
  ring

theorem partitionFn_NR_zero_pos (d : ℕ) (hb : 0 < b) : 0 < partitionFn (volume : Measure (Mom d)) energyNR b 0 :=
  (energyLaw_NR d hb).partitionFn_pos 0

theorem maxwellian_pos (hb : 0 < b) (w : Mom d) : 0 < maxwellian d b w := div_pos (Real.exp_pos _) (partitionFn_NR_zero_pos d hb)

theorem contDiff_maxwellian (d : ℕ) (b : ℝ) : ContDiff ℝ 1 (maxwellian d b) := by
  unfold maxwellian
  exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp).div_const _

theorem integrable_maxwellian (hb : 0 < b) : Integrable (maxwellian d b) := (integrable_gauss d (half_pos hb)).div_const _

theorem integral_maxwellian (hb : 0 < b) : ∫ w, maxwellian d b w = 1 := by
  unfold maxwellian
  rw [integral_div, ← partitionFn_NR_zero, div_self (partitionFn_NR_zero_pos d hb).ne']

theorem integrable_sq_maxwellian (hb : 0 < b) : Integrable (fun w => ‖w‖ ^ 2 * maxwellian d b w) := by
  refine ((integrable_sq_gauss d (half_pos hb)).div_const (partitionFn (volume : Measure (Mom d)) energyNR b 0)).congr (Eventually.of_forall fun w => ?_)
  simp only [maxwellian]
  ring

theorem log_maxwellian (hb : 0 < b) (w : Mom d) :
    Real.log (maxwellian d b w) = -(b / 2) * ‖w‖ ^ 2 - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
  rw [maxwellian, Real.log_div (Real.exp_pos _).ne' (partitionFn_NR_zero_pos d hb).ne', Real.log_exp]

theorem maxwellian_mul_log (hb : 0 < b) (w : Mom d) :
    maxwellian d b w * Real.log (maxwellian d b w)
      = -(b / 2) * (‖w‖ ^ 2 * maxwellian d b w) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) * maxwellian d b w := by
  rw [log_maxwellian hb]
  ring

theorem integrable_maxwellian_mul_log (hb : 0 < b) : Integrable (fun w => maxwellian d b w * Real.log (maxwellian d b w)) := by
  simp_rw [maxwellian_mul_log hb]
  exact ((integrable_sq_maxwellian hb).const_mul _).sub ((integrable_maxwellian hb).const_mul _)

theorem integral_maxwellian_mul_log (hb : 0 < b) :
    ∫ w, maxwellian d b w * Real.log (maxwellian d b w)
      = -(b / 2) * (∫ w, ‖w‖ ^ 2 * maxwellian d b w) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
  simp_rw [maxwellian_mul_log hb]
  rw [integral_sub ((integrable_sq_maxwellian hb).const_mul _) ((integrable_maxwellian hb).const_mul _), integral_const_mul, integral_const_mul,
    integral_maxwellian hb, mul_one]

end Maxwellian

/-! ### Means over the box -/

section Box

variable {L : ℝ}

theorem integrable_box {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) : Integrable f (boxMeasure L) :=
  (hf.integrableOn_Ioc (a := 0) (b := L)).smul_measure ENNReal.ofReal_ne_top

theorem integrable_box_prod {d : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (hL : 0 < L) {h : Mom d → ℝ} (hh : Integrable h) :
    Integrable (fun y : ℝ × Mom d => f y.1 * h y.2) ((boxMeasure L).prod volume) := by
  haveI := boxMeasure_isProbability hL
  exact (integrable_box hf L).mul_prod hh

theorem integral_box_prod {d : ℕ} (f : ℝ → ℝ) (hL : 0 < L) (h : Mom d → ℝ) :
    ∫ y : ℝ × Mom d, f y.1 * h y.2 ∂(boxMeasure L).prod volume = mean L f * ∫ w, h w := by
  haveI := boxMeasure_isProbability hL
  rw [integral_prod_mul, integral_boxMeasure hL]

end Box

/-! ### The state -/

/-- The state in which the electrons with canonical momentum `P` have the density `1 + P f(x)`, with a Maxwellian in `w`.
The absolute value matters only for values of `P` that do not occur. -/
noncomputable def pinchState (d : ℕ) (b : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ × Mom d) : ℝ := |1 + z.1 * f z.2.1| * maxwellian d b z.2.2

/-- The entropy density `(1 + y) log (1 + y)`. -/
noncomputable def ent (y : ℝ) : ℝ := (1 + y) * Real.log (1 + y)

@[fun_prop]
theorem continuous_ent : Continuous ent := by
  unfold ent
  exact Real.continuous_mul_log.comp (by fun_prop : Continuous fun y : ℝ => 1 + y)

section State

variable {d : ℕ} {b L u₁ u₂ P : ℝ} {f A : ℝ → ℝ}

theorem pinchState_eq (hP : ∀ x, 0 ≤ 1 + P * f x) (y : ℝ × Mom d) : pinchState d b f (P, y) = (1 + P * f y.1) * maxwellian d b y.2 := by
  simp only [pinchState, abs_of_nonneg (hP y.1)]

theorem mean_density (hL : 0 < L) (hf : Continuous f) (hf0 : mean L f = 0) (P : ℝ) : mean L (fun x => 1 + P * f x) = 1 := by
  rw [mean_add (by fun_prop) (by fun_prop), mean_const hL, mean_const_mul, hf0, mul_zero, add_zero]

theorem kinetic_integrand (w : Mom d) (p r m : ℝ) : energyNR w p * (r * m) = 1 / 2 * (r * (‖w‖ ^ 2 * m)) + 1 / 2 * ((p ^ 2 * r) * m) := by
  unfold energyNR
  ring

theorem entropy_integrand (y : ℝ) {m : ℝ} (hm : 0 < m) :
    (1 + y) * m * Real.log ((1 + y) * m) = ent y * m + (1 + y) * (m * Real.log m) := by
  unfold ent
  rcases eq_or_ne (1 + y) 0 with h | h
  · simp [h]
  · rw [Real.log_mul h hm.ne']
    ring

theorem integrable_kinetic (hb : 0 < b) (hL : 0 < L) (hf : Continuous f) (hA : Continuous A) (hP : ∀ x, 0 ≤ 1 + P * f x) :
    Integrable (fun y : ℝ × Mom d => energyNR y.2 (P - A y.1) * pinchState d b f (P, y)) ((boxMeasure L).prod volume) := by
  simp_rw [pinchState_eq hP, kinetic_integrand]
  exact ((integrable_box_prod (f := fun x => 1 + P * f x) (by fun_prop) hL (integrable_sq_maxwellian hb)).const_mul _).add
    ((integrable_box_prod (f := fun x => (P - A x) ^ 2 * (1 + P * f x)) (by fun_prop) hL (integrable_maxwellian hb)).const_mul _)

theorem integral_kinetic (hb : 0 < b) (hL : 0 < L) (hf : Continuous f) (hA : Continuous A) (hf0 : mean L f = 0) (hP : ∀ x, 0 ≤ 1 + P * f x) :
    ∫ y : ℝ × Mom d, energyNR y.2 (P - A y.1) * pinchState d b f (P, y) ∂(boxMeasure L).prod volume
      = 1 / 2 * (∫ w, ‖w‖ ^ 2 * maxwellian d b w) + 1 / 2 * mean L (fun x => (P - A x) ^ 2 * (1 + P * f x)) := by
  simp_rw [pinchState_eq hP, kinetic_integrand]
  rw [integral_add ((integrable_box_prod (f := fun x => 1 + P * f x) (by fun_prop) hL (integrable_sq_maxwellian hb)).const_mul _)
    ((integrable_box_prod (f := fun x => (P - A x) ^ 2 * (1 + P * f x)) (by fun_prop) hL (integrable_maxwellian hb)).const_mul _),
    integral_const_mul, integral_const_mul, integral_box_prod (fun x => 1 + P * f x) hL (fun w : Mom d => ‖w‖ ^ 2 * maxwellian d b w),
    integral_box_prod (fun x => (P - A x) ^ 2 * (1 + P * f x)) hL (maxwellian d b), mean_density hL hf hf0, integral_maxwellian hb, one_mul, mul_one]

theorem integrable_entropy (hb : 0 < b) (hL : 0 < L) (hf : Continuous f) (hP : ∀ x, 0 ≤ 1 + P * f x) :
    Integrable (fun y : ℝ × Mom d => pinchState d b f (P, y) * Real.log (pinchState d b f (P, y))) ((boxMeasure L).prod volume) := by
  simp_rw [pinchState_eq hP, entropy_integrand _ (maxwellian_pos hb _)]
  exact (integrable_box_prod (f := fun x => ent (P * f x)) (by fun_prop) hL (integrable_maxwellian hb)).add
    (integrable_box_prod (f := fun x => 1 + P * f x) (by fun_prop) hL (integrable_maxwellian_mul_log hb))

theorem integral_entropy (hb : 0 < b) (hL : 0 < L) (hf : Continuous f) (hf0 : mean L f = 0) (hP : ∀ x, 0 ≤ 1 + P * f x) :
    ∫ y : ℝ × Mom d, pinchState d b f (P, y) * Real.log (pinchState d b f (P, y)) ∂(boxMeasure L).prod volume
      = mean L (fun x => ent (P * f x)) - b / 2 * (∫ w, ‖w‖ ^ 2 * maxwellian d b w)
        - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
  simp_rw [pinchState_eq hP, entropy_integrand _ (maxwellian_pos hb _)]
  rw [integral_add (integrable_box_prod (f := fun x => ent (P * f x)) (by fun_prop) hL (integrable_maxwellian hb))
    (integrable_box_prod (f := fun x => 1 + P * f x) (by fun_prop) hL (integrable_maxwellian_mul_log hb)),
    integral_box_prod (fun x => ent (P * f x)) hL (maxwellian d b),
    integral_box_prod (fun x => 1 + P * f x) hL (fun w : Mom d => maxwellian d b w * Real.log (maxwellian d b w)),
    mean_density hL hf hf0, integral_maxwellian hb, integral_maxwellian_mul_log hb]
  ring

/-- `⟨(P - A)² (1 + P f)⟩ = P² - 2 P ⟨A⟩ - 2 P² ⟨f A⟩ + ⟨A²⟩ + P ⟨A² f⟩`. -/
theorem mean_kinetic (hL : 0 < L) (hf : Continuous f) (hA : Continuous A) (hf0 : mean L f = 0) (P : ℝ) :
    mean L (fun x => (P - A x) ^ 2 * (1 + P * f x))
      = P ^ 2 - 2 * P * mean L A - 2 * P ^ 2 * mean L (fun x => f x * A x) + mean L (fun x => A x ^ 2) + P * mean L (fun x => A x ^ 2 * f x) := by
  have h : (fun x => (P - A x) ^ 2 * (1 + P * f x))
      = fun x => (((P ^ 2 + P ^ 3 * f x) - 2 * P * A x) - 2 * P ^ 2 * (f x * A x) + A x ^ 2) + P * (A x ^ 2 * f x) := by
    funext x
    ring
  rw [h, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_sub (by fun_prop) (by fun_prop),
    mean_sub (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const hL]
  simp only [mean_const_mul, hf0]
  ring

/-- **The budget of the state `1 + P f(x)`.** -/
theorem budget_pinchState (d : ℕ) (hb : 0 < b) (hL : 0 < L) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hf : Continuous f) (hA : Continuous A) (hf0 : mean L f = 0)
    (h₁ : ∀ x, 0 ≤ 1 + -u₁ * f x) (h₂ : ∀ x, 0 ≤ 1 + u₂ * f x) (Em : ℝ) :
    b * budget (volume : Measure (Mom d)) energyNR b (twoColdBeams u₁ u₂) L Em A (pinchState d b f)
      = b * Em + b / 2 * mean L (fun x => A x ^ 2) - b * (u₁ * u₂) * mean L (fun x => f x * A x)
        + (u₂ / (u₁ + u₂) * mean L (fun x => ent (-u₁ * f x)) + u₁ / (u₁ + u₂) * mean L (fun x => ent (u₂ * f x))) := by
  haveI := boxMeasure_isProbability hL
  unfold budget kineticEnergy entropyIntegral phaseMeasure
  rw [integral_twoColdBeams_prod hu₁ hu₂ (F := fun z : ℝ × ℝ × Mom d => energyNR z.2.2 (z.1 - A z.2.1) * pinchState d b f z)
      (integrable_kinetic hb hL hf hA h₁) (integrable_kinetic hb hL hf hA h₂),
    integral_twoColdBeams_prod hu₁ hu₂ (F := fun z : ℝ × ℝ × Mom d => pinchState d b f z * Real.log (pinchState d b f z))
      (integrable_entropy hb hL hf h₁) (integrable_entropy hb hL hf h₂),
    integral_twoColdBeams hu₁ hu₂, integral_kinetic hb hL hf hA hf0 h₁, integral_kinetic hb hL hf hA hf0 h₂,
    integral_entropy hb hL hf hf0 h₁, integral_entropy hb hL hf hf0 h₂, mean_kinetic hL hf hA hf0, mean_kinetic hL hf hA hf0,
    partitionFn_NR d b (-u₁), partitionFn_NR d b u₂, Real.log_mul (Real.exp_pos _).ne' (partitionFn_NR_zero_pos d hb).ne',
    Real.log_mul (Real.exp_pos _).ne' (partitionFn_NR_zero_pos d hb).ne', Real.log_exp, Real.log_exp]
  field_simp
  ring

/-- **The state `1 + P f(x)` is a neutral state without electric field.** -/
theorem isNeutralState1_pinchState (d : ℕ) (hb : 0 < b) (hL : 0 < L) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hf : ContDiff ℝ 1 f) (hA : ContDiff ℝ 2 A)
    (hfL : Function.Periodic f L) (hAL : Function.Periodic A L) (hf0 : mean L f = 0)
    (h₁ : ∀ x, 0 ≤ 1 + -u₁ * f x) (h₂ : ∀ x, 0 ≤ 1 + u₂ * f x) :
    IsNeutralState1 (energyNR (d := d)) (twoColdBeams u₁ u₂) L A (pinchState d b f) := by
  haveI := boxMeasure_isProbability hL
  have hfc := hf.continuous
  have hAc := hA.continuous
  have hmass : ∀ P : ℝ, (∀ x, 0 ≤ 1 + P * f x) → ∫ y : ℝ × Mom d, pinchState d b f (P, y) ∂(boxMeasure L).prod volume = 1 := by
    intro P hP
    simp_rw [pinchState_eq hP]
    rw [integral_box_prod (fun x => 1 + P * f x) hL (maxwellian d b), mean_density hL hfc hf0, integral_maxwellian hb, one_mul]
  have hsmooth : ∀ P : ℝ, (∀ x, 0 ≤ 1 + P * f x) → ContDiff ℝ 1 fun y : ℝ × Mom d => pinchState d b f (P, y) := by
    intro P hP
    simp_rw [pinchState_eq hP]
    exact (contDiff_const.add (contDiff_const.mul (hf.comp contDiff_fst))).mul ((contDiff_maxwellian d b).comp contDiff_snd)
  have hfin : ∀ x P : ℝ, Integrable fun w : Mom d => (1 : ℝ) * pinchState d b f (P, x, w) := by
    intro x P
    simp only [one_mul, pinchState]
    exact (integrable_maxwellian hb).const_mul _
  refine ⟨hA, hAL, ⟨?_, ?_, ae_twoColdBeams (hmass _ h₁) (hmass _ h₂), ?_, ?_⟩, ae_twoColdBeams (hsmooth _ h₁) (hsmooth _ h₂),
    Eventually.of_forall fun P x w => ?_, fun x => ?_, fun x => ?_⟩
  · have hM : Continuous (maxwellian d b) := (contDiff_maxwellian d b).continuous
    unfold pinchState
    fun_prop
  · intro z
    exact mul_nonneg (abs_nonneg _) (maxwellian_pos hb _).le
  · exact integrable_twoColdBeams_prod (F := fun z : ℝ × ℝ × Mom d => energyNR z.2.2 (z.1 - A z.2.1) * pinchState d b f z)
      (integrable_kinetic hb hL hfc hAc h₁) (integrable_kinetic hb hL hfc hAc h₂)
  · exact integrable_twoColdBeams_prod (F := fun z : ℝ × ℝ × Mom d => pinchState d b f z * Real.log (pinchState d b f z))
      (integrable_entropy hb hL hfc h₁) (integrable_entropy hb hL hfc h₂)
  · simp only [pinchState, hfL x]
  · exact integrable_twoColdBeams_prod (F := fun q : ℝ × Mom d => (1 : ℝ) * pinchState d b f (q.1, x, q.2)) (hfin x _) (hfin x _)
  · have h : ∀ P : ℝ, (∀ x, 0 ≤ 1 + P * f x) → ∫ w : Mom d, (1 : ℝ) * pinchState d b f (P, x, w) = 1 + P * f x := by
      intro P hP
      simp_rw [one_mul, pinchState_eq hP]
      rw [integral_const_mul, integral_maxwellian hb, mul_one]
    unfold moment
    rw [integral_twoColdBeams_prod hu₁ hu₂ (F := fun q : ℝ × Mom d => (1 : ℝ) * pinchState d b f (q.1, x, q.2)) (hfin x _) (hfin x _),
      h _ h₁, h _ h₂]
    field_simp
    ring

end State

end WeibelThreshold.Pinch
