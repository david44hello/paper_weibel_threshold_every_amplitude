-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Bridge.lean - a classical solution of the Vlasov-Maxwell equations satisfies the list of properties used by the threshold theorems
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Conservation

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-! ### Fields at one time -/

theorem C1On.slice {I : Set ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (f t) := by
  rw [← contDiffOn_univ]
  exact ContDiffOn.comp (g := Function.uncurry f) (f := fun x : X => (t, x)) hf (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩

theorem C1On.cont {I : Set ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) :
    Continuous (f t) := (hf.slice ht).continuous

theorem integrable_boxMeasure {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (boxMeasure L) := by
  unfold boxMeasure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (hf.integrableOn_Icc (a := 0) (b := L)).mono_set Ioc_subset_Icc_self

theorem integrable_rectMeasure {L₁ L₂ : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Integrable f (rectMeasure L₁ L₂) := by
  have h : rectMeasure L₁ L₂ = (ENNReal.ofReal L₁⁻¹ * ENNReal.ofReal L₂⁻¹) • (volume.restrict (Ioc 0 L₁ ×ˢ Ioc 0 L₂) : Measure (ℝ × ℝ)) := by
    unfold rectMeasure boxMeasure
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [h]
  refine Integrable.smul_measure ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-! ### One space dimension -/

section One

variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
  {ε : Mom (n + 1) → ℝ → ℝ}

theorem IsSolution1.isState (hsol : IsSolution1 ε g L lam I Φ ρ) (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) {t : ℝ} (ht : t ∈ I) :
    IsState volume ε g L (Φ.A t) (ρ t) where
  measurable := hsol.measurable.comp (measurable_const.prodMk measurable_id)
  nonneg := hsol.nonneg t ht
  mass := hsol.mass.mono fun _ h => h t ht
  finite_energy := (energy_law_1 hε hL hsol ht).1
  finite_entropy := (entropy_law_1 hε hL hsol).1 t ht

theorem entropyIntegral_eq (hL : 0 < L) {ρ₀ : ℝ × ℝ × Mom (n + 1) → ℝ}
    (h : Integrable (fun z => ρ₀ z * Real.log (ρ₀ z)) (phaseMeasure volume g L)) :
    entropyIntegral volume g L ρ₀ = ∫ P, entropyAt volume (boxMeasure L) ρ₀ P ∂g := by
  have := boxMeasure_isProbability hL
  exact integral_prod _ h

theorem Fields1.magnetic_le (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    lam ^ 2 / 2 * mean L (fun x => dx Φ.A t x ^ 2) ≤ Φ.energy I L lam t := by
  have hz := hsol.smooth_Ez.cont ht
  have hy := hsol.smooth_By.cont ht
  have hx := hsol.smooth_Ex.cont ht
  have he := fun i => (hsol.smooth_Et i).cont ht
  have hb := fun i => (hsol.smooth_Bt i).cont ht
  unfold Fields1.energy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_boxMeasure hL, ← integral_boxMeasure hL]
  refine integral_mono (integrable_boxMeasure (hy.pow 2)) (integrable_boxMeasure ?_) fun x => ?_
  · exact (((hz.pow 2).add (hy.pow 2)).add (hx.pow 2)).add (continuous_finset_sum _ fun i _ => ((he i).pow 2).add ((hb i).pow 2))
  · have h1 : 0 ≤ ∑ i, (Φ.Et i t x ^ 2 + Φ.Bt i t x ^ 2) := Finset.sum_nonneg fun i _ => by positivity
    have h2 := sq_nonneg (dt I Φ.A t x)
    have h3 := sq_nonneg (Φ.Ex t x)
    simp only
    linarith

/-- **From the equations to the threshold theorems, one dimension.** -/
theorem IsSolution1.isEvolution (hsol : IsSolution1 ε g L lam I Φ ρ) (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) :
    IsEvolution volume ε g L lam I (Φ.energy I L lam) Φ.A (dx Φ.A) ρ where
  zero_mem := hsol.zero_mem
  state _ ht := hsol.isState hε hL ht
  periodic := hsol.periodic_A
  deriv _ ht x := ((hsol.smooth_A.slice ht).differentiable one_ne_zero x).hasDerivAt
  deriv_cont _ ht := hsol.smooth_By.cont ht
  field _ ht := Φ.magnetic_le hL hsol ht
  energy _ ht := (energy_law_1 hε hL hsol ht).2.le
  entropy _ ht := by
    rw [entropyIntegral_eq hL ((entropy_law_1 hε hL hsol).1 _ ht), entropyIntegral_eq hL hsol.finite_entropy]
    exact (integral_congr_ae ((entropy_law_1 hε hL hsol).2.mono fun _ h => (h _ ht).2)).le

end One

/-! ### Two space dimensions -/

section Two

variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
  {ε : Mom 2 → ℝ → ℝ}

theorem Fields2.magnetic_le (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    lam ^ 2 / 2 * ∫ x, (d1 Φ.A t x ^ 2 + d2 Φ.A t x ^ 2) ∂rectMeasure L₁ L₂ ≤ Φ.energy I L₁ L₂ lam t := by
  have hz := hsol.smooth_Ez.cont ht
  have h1 := hsol.smooth_A1.cont ht
  have h2 := hsol.smooth_A2.cont ht
  have e1 := hsol.smooth_E1.cont ht
  have e2 := hsol.smooth_E2.cont ht
  have hb := hsol.smooth_Bz.cont ht
  unfold Fields2.energy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (integrable_rectMeasure ((h1.pow 2).add (h2.pow 2))) (integrable_rectMeasure ?_) fun x => ?_
  · exact (((hz.pow 2).add ((h1.pow 2).add (h2.pow 2))).add ((e1.pow 2).add (e2.pow 2))).add (hb.pow 2)
  · have := sq_nonneg (dt I Φ.A t x)
    have := sq_nonneg (Φ.E1 t x)
    have := sq_nonneg (Φ.E2 t x)
    have := sq_nonneg (Φ.Bz t x)
    simp only
    linarith

theorem IsSolution2.isPotential (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    IsPotential L₁ L₂ (Φ.A t) (d1 Φ.A t) (d2 Φ.A t) where
  cont := hsol.smooth_A.cont ht
  cont_x := hsol.smooth_A1.cont ht
  cont_y := hsol.smooth_A2.cont ht
  deriv_x x y := by
    have h : DifferentiableAt ℝ (fun s : ℝ => Φ.A t (s, y)) x :=
      ((hsol.smooth_A.slice ht).differentiable one_ne_zero (x, y)).comp x (by fun_prop)
    exact h.hasDerivAt
  deriv_y x y := by
    have h : DifferentiableAt ℝ (fun s : ℝ => Φ.A t (x, s)) y :=
      ((hsol.smooth_A.slice ht).differentiable one_ne_zero (x, y)).comp y (by fun_prop)
    exact h.hasDerivAt
  per_x := (hsol.periodic_A t ht).1
  per_y := (hsol.periodic_A t ht).2

/-- **From the equations to the threshold theorems, two dimensions.** -/
theorem IsSolution2.isBoxEvolution (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) (hε : ε = energyNR ∨ ε = energyRel) (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    IsBoxEvolution volume ε g L₁ L₂ lam I (Φ.energy I L₁ L₂ lam) Φ.A (d1 Φ.A) (d2 Φ.A) ρ where
  zero_mem := hsol.zero_mem
  state t ht :=
    { measurable := hsol.measurable.comp (measurable_const.prodMk measurable_id)
      nonneg := hsol.nonneg t ht
      mass := hsol.mass.mono fun _ h => h t ht
      finite_energy := (energy_law_2 hε h₁ h₂ hsol ht).1
      finite_entropy := (entropy_law_2 hε h₁ h₂ hsol).1 t ht }
  potential _ ht := hsol.isPotential ht
  field _ ht := Φ.magnetic_le hsol ht
  energy _ ht := (energy_law_2 hε h₁ h₂ hsol ht).2.le
  entropy _ ht := (entropy_law_2 hε h₁ h₂ hsol).2.mono fun _ h => (h _ ht).2.le

end Two

end WeibelThreshold
