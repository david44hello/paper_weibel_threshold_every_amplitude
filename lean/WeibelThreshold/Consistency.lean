-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Consistency.lean - the assumptions of the threshold theorem can be met
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Instances

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

theorem integrable_gauss (d : ℕ) {c : ℝ} (hc : 0 < c) : Integrable (fun w : Mom d => Real.exp (-c * ‖w‖ ^ 2)) := by
  by_contra hcon
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Mom d) hc
  rw [integral_undef hcon] at h
  have : 0 < (π / c) ^ ((Module.finrank ℝ (Mom d) : ℝ) / 2) := by positivity
  exact this.ne h

theorem sq_mul_exp_le {c r : ℝ} (hc : 0 < c) : r ^ 2 * Real.exp (-c * r ^ 2) ≤ 2 / c * Real.exp (-(c / 2) * r ^ 2) := by
  have h1 : c / 2 * r ^ 2 ≤ Real.exp (c / 2 * r ^ 2) := by linarith [Real.add_one_le_exp (c / 2 * r ^ 2)]
  have h2 : Real.exp (-(c / 2) * r ^ 2) = Real.exp (c / 2 * r ^ 2) * Real.exp (-c * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : r ^ 2 ≤ 2 / c * Real.exp (c / 2 * r ^ 2) := by
    calc r ^ 2 = 2 / c * (c / 2 * r ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  calc r ^ 2 * Real.exp (-c * r ^ 2) ≤ 2 / c * Real.exp (c / 2 * r ^ 2) * Real.exp (-c * r ^ 2) := by gcongr
    _ = _ := by rw [h2, mul_assoc]

theorem integrable_sq_gauss (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : Mom d => ‖w‖ ^ 2 * Real.exp (-c * ‖w‖ ^ 2)) := by
  refine ((integrable_gauss d (half_pos hc)).const_mul (2 / c)).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_exp_le hc

theorem integrable_sq_gauss_real {c : ℝ} (hc : 0 < c) : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-c * y ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (2 / c)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_exp_le hc

/-- `φ(u) ψ(P - u)` is integrable if `φ` and `ψ` are. -/
theorem integrable_shear {ν : Measure ℝ} [SFinite ν] {φ ψ : ℝ → ℝ} (hφ : Integrable φ ν) (hψ : Integrable ψ)
    (hφm : Measurable φ) (hψm : Measurable ψ) :
    Integrable (fun z : ℝ × ℝ => φ z.1 * ψ (z.2 - z.1)) (ν.prod volume) := by
  have hm : Measurable fun z : ℝ × ℝ => φ z.1 * ψ (z.2 - z.1) :=
    (hφm.comp measurable_fst).mul (hψm.comp (measurable_snd.sub measurable_fst))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun u => (hψ.comp_sub_right u).const_mul (φ u), ?_⟩
  have h : ∀ u : ℝ, ∫ P, ‖φ u * ψ (P - u)‖ = ‖φ u‖ * ∫ y, ‖ψ y‖ := by
    intro u
    simp_rw [norm_mul]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖ψ y‖) u]
  simp_rw [h]
  exact hφ.norm.mul_const _

/-- The canonical momentum of nonrelativistic beams has a finite second moment. -/
theorem integrable_sq_beamMomentum_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) :
    Integrable (fun P : ℝ => P ^ 2) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) := by
  have hε := energyLaw_NR d hb
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity (volume : Measure (Mom d)) energyNR b z.1 z.2) :=
    (measurable_beamDensity hε).ennreal_ofReal
  have hsq : Measurable fun P : ℝ => P ^ 2 := by fun_prop
  rw [beamMomentum_eq_map hε, integrable_map_measure hsq.aestronglyMeasurable measurable_snd.aemeasurable, beamJoint,
    integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 := integrable_shear hν2 (integrable_exp_neg_mul_sq (half_pos hb)) (by fun_prop) (by fun_prop)
  have h2 := integrable_shear (integrable_const (1 : ℝ) (μ := ν)) (integrable_sq_gauss_real (half_pos hb))
    (by fun_prop) (by fun_prop)
  refine (((h1.const_mul 2).add (h2.const_mul 2)).const_mul √(b / (2 * π))).mono'
    ((hm.ennreal_toReal.smul (hsq.comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, smul_eq_mul, Pi.add_apply]
  rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _), beamDensity_NR d hb, Real.norm_of_nonneg (by positivity)]
  have hE := Real.exp_pos (-(b / 2) * (z.2 - z.1) ^ 2)
  have h3 : z.2 ^ 2 ≤ 2 * z.1 ^ 2 + 2 * (z.2 - z.1) ^ 2 := by nlinarith [sq_nonneg (z.2 - 2 * z.1)]
  calc √(b / (2 * π)) * Real.exp (-(b / 2) * (z.2 - z.1) ^ 2) * z.2 ^ 2
      = √(b / (2 * π)) * (Real.exp (-(b / 2) * (z.2 - z.1) ^ 2) * z.2 ^ 2) := by ring
    _ ≤ √(b / (2 * π)) * (Real.exp (-(b / 2) * (z.2 - z.1) ^ 2) * (2 * z.1 ^ 2 + 2 * (z.2 - z.1) ^ 2)) := by gcongr
    _ = _ := by ring

/-- The undisturbed state `exp (-b ε(w,P)) / Z(P)`. -/
noncomputable def referenceState (d : ℕ) (b : ℝ) (z : ℝ × ℝ × Mom d) : ℝ :=
  Real.exp (-b * energyNR z.2.2 z.1) / partitionFn (volume : Measure (Mom d)) energyNR b z.1

theorem referenceState_eq (d : ℕ) {b : ℝ} (hb : 0 < b) (z : ℝ × ℝ × Mom d) :
    referenceState d b z = Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / partitionFn (volume : Measure (Mom d)) energyNR b 0 := by
  have hZ := ((energyLaw_NR d hb).partitionFn_pos 0).ne'
  have hE := (Real.exp_pos (-(b / 2) * z.1 ^ 2)).ne'
  have h : Real.exp (-b * energyNR z.2.2 z.1) = Real.exp (-(b / 2) * z.1 ^ 2) * Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    unfold energyNR
    ring
  rw [referenceState, h, partitionFn_NR d b z.1]
  field_simp

theorem referenceState_isState (d : ℕ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) :
    IsState (volume : Measure (Mom d)) energyNR (beamMomentum (volume : Measure (Mom d)) energyNR b ν) L (fun _ => 0)
      (referenceState d b) := by
  have hε := energyLaw_NR d hb
  have hgp := beamMomentum_isProbability hε (Eventually.of_forall (beamFinite_NR d hb) : ∀ᵐ u ∂ν, _)
  have := boxMeasure_isProbability hL
  set g := beamMomentum (volume : Measure (Mom d)) energyNR b ν
  set Z0 := partitionFn (volume : Measure (Mom d)) energyNR b 0
  have hfun : referenceState d b = fun z => Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0 := funext (referenceState_eq d hb)
  have hZ0 : 0 < Z0 := hε.partitionFn_pos 0
  have hG := (integrable_gauss d (half_pos hb)).div_const Z0
  have hG2 := (integrable_sq_gauss d (half_pos hb)).div_const Z0
  have hP2 := integrable_sq_beamMomentum_NR d hb hν2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    fun_prop
  · intro z
    rw [hfun]
    positivity
  · refine Eventually.of_forall fun P => ?_
    have h := localEq_mass hε hb hL (A := fun _ => 0) measurable_const (M := 0) (fun x => by simp) P
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h
    simp [referenceState, localEq, meanPartitionFn]
  · have h1 : Integrable (fun z : ℝ × ℝ × Mom d => ‖z.2.2‖ ^ 2 * Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0)
        (phaseMeasure volume g L) := (hG2.comp_snd (boxMeasure L)).comp_snd g
    have h2 : Integrable (fun z : ℝ × ℝ × Mom d => z.1 ^ 2 * (Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0))
        (phaseMeasure volume g L) := hP2.mul_prod (hG.comp_snd (boxMeasure L))
    refine ((h1.add h2).div_const 2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, referenceState_eq d hb, energyNR, sub_zero]
    ring
  · have h1 : Integrable (fun z : ℝ × ℝ × Mom d => ‖z.2.2‖ ^ 2 * Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0)
        (phaseMeasure volume g L) := (hG2.comp_snd (boxMeasure L)).comp_snd g
    have h2 : Integrable (fun z : ℝ × ℝ × Mom d => Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0)
        (phaseMeasure volume g L) := (hG.comp_snd (boxMeasure L)).comp_snd g
    refine ((h1.const_mul (-(b / 2))).sub (h2.const_mul (Real.log Z0))).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, referenceState_eq d hb]
    rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
    ring

/-- The assumptions of the threshold theorem are not empty: the uniform plasma at rest satisfies `IsEvolution` for all times,
for every drift distribution with finite mean square. -/
theorem exists_evolution (d : ℕ) {b L : ℝ} (lam : ℝ) (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) :
    IsEvolution (volume : Measure (Mom d)) energyNR (beamMomentum (volume : Measure (Mom d)) energyNR b ν) L lam Set.univ
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => referenceState d b) where
  zero_mem := Set.mem_univ _
  state _ _ := referenceState_isState d hb hL hν2
  periodic _ _ _ := rfl
  deriv _ _ x := hasDerivAt_const x (0 : ℝ)
  deriv_cont _ _ := continuous_const
  field _ _ := by simp [mean]
  energy _ _ := le_rfl
  entropy _ _ := le_rfl

end WeibelThreshold
