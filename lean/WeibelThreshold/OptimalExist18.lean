-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist18.lean - exponential moments of the canonical momentum, and exponential decay of the uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalStart
public import WeibelThreshold.Consistency

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.OptExist

/-- `exp (c|y|) exp (-(b/2) y²)` is integrable. -/
theorem integrable_exp_abs_gauss {b c : ℝ} (hb : 0 < b) : Integrable fun y : ℝ => Real.exp (c * |y|) * Real.exp (-(b / 2) * y ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 4)).const_mul (Real.exp (c ^ 2 / b))).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : c * |y| ≤ b / 4 * y ^ 2 + c ^ 2 / b := by
    rw [← sq_abs y]
    have h2 : b / 4 * |y| ^ 2 + c ^ 2 / b - c * |y| = (b / 2 * |y| - c) ^ 2 / b := by field_simp; ring
    have h3 : 0 ≤ (b / 2 * |y| - c) ^ 2 / b := by positivity
    linarith
  linarith

/-- Nonrelativistic beams: an exponential moment of the drifts gives one of the canonical momentum. -/
theorem integrable_exp_beams_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c)
    (hexp : Integrable (fun u => Real.exp (c * |u|)) ν) : Integrable (fun P : ℝ => Real.exp (c * |P|)) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) := by
  have hε := energyLaw_NR d hb
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity (volume : Measure (Mom d)) energyNR b z.1 z.2) := (measurable_beamDensity hε).ennreal_ofReal
  have hsq : Measurable fun P : ℝ => Real.exp (c * |P|) := by fun_prop
  rw [beamMomentum_eq_map hε, integrable_map_measure hsq.aestronglyMeasurable measurable_snd.aemeasurable, beamJoint,
    integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 := integrable_shear hexp (integrable_exp_abs_gauss (c := c) hb) (by fun_prop) (by fun_prop)
  refine (h1.const_mul √(b / (2 * π))).mono' ((hm.ennreal_toReal.smul (hsq.comp measurable_snd)).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _), beamDensity_NR d hb, Real.norm_of_nonneg (by positivity)]
  have h3 : Real.exp (c * |z.2|) ≤ Real.exp (c * |z.1|) * Real.exp (c * |z.2 - z.1|) := by
    rw [← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc.le)
    have := abs_add_le z.1 (z.2 - z.1)
    rwa [add_sub_cancel] at this
  calc √(b / (2 * π)) * Real.exp (-(b / 2) * (z.2 - z.1) ^ 2) * Real.exp (c * |z.2|)
      ≤ √(b / (2 * π)) * Real.exp (-(b / 2) * (z.2 - z.1) ^ 2) * (Real.exp (c * |z.1|) * Real.exp (c * |z.2 - z.1|)) := by gcongr
    _ = _ := by ring

/-- A lower bound of the normalization of relativistic beams, uniform in the drift. -/
theorem exists_beamNorm_lower (d : ℕ) {b : ℝ} (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ ∀ u, |u| < 1 → c ≤ beamNorm (volume : Measure (Mom d)) energyRel b u := by
  have hε := energyLaw_Rel d hb
  set Z := partitionFn (volume : Measure (Mom d)) energyRel b with hZ
  have hZpos : ∀ P, 0 < Z P := hε.partitionFn_pos
  refine ⟨2 * (Z 0 * Real.exp (-2 * b)), by have := hZpos 0; positivity, fun u hu1 => ?_⟩
  have hi := beamFinite_Rel d hb hu1
  have h1 : ∫ P in Icc (-1 : ℝ) 1, Z 0 * Real.exp (-2 * b) = 2 * (Z 0 * Real.exp (-2 * b)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    ring
  rw [← h1]
  refine (setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc fun P hP => ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun P => mul_nonneg (hZpos P).le (Real.exp_pos _).le))
  have hP1 : |P| ≤ 1 := abs_le.2 hP
  have h2 : |Real.log (Z P) - Real.log (Z 0)| ≤ b * 1 := hε.abs_log_partitionFn_sub_le hb fun w => by
    have h3 := abs_sqrt_sub_le (c := 1 + ‖w‖ ^ 2) (x := P) (y := 0) (by positivity)
    have h4 : energyRel w P - energyRel w 0 = √(1 + ‖w‖ ^ 2 + P ^ 2) - √(1 + ‖w‖ ^ 2 + 0 ^ 2) := by unfold energyRel; ring
    rw [h4]
    rw [sub_zero] at h3
    linarith
  have h5 : Z 0 * Real.exp (-b) ≤ Z P := by
    rw [← Real.exp_log (hZpos 0), ← Real.exp_log (hZpos P), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h2).1])
  have h6 : Real.exp (-b) ≤ Real.exp (b * u * P) := by
    refine Real.exp_le_exp.2 ?_
    have h7 : |b * u * P| ≤ b := by
      rw [abs_mul, abs_mul, abs_of_pos hb]
      have h8 : |u| * |P| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg P]
      nlinarith
    linarith [(abs_le.1 h7).1]
  calc Z 0 * Real.exp (-2 * b) = Z 0 * Real.exp (-b) * Real.exp (-b) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Z P * Real.exp (b * u * P) := mul_le_mul h5 h6 (Real.exp_pos _).le (hZpos P).le

/-- Relativistic beams with drifts away from the speed of light have an exponential moment of the canonical momentum. -/
theorem integrable_exp_beams_Rel (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) :
    Integrable (fun P : ℝ => Real.exp (b * δ / 2 * |P|)) (beamMomentum (volume : Measure (Mom d)) energyRel b ν) := by
  have hε := energyLaw_Rel d hb
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity (volume : Measure (Mom d)) energyRel b z.1 z.2) := (measurable_beamDensity hε).ennreal_ofReal
  have hδ1 : δ ≤ 1 := by
    obtain ⟨u, hu⟩ := hν.exists
    linarith [abs_nonneg u]
  set v := 1 - δ / 2 with hv
  have hv1 : |v| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hv2 : |-v| < 1 := by rwa [abs_neg]
  obtain ⟨c, hc0, hN⟩ := exists_beamNorm_lower d hb
  set Z := partitionFn (volume : Measure (Mom d)) energyRel b with hZ
  have hZpos : ∀ P, 0 < Z P := hε.partitionFn_pos
  have hdom : Integrable fun P => (Z P * Real.exp (b * v * P) + Z P * Real.exp (b * -v * P)) / c :=
    ((beamFinite_Rel d hb hv1).add (beamFinite_Rel d hb hv2)).div_const c
  have hpt : ∀ u, |u| ≤ 1 - δ → ∀ P, Real.exp (b * δ / 2 * |P|) * beamDensity (volume : Measure (Mom d)) energyRel b u P
      ≤ (Z P * Real.exp (b * v * P) + Z P * Real.exp (b * -v * P)) / c := fun u hu P => by
    have hP := abs_nonneg P
    have h3 : Real.exp (b * u * P) ≤ Real.exp (b * (1 - δ) * |P|) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : u * P ≤ (1 - δ) * |P| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu hP)
      nlinarith
    have h5 : Real.exp (b * v * |P|) ≤ Real.exp (b * v * P) + Real.exp (b * -v * P) := by
      rcases abs_cases P with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (b * -v * P)]
      · rw [show b * v * -P = b * -v * P by ring]; linarith [Real.exp_pos (b * v * P)]
    have h6 : Real.exp (b * δ / 2 * |P|) * Real.exp (b * u * P) ≤ Real.exp (b * v * P) + Real.exp (b * -v * P) := by
      calc _ ≤ Real.exp (b * δ / 2 * |P|) * Real.exp (b * (1 - δ) * |P|) := by gcongr
        _ = Real.exp (b * v * |P|) := by rw [← Real.exp_add]; congr 1; rw [hv]; ring
        _ ≤ _ := h5
    have h7 : Real.exp (b * δ / 2 * |P|) * beamDensity (volume : Measure (Mom d)) energyRel b u P
        = Z P * (Real.exp (b * δ / 2 * |P|) * Real.exp (b * u * P)) / beamNorm (volume : Measure (Mom d)) energyRel b u := by rw [beamDensity]; ring
    rw [h7]
    have h8 := hZpos P
    refine div_le_div₀ (by positivity) ?_ hc0 (hN u (by linarith))
    calc _ ≤ Z P * (Real.exp (b * v * P) + Real.exp (b * -v * P)) := by gcongr
      _ = _ := by ring
  have hj : Integrable (fun z : ℝ × ℝ => beamDensity (volume : Measure (Mom d)) energyRel b z.1 z.2 * Real.exp (b * δ / 2 * |z.2|)) (ν.prod volume) := by
    refine (hdom.comp_snd ν).mono' ((measurable_beamDensity hε).mul (by fun_prop)).aestronglyMeasurable ?_
    have h1 : ∀ᵐ z ∂ν.prod (volume : Measure ℝ), |z.1| ≤ 1 - δ := Measure.quasiMeasurePreserving_fst.ae hν
    filter_upwards [h1] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (beamDensity_nonneg hε _ _) (Real.exp_pos _).le), mul_comm]
    exact hpt z.1 hz z.2
  have habs : Measurable fun P : ℝ => Real.exp (b * δ / 2 * |P|) := by fun_prop
  rw [beamMomentum_eq_map hε]
  refine (integrable_map_measure (g := fun P : ℝ => Real.exp (b * δ / 2 * |P|)) habs.aestronglyMeasurable measurable_snd.aemeasurable).2 ?_
  rw [beamJoint, integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hj.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _)]

/-- Both cases together. -/
theorem exists_exp_moment (d : ℕ) {ε : Mom d → ℝ → ℝ} {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun u => Real.exp (c * |u|)) ν) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun P : ℝ => Real.exp (a * |P|)) (beamMomentum volume ε b ν) := by
  rcases hε with rfl | ⟨rfl, δ, hδ, hν⟩
  · exact ⟨c, hc, integrable_exp_beams_NR d hb hc hexp⟩
  · exact ⟨b * δ / 2, by positivity, integrable_exp_beams_Rel d hb hδ hν⟩

/-- **Decay of the uniform state** in `w`, at the price of an arbitrarily small exponential growth in `P`. -/
theorem exists_gibbs_decay (d : ℕ) {ε : Mom d → ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hε : ε = energyNR ∨ ε = energyRel) {s : ℝ} (hs : 0 < s) :
    ∃ K₁ β₁ : ℝ, 0 ≤ K₁ ∧ 0 < β₁ ∧ ∀ P w, gibbsAt volume ε b P w ≤ K₁ * Real.exp (s * |P|) * Real.exp (-β₁ * ‖w‖) := by
  rcases hε with rfl | rfl
  · have hZ := (energyLaw_NR d hb).partitionFn_pos 0
    refine ⟨(partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * Real.exp (1 / (2 * b)), 1, by positivity, one_pos, fun P w => ?_⟩
    have h1 : gibbsAt volume energyNR b P w = (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * Real.exp (-(b / 2) * ‖w‖ ^ 2) := uniformDensity_NR d b (P, w)
    have h2 : Real.exp (-(b / 2) * ‖w‖ ^ 2) ≤ Real.exp (1 / (2 * b)) * Real.exp (-1 * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : 1 / (2 * b) + -1 * ‖w‖ + b / 2 * ‖w‖ ^ 2 = (b * ‖w‖ - 1) ^ 2 / (2 * b) := by field_simp; ring
      have h4 : 0 ≤ (b * ‖w‖ - 1) ^ 2 / (2 * b) := by positivity
      linarith
    have h5 : 1 ≤ Real.exp (s * |P|) := Real.one_le_exp (by positivity)
    rw [h1]
    calc _ ≤ (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * (Real.exp (1 / (2 * b)) * Real.exp (-1 * ‖w‖)) * 1 := by rw [mul_one]; gcongr
      _ ≤ (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * (Real.exp (1 / (2 * b)) * Real.exp (-1 * ‖w‖)) * Real.exp (s * |P|) := by gcongr
      _ = _ := by ring
  · have hE := energyLaw_Rel d hb
    set τ := min (s / b) (1 / 2) with hτ
    have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
    have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
    have hτs : b * τ ≤ s := by
      calc b * τ ≤ b * (s / b) := by gcongr; exact min_le_left _ _
        _ = s := by field_simp
    have hβ0 : 0 < 1 - (1 - τ) ^ 2 := by nlinarith
    set β := √(1 - (1 - τ) ^ 2) with hβ
    have hβp : 0 < β := Real.sqrt_pos.2 hβ0
    have hαβ : (1 - τ) ^ 2 + β ^ 2 = 1 := by rw [hβ, Real.sq_sqrt hβ0.le]; ring
    have hi := integrable_exp_neg_norm (volume : Measure (Mom d)) hb
    set I := ∫ w : Mom d, Real.exp (-b * ‖w‖) with hI
    have hI0 : 0 < I := integral_exp_pos hi
    have hZ : ∀ P, Real.exp (-b * |P|) * I ≤ partitionFn (volume : Measure (Mom d)) energyRel b P := fun P => by
      rw [hI, ← integral_const_mul]
      refine integral_mono (hi.const_mul _) (hE.integrable_exp P) fun w => ?_
      simp only
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : energyRel w P ≤ ‖w‖ + |P| := by
        unfold energyRel
        have h2 : √(1 + ‖w‖ ^ 2 + P ^ 2) ≤ 1 + ‖w‖ + |P| := by
          rw [Real.sqrt_le_left (by positivity), ← sq_abs P]
          nlinarith [norm_nonneg w, abs_nonneg P, mul_nonneg (norm_nonneg w) (abs_nonneg P)]
        linarith
      nlinarith
    refine ⟨Real.exp b / I, b * β, by positivity, by positivity, fun P w => ?_⟩
    have h1 := energyRel_lower w P (α := 1 - τ) (β := β) (by linarith) hβp.le hαβ
    have h2 : Real.exp (-b * energyRel w P) ≤ Real.exp b * Real.exp (s * |P|) * Real.exp (-(b * β) * ‖w‖) * Real.exp (-b * |P|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left h1 hb.le
      have h4 := mul_le_mul_of_nonneg_right hτs (abs_nonneg P)
      nlinarith
    have hZp := hE.partitionFn_pos P
    rw [gibbsAt, div_le_iff₀ hZp]
    calc _ ≤ Real.exp b * Real.exp (s * |P|) * Real.exp (-(b * β) * ‖w‖) * Real.exp (-b * |P|) := h2
      _ = Real.exp b / I * Real.exp (s * |P|) * Real.exp (-(b * β) * ‖w‖) * (Real.exp (-b * |P|) * I) := by field_simp
      _ ≤ _ := by gcongr; exact hZ P

end WeibelThreshold.OptExist
