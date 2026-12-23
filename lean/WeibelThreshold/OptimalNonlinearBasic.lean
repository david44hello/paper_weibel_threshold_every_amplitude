-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearBasic.lean - the nonlinear estimate: what it uses about the energy law and the canonical momentum of the beams
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalStart
public import WeibelThreshold.Thresholds

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real NNReal ENNReal

namespace WeibelThreshold.OptNL

/-- The weight `(1 + |P|)² (1 + |w|)⁴`, which dominates all integrands of the linear solution. -/
noncomputable def wt {d : ℕ} (q : ℝ × Mom d) : ℝ := (1 + |q.1|) ^ 2 * (1 + ‖q.2‖) ^ 4

theorem continuous_wt {d : ℕ} : Continuous (wt (d := d)) := by unfold wt; fun_prop

theorem one_le_wt {d : ℕ} (q : ℝ × Mom d) : 1 ≤ wt q := by
  unfold wt
  have h1 : 1 ≤ (1 + |q.1|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg q.1])
  have h2 : 1 ≤ (1 + ‖q.2‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg q.2])
  nlinarith

/-- What the nonlinear estimate uses about the energy law and the distribution `g` of the canonical momentum. `S` is the threshold value of `(k λ)²`. -/
structure Setting (n : ℕ) (ε h k : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (S : ℝ) : Prop where
  energy : ε = energyNR ∨ ε = energyRel
  kin : Kinetic ε h k
  b_pos : 0 < b
  prob : IsProbabilityMeasure g
  facts : UniformFacts n ε b g S
  weight : Integrable (wt (d := n + 1)) (uniformState ε b g)
  convex : ∀ w p a, ε w p - ε w (p - a) ≤ a * velZ ε w p
  slope : ∀ w p a, |velZ ε w (p - a) - velZ ε w p| ≤ |a|
  quad : ∀ w p a, |velZ ε w (p - a) - velZ ε w p + a * deriv (velZ ε w) p| ≤ 6 * a ^ 2

/-! ### Polynomials against exponentials -/

theorem pow_mul_exp_le {c : ℝ} (hc : 0 < c) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ m * Real.exp (-c * r) ≤ C * Real.exp (-(c / 2) * r) := by
  refine ⟨m.factorial * Real.exp (c / 2) / (c / 2) ^ m, by positivity, fun r hr => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c / 2 * (1 + r)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : (1 + r) ^ m ≤ m.factorial * Real.exp (c / 2) / (c / 2) ^ m * Real.exp (c / 2 * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (c / 2) ^ m * (1 + r) ^ m := mul_comm _ _
      _ ≤ _ := h1
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
  calc _ ≤ m.factorial * Real.exp (c / 2) / (c / 2) ^ m * Real.exp (c / 2 * r) * Real.exp (-c * r) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### The weight is integrable -/

theorem weight_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g] (hg : Integrable (fun P => P ^ 2) g) :
    Integrable (wt (d := d)) (uniformState energyNR b g) := by
  rw [integrable_uniformState_iff (energyLaw_NR d hb)]
  have h1 : Integrable (fun P : ℝ => (1 + |P|) ^ 2) g := by
    refine ((integrable_const (2 : ℝ)).add (hg.const_mul 2)).mono' (by fun_prop) (Eventually.of_forall fun P => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P]
  obtain ⟨C, hC0, hC⟩ := pow_mul_exp_le one_pos 4
  have hZ := (energyLaw_NR d hb).partitionFn_pos 0
  set Z := partitionFn (volume : Measure (Mom d)) energyNR b 0
  have h2 : Integrable fun w : Mom d => Z⁻¹ * (Real.exp (-(b / 2) * ‖w‖ ^ 2) * (1 + ‖w‖) ^ 4) := by
    refine ((integrable_exp_neg_norm (volume : Measure (Mom d)) (c := 1 / 2) (by norm_num)).const_mul (Z⁻¹ * (Real.exp (1 / (2 * b)) * C))).mono' (by fun_prop)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
    have h3 : Real.exp (-(b / 2) * ‖w‖ ^ 2) ≤ Real.exp (1 / (2 * b)) * Real.exp (-1 * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : 1 / (2 * b) + -1 * ‖w‖ - -(b / 2) * ‖w‖ ^ 2 = (b * ‖w‖ - 1) ^ 2 / (2 * b) := by field_simp; ring
      have h5 : 0 ≤ (b * ‖w‖ - 1) ^ 2 / (2 * b) := by positivity
      linarith
    calc _ ≤ Real.exp (1 / (2 * b)) * Real.exp (-1 * ‖w‖) * (1 + ‖w‖) ^ 4 := by gcongr
      _ = Real.exp (1 / (2 * b)) * ((1 + ‖w‖) ^ 4 * Real.exp (-1 * ‖w‖)) := by ring
      _ ≤ Real.exp (1 / (2 * b)) * (C * Real.exp (-(1 / 2) * ‖w‖)) := mul_le_mul_of_nonneg_left (hC _ (norm_nonneg w)) (Real.exp_pos _).le
      _ = _ := by ring
  refine (h1.mul_prod h2).congr (Eventually.of_forall fun q => ?_)
  simp only [uniformDensity_NR, wt]
  ring

/-- The normalization of relativistic beams with drift speeds away from one is bounded below. -/
theorem beamNorm_lower (d : ℕ) {b : ℝ} (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, |u| < 1 → c ≤ beamNorm (volume : Measure (Mom d)) energyRel b u := by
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

/-- Integrability with respect to a mixture of densities, from a common bound for all of them. -/
theorem integrable_mixture {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ × ℝ → ℝ} {υ B H : ℝ × W → ℝ}
    (hβ : Measurable β) (hβ0 : ∀ z, 0 ≤ β z) (hυ : Measurable υ) (hH : Measurable H) (hH0 : ∀ q, 0 ≤ H q) (hB0 : ∀ q, 0 ≤ B q)
    (hle : ∀ᵐ u ∂ν, ∀ q, β (u, q.1) * υ q ≤ B q) (hi : Integrable (fun q => B q * H q) ((volume : Measure ℝ).prod μ)) :
    Integrable H ((((volume : Measure ℝ).withDensity fun P => ∫⁻ u, ENNReal.ofReal (β (u, P)) ∂ν).prod μ).withDensity fun q => ENNReal.ofReal (υ q)) := by
  have hbm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (β z) := hβ.ennreal_ofReal
  have hGm : Measurable fun P : ℝ => ∫⁻ u, ENNReal.ofReal (β (u, P)) ∂ν := hbm.lintegral_prod_left'
  have hGm' : Measurable fun q : ℝ × W => ∫⁻ u, ENNReal.ofReal (β (u, q.1)) ∂ν := hGm.comp measurable_fst
  have hum := hυ.ennreal_ofReal
  have hwm := hH.ennreal_ofReal
  refine ⟨hH.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hH0), lintegral_withDensity_eq_lintegral_mul _ hum hwm, prod_withDensity_left hGm,
    lintegral_withDensity_eq_lintegral_mul _ hGm' (hum.mul hwm)]
  refine lt_of_le_of_lt (lintegral_mono fun q => ?_) (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => mul_nonneg (hB0 q) (hH0 q)) |>.1 hi.2)
  have hbq : Measurable fun u : ℝ => ENNReal.ofReal (β (u, q.1)) := hbm.comp (measurable_id.prodMk measurable_const : Measurable fun u : ℝ => (u, q.1))
  have h3 : (∫⁻ u, ENNReal.ofReal (β (u, q.1)) ∂ν) * ENNReal.ofReal (υ q) ≤ ENNReal.ofReal (B q) := by
    rw [← lintegral_mul_const _ hbq]
    calc _ ≤ ∫⁻ _u, ENNReal.ofReal (B q) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle] with u hu
          rw [← ENNReal.ofReal_mul (hβ0 _)]
          exact ENNReal.ofReal_le_ofReal (hu q)
      _ = _ := by simp
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ENNReal.ofReal_mul (hB0 q)]
  exact mul_le_mul_left h3 _

/-- The exponential bound for one relativistic beam in the uniform state. -/
theorem beam_exp_le (d : ℕ) {b : ℝ} (hb : 0 < b) {c α β δ u : ℝ} (hc0 : 0 < c) (hc : ∀ u : ℝ, |u| < 1 → c ≤ beamNorm (volume : Measure (Mom d)) energyRel b u) (hδ : 0 < δ)
    (hα0 : 0 ≤ α) (hα : α = 1 - δ / 2) (hβ0 : 0 ≤ β) (hαβ : α ^ 2 + β ^ 2 = 1) (hu : |u| ≤ 1 - δ) (q : ℝ × Mom d) :
    beamDensity (volume : Measure (Mom d)) energyRel b u q.1 * uniformDensity energyRel b q
      ≤ Real.exp b / c * (Real.exp (-(b * (δ / 2)) * |q.1|) * Real.exp (-(b * β) * ‖q.2‖)) := by
  have hε := energyLaw_Rel d hb
  have hu1 : |u| < 1 := by linarith
  have hN := hc u hu1
  have hN0 := beamNorm_pos hε (beamFinite_Rel d hb hu1)
  have hZ := hε.partitionFn_pos q.1
  have h3 : beamDensity (volume : Measure (Mom d)) energyRel b u q.1 * uniformDensity energyRel b q
      = Real.exp (-b * energyRel q.2 q.1 + b * u * q.1) / beamNorm (volume : Measure (Mom d)) energyRel b u := by
    rw [beamDensity, uniformDensity, Real.exp_add]
    field_simp
  have h4 := energyRel_lower q.2 q.1 hα0 hβ0 hαβ
  have h5 : u * q.1 ≤ (1 - δ) * |q.1| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  have h6 : -b * energyRel q.2 q.1 + b * u * q.1 ≤ b + (-(b * (δ / 2)) * |q.1| + -(b * β) * ‖q.2‖) := by
    have h7 := mul_le_mul_of_nonneg_left h4 hb.le
    have h8 := mul_le_mul_of_nonneg_left h5 hb.le
    rw [hα] at h7
    linarith
  rw [h3, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h6) hc0 hN

/-- An exponential times the weight is integrable. -/
theorem integrable_exp_wt (d : ℕ) {A a₁ a₂ : ℝ} (hA : 0 ≤ A) (h1 : 0 < a₁) (h2 : 0 < a₂) :
    Integrable (fun q : ℝ × Mom d => A * (Real.exp (-a₁ * |q.1|) * Real.exp (-a₂ * ‖q.2‖)) * wt q) (volume.prod volume) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pow_mul_exp_le h1 2
  obtain ⟨C₂, hC₂, h₂⟩ := pow_mul_exp_le h2 4
  have hint : Integrable (fun q : ℝ × Mom d => A * (C₁ * Real.exp (-(a₁ / 2) * ‖q.1‖) * (C₂ * Real.exp (-(a₂ / 2) * ‖q.2‖)))) (volume.prod volume) :=
    (((integrable_exp_neg_norm (volume : Measure ℝ) (half_pos h1)).const_mul C₁).mul_prod
      ((integrable_exp_neg_norm (volume : Measure (Mom d)) (half_pos h2)).const_mul C₂)).const_mul _
  refine hint.mono' (by unfold wt; fun_prop) (Eventually.of_forall fun q => ?_)
  have h3 := h₁ |q.1| (abs_nonneg _)
  have h4 := h₂ ‖q.2‖ (norm_nonneg _)
  have h5 : 0 ≤ wt q := zero_le_one.trans (one_le_wt q)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ = A * (((1 + |q.1|) ^ 2 * Real.exp (-a₁ * |q.1|)) * ((1 + ‖q.2‖) ^ 4 * Real.exp (-a₂ * ‖q.2‖))) := by simp only [wt]; ring
    _ ≤ A * ((C₁ * Real.exp (-(a₁ / 2) * |q.1|)) * (C₂ * Real.exp (-(a₂ / 2) * ‖q.2‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (by positivity) (by positivity)) hA

theorem weight_Rel (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) :
    Integrable (wt (d := d)) (uniformState energyRel b (beamMomentum (volume : Measure (Mom d)) energyRel b ν)) := by
  have hε := energyLaw_Rel d hb
  have hδ1 : δ ≤ 1 := by
    obtain ⟨u, hu⟩ := hν.exists
    linarith [abs_nonneg u]
  obtain ⟨c, hc0, hc⟩ := beamNorm_lower d hb
  have hα1 : 0 < 1 - (1 - δ / 2) ^ 2 := by nlinarith
  have hβ0 : 0 < √(1 - (1 - δ / 2) ^ 2) := Real.sqrt_pos.2 hα1
  have hαβ : (1 - δ / 2) ^ 2 + √(1 - (1 - δ / 2) ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt hα1.le]; ring
  have h1 := integrable_exp_wt d (A := Real.exp b / c) (a₁ := b * (δ / 2)) (a₂ := b * √(1 - (1 - δ / 2) ^ 2)) (by positivity) (by positivity) (by positivity)
  exact integrable_mixture (β := Function.uncurry (beamDensity (volume : Measure (Mom d)) energyRel b)) (measurable_beamDensity hε) (fun z => beamDensity_nonneg hε _ _)
    (measurable_uniformDensity hε) continuous_wt.measurable (fun q => zero_le_one.trans (one_le_wt q)) (fun q => by positivity)
    (hν.mono fun u hu q => beam_exp_le d hb hc0 hc hδ (by linarith) rfl hβ0.le hαβ hu q) h1

/-! ### Mean and variance of the canonical momentum of nonrelativistic beams -/

theorem beam_moments_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 ∧
      ∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = ∫ u, u ^ 2 ∂ν + 1 / b := by
  have hε := energyLaw_NR d hb
  have := beamMomentum_isProbability hε (Eventually.of_forall (beamFinite_NR d hb) : ∀ᵐ u ∂ν, _)
  have h2 := integrable_sq_beamMomentum_NR d hb hν2
  have h1 : Integrable (fun P : ℝ => P) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) := ((memLp_two_iff_integrable_sq (by fun_prop)).2 h2).integrable one_le_two
  set v : ℝ≥0 := ⟨1 / b, by positivity⟩ with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h3 : (v : ℝ) = 0 := by rw [h]; rfl
    have h4 : (0 : ℝ) < 1 / b := by positivity
    exact h4.ne' h3
  have hpdf : ∀ u P : ℝ, beamDensity (volume : Measure (Mom d)) energyNR b u P = gaussianPDFReal u v P := fun u P => by
    have hs : √(b / (2 * π)) = (√(2 * π * (1 / b)))⁻¹ := by
      rw [← Real.sqrt_inv]
      congr 1
      field_simp
    rw [beamDensity_NR d hb, gaussianPDFReal, hs]
    change _ = (√(2 * π * (1 / b)))⁻¹ * Real.exp (-(P - u) ^ 2 / (2 * (1 / b)))
    congr 2
    field_simp
  have hmean : ∀ (u : ℝ) (φ : ℝ → ℝ), ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * φ P = ∫ P, φ P ∂gaussianReal u v := fun u φ => by
    rw [integral_gaussianReal_eq_integral_smul hv0]
    simp only [hpdf, smul_eq_mul]
  constructor
  · rw [(integral_beamMomentum hε (φ := fun P => P) measurable_id h1).2]
    simp only [hmean]
    simp only [integral_id_gaussianReal]
    exact hν0
  · rw [(integral_beamMomentum hε (φ := fun P => P ^ 2) (by fun_prop) h2).2]
    have h3 : ∀ u : ℝ, ∫ P, P ^ 2 ∂gaussianReal u v = u ^ 2 + 1 / b := fun u => by
      have h4 := variance_eq_sub (μ := gaussianReal u v) (X := id) (memLp_id_gaussianReal 2)
      rw [variance_id_gaussianReal] at h4
      have h5 : ∫ x, id x ∂gaussianReal u v = u := integral_id_gaussianReal
      have h6 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal u v = ∫ P, P ^ 2 ∂gaussianReal u v := rfl
      rw [h5, h6] at h4
      have h7 : (v : ℝ) = 1 / b := rfl
      rw [h7] at h4
      linarith
    simp only [hmean, h3]
    rw [integral_add hν2 (integrable_const _)]
    simp

/-! ### The relativistic velocity along the ignorable direction -/

theorem inv_lorentz_le {d : ℕ} (w : Mom d) (p : ℝ) : 0 ≤ 1 / lorentz w p ∧ 1 / lorentz w p ≤ 1 := ⟨kinetic_Rel.h_nonneg w p, kinetic_Rel.h_le_one w p⟩

/-- The slope of the velocity has a bounded derivative. -/
theorem hasDerivAt_slope_Rel {d : ℕ} (w : Mom d) (p : ℝ) : ∃ c : ℝ, HasDerivAt (deriv (velZ energyRel w)) c p ∧ |c| ≤ 6 := by
  have h1 := kinetic_Rel.deriv_h_p w p
  have h2 := hasDerivAt_velZ_Rel w p
  have h3 : deriv (velZ energyRel w) = fun p => 1 / lorentz w p * (1 - velZ energyRel w p ^ 2) := funext fun p => deriv_velZ_Rel w p
  have h4 := h1.mul ((h2.pow 2).const_sub 1)
  refine ⟨_, by rw [h3]; exact h4, ?_⟩
  have hv := abs_velZ_Rel_le w p
  have hd := deriv_velZ_Rel_mem w p
  have hl := inv_lorentz_le w p
  have hγ := lorentz_pos w p
  have h5 : |p * -(1 / lorentz w p ^ 3)| ≤ 1 := by
    have h6 : p * -(1 / lorentz w p ^ 3) = -(velZ energyRel w p * (1 / lorentz w p * (1 / lorentz w p))) := by rw [velZ_Rel]; field_simp
    rw [h6, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hl.1 hl.1)]
    exact mul_le_one₀ hv (mul_nonneg hl.1 hl.1) (mul_le_one₀ hl.2 hl.1 hl.2)
  have h7 : |1 - velZ energyRel w p ^ 2| ≤ 1 := by
    have := (sq_le_one_iff_abs_le_one _).2 hv
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (velZ energyRel w p)]
  have h8 : |1 / lorentz w p * -(((2 : ℕ) : ℝ) * velZ energyRel w p ^ (2 - 1) * deriv (velZ energyRel w) p)| ≤ 2 := by
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_nonneg hd.1]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, abs_two]
    have h9 : |velZ energyRel w p| * deriv (velZ energyRel w) p ≤ 1 := mul_le_one₀ hv hd.1 hd.2
    have h10 : 0 ≤ |velZ energyRel w p| * deriv (velZ energyRel w) p := mul_nonneg (abs_nonneg _) hd.1
    nlinarith [hl.1, hl.2]
  refine (abs_add_le _ _).trans ?_
  simp only [Pi.pow_apply]
  have h11 : |p * -(1 / lorentz w p ^ 3) * (1 - velZ energyRel w p ^ 2)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h5 (abs_nonneg _) h7
  linarith

/-- A function with derivative of size at most `K` is Lipschitz with constant `K`. -/
theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hK : ∀ x, |f' x| ≤ K) (x y : ℝ) : |f x - f y| ≤ K * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := univ) (C := K) (x := y) (y := x)
    (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hK z) convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using h

/-- Second-order Taylor bound. -/
theorem abs_taylor_le {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hK : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (p a : ℝ) :
    |f (p - a) - f p + a * f' p| ≤ K * a ^ 2 := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 1 0)
  have h1 : ∀ s, HasDerivWithinAt (fun s : ℝ => f (p - s) + s * f' p) (-f' (p - s) + f' p) (Icc (-|a|) |a|) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => f (p - s)) (-f' (p - s)) s :=
      (HasDerivAt.comp (h₂ := f) (h := fun s : ℝ => p - s) s (hf (p - s)) ((hasDerivAt_id s).const_sub p)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => s * f' p) (f' p) s := by simpa using (hasDerivAt_id s).mul_const (f' p)
    exact (h2.add h3).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => f (p - s) + s * f' p) (C := K * |a|) (x := 0) (y := a)
    (fun s _ => h1 s) (fun s hs => ?_) (convex_Icc _ _) ⟨by simp, abs_nonneg a⟩ ⟨neg_abs_le a, le_abs_self a⟩
  · simp only [sub_zero, zero_mul, add_zero, Real.norm_eq_abs] at h
    calc _ = |f (p - a) + a * f' p - f p| := by congr 1; ring
      _ ≤ K * |a| * |a| := h
      _ = K * a ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  · rw [Real.norm_eq_abs]
    calc _ = |f' p - f' (p - s)| := by congr 1; ring
      _ ≤ K * |p - (p - s)| := hK _ _
      _ ≤ K * |a| := by rw [sub_sub_cancel]; exact mul_le_mul_of_nonneg_left (abs_le.2 hs) hK0

/-- **The setting of the theorem.** -/
theorem exists_setting (n : ℕ) {ε : Mom (n + 1) → ℝ → ℝ} {b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hb : 0 < b)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    ∃ h k, Setting n ε h k b (beamMomentum volume ε b ν) (b * ∫ u, u ^ 2 ∂ν) := by
  rcases hε with ⟨rfl, hν2⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
  · have := beamMomentum_isProbability (energyLaw_NR (n + 1) hb) (Eventually.of_forall (beamFinite_NR (n + 1) hb) : ∀ᵐ u ∂ν, _)
    have hg2 := integrable_sq_beamMomentum_NR (n + 1) hb hν2
    obtain ⟨h0, h2⟩ := beam_moments_NR (n + 1) hb hν2 hν0
    have hf := uniformFacts_NR n hb hg2 h0
    rw [h2, show b * (∫ u, u ^ 2 ∂ν + 1 / b) - 1 = b * ∫ u, u ^ 2 ∂ν by field_simp; ring] at hf
    have hz : ∀ (w : Mom (n + 1)) p, velZ energyNR w p = p := fun w p => by rw [kinetic_NR.velZ_eq, mul_one]
    refine ⟨_, _, Or.inl rfl, kinetic_NR, hb, this, hf, weight_NR (n + 1) hb hg2, fun w p a => ?_, fun w p a => ?_, fun w p a => ?_⟩
    · rw [hz]
      unfold energyNR
      nlinarith [sq_nonneg a]
    · rw [hz, hz, sub_sub_cancel_left, abs_neg]
    · have h3 : deriv (velZ energyNR w) p = 1 := by rw [kinetic_NR.deriv_velZ]; simp
      rw [hz, hz, h3, show p - a - p + a * 1 = 0 by ring, abs_zero]
      positivity
  · have hu1 : ∀ᵐ u ∂ν, |u| < 1 := hu.mono fun u hu => by linarith
    have := beamMomentum_isProbability (energyLaw_Rel (n + 1) hb) (hu1.mono fun u hu => beamFinite_Rel (n + 1) hb hu)
    refine ⟨_, _, Or.inr rfl, kinetic_Rel, hb, this, uniformFacts_Rel n hb hu1 hν0, weight_Rel (n + 1) hb hδ₀ hu, fun w p a => ?_, fun w p a => ?_, fun w p a => ?_⟩
    · -- convexity of the energy in `p`
      have hγ := lorentz_pos w p
      have hγ' := lorentz_pos w (p - a)
      have h1 := lorentz_sq w p
      have h2 := lorentz_sq w (p - a)
      have h3 : energyRel w p - energyRel w (p - a) = lorentz w p - lorentz w (p - a) := by unfold energyRel lorentz; ring
      rw [h3, velZ_Rel, mul_one_div, mul_div_assoc', le_div_iff₀ hγ]
      -- `γ γ' ≥ 1 + |w|² + p (p - a)`
      have h4 : 1 + ‖w‖ ^ 2 + p * (p - a) ≤ lorentz w p * lorentz w (p - a) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, h1, h2]
        nlinarith [sq_nonneg (p - (p - a)), sq_nonneg ‖w‖, mul_nonneg (add_nonneg zero_le_one (sq_nonneg ‖w‖)) (sq_nonneg (p - (p - a)))]
      nlinarith
    · have h1 := abs_sub_le_of_deriv (hasDerivAt_velZ_Rel w) (K := 1) (fun x => by
        rw [abs_of_nonneg (deriv_velZ_Rel_mem w x).1]
        exact (deriv_velZ_Rel_mem w x).2) (p - a) p
      rwa [sub_sub_cancel_left, abs_neg, one_mul] at h1
    · choose c hc hc6 using fun x => hasDerivAt_slope_Rel w x
      exact abs_taylor_le (hasDerivAt_velZ_Rel w) (abs_sub_le_of_deriv hc hc6) p a

end WeibelThreshold.OptNL
