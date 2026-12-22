-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
RelConsistency.lean - relativistic beams in a box: the undisturbed start, and an example for the assumptions of the theorem
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.SquareRel
public import WeibelThreshold.SquareConsistency

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b : ℝ}

/-! ### The mean energy of the reference state -/

theorem hasDerivAt_radial_energy (hb : 0 < b) (P r : ℝ) :
    HasDerivAt (fun r : ℝ => -(1 / b ^ 3) * ((b ^ 2 * √(1 + r ^ 2 + P ^ 2) * (√(1 + r ^ 2 + P ^ 2) - 1) + b * (2 * √(1 + r ^ 2 + P ^ 2) - 1) + 2)
        * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1))))
      (r * ((√(1 + r ^ 2 + P ^ 2) - 1) * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1)))) r := by
  have h0 : 0 < 1 + r ^ 2 + P ^ 2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2 + P ^ 2) (2 * r) r := by
    have := ((hasDerivAt_pow 2 r).const_add 1).add_const (P ^ 2)
    refine this.congr_deriv ?_
    norm_num
  have h2 := h1.sqrt h0.ne'
  have hs : 0 < √(1 + r ^ 2 + P ^ 2) := Real.sqrt_pos.2 h0
  have h3 := (((((h2.const_mul (b ^ 2)).mul (h2.sub_const 1)).add (((h2.const_mul 2).sub_const 1).const_mul b)).add_const 2).mul
    (((h2.sub_const 1).const_mul (-b)).exp)).const_mul (-(1 / b ^ 3))
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem tendsto_radial_energy (hb : 0 < b) (P : ℝ) :
    Tendsto (fun r : ℝ => -(1 / b ^ 3) * ((b ^ 2 * √(1 + r ^ 2 + P ^ 2) * (√(1 + r ^ 2 + P ^ 2) - 1) + b * (2 * √(1 + r ^ 2 + P ^ 2) - 1) + 2)
        * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => b * √(1 + r ^ 2 + P ^ 2)) atTop atTop := by
    refine Tendsto.const_mul_atTop hb (tendsto_atTop_mono (fun r => ?_) tendsto_id)
    exact (le_abs_self r).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg P]))
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1).const_mul (2 - b)
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).const_mul (2 - b)
  have h4 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have h5 := (((h2.add h3).add h4).const_mul (Real.exp b)).const_mul (-(1 / b ^ 3))
  simp only [add_zero, mul_zero] at h5
  refine h5.congr fun r => ?_
  simp only [Function.comp, pow_zero, pow_one, one_mul]
  have h6 : Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1)) = Real.exp b * Real.exp (-(b * √(1 + r ^ 2 + P ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h6]
  ring

/-- `∫ ε exp (-b ε) d²w = U(P) Z(P)`: `refEnergyRel` is the mean energy of the undisturbed electrons at `P`. -/
theorem integral_energy_Rel (hb : 0 < b) (P : ℝ) :
    Integrable (fun w : Mom 2 => energyRel w P * Real.exp (-b * energyRel w P)) ∧
      ∫ w : Mom 2, energyRel w P * Real.exp (-b * energyRel w P) = refEnergyRel b P * partitionFn (volume : Measure (Mom 2)) energyRel b P := by
  have hpi := Real.pi_pos
  have hM := relMass_pos P
  have hball : (volume : Measure (Mom 2)).real (Metric.ball 0 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have hpos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * ((√(1 + r ^ 2 + P ^ 2) - 1) * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1))) := by
    intro r hr
    have h1 : 1 ≤ √(1 + r ^ 2 + P ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg r, sq_nonneg P])
    exact mul_nonneg (le_of_lt hr) (mul_nonneg (by linarith) (Real.exp_pos _).le)
  have hi := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun r _ => hasDerivAt_radial_energy hb P r) hpos (tendsto_radial_energy hb P)
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun r _ => hasDerivAt_radial_energy hb P r) hpos (tendsto_radial_energy hb P)
  constructor
  · refine (integrable_fun_norm_addHaar (volume : Measure (Mom 2))
      (f := fun r => (√(1 + r ^ 2 + P ^ 2) - 1) * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1)))).2 ?_
    simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul] using hi
  · have h := integral_fun_norm_addHaar (volume : Measure (Mom 2))
      fun r => (√(1 + r ^ 2 + P ^ 2) - 1) * Real.exp (-b * (√(1 + r ^ 2 + P ^ 2) - 1))
    rw [hball] at h
    have h3 : ∫ w : Mom 2, energyRel w P * Real.exp (-b * energyRel w P)
        = ∫ w : Mom 2, (√(1 + ‖w‖ ^ 2 + P ^ 2) - 1) * Real.exp (-b * (√(1 + ‖w‖ ^ 2 + P ^ 2) - 1)) := rfl
    rw [h3, h]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [h2, partitionFn_Rel_two hb, refEnergyRel]
    have h4 : √(1 + (0 : ℝ) ^ 2 + P ^ 2) = relMass P := by
      unfold relMass
      norm_num
    rw [h4]
    field_simp
    ring

section Reference

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]

/-- The undisturbed relativistic electrons `exp (-b ε(w,P)) / Z(P)` in a box. -/
noncomputable def referenceBoxRel (X : Type*) (b : ℝ) (z : ℝ × X × Mom 2) : ℝ :=
  Real.exp (-b * energyRel z.2.2 z.1) / partitionFn (volume : Measure (Mom 2)) energyRel b z.1

theorem integral_box_snd (G : Mom 2 → ℝ) : ∫ y : X × Mom 2, G y.2 ∂m.prod volume = ∫ w, G w := by
  have h := integral_prod_mul (μ := m) (ν := (volume : Measure (Mom 2))) (fun _ => (1 : ℝ)) G
  simpa using h

theorem referenceBoxRel_mass (hb : 0 < b) (P : ℝ) : ∫ y, referenceBoxRel X b (P, y) ∂m.prod volume = 1 := by
  have hZ := (energyLaw_Rel 2 hb).partitionFn_pos P
  have h := integral_box_snd (m := m) fun w => Real.exp (-b * energyRel w P) / partitionFn (volume : Measure (Mom 2)) energyRel b P
  refine h.trans ?_
  rw [integral_div]
  exact div_self hZ.ne'

/-- Mean energy of the undisturbed electrons without fields. -/
theorem kineticAt_reference_Rel (hb : 0 < b) (P : ℝ) :
    kineticAt volume energyRel m (fun _ => 0) (referenceBoxRel X b) P = refEnergyRel b P := by
  have hZ := (energyLaw_Rel 2 hb).partitionFn_pos P
  have h := integral_box_snd (m := m) fun w => energyRel w P * Real.exp (-b * energyRel w P) / partitionFn (volume : Measure (Mom 2)) energyRel b P
  unfold kineticAt referenceBoxRel
  simp only [sub_zero, mul_div_assoc'] at h ⊢
  rw [h, integral_div, (integral_energy_Rel hb P).2]
  field_simp

/-- For the undisturbed electrons `h_P = 0`. -/
theorem coldness_reference_Rel (hb : 0 < b) (P : ℝ) :
    coldness volume energyRel b (refEnergyRel b) m (referenceBoxRel X b) P = 0 := by
  have hε := energyLaw_Rel 2 hb
  have hZ := hε.partitionFn_pos P
  set Z := partitionFn (volume : Measure (Mom 2)) energyRel b P with hZdef
  have hS : entropyAt volume m (referenceBoxRel X b) P = -b * refEnergyRel b P - Real.log Z := by
    have h1 : ∀ w : Mom 2, Real.exp (-b * energyRel w P) / Z * Real.log (Real.exp (-b * energyRel w P) / Z)
        = (-b * (energyRel w P * Real.exp (-b * energyRel w P)) - Real.log Z * Real.exp (-b * energyRel w P)) / Z := by
      intro w
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      ring
    have h2 := integral_box_snd (m := m) fun w => Real.exp (-b * energyRel w P) / Z * Real.log (Real.exp (-b * energyRel w P) / Z)
    unfold entropyAt referenceBoxRel
    refine h2.trans ?_
    simp_rw [h1]
    rw [integral_div, integral_sub ((integral_energy_Rel hb P).1.const_mul _) ((hε.integrable_exp P).const_mul _), integral_const_mul,
      integral_const_mul, (integral_energy_Rel hb P).2]
    change (-b * (refEnergyRel b P * Z) - Real.log Z * Z) / Z = _
    field_simp
  rw [coldness, hS]
  ring

/-- For the undisturbed electrons without magnetic field the budget is the initial field energy. -/
theorem boxBudget_reference_Rel (hb : 0 < b) (g : Measure ℝ) (Em0 : ℝ) :
    boxBudget volume energyRel b g m Em0 (fun _ => 0) (referenceBoxRel X b) = Em0 := by
  have h1 : ∀ P, entropyAt volume m (referenceBoxRel X b) P + Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P)
      = -b * refEnergyRel b P := by
    intro P
    have h := coldness_reference_Rel (m := m) hb P
    unfold coldness at h
    linarith
  unfold boxBudget
  simp_rw [h1, kineticAt_reference_Rel hb]
  rw [integral_const_mul]
  field_simp
  ring

/-- **Only the electric field is disturbed, relativistic beams.** The electrons start in the undisturbed state without magnetic field. If
`(k₁ λ)² > b ⟨u²⟩`, the field energy never exceeds `Em(0) / (1 - b ⟨u²⟩ / (k₁ λ)²)`, however large the initial electric field is. -/
theorem square_threshold_undisturbed_Rel (hb : 0 < b) {L₁ L₂ ℓ lam : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| < 1) (hsym : Measure.map (fun u : ℝ => -u) ν = ν)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hA0 : A 0 = fun _ => 0) (hρ0 : ρ 0 = referenceBoxRel (ℝ × ℝ) b)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ Em 0 / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  have h0 : ∀ P, coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) = 0 := by
    intro P
    rw [hρ0, coldness_reference_Rel hb]
    exact coldPenalty_of_nonpos le_rfl
  have h := square_threshold_relativistic hb h₁ h₂ hℓ₁ hℓ₂ hν hsym hsol (by simp_rw [h0]; exact integrable_zero _ _ _) hthr ht
  simp_rw [h0] at h
  rw [hA0, hρ0, boxBudget_reference_Rel hb] at h
  simpa using h

end Reference

/-- The mean of `|P|` over beams whose drift speeds stay below some `u₀ < 1` is finite. -/
theorem integrable_abs_beamMomentum_Rel (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {u₀ : ℝ} (hu₀ : u₀ < 1) (hν : ∀ᵐ u ∂ν, |u| ≤ u₀) :
    Integrable (fun P : ℝ => |P|) (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) := by
  have hε := energyLaw_Rel 2 hb
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity (volume : Measure (Mom 2)) energyRel b z.1 z.2) := (measurable_beamDensity hε).ennreal_ofReal
  have hu₀0 : 0 ≤ u₀ := by
    obtain ⟨u, hu⟩ := hν.exists
    exact (abs_nonneg u).trans hu
  have hu1 : |u₀| < 1 := by rwa [abs_of_nonneg hu₀0]
  have hN0 : 0 < jnorm b 0 := jnorm_pos hb (by simp)
  -- a bound for the density that does not depend on the drift
  have hdens : ∀ u, |u| ≤ u₀ → ∀ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P
      ≤ (1 / b + relMass P) * (jexp b u₀ P + jexp b (-u₀) P) / jnorm b 0 := by
    intro u hu P
    have hM := relMass_pos P
    have hul : |u| < 1 := hu.trans_lt hu₀
    have hNu : jnorm b 0 ≤ jnorm b u := by
      have hi : Integrable fun P => (1 / b + relMass P) * jexp b u P := by
        refine (((int_one hb hul).const_mul (1 / b)).add (int_mass hb hul)).congr (Eventually.of_forall fun P => ?_)
        simp only [Pi.add_apply]
        ring
      have hi0 : Integrable fun P => (1 / b + relMass P) * jexp b 0 P := by
        have h00 : |(0 : ℝ)| < 1 := by simp
        refine (((int_one hb h00).const_mul (1 / b)).add (int_mass hb h00)).congr (Eventually.of_forall fun P => ?_)
        simp only [Pi.add_apply]
        ring
      have hneg : ∫ P, (1 / b + relMass P) * jexp b u (-P) = jnorm b u := by
        rw [jnorm, ← integral_neg_eq_self (fun P => (1 / b + relMass P) * jexp b u P) volume]
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        simp only [relMass_neg]
      have hin : Integrable fun P => (1 / b + relMass P) * jexp b u (-P) := by
        refine hi.comp_neg.congr (Eventually.of_forall fun P => ?_)
        simp only [relMass_neg]
      have h2 : 2 * jnorm b 0 ≤ jnorm b u + jnorm b u := by
        nth_rewrite 2 [← hneg]
        rw [jnorm, jnorm, ← integral_const_mul, ← integral_add hi hin]
        refine integral_mono (hi0.const_mul 2) (hi.add hin) fun P => ?_
        have hMP := relMass_pos P
        have h3 : jexp b u P = jexp b 0 P * Real.exp (b * u * P) := by
          rw [jexp, jexp, ← Real.exp_add]
          congr 1
          ring
        have h4 : jexp b u (-P) = jexp b 0 P * Real.exp (-(b * u * P)) := by
          rw [jexp, jexp, relMass_neg, ← Real.exp_add]
          congr 1
          ring
        have h5 := Real.add_one_le_exp (b * u * P)
        have h6 := Real.add_one_le_exp (-(b * u * P))
        have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) (mul_nonneg (by positivity : 0 ≤ 1 / b + relMass P) (jexp_pos b 0 P).le)
        simp only
        rw [h3, h4]
        linarith
      linarith
    have hj : jexp b u P ≤ jexp b u₀ P + jexp b (-u₀) P := by
      have hP := abs_le.1 (show |u * P| ≤ u₀ * |P| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg P))
      rcases le_total 0 P with h0 | h0
      · rw [abs_of_nonneg h0] at hP
        have : jexp b u P ≤ jexp b u₀ P := Real.exp_le_exp.2 (by nlinarith)
        linarith [jexp_pos b (-u₀) P]
      · rw [abs_of_nonpos h0] at hP
        have : jexp b u P ≤ jexp b (-u₀) P := Real.exp_le_exp.2 (by nlinarith)
        linarith [jexp_pos b u₀ P]
    rw [beamDensity_Rel hb]
    exact div_le_div₀ (mul_nonneg (by positivity) (add_pos (jexp_pos _ _ _) (jexp_pos _ _ _)).le)
      (mul_le_mul_of_nonneg_left hj (by positivity)) hN0 hNu
  have hu1n : |-u₀| < 1 := by rwa [abs_neg]
  have hdom : Integrable fun P => |P| * ((1 / b + relMass P) * (jexp b u₀ P + jexp b (-u₀) P) / jnorm b 0) := by
    have h1 := (integrable_beam_abs hb hu1).const_mul (jnorm b u₀)
    have h2 := (integrable_beam_abs hb hu1n).const_mul (jnorm b (-u₀))
    refine ((h1.add h2).div_const (jnorm b 0)).congr (Eventually.of_forall fun P => ?_)
    have h3 := (jnorm_pos hb hu1).ne'
    have h4 := (jnorm_pos hb hu1n).ne'
    simp only [Pi.add_apply]
    rw [beamDensity_Rel hb, beamDensity_Rel hb]
    field_simp
  have hG : Integrable (fun z : ℝ × ℝ => |z.2| * ((1 / b + relMass z.2) * (jexp b u₀ z.2 + jexp b (-u₀) z.2) / jnorm b 0)) (ν.prod volume) :=
    hdom.comp_snd ν
  have hj : Integrable (fun z : ℝ × ℝ => beamDensity (volume : Measure (Mom 2)) energyRel b z.1 z.2 * |z.2|) (ν.prod volume) := by
    refine hG.mono' ((measurable_beamDensity hε).mul measurable_snd.abs).aestronglyMeasurable ?_
    have h1 : ∀ᵐ z ∂ν.prod (volume : Measure ℝ), |z.1| ≤ u₀ := Measure.quasiMeasurePreserving_fst.ae hν
    filter_upwards [h1] with z hz
    rw [norm_mul, Real.norm_of_nonneg (beamDensity_nonneg hε _ _), Real.norm_eq_abs, abs_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hdens z.1 hz z.2) (abs_nonneg _)
  have habs : Measurable fun P : ℝ => |P| := measurable_id.abs
  rw [beamMomentum_eq_map hε]
  refine (integrable_map_measure (g := fun P : ℝ => |P|) habs.aestronglyMeasurable measurable_snd.aemeasurable).2 ?_
  rw [beamJoint, integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hj.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _)]

/-- The assumptions of the relativistic theorem can be met: the undisturbed plasma at rest satisfies `IsBoxEvolution` for all times. -/
theorem exists_box_evolution_Rel {L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {u₀ : ℝ} (hu₀ : u₀ < 1) (hν : ∀ᵐ u ∂ν, |u| ≤ u₀) :
    IsBoxEvolution (volume : Measure (Mom 2)) energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam Set.univ
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => referenceBoxRel (ℝ × ℝ) b) := by
  have hε := energyLaw_Rel 2 hb
  have hgp := beamMomentum_isProbability hε (hν.mono fun u hu => beamFinite_Rel 2 hb (hu.trans_lt hu₀))
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨hUi, hZi⟩ := integrable_reference hb (integrable_abs_beamMomentum_Rel hb hu₀ hν)
  set g := beamMomentum (volume : Measure (Mom 2)) energyRel b ν
  set m := rectMeasure L₁ L₂
  have hεm : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyRel z.2.2 z.1 := by
    unfold energyRel
    fun_prop
  have hρm : Measurable (referenceBoxRel (ℝ × ℝ) b) := by
    have h2 : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => partitionFn (volume : Measure (Mom 2)) energyRel b z.1 :=
      hε.measurable_partitionFn.comp measurable_fst
    unfold referenceBoxRel
    exact ((hεm.const_mul (-b)).exp).div h2
  have hρ0 : ∀ z, 0 ≤ referenceBoxRel (ℝ × ℝ) b z := fun z => div_nonneg (Real.exp_pos _).le (hε.partitionFn_pos _).le
  have hEm : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyRel z.2.2 z.1 * referenceBoxRel (ℝ × ℝ) b z := hεm.mul hρm
  have hEi : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyRel z.2.2 z.1 * referenceBoxRel (ℝ × ℝ) b z) (g.prod (m.prod volume)) := by
    rw [integrable_prod_iff hEm.aestronglyMeasurable]
    have hf : ∀ P, Integrable (fun y : (ℝ × ℝ) × Mom 2 => energyRel y.2 P * referenceBoxRel (ℝ × ℝ) b (P, y)) (m.prod volume) := by
      intro P
      have h1 := (integral_energy_Rel hb P).1.div_const (partitionFn (volume : Measure (Mom 2)) energyRel b P)
      refine (h1.comp_snd m).congr (Eventually.of_forall fun y => ?_)
      simp only [referenceBoxRel]
      ring
    refine ⟨Eventually.of_forall hf, hUi.congr (Eventually.of_forall fun P => ?_)⟩
    have h1 := kineticAt_reference_Rel (m := m) hb P
    simp only [kineticAt, sub_zero] at h1
    simp only
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.norm_of_nonneg (mul_nonneg (hε.nonneg _ _) (hρ0 _))]
  have hmass : ∀ᵐ P ∂g, ∫ y, referenceBoxRel (ℝ × ℝ) b (P, y) ∂m.prod volume = 1 := Eventually.of_forall fun P => referenceBoxRel_mass hb P
  refine ⟨Set.mem_univ _, fun t _ => ⟨hρm, hρ0, hmass, ?_, ?_⟩, fun t _ => ?_, fun t _ => ?_, fun t _ => le_rfl, fun t _ => Eventually.of_forall fun P => le_rfl⟩
  · simpa only [sub_zero] using hEi
  · have h2 := (fiber_integrable_iff hρm hρ0 hmass hε.measurable_partitionFn.log).2 hZi
    refine ((hEi.const_mul (-b)).sub h2).congr (Eventually.of_forall fun z => ?_)
    have hZ := hε.partitionFn_pos z.1
    simp only [Pi.sub_apply]
    have h3 : Real.log (referenceBoxRel (ℝ × ℝ) b z) = -b * energyRel z.2.2 z.1 - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b z.1) := by
      rw [referenceBoxRel, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rw [h3]
    ring
  · exact ⟨continuous_const, continuous_const, continuous_const, fun x y => hasDerivAt_const x (0 : ℝ), fun x y => hasDerivAt_const y (0 : ℝ),
      fun _ _ => rfl, fun _ _ => rfl⟩
  · simp

end WeibelThreshold
