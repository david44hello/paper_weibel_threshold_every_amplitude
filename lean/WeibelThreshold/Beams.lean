-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Beams.lean - the averaged free energy of drifting thermal beams
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.FreeEnergy
public import WeibelThreshold.CircleBound

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}

/-- The beam with drift velocity `u` can be normalized. -/
def BeamFinite (μ : Measure W) (ε : W → ℝ → ℝ) (b u : ℝ) : Prop :=
  Integrable (fun p => partitionFn μ ε b p * Real.exp (b * u * p))

theorem beamNorm_pos (hε : EnergyLaw μ ε b) {u : ℝ} (hu : BeamFinite μ ε b u) : 0 < beamNorm μ ε b u := by
  refine (integral_pos_iff_support_of_nonneg (fun p => ?_) hu).2 ?_
  · exact mul_nonneg (hε.partitionFn_pos p).le (Real.exp_pos _).le
  · have : Function.support (fun p => partitionFn μ ε b p * Real.exp (b * u * p)) = Set.univ := by
      ext p
      simp [(hε.partitionFn_pos p).ne']
    rw [this]
    simp

theorem beamDensity_nonneg (hε : EnergyLaw μ ε b) (u P : ℝ) : 0 ≤ beamDensity μ ε b u P := by
  refine div_nonneg (mul_nonneg (hε.partitionFn_pos P).le (Real.exp_pos _).le) (integral_nonneg fun p => ?_)
  exact mul_nonneg (hε.partitionFn_pos p).le (Real.exp_pos _).le

theorem integral_beamDensity (hε : EnergyLaw μ ε b) {u : ℝ} (hu : BeamFinite μ ε b u) :
    ∫ P, beamDensity μ ε b u P = 1 := by
  simp only [beamDensity]
  rw [integral_div]
  exact div_self (beamNorm_pos hε hu).ne'

theorem measurable_beamDensity (hε : EnergyLaw μ ε b) :
    Measurable (Function.uncurry (beamDensity μ ε b)) := by
  have h1 : Measurable fun z : ℝ × ℝ => partitionFn μ ε b z.2 * Real.exp (b * z.1 * z.2) :=
    (hε.measurable_partitionFn.comp measurable_snd).mul
      (((measurable_fst.const_mul b).mul measurable_snd).exp)
  have h2 : Measurable (beamNorm μ ε b) := h1.stronglyMeasurable.integral_prod_right.measurable
  exact h1.div (h2.comp measurable_fst)

/-- The joint law of drift velocity and canonical momentum. -/
noncomputable def beamJoint (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (ν.prod volume).withDensity fun z => ENNReal.ofReal (beamDensity μ ε b z.1 z.2)

theorem beamMomentum_eq_map (hε : EnergyLaw μ ε b) (ν : Measure ℝ) [SFinite ν] :
    beamMomentum μ ε b ν = (beamJoint μ ε b ν).map Prod.snd := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity μ ε b z.1 z.2) :=
    (measurable_beamDensity hε).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply measurable_snd hs, beamJoint, withDensity_apply _ (measurable_snd hs), beamMomentum,
    withDensity_apply _ hs, ← lintegral_indicator (measurable_snd hs),
    lintegral_prod_symm _ (hm.indicator (measurable_snd hs)).aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun P => ?_
  by_cases hP : P ∈ s
  · simp [Set.indicator, hP]
  · simp [Set.indicator, hP]

theorem beamMomentum_isProbability (hε : EnergyLaw μ ε b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ u ∂ν, BeamFinite μ ε b u) : IsProbabilityMeasure (beamMomentum μ ε b ν) := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity μ ε b z.1 z.2) :=
    (measurable_beamDensity hε).ennreal_ofReal
  constructor
  rw [beamMomentum_eq_map hε, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, beamJoint,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ᵐ u ∂ν, ∫⁻ P, ENNReal.ofReal (beamDensity μ ε b u P) = 1 := by
    filter_upwards [hν] with u hu
    have hdi : Integrable (beamDensity μ ε b u) := hu.div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall (beamDensity_nonneg hε u)),
      integral_beamDensity hε hu, ENNReal.ofReal_one]
  rw [lintegral_congr_ae h1]
  simp

/-- An integral over `g` is the average over the drift velocities of the integral over each beam. -/
theorem integral_beamMomentum (hε : EnergyLaw μ ε b) {ν : Measure ℝ} [SFinite ν] {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hi : Integrable φ (beamMomentum μ ε b ν)) :
    Integrable (fun z : ℝ × ℝ => beamDensity μ ε b z.1 z.2 * φ z.2) (ν.prod volume) ∧
      ∫ P, φ P ∂beamMomentum μ ε b ν = ∫ u, (∫ P, beamDensity μ ε b u P * φ P) ∂ν := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity μ ε b z.1 z.2) :=
    (measurable_beamDensity hε).ennreal_ofReal
  have hfin : ∀ᵐ z ∂ν.prod volume, ENNReal.ofReal (beamDensity μ ε b z.1 z.2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hsm : ∀ z : ℝ × ℝ, (ENNReal.ofReal (beamDensity μ ε b z.1 z.2)).toReal • φ z.2
      = beamDensity μ ε b z.1 z.2 * φ z.2 := fun z => by
    rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _), smul_eq_mul]
  rw [beamMomentum_eq_map hε] at hi ⊢
  have hi2 : Integrable (fun z : ℝ × ℝ => φ z.2) (beamJoint μ ε b ν) :=
    (integrable_map_measure hφ.aestronglyMeasurable measurable_snd.aemeasurable).1 hi
  have hi3 : Integrable (fun z : ℝ × ℝ => beamDensity μ ε b z.1 z.2 * φ z.2) (ν.prod volume) := by
    have h := (integrable_withDensity_iff_integrable_smul' hm hfin).1 hi2
    simpa only [hsm] using h
  refine ⟨hi3, ?_⟩
  rw [integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable, beamJoint,
    integral_withDensity_eq_integral_toReal_smul hm hfin]
  simp only [hsm]
  exact integral_prod _ hi3

section OneBeam

variable {L : ℝ} {A A' : ℝ → ℝ} {M : ℝ}

/-- `∫ g_u(P) ⟨Z(P-A)⟩ / Z(P) dP = ⟨exp (b u A)⟩`: the shift `P → P + A` at each `x`. The energy law drops out. -/
theorem beam_shift (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    {u : ℝ} (hu : BeamFinite μ ε b u) :
    Integrable (fun P => beamDensity μ ε b u P * (meanPartitionFn μ ε b L A P / partitionFn μ ε b P)) ∧
    ∫ P, beamDensity μ ε b u P * (meanPartitionFn μ ε b L A P / partitionFn μ ε b P)
      = ∫ x, Real.exp (b * u * A x) ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have hN := beamNorm_pos hε hu
  have hZm := hε.measurable_partitionFn
  have heq : ∀ P, beamDensity μ ε b u P * (meanPartitionFn μ ε b L A P / partitionFn μ ε b P)
      = (beamNorm μ ε b u)⁻¹ * ∫ x, partitionFn μ ε b (P - A x) * Real.exp (b * u * P) ∂boxMeasure L := by
    intro P
    rw [integral_mul_const, beamDensity]
    have := (hε.partitionFn_pos P).ne'
    change _ = (beamNorm μ ε b u)⁻¹ * (meanPartitionFn μ ε b L A P * _)
    field_simp
  have hshift : ∀ x, (fun P => partitionFn μ ε b (P - A x) * Real.exp (b * u * P))
      = fun P => Real.exp (b * u * A x) * (partitionFn μ ε b (P - A x) * Real.exp (b * u * (P - A x))) := by
    intro x
    ext P
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hintx : ∀ x, Integrable fun P => partitionFn μ ε b (P - A x) * Real.exp (b * u * P) := by
    intro x
    rw [hshift x]
    exact (hu.comp_sub_right (A x)).const_mul _
  have hvalx : ∀ x, ∫ P, partitionFn μ ε b (P - A x) * Real.exp (b * u * P)
      = Real.exp (b * u * A x) * beamNorm μ ε b u := by
    intro x
    rw [hshift x, integral_const_mul,
      integral_sub_right_eq_self (fun P => partitionFn μ ε b P * Real.exp (b * u * P)) (A x)]
    rfl
  have hexpi : Integrable (fun x => Real.exp (b * u * A x)) (boxMeasure L) := by
    refine Integrable.of_bound (C := Real.exp (|b * u| * M)) ((hA.const_mul _).exp).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.2
    calc b * u * A x ≤ |b * u * A x| := le_abs_self _
      _ = |b * u| * |A x| := abs_mul _ _
      _ ≤ _ := by gcongr; exact hM x
  have hjm : Measurable fun z : ℝ × ℝ => partitionFn μ ε b (z.1 - A z.2) * Real.exp (b * u * z.1) :=
    (hZm.comp (measurable_fst.sub (hA.comp measurable_snd))).mul ((measurable_fst.const_mul (b * u)).exp)
  have hj : Integrable (fun z : ℝ × ℝ => partitionFn μ ε b (z.1 - A z.2) * Real.exp (b * u * z.1))
      (volume.prod (boxMeasure L)) := by
    rw [integrable_prod_iff' hjm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => hintx x, ?_⟩
    have hnn : ∀ P x : ℝ, ‖partitionFn μ ε b (P - A x) * Real.exp (b * u * P)‖
        = partitionFn μ ε b (P - A x) * Real.exp (b * u * P) := fun P x =>
      Real.norm_of_nonneg (mul_nonneg (hε.partitionFn_pos _).le (Real.exp_pos _).le)
    simp only [hnn, hvalx]
    exact hexpi.mul_const _
  simp_rw [heq]
  refine ⟨hj.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hj]
  simp_rw [hvalx]
  rw [integral_mul_const]
  field_simp

/-- For one beam, `∫ g_u ln (Q/Z) dP ≤ b u ⟨A⟩ + b² u² ⟨A'²⟩ / (2 k²)`, `k = 2π/L`. -/
theorem beam_bound (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hper : Function.Periodic A L)
    (hd : ∀ x, HasDerivAt A (A' x) x) (hc : Continuous A') (hM : ∀ x, |A x| ≤ M) {u : ℝ} (hu : BeamFinite μ ε b u)
    (hi : Integrable fun P => beamDensity μ ε b u P *
      (Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P))) :
    ∫ P, beamDensity μ ε b u P * (Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P))
      ≤ b * u * mean L A + (L / (2 * π)) ^ 2 / 2 * (b * u) ^ 2 * mean L (fun x => A' x ^ 2) := by
  have := boxMeasure_isProbability hL
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hA : Measurable A := hAc.measurable
  obtain ⟨hYi, hY⟩ := beam_shift hε hb hL hA hM hu
  set R : ℝ := b * u * mean L A + (L / (2 * π)) ^ 2 / 2 * (b * u) ^ 2 * mean L (fun x => A' x ^ 2) with hR
  have hcirc : ∫ x, Real.exp (b * u * A x) ∂boxMeasure L ≤ Real.exp R := by
    have h := mean_exp_le hL (f := fun x => b * u * A x) (f' := fun x => b * u * A' x)
      (fun x => by simp only [hper x]) (fun x => (hd x).const_mul (b * u)) (hc.const_mul _ |> fun h => h)
    rw [integral_boxMeasure hL]
    refine h.trans_eq ?_
    congr 1
    simp only [mul_pow, intervalIntegral.integral_const_mul, hR, mean]
    ring
  have hdi : Integrable (beamDensity μ ε b u) := hu.div_const _
  have hpt : ∀ P, beamDensity μ ε b u P * (Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P))
      ≤ Real.exp (-R) * (beamDensity μ ε b u P * (meanPartitionFn μ ε b L A P / partitionFn μ ε b P))
        + (R - 1) * beamDensity μ ε b u P := by
    intro P
    have hQ := meanPartitionFn_pos hε hb hL hA hM P
    have hZ := hε.partitionFn_pos P
    have hq : 0 < meanPartitionFn μ ε b L A P / partitionFn μ ε b P := div_pos hQ hZ
    have h1 := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-R)) hq)
    rw [Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp, Real.log_div hQ.ne' hZ.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (beamDensity_nonneg hε u P)
    nlinarith
  have h := integral_mono hi ((hYi.const_mul (Real.exp (-R))).add (hdi.const_mul (R - 1))) hpt
  refine h.trans ?_
  have h3 : ∫ P, (Real.exp (-R) * (beamDensity μ ε b u P * (meanPartitionFn μ ε b L A P / partitionFn μ ε b P))
        + (R - 1) * beamDensity μ ε b u P)
      = Real.exp (-R) * ∫ x, Real.exp (b * u * A x) ∂boxMeasure L + (R - 1) := by
    rw [integral_add (hYi.const_mul _) (hdi.const_mul _), integral_const_mul, integral_const_mul, hY,
      integral_beamDensity hε hu, mul_one]
  calc _ = _ := h3
    _ ≤ Real.exp (-R) * Real.exp R + (R - 1) := by gcongr
    _ = R := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring

end OneBeam

/-- The average over all beams: zero net current removes the mean of `A`. -/
theorem beams_bound (hε : EnergyLaw μ ε b) (hb : 0 < b) {L M : ℝ} (hL : 0 < L) {A A' : ℝ → ℝ}
    (hper : Function.Periodic A L) (hd : ∀ x, HasDerivAt A (A' x) x) (hc : Continuous A') (hM : ∀ x, |A x| ≤ M)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, BeamFinite μ ε b u)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P))
      (beamMomentum μ ε b ν)) :
    ∫ P, (Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P)) ∂beamMomentum μ ε b ν
      ≤ (L / (2 * π)) ^ 2 / 2 * b ^ 2 * (∫ u, u ^ 2 ∂ν) * mean L (fun x => A' x ^ 2) := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hφ : Measurable fun P => Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P) :=
    (measurable_meanPartitionFn hε hL hAc.measurable).log.sub hε.measurable_partitionFn.log
  obtain ⟨hj, heq⟩ := integral_beamMomentum hε hφ hi
  have hν1 : Integrable (fun u : ℝ => u) ν := by
    refine ((integrable_const (1 : ℝ)).add hν2).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, id]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]
  have hrhs : Integrable (fun u => b * u * mean L A
      + (L / (2 * π)) ^ 2 / 2 * (b * u) ^ 2 * mean L (fun x => A' x ^ 2)) ν := by
    have h1 := (hν1.const_mul b).mul_const (mean L A)
    have h2 := (hν2.const_mul ((L / (2 * π)) ^ 2 / 2 * b ^ 2)).mul_const (mean L (fun x => A' x ^ 2))
    refine (h1.add h2).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    ring
  rw [heq]
  have h := integral_mono_ae hj.integral_prod_left hrhs (by
    filter_upwards [hν, hj.prod_right_ae] with u hu hiu
    exact beam_bound hε hb hL hper hd hc hM hu hiu)
  refine h.trans_eq ?_
  have h1 : (fun u => b * u * mean L A + (L / (2 * π)) ^ 2 / 2 * (b * u) ^ 2 * mean L (fun x => A' x ^ 2))
      = fun u => b * mean L A * u + ((L / (2 * π)) ^ 2 / 2 * b ^ 2 * mean L (fun x => A' x ^ 2)) * u ^ 2 := by
    ext u
    ring
  rw [h1, integral_add (hν1.const_mul _) (hν2.const_mul _), integral_const_mul, integral_const_mul, hν0]
  ring

end WeibelThreshold
