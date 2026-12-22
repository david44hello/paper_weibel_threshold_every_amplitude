-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SquareThreshold.lean - the exact threshold in a rectangular box
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.SquareBox
public import WeibelThreshold.Consistency

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

/-! ### The exponential mean on the rectangle -/

theorem IsPotential.bounded {L₁ L₂ : ℝ} {A Ax Ay : ℝ × ℝ → ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) :
    ∃ M, ∀ x, |A x| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L₂))).exists_bound_of_continuousOn
    hA.cont.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨x', hx', hxx⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => A (s, x.2)) (fun s => hA.per_x s x.2) h₁ x.1
  obtain ⟨y', hy', hyy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => A (x', s)) (fun s => hA.per_y x' s) h₂ x.2
  have h : A x = A (x', y') := hxx.trans hyy
  rw [h]
  exact hM _ ⟨Set.Ico_subset_Icc_self hx', Set.Ico_subset_Icc_self hy'⟩

theorem IsPotential.sub_const {L₁ L₂ : ℝ} {A Ax Ay : ℝ × ℝ → ℝ} (hA : IsPotential L₁ L₂ A Ax Ay) (c : ℝ) :
    IsPotential L₁ L₂ (fun x => A x - c) Ax Ay where
  cont := hA.cont.sub continuous_const
  cont_x := hA.cont_x
  cont_y := hA.cont_y
  deriv_x x y := (hA.deriv_x x y).sub_const c
  deriv_y x y := (hA.deriv_y x y).sub_const c
  per_x x y := by rw [hA.per_x]
  per_y x y := by rw [hA.per_y]

theorem integrable_exp_mul {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {A : X → ℝ} {M : ℝ} (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (s : ℝ) : Integrable (fun x => Real.exp (s * A x)) m := by
  refine Integrable.of_bound (C := Real.exp (|s| * M)) ((hA.const_mul _).exp).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.2
  calc s * A x ≤ |s * A x| := le_abs_self _
    _ = |s| * |A x| := abs_mul _ _
    _ ≤ _ := by gcongr; exact hM x

/-- If `(θ s)² ⟨|∇A|²⟩ / k₁² ≤ θ² - 1` with `θ ≥ 1` and `A` has zero mean, then `θ ln ⟨exp (s A)⟩ ≤ θ - 1`. -/
theorem mul_log_mean_exp_le {L₁ L₂ ℓ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ) {A Ax Ay : ℝ × ℝ → ℝ}
    (hA : IsPotential L₁ L₂ A Ax Ay) (hA0 : ∫ x, A x ∂rectMeasure L₁ L₂ = 0) {θ s : ℝ} (hθ : 1 ≤ θ)
    (hs : (θ * s) ^ 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂) ≤ θ ^ 2 - 1) :
    θ * Real.log (∫ x, Real.exp (s * A x) ∂rectMeasure L₁ L₂) ≤ θ - 1 := by
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨M, hM⟩ := hA.bounded h₁ h₂
  have hAm := hA.cont.measurable
  have hei := integrable_exp_mul (m := rectMeasure L₁ L₂) hAm hM s
  set J := ∫ x, Real.exp (s * A x) ∂rectMeasure L₁ L₂ with hJ
  have hJ0 : 0 < J := integral_exp_pos hei
  set q : ℝ × ℝ → ℝ := fun x => Real.exp (s * A x) / J with hq
  have hqm : Measurable q := (hAm.const_mul s).exp.div_const J
  have hq0 : ∀ x, 0 < q x := fun x => div_pos (Real.exp_pos _) hJ0
  have hlog : ∀ x, Real.log (q x) = s * A x - Real.log J := fun x => by
    rw [hq, Real.log_div (Real.exp_pos _).ne' hJ0.ne', Real.log_exp]
  have hqi : Integrable q (rectMeasure L₁ L₂) := hei.div_const J
  have hqAi : Integrable (fun x => q x * A x) (rectMeasure L₁ L₂) := by
    refine (hqi.mul_const M).mono' (hqm.mul hAm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hq0 x).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM x) (hq0 x).le
  have hmass : ∫ x, q x ∂rectMeasure L₁ L₂ = 1 := by
    rw [hq, integral_div]
    exact div_self hJ0.ne'
  have hent : ∀ x, q x * Real.log (q x) = s * (q x * A x) - Real.log J * q x := fun x => by rw [hlog]; ring
  have hd : IsDensity (rectMeasure L₁ L₂) q := by
    refine ⟨hqm, fun x => (hq0 x).le, hmass, ?_⟩
    simp_rw [hent]
    exact (hqAi.const_mul s).sub (hqi.const_mul _)
  have hD : entropy (rectMeasure L₁ L₂) q = s * ∫ x, q x * A x ∂rectMeasure L₁ L₂ - Real.log J := by
    unfold entropy
    simp_rw [hent]
    rw [integral_sub (hqAi.const_mul s) (hqi.const_mul _), integral_const_mul, integral_const_mul, hmass, mul_one]
  have hD0 : 0 ≤ entropy (rectMeasure L₁ L₂) q := by
    have h := hd.gibbs (u := fun _ => 0) measurable_const (K := 0) (fun x => by simp)
    simpa using h
  have hqb : ∀ x, |q x| ≤ Real.exp (|s| * M) / J := fun x => by
    rw [abs_of_pos (hq0 x), hq]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hJ0.le
    calc s * A x ≤ |s * A x| := le_abs_self _
      _ = |s| * |A x| := abs_mul _ _
      _ ≤ _ := by gcongr; exact hM x
  have hpair := pairing_le h₁ h₂ hA hA0 hℓ₁ hℓ₂ hd hqb
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂
  set D := entropy (rectMeasure L₁ L₂) q
  set y := ∫ x, q x * A x ∂rectMeasure L₁ L₂
  have h3 : (θ * s * y) ^ 2 ≤ (θ * (1 + D) - 1) ^ 2 := by
    have h4 : (θ * s) ^ 2 * y ^ 2 ≤ (θ * s) ^ 2 * ((2 * D + D ^ 2) * S) := mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
    have h5 : (θ * s) ^ 2 * ((2 * D + D ^ 2) * S) ≤ (2 * D + D ^ 2) * (θ ^ 2 - 1) :=
      le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * D + D ^ 2))
    nlinarith [sq_nonneg (θ - 1 - D)]
  have h6 : 0 ≤ θ * (1 + D) - 1 := by nlinarith
  have h7 : θ * s * y ≤ θ * (1 + D) - 1 := (le_abs_self _).trans (abs_le_of_sq_le_sq h3 h6)
  have h8 : Real.log J = s * y - D := by linarith
  rw [h8]
  nlinarith

/-! ### One beam -/

section OneBeam

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {A : X → ℝ} {M : ℝ}

theorem beamDensity_pos (hε : EnergyLaw μ ε b) {u : ℝ} (hu : BeamFinite μ ε b u) (P : ℝ) : 0 < beamDensity μ ε b u P :=
  div_pos (mul_pos (hε.partitionFn_pos P) (Real.exp_pos _)) (beamNorm_pos hε hu)

/-- One beam with drift `u`, heated by the factor `θ`. `v` is a velocity for which the shift inequality `hshift` holds. -/
theorem beam_release_ge (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) (hεb : EnergyLaw μ ε b) (hε : EnergyLaw μ ε (b / θ)) {u v : ℝ}
    (hu : BeamFinite μ ε b u) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    (hshift : ∀ a, Integrable (fun P => beamDensity μ ε b u P * (partitionFn μ ε (b / θ) (P - a) / partitionFn μ ε (b / θ) P)) ∧
      ∫ P, beamDensity μ ε b u P * (partitionFn μ ε (b / θ) (P - a) / partitionFn μ ε (b / θ) P) ≤ Real.exp (b / θ * v * a))
    (hP : Integrable fun P => beamDensity μ ε b u P * |P|) {c : ℝ → ℝ} (hc : Integrable fun P => beamDensity μ ε b u P * c P)
    {Φ : ℝ → ℝ} (hΦ : Integrable fun P => beamDensity μ ε b u P * Φ P) {w : ℝ}
    (hle : ∀ᵐ P, -(w + θ * c P + θ * (Real.log (shiftedPartition μ ε (b / θ) m A P) - Real.log (partitionFn μ ε (b / θ) P))) ≤ Φ P) :
    -(w + θ * (∫ P, beamDensity μ ε b u P * c P) + θ * Real.log (∫ x, Real.exp (b / θ * v * A x) ∂m))
      ≤ ∫ P, beamDensity μ ε b u P * Φ P := by
  have hθ0 : 0 < θ := by linarith
  have hβ : 0 < b / θ := div_pos hb hθ0
  set β := b / θ with hβdef
  have hdi : Integrable (beamDensity μ ε b u) := hu.div_const _
  have hd0 := beamDensity_nonneg hεb u
  have hdm : Measurable (beamDensity μ ε b u) := (measurable_beamDensity hεb).comp (measurable_const.prodMk measurable_id)
  have hZm := hε.measurable_partitionFn
  have hQm := measurable_shiftedPartition (m := m) hε hA
  set R : ℝ → ℝ := fun P => Real.log (shiftedPartition μ ε β m A P) - Real.log (partitionFn μ ε β P) with hR
  have hRi : Integrable fun P => beamDensity μ ε b u P * R P := by
    refine ((hP.const_mul (β * M)).add (hdi.const_mul (β * M * (M + 1)))).mono' (hdm.mul (hQm.log.sub hZm.log)).aestronglyMeasurable
      (Eventually.of_forall fun P => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hd0 P), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (abs_log_ratio_le (m := m) hε hβ hA hM P) (hd0 P)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  -- the shifted average
  set J := ∫ x, Real.exp (β * v * A x) ∂m with hJ
  have hexp := integrable_exp_mul (m := m) hA hM (β * v)
  have hJ0 : 0 < J := integral_exp_pos hexp
  set H : ℝ × X → ℝ := fun z => beamDensity μ ε b u z.1 * (partitionFn μ ε β (z.1 - A z.2) / partitionFn μ ε β z.1) with hH
  have hHm : Measurable H := (hdm.comp measurable_fst).mul
    ((hZm.comp (measurable_fst.sub (hA.comp measurable_snd))).div (hZm.comp measurable_fst))
  have hH0 : ∀ z, 0 ≤ H z := fun z => mul_nonneg (hd0 _) (div_nonneg (hε.partitionFn_pos _).le (hε.partitionFn_pos _).le)
  have hHi : Integrable H (volume.prod m) := by
    rw [integrable_prod_iff' hHm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (hshift (A x)).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hH0 _)]
    refine hexp.mono' (hHm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun P => hH0 _)]
    exact (hshift (A x)).2
  have hfib : ∀ P, ∫ x, H (P, x) ∂m = beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) := by
    intro P
    simp only [hH]
    rw [integral_const_mul, integral_div]
    rfl
  have hYi : Integrable fun P => beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) := by
    simpa only [hfib] using hHi.integral_prod_left
  have hY : ∫ P, beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) ≤ J := by
    have h1 : ∫ P, beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) = ∫ x, (∫ P, H (P, x)) ∂m := by
      rw [← integral_prod_symm _ hHi, integral_prod _ hHi]
      exact integral_congr_ae (Eventually.of_forall fun P => (hfib P).symm)
    rw [h1]
    exact integral_mono hHi.integral_prod_right hexp fun x => (hshift (A x)).2
  have hRle : ∫ P, beamDensity μ ε b u P * R P ≤ Real.log J := by
    have hpt : ∀ P, beamDensity μ ε b u P * R P
        ≤ J⁻¹ * (beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P)) + (Real.log J - 1) * beamDensity μ ε b u P := by
      intro P
      have hQ := shiftedPartition_pos (m := m) hε hβ hA hM P
      have hZ := hε.partitionFn_pos P
      have hq := div_pos hQ hZ
      have h1 := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.2 hJ0) hq)
      rw [Real.log_mul (inv_pos.2 hJ0).ne' hq.ne', Real.log_inv, Real.log_div hQ.ne' hZ.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hd0 P)
      simp only [hR]
      nlinarith
    have h := integral_mono hRi ((hYi.const_mul J⁻¹).add (hdi.const_mul (Real.log J - 1))) hpt
    have h3 : ∫ P, (J⁻¹ * (beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P))
        + (Real.log J - 1) * beamDensity μ ε b u P) = J⁻¹ * (∫ P, beamDensity μ ε b u P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P))
          + (Real.log J - 1) := by
      rw [integral_add (hYi.const_mul _) (hdi.const_mul _), integral_const_mul, integral_const_mul, integral_beamDensity hεb hu, mul_one]
    calc _ ≤ _ := h
      _ = _ := h3
      _ ≤ J⁻¹ * J + (Real.log J - 1) := by gcongr
      _ = _ := by rw [inv_mul_cancel₀ hJ0.ne']; ring
  have hleft : ∫ P, beamDensity μ ε b u P * -(w + θ * c P + θ * R P)
      = -(w + θ * (∫ P, beamDensity μ ε b u P * c P) + θ * ∫ P, beamDensity μ ε b u P * R P) := by
    have h1 : (fun P => beamDensity μ ε b u P * -(w + θ * c P + θ * R P))
        = fun P => -(w * beamDensity μ ε b u P + θ * (beamDensity μ ε b u P * c P) + θ * (beamDensity μ ε b u P * R P)) := by
      ext P
      ring
    have h12 : Integrable fun P => w * beamDensity μ ε b u P + θ * (beamDensity μ ε b u P * c P) := (hdi.const_mul w).add (hc.const_mul θ)
    rw [h1, integral_neg, integral_add h12 (hRi.const_mul θ), integral_add (hdi.const_mul w) (hc.const_mul θ), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_beamDensity hεb hu, mul_one]
  have hlefti : Integrable fun P => beamDensity μ ε b u P * -(w + θ * c P + θ * R P) := by
    refine ((((hdi.const_mul w).add (hc.const_mul θ)).add (hRi.const_mul θ)).neg).congr (Eventually.of_forall fun P => ?_)
    simp only [Pi.neg_apply, Pi.add_apply]
    ring
  have h := integral_mono_ae hlefti hΦ (by
    filter_upwards [hle] with P hP'
    exact mul_le_mul_of_nonneg_left hP' (hd0 P))
  rw [hleft] at h
  have := mul_le_mul_of_nonneg_left hRle hθ0.le
  linarith

/-- A property that holds for `g`-almost every `P` holds for Lebesgue-almost every `P`, because `g` has a positive density. -/
theorem ae_of_ae_beamMomentum (hε : EnergyLaw μ ε b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, BeamFinite μ ε b u)
    {p : ℝ → Prop} (hp : ∀ᵐ P ∂beamMomentum μ ε b ν, p P) : ∀ᵐ P, p P := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity μ ε b z.1 z.2) := (measurable_beamDensity hε).ennreal_ofReal
  have hm2 : Measurable fun P : ℝ => ∫⁻ u, ENNReal.ofReal (beamDensity μ ε b u P) ∂ν := hm.lintegral_prod_left'
  refine (withDensity_absolutelyContinuous' hm2.aemeasurable (Eventually.of_forall fun P => ?_)).ae_le hp
  intro h0
  have hm3 : Measurable fun u : ℝ => ENNReal.ofReal (beamDensity μ ε b u P) := hm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_eq_zero_iff hm3] at h0
  have : ∀ᵐ u ∂ν, False := by
    filter_upwards [h0, hν] with u h1 h2
    have h3 := beamDensity_pos hε h2 P
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
    linarith
  rw [ae_iff] at this
  simp at this

end OneBeam

end WeibelThreshold
