-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SquareConsistency.lean - the penalty κ in closed form, the undisturbed start, and an example for the assumptions of the box theorem
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SquareNonrel

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

theorem log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hx)
  rwa [Real.sinh_log (by linarith)] at h

/-- `x ln (x/a) ≤ (x - a) + (x - a)²/2` for `x, a ≥ 1`. -/
theorem mul_log_div_le {x a : ℝ} (hx : 1 ≤ x) (ha : 1 ≤ a) : x * Real.log (x / a) ≤ (x - a) + (x - a) ^ 2 / 2 := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  rcases le_total a x with h | h
  · have h1 := mul_le_mul_of_nonneg_left (log_le_half_sub_inv ((one_le_div ha0).2 h)) hx0.le
    refine h1.trans ?_
    have h2 : x * ((x / a - (x / a)⁻¹) / 2) = (x - a) * (x + a) / (2 * a) := by field_simp; ring
    rw [h2, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha))]
  · have hz : 0 ≤ (a - x) / x := div_nonneg (sub_nonneg.2 h) hx0.le
    have h1 := Real.le_log_one_add_of_nonneg hz
    have h2 : 1 + (a - x) / x = (x / a)⁻¹ := by field_simp; ring
    rw [h2, Real.log_inv] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h4 : x * (2 * ((a - x) / x) / ((a - x) / x + 2)) = 2 * (a - x) * x / (a + x) := by field_simp; ring
    rw [h4, div_le_iff₀ (by positivity)] at h3
    have h5 : (x - a + (x - a) ^ 2 / 2 - x * Real.log (x / a)) * (a + x) ≥ 0 := by
      nlinarith [mul_nonneg (sq_nonneg (a - x)) (by linarith : (0 : ℝ) ≤ a + x - 2)]
    have h6 : 0 < a + x := by linarith
    nlinarith [nonneg_of_mul_nonneg_left h5 h6]

/-- The closed form used in the paper: `κ(h) = t²/2 - h` if `t ≥ 0` solves `t - ln (1 + t) = h`. -/
theorem coldPenalty_eq {t h : ℝ} (ht : 0 ≤ t) (hh : t - Real.log (1 + t) = h) : coldPenalty h = t ^ 2 / 2 - h := by
  have hval : t * h - heatSlack t = t ^ 2 / 2 - h := by
    rw [← hh, heatSlack]
    ring
  refine le_antisymm (ciSup_le fun s => ?_) (hval ▸ mul_sub_heatSlack_le h ht)
  obtain ⟨s, hs⟩ := s
  have hs0 : 0 ≤ s := hs
  have h1 := mul_log_div_le (x := 1 + s) (a := 1 + t) (by linarith) (by linarith)
  rw [Real.log_div (by linarith) (by linarith)] at h1
  simp only [heatSlack]
  rw [← hh]
  nlinarith

/-- `κ(h) = 0` for `h ≤ 0`: electrons that start hotter than the reference state cost nothing. -/
theorem coldPenalty_of_nonpos {h : ℝ} (hh : h ≤ 0) : coldPenalty h = 0 := by
  have h0 : coldPenalty 0 = 0 := by simpa using coldPenalty_eq (t := 0) (h := 0) le_rfl (by simp)
  exact le_antisymm (h0 ▸ monotone_coldPenalty hh) (coldPenalty_nonneg h)

section Reference

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {b : ℝ}

/-- The undisturbed electrons `exp (-b ε(w,P)) / Z(P)` in a box. -/
noncomputable def referenceBox (X : Type*) (b : ℝ) (z : ℝ × X × Mom 2) : ℝ :=
  Real.exp (-b * energyNR z.2.2 z.1) / partitionFn (volume : Measure (Mom 2)) energyNR b z.1

theorem referenceBox_eq (hb : 0 < b) (z : ℝ × X × Mom 2) :
    referenceBox X b z = Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / partitionFn (volume : Measure (Mom 2)) energyNR b 0 :=
  referenceState_eq 2 hb (z.1, 0, z.2.2)

theorem referenceBox_mass (hb : 0 < b) (P : ℝ) : ∫ y, referenceBox X b (P, y) ∂m.prod volume = 1 := by
  have hZ := (energyLaw_NR 2 hb).partitionFn_pos 0
  simp_rw [referenceBox_eq hb]
  have h := integral_prod_mul (μ := m) (ν := (volume : Measure (Mom 2))) (fun _ => (1 : ℝ))
    fun w => Real.exp (-(b / 2) * ‖w‖ ^ 2) / partitionFn (volume : Measure (Mom 2)) energyNR b 0
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [h, integral_div, div_eq_one_iff_eq hZ.ne']
  unfold partitionFn
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [energyNR]
  congr 1
  ring

theorem integral_gauss_two {β : ℝ} (hβ : 0 < β) : ∫ w : Mom 2, Real.exp (-(β / 2) * ‖w‖ ^ 2) = 2 * π / β := by
  have h := partitionFn_NR_two hβ 0
  simp only [partitionFn, energyNR] at h
  rw [show (2 * π / β * Real.exp (-(β / 2) * 0 ^ 2)) = 2 * π / β by simp] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  congr 1
  ring

/-- The mean of `b |w|²/2` is one: differentiate the Gaussian integral in the parameter. -/
theorem integral_sq_gauss_two (hb : 0 < b) : ∫ w : Mom 2, b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2) = 2 * π / b := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Mom 2))) (x₀ := b)
    (F := fun β w => Real.exp (-(β / 2) * ‖w‖ ^ 2)) (F' := fun β w => -(‖w‖ ^ 2 / 2) * Real.exp (-(β / 2) * ‖w‖ ^ 2))
    (bound := fun w => ‖w‖ ^ 2 * Real.exp (-(b / 4) * ‖w‖ ^ 2)) (s := Set.Ioi (b / 2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun β => by fun_prop) (integrable_gauss 2 (half_pos hb)) (by fun_prop)
    (Eventually.of_forall fun w β hβ => by
      have hβ' : b / 2 < β := hβ
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (by nlinarith [sq_nonneg ‖w‖]) (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖w‖])) (Real.exp_pos _).le (sq_nonneg _))
    (integrable_sq_gauss 2 (by linarith : 0 < b / 4))
    (Eventually.of_forall fun w β _ => by
      have h1 : HasDerivAt (fun β : ℝ => -(β / 2) * ‖w‖ ^ 2) (-(‖w‖ ^ 2 / 2)) β := by
        have := (((hasDerivAt_id β).div_const 2).neg).mul_const (‖w‖ ^ 2)
        refine this.congr_deriv ?_
        ring
      have h2 := h1.exp
      refine h2.congr_deriv ?_
      ring)
  have he : (fun β : ℝ => ∫ w : Mom 2, Real.exp (-(β / 2) * ‖w‖ ^ 2)) =ᶠ[nhds b] fun β => 2 * π / β := by
    filter_upwards [Ioi_mem_nhds hb] with β hβ
    exact integral_gauss_two hβ
  have h3 : HasDerivAt (fun β : ℝ => 2 * π / β) (-(2 * π) / b ^ 2) b := by
    have := ((hasDerivAt_inv hb.ne').const_mul (2 * π))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun β => ?_)
    · field_simp
    · exact div_eq_mul_inv _ _
  have h4 := hd.2.unique (h3.congr_of_eventuallyEq he)
  have h5 : ∀ w : Mom 2, b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2) = -b * (-(‖w‖ ^ 2 / 2) * Real.exp (-(b / 2) * ‖w‖ ^ 2)) :=
    fun w => by ring
  simp_rw [h5]
  rw [integral_const_mul, h4]
  field_simp

/-- For the undisturbed electrons `h_P = 0`, so the penalty vanishes and the numerator of the bound is the initial field energy. -/
theorem coldness_reference (hb : 0 < b) (P : ℝ) :
    coldness volume energyNR b (refEnergyNR b) m (referenceBox X b) P = 0 := by
  have hpi := Real.pi_pos
  have hZ : partitionFn (volume : Measure (Mom 2)) energyNR b 0 = 2 * π / b := by simpa using partitionFn_NR_two hb 0
  have hnorm := integral_gauss_two hb
  have hsecond := integral_sq_gauss_two hb
  have hS : entropyAt volume m (referenceBox X b) P = -1 - Real.log (2 * π / b) := by
    unfold entropyAt
    set G : Mom 2 → ℝ := fun w => (-(b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2))
      - Real.log (2 * π / b) * Real.exp (-(b / 2) * ‖w‖ ^ 2)) / (2 * π / b) with hGdef
    have h1 : ∀ y : X × Mom 2, referenceBox X b (P, y) * Real.log (referenceBox X b (P, y)) = (1 : ℝ) * G y.2 := by
      intro y
      rw [referenceBox_eq hb, hZ, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, hGdef]
      ring
    have h6 : ∫ y : X × Mom 2, (1 : ℝ) * G y.2 ∂m.prod volume = (∫ _x : X, (1 : ℝ) ∂m) * ∫ w, G w := integral_prod_mul (fun _ => (1 : ℝ)) G
    simp_rw [h1]
    rw [h6, hGdef]
    have hi1 : Integrable fun w : Mom 2 => -(b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2)) := by
      refine ((integrable_sq_gauss 2 (half_pos hb)).const_mul (-(b / 2))).congr (Eventually.of_forall fun w => ?_)
      simp only
      ring
    rw [integral_div, integral_sub hi1 ((integrable_gauss 2 (half_pos hb)).const_mul _), integral_neg, integral_const_mul, hsecond, hnorm]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
    field_simp
  rw [coldness, hS, log_partitionFn_NR_two hb, refEnergyNR]
  field_simp
  ring

/-- Mean energy of the undisturbed electrons without fields. -/
theorem kineticAt_reference (hb : 0 < b) (P : ℝ) :
    kineticAt volume energyNR m (fun _ => 0) (referenceBox X b) P = refEnergyNR b P := by
  have hpi := Real.pi_pos
  have hZ : partitionFn (volume : Measure (Mom 2)) energyNR b 0 = 2 * π / b := by simpa using partitionFn_NR_two hb 0
  set G : Mom 2 → ℝ := fun w => (1 / b * (b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2)) + P ^ 2 / 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2)) / (2 * π / b) with hG
  have h1 : ∀ y : X × Mom 2, energyNR y.2 (P - 0) * referenceBox X b (P, y) = (1 : ℝ) * G y.2 := by
    intro y
    rw [referenceBox_eq hb, hZ, energyNR, hG, sub_zero]
    field_simp
  have h6 : ∫ y : X × Mom 2, (1 : ℝ) * G y.2 ∂m.prod volume = (∫ _x : X, (1 : ℝ) ∂m) * ∫ w, G w := integral_prod_mul (fun _ => (1 : ℝ)) G
  unfold kineticAt
  simp_rw [h1]
  have hi1 : Integrable fun w : Mom 2 => 1 / b * (b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2)) := by
    refine ((integrable_sq_gauss 2 (half_pos hb)).const_mul (1 / 2)).congr (Eventually.of_forall fun w => ?_)
    simp only
    field_simp
  rw [h6, hG, integral_div, integral_add hi1 ((integrable_gauss 2 (half_pos hb)).const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_gauss_two hb, integral_gauss_two hb]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, refEnergyNR]
  field_simp

/-- For the undisturbed electrons without magnetic field the budget is the initial field energy. -/
theorem boxBudget_reference (hb : 0 < b) (g : Measure ℝ) (Em0 : ℝ) :
    boxBudget volume energyNR b g m Em0 (fun _ => 0) (referenceBox X b) = Em0 := by
  have h1 : ∀ P, entropyAt volume m (referenceBox X b) P + Real.log (partitionFn (volume : Measure (Mom 2)) energyNR b P)
      = -b * refEnergyNR b P := by
    intro P
    have h := coldness_reference (m := m) hb P
    unfold coldness at h
    linarith
  unfold boxBudget
  simp_rw [h1, kineticAt_reference hb]
  rw [integral_const_mul]
  field_simp
  ring

/-- **Only the electric field is disturbed.** Nonrelativistic beams start in the undisturbed state without magnetic field. If `(k₁ λ)² > b ⟨u²⟩`,
the field energy never exceeds `Em(0) / (1 - b ⟨u²⟩ / (k₁ λ)²)`, however large the initial electric field is. -/
theorem square_threshold_undisturbed (hb : 0 < b) {L₁ L₂ ℓ lam : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hA0 : A 0 = fun _ => 0) (hρ0 : ρ 0 = referenceBox (ℝ × ℝ) b)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ Em 0 / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  have h0 : ∀ P, coldPenalty (coldness volume energyNR b (refEnergyNR b) (rectMeasure L₁ L₂) (ρ 0) P) = 0 := by
    intro P
    rw [hρ0, coldness_reference hb]
    exact coldPenalty_of_nonpos le_rfl
  have h := square_threshold_nonrelativistic hb h₁ h₂ hℓ₁ hℓ₂ hν2 hν0 hsol (by simp_rw [h0]; exact integrable_zero _ _ _) hthr ht
  simp_rw [h0] at h
  rw [hA0, hρ0, boxBudget_reference hb] at h
  simpa using h

/-- The assumptions of the box theorem can be met: the undisturbed plasma at rest satisfies `IsBoxEvolution` for all times. -/
theorem exists_box_evolution {L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun u => u ^ 2) ν) :
    IsBoxEvolution (volume : Measure (Mom 2)) energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam Set.univ
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => referenceBox (ℝ × ℝ) b) := by
  have hε := energyLaw_NR 2 hb
  have hgp := beamMomentum_isProbability hε (Eventually.of_forall (beamFinite_NR 2 hb) : ∀ᵐ u ∂ν, _)
  have := rectMeasure_isProbability h₁ h₂
  set g := beamMomentum (volume : Measure (Mom 2)) energyNR b ν
  set m := rectMeasure L₁ L₂
  set Z0 := partitionFn (volume : Measure (Mom 2)) energyNR b 0
  have hZ0 : 0 < Z0 := hε.partitionFn_pos 0
  have hfun : referenceBox (ℝ × ℝ) b = fun z => Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0 := funext (referenceBox_eq hb)
  have hG := (integrable_gauss 2 (half_pos hb)).div_const Z0
  have hG2 := (integrable_sq_gauss 2 (half_pos hb)).div_const Z0
  have hP2 := integrable_sq_beamMomentum_NR 2 hb hν2
  refine ⟨Set.mem_univ _, fun t _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun t _ => ?_, fun t _ => ?_, fun t _ => le_rfl, fun t _ => Eventually.of_forall fun P => le_rfl⟩
  · rw [hfun]
    fun_prop
  · intro z
    rw [hfun]
    positivity
  · exact Eventually.of_forall fun P => referenceBox_mass hb P
  · have h1 : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ‖z.2.2‖ ^ 2 * Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0) (g.prod (m.prod volume)) :=
      (hG2.comp_snd m).comp_snd g
    have h2 : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => z.1 ^ 2 * (Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0)) (g.prod (m.prod volume)) :=
      hP2.mul_prod (hG.comp_snd m)
    refine ((h1.add h2).div_const 2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, referenceBox_eq hb, energyNR, sub_zero]
    ring
  · have h1 : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ‖z.2.2‖ ^ 2 * Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0) (g.prod (m.prod volume)) :=
      (hG2.comp_snd m).comp_snd g
    have h2 : Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => Real.exp (-(b / 2) * ‖z.2.2‖ ^ 2) / Z0) (g.prod (m.prod volume)) :=
      (hG.comp_snd m).comp_snd g
    refine ((h1.const_mul (-(b / 2))).sub (h2.const_mul (Real.log Z0))).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, referenceBox_eq hb]
    rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
    ring
  · exact ⟨continuous_const, continuous_const, continuous_const, fun x y => hasDerivAt_const x (0 : ℝ), fun x y => hasDerivAt_const y (0 : ℝ),
      fun _ _ => rfl, fun _ _ => rfl⟩
  · simp

end Reference

end WeibelThreshold
