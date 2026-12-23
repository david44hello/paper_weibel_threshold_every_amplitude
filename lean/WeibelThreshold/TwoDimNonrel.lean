-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TwoDimNonrel.lean - the exact threshold in two dimensions for nonrelativistic beams, with the numerator `𝒩` of the paper
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Bridge
public import WeibelThreshold.Elementary
public import WeibelThreshold.SquareConsistency

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-! ### The density in the box at one value of `P` -/

section Position

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- The density in the box, `p(x) = ∫ r(x, w) dw`. -/
noncomputable def positionDensity (r : X × Mom 2 → ℝ) (x : X) : ℝ := ∫ w, r (x, w)

/-- At one point of the box: `p ln p ≤ ∫ s ln s dw + β ∫ (|w|²/2) s dw + p ln (2π/β)` with `p = ∫ s dw`. -/
theorem position_entropy_at {s : Mom 2 → ℝ} {β : ℝ} (hβ : 0 < β) (h0 : ∀ w, 0 ≤ s w) (hi : Integrable s)
    (he : Integrable fun w => ‖w‖ ^ 2 / 2 * s w) (hs : Integrable fun w => s w * Real.log (s w)) :
    (∫ w, s w) * Real.log (∫ w, s w)
      ≤ (∫ w, s w * Real.log (s w)) + β * (∫ w, ‖w‖ ^ 2 / 2 * s w) + Real.log (2 * π / β) * ∫ w, s w := by
  have hpi := Real.pi_pos
  rcases (integral_nonneg h0 : 0 ≤ ∫ w, s w).eq_or_lt with h | h
  · have h1 : s =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg h0 hi).1 h.symm
    have h2 : ∫ w, s w * Real.log (s w) = 0 := integral_eq_zero_of_ae (h1.mono fun w hw => by simp [hw])
    have h3 : ∫ w, ‖w‖ ^ 2 / 2 * s w = 0 := integral_eq_zero_of_ae (h1.mono fun w hw => by simp [hw])
    rw [← h, h2, h3]
    simp
  · set q := ∫ w, s w with hq
    have hform : ∀ w, s w / q * Real.log (s w / q) = q⁻¹ * (s w * Real.log (s w)) - Real.log q * q⁻¹ * s w := by
      intro w
      rcases (h0 w).eq_or_lt with hw | hw
      · simp [← hw]
      · rw [Real.log_div hw.ne' h.ne']
        ring
    have hE : ∀ w : Mom 2, ‖w‖ ^ 2 / 2 * (s w / q) = q⁻¹ * (‖w‖ ^ 2 / 2 * s w) := fun w => by ring
    have hG : (fun w : Mom 2 => Real.exp (-β * (‖w‖ ^ 2 / 2))) = fun w => Real.exp (-(β / 2) * ‖w‖ ^ 2) := by
      ext w
      congr 1
      ring
    have hf := fiber_free_energy (κ := (volume : Measure (Mom 2))) (r := fun w => s w / q) (E := fun w => ‖w‖ ^ 2 / 2) (β := β)
      (Q := 2 * π / β) (fun w => div_nonneg (h0 w) h.le) (by rw [integral_div, ← hq, div_self h.ne'])
      (by simp_rw [hE]; exact he.const_mul _) (by simp_rw [hform]; exact (hs.const_mul _).sub (hi.const_mul _))
      (by rw [hG]; exact integrable_gauss 2 (half_pos hβ)) (by rw [hG]; exact integral_gauss_two hβ) (by positivity)
    simp_rw [hform, hE] at hf
    rw [integral_sub (hs.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, ← hq] at hf
    have h4 := mul_le_mul_of_nonneg_left hf h.le
    have h5 : q * (q⁻¹ * (∫ w, s w * Real.log (s w)) - Real.log q * q⁻¹ * q + β * (q⁻¹ * ∫ w, ‖w‖ ^ 2 / 2 * s w) + Real.log (2 * π / β))
        = (∫ w, s w * Real.log (s w)) - q * Real.log q + β * (∫ w, ‖w‖ ^ 2 / 2 * s w) + Real.log (2 * π / β) * q := by
      field_simp
    rw [mul_zero, h5] at h4
    linarith

theorem neg_one_le_mul_log {q : ℝ} (hq : 0 ≤ q) : -1 ≤ q * Real.log q := by
  rcases hq.eq_or_lt with h | h
  · simp [← h]
  · have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) hq
    have h2 : q * (1 - q⁻¹) = q - 1 := by field_simp
    linarith

variable [IsProbabilityMeasure m] {r : X × Mom 2 → ℝ}

/-- The density in the box is a probability density with finite entropy `D`, and `D ≤ S + β K⊥ + ln (2π/β)` for every `β > 0`. -/
theorem position_entropy (hrm : Measurable r) (h0 : ∀ y, 0 ≤ r y) (h1 : ∫ y, r y ∂m.prod volume = 1)
    (he : Integrable (fun y : X × Mom 2 => ‖y.2‖ ^ 2 / 2 * r y) (m.prod volume)) (hs : Integrable (fun y => r y * Real.log (r y)) (m.prod volume)) :
    IsDensity m (positionDensity r) ∧ ∀ β : ℝ, 0 < β → entropy m (positionDensity r)
      ≤ ∫ y, r y * Real.log (r y) ∂m.prod volume + β * ∫ y, ‖y.2‖ ^ 2 / 2 * r y ∂m.prod volume + Real.log (2 * π / β) := by
  have hri : Integrable r (m.prod volume) := by
    by_contra hcon
    rw [integral_undef hcon] at h1
    exact zero_ne_one h1
  set p := positionDensity r with hp
  have hpm : Measurable p := hrm.stronglyMeasurable.integral_prod_right'.measurable
  have hp0 : ∀ x, 0 ≤ p x := fun x => integral_nonneg fun w => h0 (x, w)
  have hp1 : ∫ x, p x ∂m = 1 := by rw [← h1, integral_prod _ hri]; rfl
  have hpi : Integrable p m := hri.integral_prod_left
  set F : ℝ → X → ℝ := fun β x => (∫ w, r (x, w) * Real.log (r (x, w))) + β * (∫ w, ‖w‖ ^ 2 / 2 * r (x, w)) + Real.log (2 * π / β) * p x with hF
  have hi1 : Integrable (fun x => ∫ w, r (x, w) * Real.log (r (x, w))) m := hs.integral_prod_left
  have hi2 : Integrable (fun x => ∫ w : Mom 2, ‖w‖ ^ 2 / 2 * r (x, w)) m := he.integral_prod_left
  have hFi : ∀ β, Integrable (F β) m := fun β => (hi1.add (hi2.const_mul β)).add (hpi.const_mul _)
  have hle : ∀ β : ℝ, 0 < β → ∀ᵐ x ∂m, p x * Real.log (p x) ≤ F β x := by
    intro β hβ
    filter_upwards [hri.prod_right_ae, he.prod_right_ae, hs.prod_right_ae] with x hx1 hx2 hx3
    exact position_entropy_at hβ (fun w => h0 (x, w)) hx1 hx2 hx3
  have hent : Integrable (fun x => p x * Real.log (p x)) m := by
    refine ((hFi 1).norm.add (integrable_const (1 : ℝ))).mono' (hpm.mul hpm.log).aestronglyMeasurable ?_
    filter_upwards [hle 1 one_pos] with x hx
    have h2 := neg_one_le_mul_log (hp0 x)
    have h3 := le_abs_self (F 1 x)
    have h4 := abs_nonneg (F 1 x)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨hpm, hp0, hp1, hent⟩, fun β hβ => ?_⟩
  have h2 := integral_mono_ae hent (hFi β) (hle β hβ)
  have h3 : ∫ x, F β x ∂m = ∫ y, r y * Real.log (r y) ∂m.prod volume + β * ∫ y, ‖y.2‖ ^ 2 / 2 * r y ∂m.prod volume + Real.log (2 * π / β) := by
    have h12 : Integrable (fun x => (∫ w, r (x, w) * Real.log (r (x, w))) + β * ∫ w : Mom 2, ‖w‖ ^ 2 / 2 * r (x, w)) m := hi1.add (hi2.const_mul β)
    simp only [hF]
    rw [integral_add h12 (hpi.const_mul _), integral_add hi1 (hi2.const_mul β), integral_const_mul, integral_const_mul, hp1, mul_one,
      integral_prod _ hs, integral_prod _ he]
  exact h2.trans_eq h3

/-- **Heating.** The kinetic energy in the plane is at least `e^{D - h} / b`, where `D` is the entropy of the density in the box and
`h ≥ S + ln (2πe/b)`. -/
theorem exp_le_kinetic {b h : ℝ} (hb : 0 < b) (hrm : Measurable r) (h0 : ∀ y, 0 ≤ r y) (h1 : ∫ y, r y ∂m.prod volume = 1)
    (he : Integrable (fun y : X × Mom 2 => ‖y.2‖ ^ 2 / 2 * r y) (m.prod volume)) (hs : Integrable (fun y => r y * Real.log (r y)) (m.prod volume))
    (hh : ∫ y, r y * Real.log (r y) ∂m.prod volume + Real.log (2 * π * Real.exp 1 / b) ≤ h) :
    Real.exp (entropy m (positionDensity r) - h) ≤ b * ∫ y, ‖y.2‖ ^ 2 / 2 * r y ∂m.prod volume := by
  have hpi := Real.pi_pos
  set D := entropy m (positionDensity r)
  set K := ∫ y, ‖y.2‖ ^ 2 / 2 * r y ∂m.prod volume
  have hβ : 0 < b * Real.exp (h - D) := mul_pos hb (Real.exp_pos _)
  have h2 := (position_entropy hrm h0 h1 he hs).2 _ hβ
  have h3 : Real.log (2 * π / (b * Real.exp (h - D))) = Real.log (2 * π / b) - (h - D) := by
    rw [← div_div, Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log (2 * π * Real.exp 1 / b) = Real.log (2 * π / b) + 1 := by
    rw [show 2 * π * Real.exp 1 / b = 2 * π / b * Real.exp 1 by ring, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [h3] at h2
  rw [h4] at hh
  have h5 : 1 ≤ b * Real.exp (h - D) * K := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (D - h)).le
  have h7 : Real.exp (D - h) * (b * Real.exp (h - D) * K) = Real.exp (D - h) * Real.exp (h - D) * (b * K) := by ring
  rw [h7, ← Real.exp_add, show D - h + (h - D) = 0 by ring, Real.exp_zero, mul_one, one_mul] at h6
  exact h6

theorem IsDensity.entropy_nonneg {q : X → ℝ} (hq : IsDensity m q) : 0 ≤ entropy m q := by
  have h := hq.gibbs (u := fun _ => 0) measurable_const (K := 0) (fun x => by simp)
  simpa using h

end Position

/-! ### The electrons with one canonical momentum -/

theorem mul_numeratorNR {b : ℝ} (hb : 0 < b) (g : Measure ℝ) (m : Measure (ℝ × ℝ)) (Em0 : ℝ) (A₀ : ℝ × ℝ → ℝ) (ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ) :
    b * numeratorNR b g m Em0 A₀ ρ₀ = b * (Em0 + ∫ P, kineticAt volume energyNR m A₀ ρ₀ P ∂g) - b / 2 * (∫ P, P ^ 2 ∂g)
      - (∫ P, Real.exp (-coldnessNR b m ρ₀ P) ∂g) + ∫ P, kappaNR (coldnessNR b m ρ₀ P) ∂g := by
  unfold numeratorNR
  field_simp

theorem coldnessNR_eq {b : ℝ} (hb : 0 < b) (m : Measure (ℝ × ℝ)) (ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ) (P : ℝ) :
    coldnessNR b m ρ₀ P = coldness volume energyNR b (refEnergyNR b) m ρ₀ P := (coldness_NR hb ρ₀ P).symm

section Fiber

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {A : X → ℝ} {ρ : ℝ × X × Mom 2 → ℝ} {P : ℝ}

/-- The kinetic energy at one `P` splits into the energy in the plane and the energy along the ignorable direction, and both converge. -/
theorem kinetic_split (hρ : Measurable ρ) (hA : Measurable A) (h0 : ∀ z, 0 ≤ ρ z)
    (he : Integrable (fun y : X × Mom 2 => energyNR y.2 (P - A y.1) * ρ (P, y)) (m.prod volume)) :
    Integrable (fun y : X × Mom 2 => ‖y.2‖ ^ 2 / 2 * ρ (P, y)) (m.prod volume) ∧
      Integrable (fun y : X × Mom 2 => (P - A y.1) ^ 2 / 2 * ρ (P, y)) (m.prod volume) ∧
      kineticAt volume energyNR m A ρ P
        = ∫ y, ‖y.2‖ ^ 2 / 2 * ρ (P, y) ∂m.prod volume + ∫ y, (P - A y.1) ^ 2 / 2 * ρ (P, y) ∂m.prod volume := by
  have hr : Measurable fun y : X × Mom 2 => ρ (P, y) := hρ.comp (measurable_const.prodMk measurable_id)
  have hAy : Measurable fun y : X × Mom 2 => (P - A y.1) ^ 2 / 2 := ((measurable_const.sub (hA.comp measurable_fst)).pow_const 2).div_const 2
  have hwy : Measurable fun y : X × Mom 2 => ‖y.2‖ ^ 2 / 2 := (measurable_snd.norm.pow_const 2).div_const 2
  have h1 : Integrable (fun y : X × Mom 2 => ‖y.2‖ ^ 2 / 2 * ρ (P, y)) (m.prod volume) := by
    refine he.mono' (hwy.mul hr).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 _))]
    refine mul_le_mul_of_nonneg_right ?_ (h0 _)
    unfold energyNR
    linarith [sq_nonneg (P - A y.1)]
  have h2 : Integrable (fun y : X × Mom 2 => (P - A y.1) ^ 2 / 2 * ρ (P, y)) (m.prod volume) := by
    refine he.mono' (hAy.mul hr).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (h0 _))]
    refine mul_le_mul_of_nonneg_right ?_ (h0 _)
    unfold energyNR
    linarith [sq_nonneg ‖y.2‖]
  refine ⟨h1, h2, ?_⟩
  rw [← integral_add h1 h2]
  unfold kineticAt
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [energyNR]
  ring

variable [IsProbabilityMeasure m] {b : ℝ}

/-- `e^{-h_P} ≤ b K_P`: cold electrons with one canonical momentum still have the energy that their entropy requires. -/
theorem exp_neg_le_kinetic (hb : 0 < b) (hρ : Measurable ρ) (hA : Measurable A) (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ y, ρ (P, y) ∂m.prod volume = 1)
    (he : Integrable (fun y : X × Mom 2 => energyNR y.2 (P - A y.1) * ρ (P, y)) (m.prod volume))
    (hs : Integrable (fun y : X × Mom 2 => ρ (P, y) * Real.log (ρ (P, y))) (m.prod volume)) :
    Real.exp (-(entropyAt volume m ρ P + Real.log (2 * π * Real.exp 1 / b))) ≤ b * kineticAt volume energyNR m A ρ P := by
  have hr : Measurable fun y : X × Mom 2 => ρ (P, y) := hρ.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi1, _, hsum⟩ := kinetic_split hρ hA h0 he
  have h2 := exp_le_kinetic hb hr (fun y => h0 (P, y)) h1 hi1 hs le_rfl
  have hD := (position_entropy hr (fun y => h0 (P, y)) h1 hi1 hs).1.entropy_nonneg
  have h3 : 0 ≤ ∫ y : X × Mom 2, (P - A y.1) ^ 2 / 2 * ρ (P, y) ∂m.prod volume :=
    integral_nonneg fun y => mul_nonneg (by positivity) (h0 _)
  rw [hsum, mul_add]
  refine (Real.exp_le_exp.2 ?_).trans (h2.trans (le_add_of_nonneg_right (mul_nonneg hb.le h3)))
  unfold entropyAt
  linarith

/-- The mean of `(P - A)²/2` with the density in the box, bounded below by the Gibbs inequality with temperature factor `θ`. -/
theorem position_gibbs (hA : Measurable A) {M : ℝ} (hM : ∀ x, |A x| ≤ M) {θ : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (hd : IsDensity m (positionDensity fun y => ρ (P, y)))
    (hi : Integrable (fun y : X × Mom 2 => (P - A y.1) ^ 2 / 2 * ρ (P, y)) (m.prod volume)) :
    -(θ * Real.log (∫ x, Real.exp (-(b / θ / 2) * (P - A x) ^ 2) ∂m))
      ≤ b * ∫ y, (P - A y.1) ^ 2 / 2 * ρ (P, y) ∂m.prod volume + θ * entropy m (positionDensity fun y => ρ (P, y)) := by
  have hu : Measurable fun x => -(b / θ / 2) * (P - A x) ^ 2 := ((measurable_const.sub hA).pow_const 2).const_mul _
  have hK : ∀ x, |-(b / θ / 2) * (P - A x) ^ 2| ≤ b / θ / 2 * (|P| + M) ^ 2 := by
    intro x
    have h2 : |P - A x| ≤ |P| + M := (abs_sub _ _).trans (by linarith [hM x])
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_pow]
    gcongr
  have h := hd.gibbs hu hK
  have h3 : ∫ y, (P - A y.1) ^ 2 / 2 * ρ (P, y) ∂m.prod volume = ∫ x, (P - A x) ^ 2 / 2 * positionDensity (fun y => ρ (P, y)) x ∂m := by
    rw [integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [positionDensity]
    rw [integral_const_mul]
  have h4 : ∫ x, positionDensity (fun y => ρ (P, y)) x * (-(b / θ / 2) * (P - A x) ^ 2) ∂m
      = -(b / θ) * ∫ x, (P - A x) ^ 2 / 2 * positionDensity (fun y => ρ (P, y)) x ∂m := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [h4] at h
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_left h hθ.le
  have h6 : θ * (-(b / θ) * ∫ x, (P - A x) ^ 2 / 2 * positionDensity (fun y => ρ (P, y)) x ∂m)
      = -(b * ∫ x, (P - A x) ^ 2 / 2 * positionDensity (fun y => ρ (P, y)) x ∂m) := by field_simp
  rw [h6] at h5
  linarith

theorem log_shiftedPartition_NR (hA : Measurable A) {M : ℝ} (hM : ∀ x, |A x| ≤ M) {β : ℝ} (hβ : 0 < β) :
    Real.log (shiftedPartition (volume : Measure (Mom 2)) energyNR β m A P) - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR β P)
      = Real.log (∫ x, Real.exp (-(β / 2) * (P - A x) ^ 2) ∂m) + β / 2 * P ^ 2 := by
  have hpi := Real.pi_pos
  have hform : shiftedPartition (volume : Measure (Mom 2)) energyNR β m A P = 2 * π / β * ∫ x, Real.exp (-(β / 2) * (P - A x) ^ 2) ∂m := by
    unfold shiftedPartition
    simp_rw [partitionFn_NR_two hβ]
    rw [integral_const_mul]
  have hQ := shiftedPartition_pos (m := m) (energyLaw_NR 2 hβ) hβ hA hM P
  rw [hform] at hQ
  have hJ : 0 < ∫ x, Real.exp (-(β / 2) * (P - A x) ^ 2) ∂m := (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * π / β)).1 hQ
  rw [hform, log_partitionFn_NR_two hβ, Real.log_mul (by positivity) hJ.ne']
  ring

/-- What the electrons with canonical momentum `P` can release, for one heating factor `θ ≥ 1`. `h` is their coldness at the start. -/
theorem release_NR (hb : 0 < b) (hρ : Measurable ρ) (hA : Measurable A) {M : ℝ} (hM : ∀ x, |A x| ≤ M) (h0 : ∀ z, 0 ≤ ρ z)
    (h1 : ∫ y, ρ (P, y) ∂m.prod volume = 1) (he : Integrable (fun y : X × Mom 2 => energyNR y.2 (P - A y.1) * ρ (P, y)) (m.prod volume))
    (hs : Integrable (fun y : X × Mom 2 => ρ (P, y) * Real.log (ρ (P, y))) (m.prod volume)) {h θ : ℝ} (hθ : 1 ≤ θ)
    (hh : entropyAt volume m ρ P + Real.log (2 * π * Real.exp 1 / b) ≤ h) :
    -((θ - 1) ^ 2 / 2 + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyNR (b / θ) m A P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR (b / θ) P)))
      ≤ b * kineticAt volume energyNR m A ρ P - b / 2 * P ^ 2 - Real.exp (-h) + kappaNR h := by
  have hθ0 : 0 < θ := by linarith
  have hr : Measurable fun y : X × Mom 2 => ρ (P, y) := hρ.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi1, hi2, hsum⟩ := kinetic_split hρ hA h0 he
  have hd := (position_entropy hr (fun y => h0 (P, y)) h1 hi1 hs).1
  have h2 := exp_le_kinetic hb hr (fun y => h0 (P, y)) h1 hi1 hs hh
  have h3 := position_gibbs hA hM hb hθ0 hd hi2
  have hD := hd.entropy_nonneg
  have h4 := le_kappaNR h hD
  rw [log_shiftedPartition_NR hA hM (div_pos hb hθ0), hsum]
  set D := entropy m (positionDensity fun y => ρ (P, y))
  have h5 : Real.exp (D - h) = Real.exp (-h) * Real.exp D := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : θ * (b / θ / 2 * P ^ 2) = b / 2 * P ^ 2 := by field_simp
  rw [h5] at h2
  rw [mul_add θ, h6]
  nlinarith [sq_nonneg (D - (θ - 1))]

end Fiber

/-! ### Average over the beams -/

/-- If the inequality of `release_NR` holds at almost every `P`, then its average over the beams is bounded by the mean square drift. -/
theorem beams_release_NR {b : ℝ} (hb : 0 < b) {L₁ L₂ ℓ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    {A Ax Ay : ℝ × ℝ → ℝ} (hA : IsPotential L₁ L₂ A Ax Ay) {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦi : Integrable Φ (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hpoint : ∀ᵐ P, ∀ θ : ℝ, 1 ≤ θ → -((θ - 1) ^ 2 / 2
      + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyNR (b / θ) (rectMeasure L₁ L₂) A P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR (b / θ) P))) ≤ Φ P) :
    -(b ^ 2 * (∫ u, u ^ 2 ∂ν) / 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂))
      ≤ ∫ P, Φ P ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν := by
  have hε := energyLaw_NR 2 hb
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyNR b u := Eventually.of_forall (beamFinite_NR 2 hb)
  have hgp := beamMomentum_isProbability hε hfin
  have := rectMeasure_isProbability h₁ h₂
  have hP2 := integrable_sq_beamMomentum_NR 2 hb hν2
  set g := beamMomentum (volume : Measure (Mom 2)) energyNR b ν with hg
  set m := rectMeasure L₁ L₂ with hm
  have hPi : Integrable (fun P : ℝ => |P|) g := by
    refine ((integrable_const (1 : ℝ)).add hP2).mono' measurable_id.abs.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  obtain ⟨M, hM⟩ := hA.bounded h₁ h₂
  have hAm := hA.cont.measurable
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂m with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  set abar := ∫ x, A x ∂m with habar
  obtain ⟨hj, heq⟩ := integral_beamMomentum hε hΦm hΦi
  obtain ⟨hjP, _⟩ := integral_beamMomentum hε (φ := fun P => |P|) measurable_id.abs hPi
  have hbeam : ∀ᵐ u ∂ν, -(b * abar * u + b ^ 2 * S / 2 * u ^ 2) ≤ ∫ P, beamDensity (volume : Measure (Mom 2)) energyNR b u P * Φ P := by
    filter_upwards [hj.prod_right_ae, hjP.prod_right_ae] with u hu1 hu2
    set θ := √(1 + b ^ 2 * u ^ 2 * S) with hθdef
    have hθ2 : θ ^ 2 = 1 + b ^ 2 * u ^ 2 * S := Real.sq_sqrt (by positivity)
    have hθ : 1 ≤ θ := Real.one_le_sqrt.2 (by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg u)) hS0])
    have hθ0 : 0 < θ := by linarith
    have hβ := div_pos hb hθ0
    have h9 := beam_release_ge (c := fun _ => 0) (w := (θ - 1) ^ 2 / 2) hb hθ hε (energyLaw_NR 2 hβ)
      (beamFinite_NR 2 hb u) hAm hM (shift_NR hb hβ (div_le_self hb.le hθ) u) hu2 (by simp) hu1
      (hpoint.mono fun P hP => by simpa only [mul_zero, add_zero] using hP θ hθ)
    refine le_trans ?_ h9
    have hexp : ∫ x, Real.exp (b / θ * u * A x) ∂m = Real.exp (b / θ * u * abar) * ∫ x, Real.exp (b / θ * u * (A x - abar)) ∂m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    have hA0 : ∫ x, (A x - abar) ∂m = 0 := by
      have hAi : Integrable A m := Integrable.of_bound (C := M) hAm.aestronglyMeasurable (Eventually.of_forall hM)
      rw [integral_sub hAi (integrable_const _)]
      simp [habar]
    have hpos : 0 < ∫ x, Real.exp (b / θ * u * (A x - abar)) ∂m := by
      obtain ⟨M', hM'⟩ := (hA.sub_const abar).bounded h₁ h₂
      exact integral_exp_pos (integrable_exp_mul (hAm.sub_const abar) hM' _)
    have h10 := mul_log_mean_exp_le h₁ h₂ hℓ₁ hℓ₂ (hA.sub_const abar) hA0 (s := b / θ * u) hθ (le_of_eq (by
      rw [← hm, ← hS, hθ2]
      field_simp
      ring))
    rw [hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    have h11 : θ * (b / θ * u * abar) = b * abar * u := by field_simp
    simp only [mul_zero, integral_zero, add_zero]
    rw [mul_add, h11]
    nlinarith
  have hν1 : Integrable (fun u : ℝ => u) ν := by
    refine ((integrable_const (1 : ℝ)).add hν2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]
  have h13 := integral_mono_ae ((hν1.const_mul (b * abar)).add (hν2.const_mul (b ^ 2 * S / 2))).neg hj.integral_prod_left hbeam
  rw [heq]
  refine le_trans (le_of_eq ?_) h13
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [integral_neg, integral_add (hν1.const_mul _) (hν2.const_mul _), integral_const_mul, integral_const_mul, hν0]
  ring

/-- The last step: the magnetic energy on the right side is absorbed by the field energy on the left side. -/
theorem absorb_field {b V ℓ lam E N G : ℝ} (hb : 0 < b) (hV : 0 ≤ V) (hthr : b * V < (2 * π / ℓ * lam) ^ 2) (hG : lam ^ 2 / 2 * G ≤ E)
    (h : b * E ≤ b * N + b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * G)) : E ≤ N / (1 - b * V / (2 * π / ℓ * lam) ^ 2) := by
  set r : ℝ := (2 * π / ℓ * lam) ^ 2 with hr
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg hb.le hV) hthr
  have hlam : lam ≠ 0 := by
    rintro rfl
    simp [hr] at hr0
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp [hr] at hr0
  have hpi := Real.pi_pos
  have hrw : b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * G) = b * (b * V / r) * (lam ^ 2 / 2 * G) := by
    rw [hr]
    field_simp
  have hq0 : 0 ≤ b * V / r := by positivity
  have hq1 : 0 < 1 - b * V / r := by
    rw [sub_pos, div_lt_one hr0]
    exact hthr
  have hstep : b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * G) ≤ b * (b * V / r * E) := by
    rw [hrw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG hq0) hb.le
  rw [le_div_iff₀ hq1]
  refine le_of_mul_le_mul_left ?_ hb
  linarith

/-! ### The numerator -/

section Numerator

variable {b L₁ L₂ : ℝ}

theorem monotone_kappaNR : Monotone kappaNR := by
  intro h h' hh
  refine ciSup_mono (kappaNR_bddAbove h') fun D => ?_
  have h1 : Real.exp (-h') ≤ Real.exp (-h) := Real.exp_le_exp.2 (by linarith)
  have h2 : 0 ≤ Real.exp (D : ℝ) - 1 := sub_nonneg.2 (Real.one_le_exp D.2)
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  linarith

theorem kappaNR_zero : kappaNR 0 = 0 := by
  refine le_antisymm (ciSup_le fun D => ?_) (kappaNR_nonneg 0)
  have h := Real.quadratic_le_exp_of_nonneg D.2
  rw [neg_zero, Real.exp_zero, one_mul]
  linarith

theorem measurable_entropyAt {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {ρ : ℝ × X × Mom 2 → ℝ} (hρ : Measurable ρ) :
    Measurable (entropyAt (volume : Measure (Mom 2)) m ρ) :=
  (hρ.mul hρ.log).stronglyMeasurable.integral_prod_right'.measurable

/-- The mean of `e^{-h_P}` is finite for every state of finite energy and entropy. -/
theorem integrable_exp_neg_coldness_of_state (hb : 0 < b) {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m] {g : Measure ℝ} [SFinite g]
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Measurable A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hs : IsBoxState volume energyNR g m A₀ ρ₀) :
    Integrable (fun P => Real.exp (-coldnessNR b m ρ₀ P)) g := by
  have hcm : Measurable (coldnessNR b m ρ₀) := (measurable_entropyAt hs.measurable).add_const _
  refine (hs.integrable_kineticAt.const_mul b).mono' hcm.neg.exp.aestronglyMeasurable ?_
  filter_upwards [hs.mass, hs.finite_energy.prod_right_ae, hs.finite_entropy.prod_right_ae] with P h3 h4 h5
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_le_kinetic hb hs.measurable hA₀ hs.nonneg h3 h4 h5

/-- **Theorem 10, the numerator.** For every state of finite energy and entropy with a continuous periodic potential, the mean of `e^{-h_P}` is finite. -/
theorem integrable_exp_neg_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g]
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀) :
    Integrable (fun P => Real.exp (-coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g := by
  have := rectMeasure_isProbability h₁ h₂
  exact integrable_exp_neg_coldness_of_state hb hA₀.measurable hs

/-- **Theorem 10, the numerator.** `𝒩 ≤ B + (1/b) E[κ(h_P)]`. -/
theorem numerator_le (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hs : IsBoxState volume energyNR g (rectMeasure L₁ L₂) A₀ ρ₀)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) g) (Em0 : ℝ) :
      numeratorNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀
        ≤ boxBudget volume energyNR b g (rectMeasure L₁ L₂) Em0 A₀ ρ₀ + 1 / b * ∫ P, kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P) ∂g := by
  have := rectMeasure_isProbability h₁ h₂
  have hexp := integrable_exp_neg_coldness hb h₁ h₂ hA₀ hper hs
  set m := rectMeasure L₁ L₂
  have hci : Integrable (coldnessNR b m ρ₀) g := hs.integrable_entropyAt.add (integrable_const _)
  have h3 : ∀ P, entropyAt volume m ρ₀ P + Real.log (partitionFn (volume : Measure (Mom 2)) energyNR b P)
      = (coldnessNR b m ρ₀ P - 1) - b / 2 * P ^ 2 := by
    intro P
    rw [coldnessNR_eq hb, coldness, refEnergyNR]
    field_simp
    ring
  have h4 : -∫ P, Real.exp (-coldnessNR b m ρ₀ P) ∂g ≤ ∫ P, (coldnessNR b m ρ₀ P - 1) ∂g := by
    rw [← integral_neg]
    refine integral_mono hexp.neg (hci.sub (integrable_const _)) fun P => ?_
    simp only
    linarith [Real.add_one_le_exp (-coldnessNR b m ρ₀ P)]
  unfold numeratorNR boxBudget
  simp_rw [h3]
  have hc1 : Integrable (fun P => coldnessNR b m ρ₀ P - 1) g := hci.sub (integrable_const _)
  rw [integral_sub hc1 (hg2.const_mul _), integral_const_mul]
  have h5 : (∫ P, (coldnessNR b m ρ₀ P - 1) ∂g - b / 2 * ∫ P, P ^ 2 ∂g) / b
      = 1 / b * ∫ P, (coldnessNR b m ρ₀ P - 1) ∂g - 1 / 2 * ∫ P, P ^ 2 ∂g := by field_simp
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h4 (one_div_pos.2 hb).le
  linarith

/-- **Theorem 10, only the electric field disturbed:** `𝒩 = EM(0)`. -/
theorem numerator_undisturbed (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (Em0 : ℝ) :
    numeratorNR b g (rectMeasure L₁ L₂) Em0 (fun _ => 0) (fun z => Real.exp (-b * energyNR z.2.2 z.1) / partitionFn (volume : Measure (Mom 2)) energyNR b z.1) = Em0 := by
  have := rectMeasure_isProbability h₁ h₂
  change numeratorNR b g (rectMeasure L₁ L₂) Em0 (fun _ => 0) (referenceBox (ℝ × ℝ) b) = Em0
  unfold numeratorNR
  simp_rw [coldnessNR_eq hb, coldness_reference hb, kineticAt_reference hb, kappaNR_zero, neg_zero, Real.exp_zero, refEnergyNR]
  rw [integral_add (integrable_const _) (hg2.div_const 2), integral_div (2 : ℝ) fun P : ℝ => P ^ 2]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, mul_zero, add_zero]
  ring

end Numerator

/-! ### Theorem 10 -/

section Threshold

variable {b L₁ L₂ ℓ lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ}

theorem measurable_kineticAt_NR {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {A : X → ℝ} (hA : Measurable A)
    {ρ : ℝ × X × Mom 2 → ℝ} (hρ : Measurable ρ) : Measurable (kineticAt (volume : Measure (Mom 2)) energyNR m A ρ) := by
  have h1 : Measurable fun z : ℝ × X × Mom 2 => energyNR z.2.2 (z.1 - A z.2.1) * ρ z :=
    ((energyLaw_NR 2 one_pos).measurable.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.sub (hA.comp (measurable_fst.comp measurable_snd))))).mul hρ
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

/-- What all electrons together can release at one time, if the coldness at the start is `h`. -/
theorem state_release_NR (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) {A Ax Ay : ℝ × ℝ → ℝ} (hA : IsPotential L₁ L₂ A Ax Ay)
    {ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hst : IsBoxState volume energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) (rectMeasure L₁ L₂) A ρ)
    {h : ℝ → ℝ} (hm : Measurable h) (hexp : Integrable (fun P => Real.exp (-h P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hκ : Integrable (fun P => kappaNR (h P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hh : ∀ᵐ P ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν, coldnessNR b (rectMeasure L₁ L₂) ρ P ≤ h P) :
    -(b ^ 2 * (∫ u, u ^ 2 ∂ν) / 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂))
      ≤ b * (∫ P, kineticAt volume energyNR (rectMeasure L₁ L₂) A ρ P ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        - b / 2 * (∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        - (∫ P, Real.exp (-h P) ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        + ∫ P, kappaNR (h P) ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν := by
  have hε := energyLaw_NR 2 hb
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyNR b u := Eventually.of_forall (beamFinite_NR 2 hb)
  have hgp := beamMomentum_isProbability hε hfin
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨M, hM⟩ := hA.bounded h₁ h₂
  have hAm := hA.cont.measurable
  have hi1 := hst.integrable_kineticAt.const_mul b
  have hi2 := (integrable_sq_beamMomentum_NR 2 hb hν2).const_mul (b / 2)
  have hK := measurable_kineticAt_NR (m := rectMeasure L₁ L₂) hAm hst.measurable
  have hpoint : ∀ᵐ P, ∀ θ : ℝ, 1 ≤ θ → -((θ - 1) ^ 2 / 2
      + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyNR (b / θ) (rectMeasure L₁ L₂) A P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR (b / θ) P)))
      ≤ b * kineticAt volume energyNR (rectMeasure L₁ L₂) A ρ P - b / 2 * P ^ 2 - Real.exp (-h P) + kappaNR (h P) := by
    refine ae_of_ae_beamMomentum hε hfin ?_
    filter_upwards [hst.mass, hst.finite_energy.prod_right_ae, hst.finite_entropy.prod_right_ae, hh] with P h3 h4 h5 h6 θ hθ
    exact release_NR hb hst.measurable hAm hM hst.nonneg h3 h4 h5 hθ h6
  generalize kineticAt volume energyNR (rectMeasure L₁ L₂) A ρ = K at hi1 hK hpoint ⊢
  have hi12 : Integrable (fun P => b * K P - b / 2 * P ^ 2) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) := hi1.sub hi2
  have hi123 : Integrable (fun P => b * K P - b / 2 * P ^ 2 - Real.exp (-h P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) := hi12.sub hexp
  have hsum : ∫ P, (b * K P - b / 2 * P ^ 2 - Real.exp (-h P) + kappaNR (h P)) ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν
      = b * (∫ P, K P ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        - b / 2 * (∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        - (∫ P, Real.exp (-h P) ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν)
        + ∫ P, kappaNR (h P) ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν := by
    rw [integral_add hi123 hκ, integral_sub hi12 hexp, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
  rw [← hsum]
  refine beams_release_NR hb h₁ h₂ hℓ₁ hℓ₂ hν2 hν0 hA ?_ (hi123.add hκ) hpoint
  have hk := monotone_kappaNR.measurable.comp hm
  exact (((hK.const_mul b).sub ((measurable_id.pow_const 2).const_mul _)).sub hm.neg.exp).add hk

/-- The threshold with the numerator `𝒩`, for everything that satisfies `IsBoxEvolution`. -/
theorem threshold_2_of_boxEvolution (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ numeratorNR b (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have hgp := beamMomentum_isProbability (energyLaw_NR 2 hb) (Eventually.of_forall (beamFinite_NR 2 hb) : ∀ᵐ u ∂ν, _)
  have := rectMeasure_isProbability h₁ h₂
  have hs0 := hsol.state 0 hsol.zero_mem
  have hexp := integrable_exp_neg_coldness_of_state hb (hsol.potential 0 hsol.zero_mem).cont.measurable hs0
  have hcm : Measurable (coldnessNR b (rectMeasure L₁ L₂) (ρ 0)) := (measurable_entropyAt hs0.measurable).add_const _
  have hrel := state_release_NR hb h₁ h₂ hℓ₁ hℓ₂ hν2 hν0 (hsol.potential t ht) (hsol.state t ht) hcm hexp hκ
    ((hsol.entropy t ht).mono fun P hP => add_le_add hP le_rfl)
  refine absorb_field hb (integral_nonneg fun u => sq_nonneg u) hthr (hsol.field t ht) ?_
  have hen := mul_le_mul_of_nonneg_left (hsol.energy t ht) hb.le
  rw [mul_numeratorNR hb]
  linarith

/-- **Theorem 10.** `ℓ` is the longest side, `k₁ = 2π/ℓ`. -/
theorem threshold_2_nonrelativistic {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P)) (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ numeratorNR b (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyNR b u := Eventually.of_forall (beamFinite_NR 2 hb)
  have hgp := beamMomentum_isProbability (energyLaw_NR 2 hb) hfin
  exact threshold_2_of_boxEvolution hb h₁ h₂ (hℓ ▸ le_max_left _ _) (hℓ ▸ le_max_right _ _) hν2 hν0
    (hsol.isBoxEvolution (Or.inl rfl) h₁ h₂) hκ hthr ht

end Threshold

end WeibelThreshold
