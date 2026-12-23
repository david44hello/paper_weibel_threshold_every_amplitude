-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Unsym.lean - relativistic beams with unsymmetric drifts: the threshold in a rectangular box from the elementary inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymFacts
public import WeibelThreshold.SharpTorus
public import WeibelThreshold.Bridge

@[expose] public section

open MeasureTheory Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-! ### The sharp entropy inequality on a rectangle -/

section Pairing

open Finset

variable {L₁ L₂ : ℝ} {A Ax Ay : ℝ × ℝ → ℝ}

/-- **Pairing of a density with a potential, sharp form.** `(∫ q A)² ≤ (2 D + (5/6) D²) ⟨|∇A|²⟩ / k₁²`, `k₁ = 2π/ℓ`. -/
theorem pairing_sharp (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) (hA0 : ∫ x, A x ∂rectMeasure L₁ L₂ = 0)
    {ℓ : ℝ} (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ) {q : ℝ × ℝ → ℝ} (hq : IsDensity (rectMeasure L₁ L₂) q) {K : ℝ} (hqK : ∀ x, |q x| ≤ K) :
    (∫ x, q x * A x ∂rectMeasure L₁ L₂) ^ 2
      ≤ (2 * entropy (rectMeasure L₁ L₂) q + 5 / 6 * entropy (rectMeasure L₁ L₂) q ^ 2)
        * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂) := by
  have hr := measurePreserving_toRect h₁ h₂
  set Φ := toRect L₁ L₂ with hΦ
  obtain ⟨K', hK'⟩ := bounded_toRect h₁ h₂ hA.cont
  have hcomp : ∀ {f : ℝ × ℝ → ℝ}, Measurable f → ∫ x, f x ∂rectMeasure L₁ L₂ = ∫ z, f (Φ z) ∂torM := by
    intro f hf
    rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  have hqT : IsDensity torM fun z => q (Φ z) := by
    refine ⟨hq.measurable.comp hr.measurable, fun z => hq.nonneg _, ?_, ?_⟩
    · rw [← hcomp hq.measurable, hq.mass]
    · exact (hr.integrable_comp (hq.measurable.mul hq.measurable.log).aestronglyMeasurable).2 hq.finite_entropy
  have hD : entropy torM (fun z => q (Φ z)) = entropy (rectMeasure L₁ L₂) q :=
    (hcomp (f := fun x => q x * Real.log (q x)) (hq.measurable.mul hq.measurable.log)).symm
  obtain ⟨hsum, hle⟩ := torus_sharp hqT
  rw [hD, torusEnergy] at hle
  set D := entropy (rectMeasure L₁ L₂) q
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂ with hS
  set u : ℤ × ℤ → ℂ := fun k => coeff2 (fun z => q (Φ z)) k.1 k.2 with hu
  set a : ℤ × ℤ → ℂ := fun k => coeff2 (fun z => A (Φ z)) k.1 k.2 with ha
  set w : ℤ × ℤ → ℝ := fun k => (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by simp only [hw]; positivity
  have ha0 : a (0, 0) = 0 := by
    simp only [ha, coeff2, neg_zero, fourier_zero, one_mul]
    rw [integral_complex_ofReal, ← hcomp hA.cont.measurable, hA0, Complex.ofReal_zero]
  have hterm : ∀ k, ‖u k‖ * ‖a k‖ = (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖) := by
    intro k
    rcases eq_or_ne k (0, 0) with rfl | hk
    · rw [ha0]
      simp
    · have hwk : 0 < w k := by
        refine (hw0 k).lt_of_ne fun h => hk ?_
        simp only [hw] at h
        have h3 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        have h4 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        exact Prod.ext (by exact_mod_cast h3) (by exact_mod_cast h4)
      have := (Real.sqrt_pos.2 hwk).ne'
      field_simp
  have hfin : ∀ F : Finset (ℤ × ℤ), ‖∑ k ∈ F, conj (u k) * a k‖ ^ 2 ≤ (2 * D + 5 / 6 * D ^ 2) * S := by
    intro F
    have h1 : ‖∑ k ∈ F, conj (u k) * a k‖ ≤ ∑ k ∈ F, (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      rw [norm_mul, RCLike.norm_conj, hterm]
    have h2 := sum_mul_sq_le_sq_mul_sq F (fun k => ‖u k‖ / √(w k)) fun k => √(w k) * ‖a k‖
    have h3 : ∑ k ∈ F, (‖u k‖ / √(w k)) ^ 2 ≤ 2 * D + 5 / 6 * D ^ 2 := by
      have h5 : ∑ k ∈ F, (‖u k‖ / √(w k)) ^ 2 ≤ ∑' k : ℤ × ℤ, ‖u k‖ ^ 2 / w k := by
        refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (hsum.sum_le_tsum F fun k _ => div_nonneg (sq_nonneg _) (hw0 k))
        rw [div_pow, Real.sq_sqrt (hw0 k)]
      simp only [hu, hw] at h5 ⊢
      linarith
    have h4 : ∑ k ∈ F, (√(w k) * ‖a k‖) ^ 2 ≤ S := by
      refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (sum_weight_le h₁ h₂ hA hℓ₁ hℓ₂ F)
      rw [mul_pow, Real.sq_sqrt (hw0 k)]
    calc _ ≤ (∑ k ∈ F, (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖)) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul h3 h4 (sum_nonneg fun k _ => sq_nonneg _) (le_trans (sum_nonneg fun k _ => sq_nonneg _) h3)
  have hpars := hasSum_coeff2_mul (g := fun z => A (Φ z)) hqT.measurable (hA.cont.measurable.comp hr.measurable) (K := max K K')
    (fun z => (hqK _).trans (le_max_left _ _)) fun z => (hK' z).trans (le_max_right _ _)
  have hlim := ((continuous_norm.pow 2).tendsto _).comp hpars
  have h := le_of_tendsto' hlim hfin
  simp only [Pi.pow_apply] at h
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [hcomp (f := fun x => q x * A x) (hq.measurable.mul hA.cont.measurable)]
  exact h

end Pairing

/-- If `(θ s)² ⟨|∇A|²⟩ / k₁² ≤ (6/5) (θ² - 1)` with `θ ≥ 1` and `A` has zero mean, then `θ ln ⟨exp (s A)⟩ ≤ (6/5) (θ - 1)`. -/
theorem mul_log_mean_exp_sharp {L₁ L₂ ℓ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ) {A Ax Ay : ℝ × ℝ → ℝ}
    (hA : IsPotential L₁ L₂ A Ax Ay) (hA0 : ∫ x, A x ∂rectMeasure L₁ L₂ = 0) {θ s : ℝ} (hθ : 1 ≤ θ)
    (hs : (θ * s) ^ 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂) ≤ 6 / 5 * (θ ^ 2 - 1)) :
    θ * Real.log (∫ x, Real.exp (s * A x) ∂rectMeasure L₁ L₂) ≤ 6 / 5 * (θ - 1) := by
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
  have hpair := pairing_sharp h₁ h₂ hA hA0 hℓ₁ hℓ₂ hd hqb
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂
  set D := entropy (rectMeasure L₁ L₂) q
  set y := ∫ x, q x * A x ∂rectMeasure L₁ L₂
  have h3 : (θ * s * y) ^ 2 ≤ (θ * (D + 6 / 5) - 6 / 5) ^ 2 := by
    have h4 : (θ * s) ^ 2 * y ^ 2 ≤ (θ * s) ^ 2 * ((2 * D + 5 / 6 * D ^ 2) * S) := mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
    have h5 : (θ * s) ^ 2 * ((2 * D + 5 / 6 * D ^ 2) * S) ≤ (2 * D + 5 / 6 * D ^ 2) * (6 / 5 * (θ ^ 2 - 1)) :=
      le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * D + 5 / 6 * D ^ 2))
    nlinarith [sq_nonneg (D + 6 / 5 - 6 / 5 * θ)]
  have h6 : 0 ≤ θ * (D + 6 / 5) - 6 / 5 := by nlinarith
  have h7 : θ * s * y ≤ θ * (D + 6 / 5) - 6 / 5 := (le_abs_self _).trans (abs_le_of_sq_le_sq h3 h6)
  have h8 : Real.log J = s * y - D := by linarith
  rw [h8]
  nlinarith

/-! ### The energy released at one momentum, with a quadratic penalty for the initial state -/

/-- `t h ≤ t²/20 + 5 (h⁺)²` for `t ≥ 0`. -/
theorem quad_penalty (h : ℝ) {t : ℝ} (ht : 0 ≤ t) : t * h ≤ t ^ 2 / 20 + 5 * max h 0 ^ 2 := by
  have h1 : t * h ≤ t * max h 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ht
  nlinarith [sq_nonneg (t - 10 * max h 0)]

section Release

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {A : X → ℝ} {M : ℝ}

/-- What the electrons with canonical momentum `P` can release, for one heating factor `θ ≥ 1`, with the penalty `5 (h⁺)²`. -/
theorem release_quad (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) (hε : EnergyLaw μ ε (b / θ)) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    {ρ : ℝ × X × W → ℝ} {P : ℝ} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ y, ρ (P, y) ∂m.prod μ = 1)
    (he : Integrable (fun y : X × W => ε y.2 (P - A y.1) * ρ (P, y)) (m.prod μ))
    (hs : Integrable (fun y : X × W => ρ (P, y) * Real.log (ρ (P, y))) (m.prod μ)) {S0 : ℝ} (hS : entropyAt μ m ρ P ≤ S0) (U lZ : ℝ) :
    -((θ - 1) ^ 2 / 20 + θ * (Real.log (partitionFn μ ε (b / θ) P) - lZ - b * (1 - 1 / θ) * U)
        + θ * (Real.log (shiftedPartition μ ε (b / θ) m A P) - Real.log (partitionFn μ ε (b / θ) P)))
      ≤ b * kineticAt μ ε m A ρ P - b * U + (S0 + lZ + b * U) + 5 * max (S0 + lZ + b * U) 0 ^ 2 := by
  have hθ0 : 0 < θ := by linarith
  have h2 := box_fiber_free_energy hε (div_pos hb hθ0) hA hM h0 h1 he hs
  have h3 := mul_le_mul_of_nonneg_left h2 hθ0.le
  have h4 : θ * (entropyAt μ m ρ P + b / θ * kineticAt μ ε m A ρ P + Real.log (shiftedPartition μ ε (b / θ) m A P))
      = θ * entropyAt μ m ρ P + b * kineticAt μ ε m A ρ P + θ * Real.log (shiftedPartition μ ε (b / θ) m A P) := by
    field_simp
  rw [mul_zero, h4] at h3
  have h5 := quad_penalty (S0 + lZ + b * U) (sub_nonneg.2 hθ)
  have h6 := mul_le_mul_of_nonneg_left hS hθ0.le
  have h7 : θ * (b * (1 - 1 / θ) * U) = θ * (b * U) - b * U := by
    field_simp
  nlinarith

end Release

/-! ### What the heating of one beam costs -/

/-- The cost of the heating at the momentum `P` is at most an affine function of `c = T/(T + M)` that touches it at `c = χ`. -/
theorem heat_cost_tangent {b : ℝ} (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) {χ : ℝ} (hχ : 0 ≤ χ) (P : ℝ) :
    Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P) - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P)
        - b * (1 - 1 / θ) * refEnergyRel b P
      ≤ (2 * cOne (1 - 1 / θ) - cOne ((1 - 1 / θ) * (1 - χ)))
        + ((1 - 1 / θ) / (1 - (1 - 1 / θ) * (1 - χ)) - (1 - 1 / θ)) * (1 / b / (1 / b + relMass P) - χ) := by
  have hpi := Real.pi_pos
  have hM := relMass_pos P
  have hθ0 : 0 < θ := by linarith
  have hB : 0 < 1 + b * relMass P := by positivity
  have hB' : 0 < 1 + b / θ * relMass P := by positivity
  have hc : 1 / b / (1 / b + relMass P) = 1 / (1 + b * relMass P) := by field_simp
  have hi0 : 0 < 1 / θ := by positivity
  have hi1 : 1 / θ ≤ 1 := by rw [div_le_one hθ0]; exact hθ
  have hx0 : 0 < 1 - (1 - 1 / θ) * (1 - χ) := by nlinarith [mul_nonneg (sub_nonneg.2 hi1) hχ]
  have h1 : Real.log (2 * π / (b / θ) ^ 2) = Real.log (2 * π / b ^ 2) + 2 * Real.log θ := by
    rw [show 2 * Real.log θ = Real.log (θ ^ 2) by rw [Real.log_pow]; norm_num, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h2 : Real.log (1 + b / θ * relMass P) - Real.log (1 + b * relMass P)
      ≤ Real.log (1 - (1 - 1 / θ) * (1 - χ)) + (1 - 1 / θ) / (1 - (1 - 1 / θ) * (1 - χ)) * (1 / (1 + b * relMass P) - χ) := by
    have h3 := Real.log_le_sub_one_of_pos (div_pos (div_pos hB' hB) hx0)
    rw [Real.log_div (div_pos hB' hB).ne' hx0.ne', Real.log_div hB'.ne' hB.ne'] at h3
    have h4 : (1 + b / θ * relMass P) / (1 + b * relMass P) = 1 - (1 - 1 / θ) * (1 - 1 / (1 + b * relMass P)) := by
      field_simp
      ring
    have h5 : (1 + b / θ * relMass P) / (1 + b * relMass P) / (1 - (1 - 1 / θ) * (1 - χ)) - 1
        = (1 - 1 / θ) / (1 - (1 - 1 / θ) * (1 - χ)) * (1 / (1 + b * relMass P) - χ) := by
      rw [h4, div_sub_one hx0.ne', div_mul_eq_mul_div]
      congr 1
      ring
    rw [h5] at h3
    linarith
  have h3 : -(b / θ) * (relMass P - 1) + b * (relMass P - 1) - b * (1 - 1 / θ) * refEnergyRel b P
      = -(1 - 1 / θ) - (1 - 1 / θ) * (1 / (1 + b * relMass P)) := by
    unfold refEnergyRel
    field_simp
    ring
  have h4 : Real.log (1 - (1 - 1 / θ)) = -Real.log θ := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
  rw [log_partitionFn_Rel_two (div_pos hb hθ0), log_partitionFn_Rel_two hb, hc, cOne, cOne, h4, h1]
  linarith

/-- The mean of the affine bound over the beam. -/
theorem heat_cost_mean {b u : ℝ} (hb : 0 < b) (hu : |u| < 1) (c₀ c₁ : ℝ) :
    Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (c₀ + c₁ * (1 / b / (1 / b + relMass P) - heatFrac b u))) ∧
      ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * (c₀ + c₁ * (1 / b / (1 / b + relMass P) - heatFrac b u)) = c₀ := by
  have hdi : Integrable (beamDensity (volume : Measure (Mom 2)) energyRel b u) := (beamFinite_Rel 2 hb hu).div_const _
  have hfr := integrable_beam_frac hb hu
  have h1 : (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (c₀ + c₁ * (1 / b / (1 / b + relMass P) - heatFrac b u)))
      = fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (c₀ - c₁ * heatFrac b u)
        + c₁ * (beamDensity (volume : Measure (Mom 2)) energyRel b u P * (1 / b / (1 / b + relMass P))) := by
    ext P
    ring
  rw [h1]
  refine ⟨(hdi.mul_const _).add (hfr.const_mul _), ?_⟩
  rw [integral_add (hdi.mul_const _) (hfr.const_mul _), integral_mul_const, integral_const_mul,
    integral_beamDensity (energyLaw_Rel 2 hb) (beamFinite_Rel 2 hb hu)]
  change 1 * (c₀ - c₁ * heatFrac b u) + c₁ * heatFrac b u = c₀
  ring

/-! ### The slowing factor and the elementary inequality -/

section Slowing

variable {b z u y : ℝ}

theorem slowF_nonneg (hb : 0 < b) (hz : 0 ≤ z) : 0 ≤ slowF b z := by
  have h1 : 1 ≤ √(1 + z) := Real.one_le_sqrt.2 (by linarith)
  have h2 : 0 ≤ √(1 + z) - 1 := by linarith
  have h3 : 0 ≤ √(1 + z) + 1 := by linarith
  unfold slowF
  positivity

theorem continuous_slowF (b : ℝ) : Continuous (slowF b) := by
  unfold slowF
  fun_prop

/-- The number `z` of the field: `z (1 + ς(z)) = Q`. -/
theorem exists_slowing (hb : 0 < b) {Q : ℝ} (hQ : 0 ≤ Q) : ∃ z, 0 ≤ z ∧ z * (1 + slowF b z) = Q := by
  have hcont : ContinuousOn (fun z : ℝ => z * (1 + slowF b z)) (Set.Icc 0 Q) :=
    (continuous_id.mul (continuous_const.add (continuous_slowF b))).continuousOn
  have hmem : Q ∈ Set.Icc ((fun z : ℝ => z * (1 + slowF b z)) 0) ((fun z : ℝ => z * (1 + slowF b z)) Q) := by
    constructor
    · simpa using hQ
    · have := mul_nonneg hQ (slowF_nonneg hb hQ)
      simp only
      linarith
  obtain ⟨z, hz, hzQ⟩ := intermediate_value_Icc hQ hcont hmem
  exact ⟨z, hz.1, hzQ⟩

theorem rHat_sq (hb : 0 < b) (hz : 0 ≤ z) : rHat b z ^ 2 * (1 + slowF b z) = 1 := by
  have h := slowF_nonneg hb hz
  rw [rHat, div_pow, one_pow, Real.sq_sqrt (by linarith), one_div, inv_mul_cancel₀ (by linarith)]

theorem rHat_pos (hb : 0 < b) (hz : 0 ≤ z) : 0 < rHat b z := by
  have h := slowF_nonneg hb hz
  unfold rHat
  positivity

theorem rHat_le_one (hb : 0 < b) (hz : 0 ≤ z) : rHat b z ≤ 1 := by
  have h := slowF_nonneg hb hz
  unfold rHat
  exact (div_le_one (Real.sqrt_pos.2 (by linarith))).2 (Real.one_le_sqrt.2 (by linarith))

theorem one_le_thetaF (hz : 0 ≤ z) (u : ℝ) : 1 ≤ thetaF z u :=
  Real.one_le_sqrt.2 (by have := mul_nonneg hz (sq_nonneg u); linarith)

theorem thetaF_sq (hz : 0 ≤ z) (u : ℝ) : thetaF z u ^ 2 = 1 + z * u ^ 2 := Real.sq_sqrt (by positivity)

theorem lambdaF_le_lambdaF (hb : 0 < b) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w < 1) : lambdaF b v ≤ lambdaF b w := by
  have h1 : 0 < 1 - w ^ 2 := by nlinarith
  have h2 : 1 - w ^ 2 ≤ 1 - v ^ 2 := by nlinarith
  have h3 : driftGamma v ≤ driftGamma w := one_div_le_one_div_of_le (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt h2)
  have h4 : 0 ≤ driftGamma v := by unfold driftGamma; positivity
  unfold lambdaF
  gcongr

theorem lambdaF_nonneg (hb : 0 < b) (v : ℝ) : 0 ≤ lambdaF b v := by
  have h4 : 0 ≤ driftGamma v := by unfold driftGamma; positivity
  unfold lambdaF
  positivity

/-- The elementary inequality also holds without a field, `z = 0`. -/
theorem UnsymInequality.of_nonneg (hU : UnsymInequality) (hb : 0 < b) (hz : 0 ≤ z) (hu : 0 < u) (hu9 : u ≤ 9 / 10)
    (hy : RatioBounds (driftZeta b u) y) :
    (u < uPlus b z u y → uPlus b z u y < 1 ∧
      heatCost b z u y + thetaF z u / 2 * lambdaF b (uPlus b z u y) * (uPlus b z u y - u) ^ 2 ≤ heatGain b z u) ∧
    heatCost b z u y + thetaF z u / 2 * lambdaF b u * max (u - uMinus b z u y) 0 ^ 2 ≤ heatGain b z u := by
  rcases hz.eq_or_lt with rfl | hz
  · have h1 : thetaF 0 u = 1 := by simp [thetaF]
    have h2 : slowF b 0 = 0 := by simp [slowF]
    have h3 : rHat b 0 = 1 := by simp [rHat, h2]
    have h4 : uPlus b 0 u y = u := by simp [uPlus, h1, h3]
    have h5 : uMinus b 0 u y = u := by simp [uMinus, h1, h3]
    have h6 : heatCost b 0 u y = 0 := by simp [heatCost, h1, cOne]
    have h7 : heatGain b 0 u = 0 := by simp [heatGain, h1]
    rw [h4, h5, h6, h7]
    refine ⟨fun h => absurd h (lt_irrefl u), ?_⟩
    simp
  · exact hU b z u y hb hz hu hu9 hy

/-- The elementary inequality for the comparison with any drift `v` between `u₋` and `u₊`. -/
theorem cost_le_gain (hU : UnsymInequality) (hb : 0 < b) (hz : 0 ≤ z) (hu : 0 < u) (hu9 : u ≤ 9 / 10)
    (hy : RatioBounds (driftZeta b u) y) {v : ℝ} (h1 : u ≤ v → v ≤ uPlus b z u y) (h2 : v ≤ u → uMinus b z u y ≤ v) :
    heatCost b z u y + thetaF z u * (1 / 2 * lambdaF b (max u v) * (v - u) ^ 2) ≤ heatGain b z u := by
  obtain ⟨h3, h4⟩ := hU.of_nonneg hb hz hu hu9 hy
  have hθ : 0 ≤ thetaF z u := zero_le_one.trans (one_le_thetaF hz u)
  rcases lt_or_ge u v with h | h
  · have h5 := h1 h.le
    obtain ⟨h6, h7⟩ := h3 (h.trans_le h5)
    refine le_trans ?_ h7
    have h8 := lambdaF_le_lambdaF hb (hu.trans h).le h5 h6
    have h9 : (v - u) ^ 2 ≤ (uPlus b z u y - u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h10 := mul_le_mul h8 h9 (sq_nonneg _) (lambdaF_nonneg hb _)
    have h11 := mul_le_mul_of_nonneg_left h10 hθ
    rw [max_eq_right h.le]
    linarith
  · have h5 := h2 h
    refine le_trans ?_ h4
    have h6 : u - v ≤ max (u - uMinus b z u y) 0 := le_max_of_le_left (by linarith)
    have h9 : (u - v) ^ 2 ≤ max (u - uMinus b z u y) 0 ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
    have h11 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 (lambdaF_nonneg hb u)) hθ
    rw [max_eq_left h, show (v - u) ^ 2 = (u - v) ^ 2 by ring]
    linarith

/-- The sum of the gains is the energy of the field: `a t + t²/20 + (11/20) t² + (3/5) ς z u² = ½ a z (1 + ς) u²`, `a = 6/5`. -/
theorem gain_sum (hz : 0 ≤ z) (b u : ℝ) :
    6 / 5 * (thetaF z u - 1) + (thetaF z u - 1) ^ 2 / 20 + heatGain b z u = 3 / 5 * (z * (1 + slowF b z)) * u ^ 2 := by
  have h := thetaF_sq hz u
  unfold heatGain
  linear_combination 3 / 5 * h

end Slowing

/-! ### From the released energy to the field energy, for any penalty -/

section Box

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}

/-- From the energy that the beams can release to the bound on the field energy, for any integrable penalty `κ`. -/
theorem box_bound_penalty [SFinite μ] {g : Measure ℝ} [IsProbabilityMeasure g] {L₁ L₂ ℓ lam : ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : 0 < ℓ)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × W → ℝ} (hsol : IsBoxEvolution μ ε g L₁ L₂ lam I Em A Ax Ay ρ)
    {U κ : ℝ → ℝ} (hZi : Integrable (fun P => Real.log (partitionFn μ ε b P)) g) (hκ : Integrable κ g) {V : ℝ} (hV : 0 ≤ V)
    (hthr : b * V < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I)
    (hrel : -(b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂rectMeasure L₁ L₂))
      ≤ ∫ P, (b * kineticAt μ ε (rectMeasure L₁ L₂) (A t) (ρ t) P - b * U P + coldness μ ε b U (rectMeasure L₁ L₂) (ρ 0) P + κ P) ∂g) :
    Em t ≤ (boxBudget μ ε b g (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0) + (∫ P, κ P ∂g) / b) / (1 - b * V / (2 * π / ℓ * lam) ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  set m := rectMeasure L₁ L₂
  have hKi := (hsol.state t ht).integrable_kineticAt
  have hSi := (hsol.state 0 hsol.zero_mem).integrable_entropyAt
  have hsplit : ∫ P, (b * kineticAt μ ε m (A t) (ρ t) P - b * U P + coldness μ ε b U m (ρ 0) P + κ P) ∂g
      = b * (∫ P, kineticAt μ ε m (A t) (ρ t) P ∂g) + (∫ P, (entropyAt μ m (ρ 0) P + Real.log (partitionFn μ ε b P)) ∂g) + ∫ P, κ P ∂g := by
    have h1 : (fun P => b * kineticAt μ ε m (A t) (ρ t) P - b * U P + coldness μ ε b U m (ρ 0) P + κ P)
        = fun P => b * kineticAt μ ε m (A t) (ρ t) P + (entropyAt μ m (ρ 0) P + Real.log (partitionFn μ ε b P)) + κ P := by
      ext P
      unfold coldness
      ring
    have hSZ : Integrable (fun P => entropyAt μ m (ρ 0) P + Real.log (partitionFn μ ε b P)) g := hSi.add hZi
    have h12 : Integrable (fun P => b * kineticAt μ ε m (A t) (ρ t) P + (entropyAt μ m (ρ 0) P + Real.log (partitionFn μ ε b P))) g :=
      (hKi.const_mul b).add hSZ
    rw [h1, integral_add h12 hκ, integral_add (hKi.const_mul b) hSZ, integral_const_mul]
  rw [hsplit] at hrel
  have hen := hsol.energy t ht
  have hfield := hsol.field t ht
  set D := ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂m
  set Kt := ∫ P, kineticAt μ ε m (A t) (ρ t) P ∂g
  set K0 := ∫ P, kineticAt μ ε m (A 0) (ρ 0) P ∂g with hK0
  set SZ := ∫ P, (entropyAt μ m (ρ 0) P + Real.log (partitionFn μ ε b P)) ∂g with hSZ
  set κ0 := ∫ P, κ P ∂g
  set r : ℝ := (2 * π / ℓ * lam) ^ 2 with hr
  have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg hb.le hV) hthr
  have hlam : lam ≠ 0 := by
    rintro rfl
    simp [hr] at hr0
  have hpi := Real.pi_pos
  have hrw : b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * D) = b * (b * V / r) * (lam ^ 2 / 2 * D) := by
    rw [hr]
    field_simp
  have hq0 : 0 ≤ b * V / r := by positivity
  have hq1 : 0 < 1 - b * V / r := by
    rw [sub_pos, div_lt_one hr0]
    exact hthr
  have hstep : b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * D) ≤ b * (b * V / r * Em t) := by
    rw [hrw, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfield hq0) hb.le
  rw [le_div_iff₀ hq1]
  have hen' : b * (Em t + Kt) ≤ b * (Em 0 + K0) := mul_le_mul_of_nonneg_left hen hb.le
  have hfin : b * (Em t * (1 - b * V / r)) ≤ b * (boxBudget μ ε b g m (Em 0) (A 0) (ρ 0) + κ0 / b) := by
    have h1 : b * (boxBudget μ ε b g m (Em 0) (A 0) (ρ 0) + κ0 / b) = b * (Em 0 + K0) + SZ + κ0 := by
      rw [boxBudget, ← hK0, ← hSZ]
      field_simp
    rw [h1]
    linarith
  exact le_of_mul_le_mul_left hfin hb

end Box

/-! ### Comparison of a beam with a beam of another drift -/

section TwoDrifts

variable {b θ u v : ℝ}

/-- `ln (μ_u / μ_v)` is an affine function of `P`. -/
theorem log_density_ratio (hb : 0 < b) (hu : |u| < 1) (hv : |v| < 1) (P : ℝ) :
    Real.log (beamDensity (volume : Measure (Mom 2)) energyRel b u P) - Real.log (beamDensity (volume : Measure (Mom 2)) energyRel b v P)
      = Real.log (jnorm b v) - Real.log (jnorm b u) - b * (v - u) * P := by
  have hM := relMass_pos P
  have h1 : 0 < 1 / b + relMass P := by positivity
  have hNu := jnorm_pos hb hu
  have hNv := jnorm_pos hb hv
  rw [beamDensity_Rel hb, beamDensity_Rel hb, Real.log_div (mul_pos h1 (jexp_pos _ _ _)).ne' hNu.ne',
    Real.log_div (mul_pos h1 (jexp_pos _ _ _)).ne' hNv.ne', Real.log_mul h1.ne' (jexp_pos _ _ _).ne', Real.log_mul h1.ne' (jexp_pos _ _ _).ne',
    jexp, jexp, Real.log_exp, Real.log_exp]
  ring

end TwoDrifts

section Comparison

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b β u v v' : ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {A : X → ℝ} {M : ℝ}

/-- The mean of the shifted partition function over a beam with the drift `v`: `E_v [⟨Z_β(P - A)⟩ / Z_β(P)] ≤ ⟨exp (β v' A)⟩`, if the shift
inequality `hshift` holds with the velocity `v'`. -/
theorem mean_ratio_le (hεb : EnergyLaw μ ε b) (hε : EnergyLaw μ ε β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    (hshift : ∀ a, Integrable (fun P => beamDensity μ ε b v P * (partitionFn μ ε β (P - a) / partitionFn μ ε β P)) ∧
      ∫ P, beamDensity μ ε b v P * (partitionFn μ ε β (P - a) / partitionFn μ ε β P) ≤ Real.exp (β * v' * a)) :
    Integrable (fun P => beamDensity μ ε b v P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P)) ∧
    ∫ P, beamDensity μ ε b v P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) ≤ ∫ x, Real.exp (β * v' * A x) ∂m := by
  have hd0 := beamDensity_nonneg hεb v
  have hdm : Measurable (beamDensity μ ε b v) := (measurable_beamDensity hεb).comp (measurable_const.prodMk measurable_id)
  have hZm := hε.measurable_partitionFn
  have hexp := integrable_exp_mul (m := m) hA hM (β * v')
  set H : ℝ × X → ℝ := fun z => beamDensity μ ε b v z.1 * (partitionFn μ ε β (z.1 - A z.2) / partitionFn μ ε β z.1) with hH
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
  have hfib : ∀ P, ∫ x, H (P, x) ∂m = beamDensity μ ε b v P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) := by
    intro P
    simp only [hH]
    rw [integral_const_mul, integral_div]
    rfl
  refine ⟨by simpa only [hfib] using hHi.integral_prod_left, ?_⟩
  have h1 : ∫ P, beamDensity μ ε b v P * (shiftedPartition μ ε β m A P / partitionFn μ ε β P) = ∫ x, (∫ P, H (P, x)) ∂m := by
    rw [← integral_prod_symm _ hHi, integral_prod _ hHi]
    exact integral_congr_ae (Eventually.of_forall fun P => (hfib P).symm)
  rw [h1]
  exact integral_mono hHi.integral_prod_right hexp fun x => (hshift (A x)).2

/-- **Comparison with a beam of another drift:** `E_u ln (⟨Z_β(P - A)⟩ / Z_β(P)) ≤ D(μ_u | μ_v) + ln ⟨exp (β v' A)⟩`, where `ln (μ_u / μ_v) = l - k P`. -/
theorem two_drifts (hβ : 0 < β) (hεb : EnergyLaw μ ε b) (hε : EnergyLaw μ ε β) (hfu : BeamFinite μ ε b u) (hfv : BeamFinite μ ε b v)
    (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    (hshift : ∀ a, Integrable (fun P => beamDensity μ ε b v P * (partitionFn μ ε β (P - a) / partitionFn μ ε β P)) ∧
      ∫ P, beamDensity μ ε b v P * (partitionFn μ ε β (P - a) / partitionFn μ ε β P) ≤ Real.exp (β * v' * a))
    (hP : Integrable fun P => beamDensity μ ε b u P * |P|) {l k : ℝ}
    (hl : ∀ P, Real.log (beamDensity μ ε b u P) - Real.log (beamDensity μ ε b v P) = l - k * P) :
    Integrable (fun P => beamDensity μ ε b u P * (Real.log (shiftedPartition μ ε β m A P) - Real.log (partitionFn μ ε β P))) ∧
    ∫ P, beamDensity μ ε b u P * (Real.log (shiftedPartition μ ε β m A P) - Real.log (partitionFn μ ε β P))
      ≤ (l - k * ∫ P, beamDensity μ ε b u P * P) + Real.log (∫ x, Real.exp (β * v' * A x) ∂m) := by
  obtain ⟨hYi, hY⟩ := mean_ratio_le (m := m) hεb hε hA hM hshift
  have hone := integral_beamDensity hεb hfu
  have hdi : Integrable (beamDensity μ ε b u) := hfu.div_const _
  have hu0 : ∀ P, 0 < beamDensity μ ε b u P := beamDensity_pos hεb hfu
  have hv0 : ∀ P, 0 < beamDensity μ ε b v P := beamDensity_pos hεb hfv
  have hdm : Measurable (beamDensity μ ε b u) := (measurable_beamDensity hεb).comp (measurable_const.prodMk measurable_id)
  have hZm := hε.measurable_partitionFn
  have hQm := measurable_shiftedPartition (m := m) hε hA
  have hPi : Integrable fun P => beamDensity μ ε b u P * P := by
    refine hP.mono' (hdm.mul measurable_id).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hu0 P).le, Real.norm_eq_abs]
  set R : ℝ → ℝ := fun P => Real.log (shiftedPartition μ ε β m A P) - Real.log (partitionFn μ ε β P) with hR
  have hRi : Integrable fun P => beamDensity μ ε b u P * R P := by
    refine ((hP.const_mul (β * M)).add (hdi.const_mul (β * M * (M + 1)))).mono' (hdm.mul (hQm.log.sub hZm.log)).aestronglyMeasurable
      (Eventually.of_forall fun P => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hu0 P).le, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (abs_log_ratio_le (m := m) hε hβ hA hM P) (hu0 P).le).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨hRi, ?_⟩
  set J := ∫ x, Real.exp (β * v' * A x) ∂m with hJ
  have hJ0 : 0 < J := integral_exp_pos (integrable_exp_mul (m := m) hA hM _)
  set Y : ℝ → ℝ := fun P => shiftedPartition μ ε β m A P / partitionFn μ ε β P with hYdef
  have hpt : ∀ P, beamDensity μ ε b u P * R P
      ≤ J⁻¹ * (beamDensity μ ε b v P * Y P) + ((Real.log J - 1 + l) * beamDensity μ ε b u P - k * (beamDensity μ ε b u P * P)) := by
    intro P
    have hQ := shiftedPartition_pos (m := m) hε hβ hA hM P
    have hZ := hε.partitionFn_pos P
    have hq : 0 < Y P := div_pos hQ hZ
    have hlY : Real.log (Y P) = R P := Real.log_div hQ.ne' hZ.ne'
    have hx := mul_pos (inv_pos.2 hJ0) (mul_pos (hv0 P) hq)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx (hu0 P))
    rw [Real.log_div hx.ne' (hu0 P).ne', Real.log_mul (inv_pos.2 hJ0).ne' (mul_pos (hv0 P) hq).ne', Real.log_mul (hv0 P).ne' hq.ne', Real.log_inv,
      hlY] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hu0 P).le
    rw [mul_sub (beamDensity μ ε b u P) (_ / _) 1, mul_div_cancel₀ _ (hu0 P).ne'] at h2
    have h4 : Real.log (beamDensity μ ε b v P) = Real.log (beamDensity μ ε b u P) - (l - k * P) := by rw [← hl P]; ring
    rw [h4] at h2
    linarith
  have h2i : Integrable fun P => (Real.log J - 1 + l) * beamDensity μ ε b u P - k * (beamDensity μ ε b u P * P) := (hdi.const_mul _).sub (hPi.const_mul _)
  have h := integral_mono hRi ((hYi.const_mul J⁻¹).add h2i) hpt
  have h5 : ∫ P, (J⁻¹ * (beamDensity μ ε b v P * Y P) + ((Real.log J - 1 + l) * beamDensity μ ε b u P - k * (beamDensity μ ε b u P * P)))
        = J⁻¹ * (∫ P, beamDensity μ ε b v P * Y P) + ((Real.log J - 1 + l) - k * ∫ P, beamDensity μ ε b u P * P) := by
    rw [integral_add (hYi.const_mul _) h2i, integral_sub (hdi.const_mul _) (hPi.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      hone, mul_one]
  have h4 : J⁻¹ * (∫ P, beamDensity μ ε b v P * Y P) ≤ 1 := by
    calc _ ≤ J⁻¹ * J := mul_le_mul_of_nonneg_left hY (inv_pos.2 hJ0).le
      _ = 1 := inv_mul_cancel₀ hJ0.ne'
  calc _ ≤ _ := h
    _ = _ := h5
    _ ≤ _ := by linarith

/-- One beam with drift `u`, heated by the factor `θ`. `R` is the logarithm of the shifted partition function, `r` a bound for its mean. -/
theorem beam_release_mean {θ : ℝ} (hθ : 0 ≤ θ) (hεb : EnergyLaw μ ε b) (hfu : BeamFinite μ ε b u) {c R Φ : ℝ → ℝ}
    (hc : Integrable fun P => beamDensity μ ε b u P * c P) (hRi : Integrable fun P => beamDensity μ ε b u P * R P)
    {r : ℝ} (hRle : ∫ P, beamDensity μ ε b u P * R P ≤ r) (hΦ : Integrable fun P => beamDensity μ ε b u P * Φ P) {w : ℝ}
    (hle : ∀ᵐ P, -(w + θ * c P + θ * R P) ≤ Φ P) :
    -(w + θ * (∫ P, beamDensity μ ε b u P * c P) + θ * r) ≤ ∫ P, beamDensity μ ε b u P * Φ P := by
  have hone := integral_beamDensity hεb hfu
  have hd0 := beamDensity_nonneg hεb u
  set d := beamDensity μ ε b u with hd
  have hdi : Integrable d := hfu.div_const _
  have h1 : (fun P => d P * -(w + θ * c P + θ * R P)) = fun P => -(w * d P + θ * (d P * c P) + θ * (d P * R P)) := by
    ext P
    ring
  have h12 : Integrable fun P => w * d P + θ * (d P * c P) := (hdi.const_mul w).add (hc.const_mul θ)
  have h123 : Integrable fun P => w * d P + θ * (d P * c P) + θ * (d P * R P) := h12.add (hRi.const_mul θ)
  have hleft : ∫ P, d P * -(w + θ * c P + θ * R P) = -(w + θ * (∫ P, d P * c P) + θ * ∫ P, d P * R P) := by
    rw [h1, integral_neg, integral_add h12 (hRi.const_mul θ), integral_add (hdi.const_mul w) (hc.const_mul θ), integral_const_mul,
      integral_const_mul, integral_const_mul, hone, mul_one]
  have hlefti : Integrable fun P => d P * -(w + θ * c P + θ * R P) := by
    rw [h1]
    exact h123.neg
  have h := integral_mono_ae hlefti hΦ (by
    filter_upwards [hle] with P hP'
    exact mul_le_mul_of_nonneg_left hP' (hd0 P))
  rw [hleft] at h
  have := mul_le_mul_of_nonneg_left hRle hθ
  linarith

end Comparison

/-! ### One beam in the box -/

section OneBeam

variable {b : ℝ}

theorem jnorm_neg (b u : ℝ) : jnorm b (-u) = jnorm b u := by
  unfold jnorm
  rw [← integral_neg_eq_self (fun P => (1 / b + relMass P) * jexp b u P) volume]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [relMass_neg, jexp_neg]

theorem beam_mean_neg (hb : 0 < b) (u : ℝ) :
    ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b (-u) P * P = -∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P := by
  rw [← integral_neg_eq_self (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * P) volume, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel_neg hb]
  ring

/-- The relative entropy `D(μ_u | μ_v) = ln N(v) - ln N(u) - b (v - u) E_u P` of two beams. -/
noncomputable def beamDiv (b u v : ℝ) : ℝ :=
  Real.log (jnorm b v) - Real.log (jnorm b u) - b * (v - u) * ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P

theorem beamDiv_neg (hb : 0 < b) (u v : ℝ) : beamDiv b (-u) (-v) = beamDiv b u v := by
  unfold beamDiv
  rw [jnorm_neg, jnorm_neg, beam_mean_neg hb]
  ring

theorem beamDiv_self (b u : ℝ) : beamDiv b u u = 0 := by simp [beamDiv]

/-- What a beam can release, as a function of the heating factor `θ`, the fraction `χ` and the relative entropy `D`. -/
noncomputable def releaseBound (θ χ D : ℝ) : ℝ :=
  (θ - 1) ^ 2 / 20 + θ * (2 * cOne (1 - 1 / θ) - cOne ((1 - 1 / θ) * (1 - χ))) + θ * D + 6 / 5 * (θ - 1)

/-- One beam with the drift `u`, heated by the factor `θ` and compared with a beam of drift `v`. -/
theorem one_beam (hb : 0 < b) {L₁ L₂ ℓ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ) {A Ax Ay : ℝ × ℝ → ℝ}
    (hA : IsPotential L₁ L₂ A Ax Ay) {Φ : ℝ → ℝ} {θ u v : ℝ} (hθ : 1 ≤ θ) (hu : |u| < 1) (hv : |v| < 1)
    (hΦ : Integrable fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P)
    (hpoint : ∀ᵐ P, -((θ - 1) ^ 2 / 20 + θ * (Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P)
          - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P) - b * (1 - 1 / θ) * refEnergyRel b P)
        + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyRel (b / θ) (rectMeasure L₁ L₂) A P)
          - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P))) ≤ Φ P)
    (hS : (b * slowDrift b θ v) ^ 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂) ≤ 6 / 5 * (θ ^ 2 - 1)) :
    -(b * (∫ x, A x ∂rectMeasure L₁ L₂) * slowDrift b θ v + releaseBound θ (heatFrac b u) (beamDiv b u v))
      ≤ ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P := by
  have := rectMeasure_isProbability h₁ h₂
  have hθ0 : 0 < θ := by linarith
  have hβ : 0 < b / θ := div_pos hb hθ0
  obtain ⟨M, hM⟩ := hA.bounded h₁ h₂
  have hAm := hA.cont.measurable
  have hεb := energyLaw_Rel 2 hb
  have hε := energyLaw_Rel 2 hβ
  have hfu := beamFinite_Rel 2 hb hu
  set m := rectMeasure L₁ L₂ with hm
  set abar := ∫ x, A x ∂m with habar
  set w := slowDrift b θ v with hw
  obtain ⟨hRi, hRle⟩ := two_drifts (m := m) (l := Real.log (jnorm b v) - Real.log (jnorm b u)) (k := b * (v - u)) hβ hεb hε hfu
    (beamFinite_Rel 2 hb hv) hAm hM (shift_Rel hb hv hθ) (integrable_beam_abs hb hu) (log_density_ratio hb hu hv)
  obtain ⟨hci, hcv⟩ := heat_cost_mean hb hu (2 * cOne (1 - 1 / θ) - cOne ((1 - 1 / θ) * (1 - heatFrac b u)))
    ((1 - 1 / θ) / (1 - (1 - 1 / θ) * (1 - heatFrac b u)) - (1 - 1 / θ))
  have h1 := beam_release_mean (w := (θ - 1) ^ 2 / 20) hθ0.le hεb hfu hci hRi hRle hΦ (by
    filter_upwards [hpoint] with P hP
    refine le_trans ?_ hP
    have h8 := mul_le_mul_of_nonneg_left (heat_cost_tangent hb hθ (heatFrac_nonneg hb hu) P) hθ0.le
    linarith)
  rw [hcv] at h1
  refine le_trans ?_ h1
  have hexp : ∫ x, Real.exp (b / θ * w * A x) ∂m = Real.exp (b / θ * w * abar) * ∫ x, Real.exp (b / θ * w * (A x - abar)) ∂m := by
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
  have hpos : 0 < ∫ x, Real.exp (b / θ * w * (A x - abar)) ∂m := by
    obtain ⟨M', hM'⟩ := (hA.sub_const abar).bounded h₁ h₂
    exact integral_exp_pos (integrable_exp_mul (hAm.sub_const abar) hM' _)
  have h10 := mul_log_mean_exp_sharp h₁ h₂ hℓ₁ hℓ₂ (hA.sub_const abar) hA0 (s := b / θ * w) hθ (by
    rw [← hm, show θ * (b / θ * w) = b * w by field_simp]
    exact hS)
  rw [hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  have h11 : θ * (b / θ * w * abar) = b * abar * w := by field_simp
  have h12 : θ * ((Real.log (jnorm b v) - Real.log (jnorm b u) - b * (v - u) * ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P)
      + (b / θ * w * abar + Real.log (∫ x, Real.exp (b / θ * w * (A x - abar)) ∂m)))
        = θ * beamDiv b u v + b * abar * w + θ * Real.log (∫ x, Real.exp (b / θ * w * (A x - abar)) ∂m) := by
    rw [← h11, beamDiv]
    ring
  rw [h12, releaseBound]
  linarith

/-- **The choice of the drift.** For a beam with the drift `u ∈ (0, 9/10]` in a field with the number `z` there is a drift `v` such that heating by
`θ = √(1 + z u²)` slows the beam `v` to the velocity `r̂ u`, and the energy that can be released is at most `½ a z (1 + ς) u²` with `a = 6/5`. -/
theorem exists_drift (hU : UnsymInequality) (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z) {u : ℝ} (hu : 0 < u) (hu9 : u ≤ 9 / 10) :
    ∃ θ v : ℝ, 1 ≤ θ ∧ θ ^ 2 - 1 = z * u ^ 2 ∧ |v| < 1 ∧ slowDrift b θ v = rHat b z * u ∧
      releaseBound θ (heatFrac b u) (beamDiv b u v) ≤ 3 / 5 * (z * (1 + slowF b z)) * u ^ 2 := by
  have hu1 : u < 1 := by linarith
  have hθ := one_le_thetaF hz u
  have hr0 := rHat_pos hb hz
  have hr1 := rHat_le_one hb hz
  obtain ⟨y, hy, hχ, hr⟩ := beam_ratio hb hu hu1
  obtain ⟨v, hv0, hv1, hv⟩ := slowDrift_surjective hb hθ (mul_pos hr0 hu) (by nlinarith : rHat b z * u < 1)
  have h1 := hr v hv0 hv1 (thetaF z u - 1) (by linarith)
  rw [add_sub_cancel, hv] at h1
  refine ⟨thetaF z u, v, hθ, by rw [thetaF_sq hz]; ring, by rwa [abs_of_pos hv0], hv, ?_⟩
  have h2 := cost_le_gain hU hb hz hu hu9 hy h1.1 h1.2
  have h3 : beamDiv b u v ≤ 1 / 2 * lambdaF b (max u v) * (v - u) ^ 2 := beam_entropy hb hu hu1 hv0 hv1
  have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hθ)
  have h5 := gain_sum hz b u
  have h6 : heatCost b z u y = thetaF z u * (2 * cOne (1 - 1 / thetaF z u) - cOne ((1 - 1 / thetaF z u) * (1 - heatFrac b u))) := by
    rw [hχ, heatCost]
  rw [releaseBound, ← h6]
  linarith

/-- **What one beam can release**, for every drift `|u| ≤ 9/10`: at most `b r̂ u ⟨A⟩ + ½ b² u² ⟨|∇A|²⟩ / k₁²`. -/
theorem beam_lower (hU : UnsymInequality) (hb : 0 < b) {L₁ L₂ ℓ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {A Ax Ay : ℝ × ℝ → ℝ} (hA : IsPotential L₁ L₂ A Ax Ay) {Φ : ℝ → ℝ} {z S : ℝ} (hz : 0 ≤ z)
    (hSdef : (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂ = S) (hzS : z * (1 + slowF b z) = 5 / 6 * (b ^ 2 * S))
    {u : ℝ} (hu : |u| ≤ 9 / 10) (hΦ : Integrable fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P)
    (hpoint : ∀ᵐ P, ∀ θ : ℝ, 1 ≤ θ → -((θ - 1) ^ 2 / 20 + θ * (Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P)
          - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P) - b * (1 - 1 / θ) * refEnergyRel b P)
        + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyRel (b / θ) (rectMeasure L₁ L₂) A P)
          - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P))) ≤ Φ P) :
    -(b * (∫ x, A x ∂rectMeasure L₁ L₂) * rHat b z * u + b ^ 2 * S / 2 * u ^ 2)
      ≤ ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P := by
  have hu1 : |u| < 1 := by linarith
  have hr2 := rHat_sq hb hz
  have hfield : ∀ {p θ : ℝ}, θ ^ 2 - 1 = z * p ^ 2 → (b * (rHat b z * p)) ^ 2 * S = 6 / 5 * (θ ^ 2 - 1) := by
    intro p θ h
    have h3 : b ^ 2 * S = 6 / 5 * (z * (1 + slowF b z)) := by linarith
    calc _ = rHat b z ^ 2 * p ^ 2 * (b ^ 2 * S) := by ring
      _ = 6 / 5 * (z * p ^ 2) * (rHat b z ^ 2 * (1 + slowF b z)) := by rw [h3]; ring
      _ = _ := by rw [hr2, h, mul_one]
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · obtain ⟨θ, v, hθ, hθz, hv, hsv, hrel⟩ := exists_drift hU hb hz (u := -u) (by linarith) (by rw [abs_of_neg h0] at hu; exact hu)
    have hsv' : slowDrift b θ (-v) = rHat b z * u := by rw [slowDrift_neg hb, hsv]; ring
    have h := one_beam hb h₁ h₂ hℓ₁ hℓ₂ hA hθ hu1 (by rwa [abs_neg] : |-v| < 1) hΦ (hpoint.mono fun P hP => hP θ hθ)
      (by rw [hSdef, hsv']; exact (hfield (by rw [hθz, neg_sq])).le)
    rw [hsv', ← heatFrac_neg hb, ← beamDiv_neg hb, neg_neg] at h
    rw [hzS] at hrel
    refine le_trans ?_ h
    linarith
  · have h := one_beam hb h₁ h₂ hℓ₁ hℓ₂ hA le_rfl hu1 hu1 hΦ (hpoint.mono fun P hP => hP 1 le_rfl)
    have hs0 : slowDrift b 1 0 = 0 := by
      have h3 := slowDrift_neg (u := 0) hb 1
      rw [neg_zero] at h3
      linarith
    rw [hs0] at h
    refine le_trans (le_of_eq ?_) (h (by simp))
    simp [releaseBound, beamDiv_self, cOne]
  · obtain ⟨θ, v, hθ, hθz, hv, hsv, hrel⟩ := exists_drift hU hb hz h0 (by rw [abs_of_pos h0] at hu; exact hu)
    have h := one_beam hb h₁ h₂ hℓ₁ hℓ₂ hA hθ hu1 hv hΦ (hpoint.mono fun P hP => hP θ hθ)
      (by rw [hSdef, hsv]; exact (hfield hθz).le)
    rw [hsv] at h
    rw [hzS] at hrel
    refine le_trans ?_ h
    linarith

end OneBeam

/-! ### The threshold -/

/-- **Threshold in a rectangular box, relativistic beams with unsymmetric drifts.** The distribution `ν` of the drift velocities has zero mean and is
supported in `|u| ≤ 9/10`. No symmetry is needed. `h_P` is `coldness … P`, and the initial state enters through the mean of `(h_P⁺)²`. -/
theorem box_threshold_unsymmetric (hU : UnsymInequality) {b : ℝ} (hb : 0 < b) {L₁ L₂ ℓ lam : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| ≤ 9 / 10) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hκ : Integrable (fun P => max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2)
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0)
        + 5 / b * ∫ P, max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2
            ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have hε := energyLaw_Rel 2 hb
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyRel b u := hν.mono fun u hu => beamFinite_Rel 2 hb (by linarith)
  have hgp := beamMomentum_isProbability hε hfin
  have := rectMeasure_isProbability h₁ h₂
  have hν1 : Integrable (fun u : ℝ => u) ν := Integrable.of_bound (C := 9 / 10) (by fun_prop) (hν.mono fun u hu => by rwa [Real.norm_eq_abs])
  have hν2 : Integrable (fun u : ℝ => u ^ 2) ν := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [hν] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg u), ← sq_abs]
    nlinarith [abs_nonneg u]
  set g := beamMomentum (volume : Measure (Mom 2)) energyRel b ν with hg
  set m := rectMeasure L₁ L₂ with hm
  have hst := hsol.state t ht
  have hs0 := hsol.state 0 hsol.zero_mem
  obtain ⟨M0, hM0⟩ := (hsol.potential 0 hsol.zero_mem).bounded h₁ h₂
  obtain ⟨hUi, hZi⟩ := integrable_reference hb (hs0.integrable_abs hε hM0)
  set hc : ℝ → ℝ := coldness volume energyRel b (refEnergyRel b) m (ρ 0) with hhc
  have hκ5 : Integrable (fun P => 5 * max (hc P) 0 ^ 2) g := hκ.const_mul 5
  rw [show 5 / b * ∫ P, max (hc P) 0 ^ 2 ∂g = (∫ P, 5 * max (hc P) 0 ^ 2 ∂g) / b by rw [integral_const_mul]; ring]
  refine box_bound_penalty (U := refEnergyRel b) (κ := fun P => 5 * max (hc P) 0 ^ 2) hb h₁ h₂ (h₁.trans_le hℓ₁) hsol hZi hκ5
    (integral_nonneg fun u => sq_nonneg u) hthr ht ?_
  -- the energy released by the beams
  obtain ⟨M, hM⟩ := (hsol.potential t ht).bounded h₁ h₂
  have hAm := (hsol.potential t ht).cont.measurable
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂m with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  set Φ : ℝ → ℝ := fun P => b * kineticAt volume energyRel m (A t) (ρ t) P - b * refEnergyRel b P + hc P + 5 * max (hc P) 0 ^ 2 with hΦ
  have hΦi : Integrable Φ g := by
    have hci : Integrable hc g := (hs0.integrable_entropyAt.add hZi).add (hUi.const_mul b)
    exact (((hst.integrable_kineticAt.const_mul b).sub (hUi.const_mul b)).add hci).add hκ5
  have hΦm : Measurable Φ := by
    have hK : Measurable (kineticAt volume energyRel m (A t) (ρ t)) := by
      have h1 : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyRel z.2.2 (z.1 - A t z.2.1) * ρ t z :=
        (hε.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.sub (hAm.comp (measurable_fst.comp measurable_snd))))).mul hst.measurable
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    have hUm : Measurable (refEnergyRel b) := (continuous_refEnergyRel hb).measurable
    have hE : Measurable (entropyAt (volume : Measure (Mom 2)) m (ρ 0)) :=
      (hs0.measurable.mul hs0.measurable.log).stronglyMeasurable.integral_prod_right'.measurable
    have hcm : Measurable hc := (hE.add hε.measurable_partitionFn.log).add (hUm.const_mul b)
    exact (((hK.const_mul b).sub (hUm.const_mul b)).add hcm).add (((hcm.max measurable_const).pow_const 2).const_mul 5)
  -- the inequality at almost every `P`, for every heating factor `θ`
  have hpoint : ∀ᵐ P, ∀ θ : ℝ, 1 ≤ θ → -((θ - 1) ^ 2 / 20 + θ * (Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P) - b * (1 - 1 / θ) * refEnergyRel b P)
      + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyRel (b / θ) m (A t) P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P))) ≤ Φ P := by
    refine ae_of_ae_beamMomentum hε hfin ?_
    filter_upwards [hst.mass, hst.finite_energy.prod_right_ae, hst.finite_entropy.prod_right_ae, hsol.entropy t ht] with P h3 h4 h5 h6 θ hθ
    exact release_quad hb hθ (energyLaw_Rel 2 (div_pos hb (by linarith))) hAm hM hst.nonneg h3 h4 h5 h6 (refEnergyRel b P)
      (Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P))
  -- one slowing factor for all beams
  obtain ⟨z, hz, hzS⟩ := exists_slowing hb (Q := 5 / 6 * (b ^ 2 * S)) (by positivity)
  obtain ⟨hj, heq⟩ := integral_beamMomentum hε hΦm hΦi
  set abar := ∫ x, A t x ∂m with habar
  have hbeam : ∀ᵐ u ∂ν, -(b * abar * rHat b z * u + b ^ 2 * S / 2 * u ^ 2)
      ≤ ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P := by
    filter_upwards [hν, hj.prod_right_ae] with u hu hui
    exact beam_lower hU hb h₁ h₂ hℓ₁ hℓ₂ (hsol.potential t ht) hz hS.symm hzS hu hui hpoint
  -- average over the beams: the mean of `A` drops out because `ν` has zero mean
  have hlin : Integrable (fun u : ℝ => b * abar * rHat b z * u) ν := hν1.const_mul _
  have hsq : Integrable (fun u : ℝ => b ^ 2 * S / 2 * u ^ 2) ν := hν2.const_mul _
  have hF : ∫ u, -(b * abar * rHat b z * u + b ^ 2 * S / 2 * u ^ 2) ∂ν ≤ ∫ u, (∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P) ∂ν :=
    integral_mono_ae (hlin.add hsq).neg hj.integral_prod_left hbeam
  have hL : ∫ u, -(b * abar * rHat b z * u + b ^ 2 * S / 2 * u ^ 2) ∂ν = -(b ^ 2 * S / 2 * ∫ u, u ^ 2 ∂ν) := by
    rw [integral_neg, integral_add hlin hsq, integral_const_mul, integral_const_mul, hν0, mul_zero, zero_add]
  rw [hL] at hF
  rw [heq]
  refine le_trans (le_of_eq ?_) hF
  ring

section TwoDimensions

variable {b L₁ L₂ ℓ lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}

/-- **Theorem 24**, from the elementary inequality `UnsymInequality`. -/
theorem threshold_2_unsymmetric_of (hU : UnsymInequality) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 9 / 10) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Φ ρ)
    (hκ : Integrable (fun P => max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2)
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
      ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          + 5 / b * ∫ P, max (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P) 0 ^ 2
              ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν)
        / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have := beamMomentum_isProbability (energyLaw_Rel 2 hb) (hν.mono fun u hu => beamFinite_Rel 2 hb (by linarith : |u| < 1))
  exact box_threshold_unsymmetric hU hb h₁ h₂ (hℓ ▸ le_max_left _ _) (hℓ ▸ le_max_right _ _) hν hν0 (hsol.isBoxEvolution (Or.inr rfl) h₁ h₂) hκ hthr ht

end TwoDimensions

end WeibelThreshold
