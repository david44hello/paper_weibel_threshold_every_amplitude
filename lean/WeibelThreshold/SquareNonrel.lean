-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SquareNonrel.lean - the exact threshold in a rectangular box for nonrelativistic beams
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.SquareThreshold

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}

/-- What the two-dimensional theorem uses about a solution of the Vlasov-Maxwell equations on the set `I` of times, in the box
`(0, L₁] × (0, L₂]`. Compared with `IsEvolution`, the entropy integral must not increase at (almost) every value of `P`. -/
structure IsBoxEvolution (μ : Measure W) (ε : W → ℝ → ℝ) (g : Measure ℝ) (L₁ L₂ lam : ℝ) (I : Set ℝ)
    (Em : ℝ → ℝ) (A Ax Ay : ℝ → ℝ × ℝ → ℝ) (ρ : ℝ → ℝ × (ℝ × ℝ) × W → ℝ) : Prop where
  zero_mem : (0 : ℝ) ∈ I
  state : ∀ t ∈ I, IsBoxState μ ε g (rectMeasure L₁ L₂) (A t) (ρ t)
  potential : ∀ t ∈ I, IsPotential L₁ L₂ (A t) (Ax t) (Ay t)
  field : ∀ t ∈ I, lam ^ 2 / 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂rectMeasure L₁ L₂ ≤ Em t
  energy : ∀ t ∈ I, Em t + ∫ P, kineticAt μ ε (rectMeasure L₁ L₂) (A t) (ρ t) P ∂g
    ≤ Em 0 + ∫ P, kineticAt μ ε (rectMeasure L₁ L₂) (A 0) (ρ 0) P ∂g
  entropy : ∀ t ∈ I, ∀ᵐ P ∂g, entropyAt μ (rectMeasure L₁ L₂) (ρ t) P ≤ entropyAt μ (rectMeasure L₁ L₂) (ρ 0) P

theorem IsBoxState.integrable_kineticAt [SFinite μ] {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {g : Measure ℝ} [SFinite g] {A : X → ℝ}
    {ρ : ℝ × X × W → ℝ} (hs : IsBoxState μ ε g m A ρ) : Integrable (kineticAt μ ε m A ρ) g := hs.finite_energy.integral_prod_left

theorem IsBoxState.integrable_entropyAt [SFinite μ] {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {g : Measure ℝ} [SFinite g] {A : X → ℝ}
    {ρ : ℝ × X × W → ℝ} (hs : IsBoxState μ ε g m A ρ) : Integrable (entropyAt μ m ρ) g := hs.finite_entropy.integral_prod_left

/-- From the energy that the beams can release to the bound on the field energy. -/
theorem box_bound [SFinite μ] {g : Measure ℝ} [IsProbabilityMeasure g] {L₁ L₂ ℓ lam : ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : 0 < ℓ)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × W → ℝ} (hsol : IsBoxEvolution μ ε g L₁ L₂ lam I Em A Ax Ay ρ)
    {U : ℝ → ℝ} (hUi : Integrable U g) (hZi : Integrable (fun P => Real.log (partitionFn μ ε b P)) g)
    (hκ : Integrable (fun P => coldPenalty (coldness μ ε b U (rectMeasure L₁ L₂) (ρ 0) P)) g) {V : ℝ} (hV : 0 ≤ V)
    (hthr : b * V < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I)
    (hrel : -(b ^ 2 * V / 2 * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂rectMeasure L₁ L₂))
      ≤ ∫ P, (b * kineticAt μ ε (rectMeasure L₁ L₂) (A t) (ρ t) P - b * U P + coldness μ ε b U (rectMeasure L₁ L₂) (ρ 0) P
        + coldPenalty (coldness μ ε b U (rectMeasure L₁ L₂) (ρ 0) P)) ∂g) :
    Em t ≤ (boxBudget μ ε b g (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0)
        + (∫ P, coldPenalty (coldness μ ε b U (rectMeasure L₁ L₂) (ρ 0) P) ∂g) / b) / (1 - b * V / (2 * π / ℓ * lam) ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  set m := rectMeasure L₁ L₂
  have hKi := (hsol.state t ht).integrable_kineticAt
  have hSi := (hsol.state 0 hsol.zero_mem).integrable_entropyAt
  set κ : ℝ → ℝ := fun P => coldPenalty (coldness μ ε b U m (ρ 0) P) with hκdef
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

/-! ### Nonrelativistic beams, two momentum components in the plane of the box -/

theorem partitionFn_NR_two {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    partitionFn (volume : Measure (Mom 2)) energyNR β P = 2 * π / β * Real.exp (-(β / 2) * P ^ 2) := by
  have h : partitionFn (volume : Measure (Mom 2)) energyNR β 0 = 2 * π / β := by
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Mom 2) (half_pos hβ)
    have h2 : partitionFn (volume : Measure (Mom 2)) energyNR β 0 = ∫ v : Mom 2, Real.exp (-(β / 2) * ‖v‖ ^ 2) := by
      unfold partitionFn
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [energyNR]
      congr 1
      ring
    rw [h2, h1]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    rw [div_self (two_ne_zero), Real.rpow_one]
    field_simp
  rw [partitionFn_NR 2 β P, h, mul_comm]

theorem log_partitionFn_NR_two {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    Real.log (partitionFn (volume : Measure (Mom 2)) energyNR β P) = Real.log (2 * π / β) - β / 2 * P ^ 2 := by
  have := Real.pi_pos
  rw [partitionFn_NR_two hβ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Mean energy of the undisturbed nonrelativistic electrons with canonical momentum `P`: `T + P²/2`. -/
noncomputable def refEnergyNR (b P : ℝ) : ℝ := 1 / b + P ^ 2 / 2

/-- In the nonrelativistic case `h_P = S_P + ln (2 π e / b)`. -/
theorem coldness_NR {X : Type*} [MeasurableSpace X] {m : Measure X} (hb : 0 < b) (ρ : ℝ × X × Mom 2 → ℝ) (P : ℝ) :
    coldness volume energyNR b (refEnergyNR b) m ρ P = entropyAt volume m ρ P + Real.log (2 * π * Real.exp 1 / b) := by
  have hpi := Real.pi_pos
  have h : 2 * π * Real.exp 1 / b = 2 * π / b * Real.exp 1 := by ring
  rw [coldness, log_partitionFn_NR_two hb, refEnergyNR, h, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- The shift after heating: for `β = b/θ ≤ b`, `∫ g_u(P) Z_β(P - a) / Z_β(P) dP ≤ exp (β u a)`. -/
theorem shift_NR (hb : 0 < b) {β : ℝ} (hβ : 0 < β) (hβb : β ≤ b) (u a : ℝ) :
    Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyNR b u P
      * (partitionFn (volume : Measure (Mom 2)) energyNR β (P - a) / partitionFn (volume : Measure (Mom 2)) energyNR β P)) ∧
    ∫ P, beamDensity (volume : Measure (Mom 2)) energyNR b u P
      * (partitionFn (volume : Measure (Mom 2)) energyNR β (P - a) / partitionFn (volume : Measure (Mom 2)) energyNR β P)
        ≤ Real.exp (β * u * a) := by
  have hpi := Real.pi_pos
  set C := Real.exp (β * u * a + β ^ 2 * a ^ 2 / (2 * b) - β * a ^ 2 / 2) with hC
  have hform : ∀ P, beamDensity (volume : Measure (Mom 2)) energyNR b u P
      * (partitionFn (volume : Measure (Mom 2)) energyNR β (P - a) / partitionFn (volume : Measure (Mom 2)) energyNR β P)
        = C * √(b / (2 * π)) * Real.exp (-(b / 2) * (P - (u + β * a / b)) ^ 2) := by
    intro P
    have h1 : partitionFn (volume : Measure (Mom 2)) energyNR β (P - a) / partitionFn (volume : Measure (Mom 2)) energyNR β P
        = Real.exp (β * P * a - β * a ^ 2 / 2) := by
      rw [partitionFn_NR_two hβ, partitionFn_NR_two hβ, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
      congr 1
      ring
    have h2 : Real.exp (-(b / 2) * (P - u) ^ 2) * Real.exp (β * P * a - β * a ^ 2 / 2)
        = C * Real.exp (-(b / 2) * (P - (u + β * a / b)) ^ 2) := by
      rw [hC, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h1, beamDensity_NR 2 hb]
    linear_combination √(b / (2 * π)) * h2
  simp_rw [hform]
  refine ⟨((integrable_exp_neg_mul_sq (half_pos hb)).comp_sub_right _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun P => Real.exp (-(b / 2) * P ^ 2)) (u + β * a / b), integral_gaussian]
  have h1 : √(b / (2 * π)) * √(π / (b / 2)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show b / (2 * π) * (π / (b / 2)) = 1 by field_simp, Real.sqrt_one]
  rw [mul_assoc, h1, mul_one, hC]
  apply Real.exp_le_exp.2
  have h2 : β ^ 2 * a ^ 2 / (2 * b) ≤ β * a ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hβ.le (sq_nonneg a)) (sub_nonneg.2 hβb)]
  linarith

/-- **Exact threshold in a rectangular box, nonrelativistic beams.** The electrons are any mixture of Maxwellian beams of temperature `T = 1/b`
(units `m = c = 1`) with drift velocities `u` distributed by `ν`, zero mean drift and finite mean square drift. The momentum `w` has two components in
the plane of the box `(0, L₁] × (0, L₂]`. Let `ℓ` be at least as long as both sides, `k₁ = 2π/ℓ`. If `(k₁ λ)² > b ⟨u²⟩`, then at every amplitude and
every time of the solution the field energy is at most `(B + ⟨κ(h_P)⟩ / b) / (1 - b ⟨u²⟩ / (k₁ λ)²)`, for any initial fields. -/
theorem square_threshold_nonrelativistic (hb : 0 < b) {L₁ L₂ ℓ lam : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyNR (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hκ : Integrable (fun P => coldPenalty (coldness volume energyNR b (refEnergyNR b) (rectMeasure L₁ L₂) (ρ 0) P))
      (beamMomentum (volume : Measure (Mom 2)) energyNR b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ (boxBudget volume energyNR b (beamMomentum (volume : Measure (Mom 2)) energyNR b ν) (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0)
        + (∫ P, coldPenalty (coldness volume energyNR b (refEnergyNR b) (rectMeasure L₁ L₂) (ρ 0) P)
            ∂beamMomentum (volume : Measure (Mom 2)) energyNR b ν) / b)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have hε := energyLaw_NR 2 hb
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyNR b u := Eventually.of_forall (beamFinite_NR 2 hb)
  have hgp := beamMomentum_isProbability hε hfin
  have := rectMeasure_isProbability h₁ h₂
  have hP2 := integrable_sq_beamMomentum_NR 2 hb hν2
  set g := beamMomentum (volume : Measure (Mom 2)) energyNR b ν with hg
  set m := rectMeasure L₁ L₂ with hm
  have hUi : Integrable (refEnergyNR b) g := (integrable_const (1 / b)).add (hP2.div_const 2)
  have hZi : Integrable (fun P => Real.log (partitionFn (volume : Measure (Mom 2)) energyNR b P)) g := by
    simp_rw [log_partitionFn_NR_two hb]
    exact (integrable_const _).sub (hP2.const_mul _)
  have hPi : Integrable (fun P : ℝ => |P|) g := by
    refine ((integrable_const (1 : ℝ)).add hP2).mono' measurable_id.abs.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs, id]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  refine box_bound hb h₁ h₂ (h₁.trans_le hℓ₁) hsol hUi hZi hκ (integral_nonneg fun u => sq_nonneg u) hthr ht ?_
  -- the energy released by the beams
  have hst := hsol.state t ht
  have hs0 := hsol.state 0 hsol.zero_mem
  obtain ⟨M, hM⟩ := (hsol.potential t ht).bounded h₁ h₂
  have hAm := (hsol.potential t ht).cont.measurable
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂m with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  set abar := ∫ x, A t x ∂m with habar
  set hc : ℝ → ℝ := coldness volume energyNR b (refEnergyNR b) m (ρ 0) with hhc
  set Φ : ℝ → ℝ := fun P => b * kineticAt volume energyNR m (A t) (ρ t) P - b * refEnergyNR b P + hc P + coldPenalty (hc P) with hΦ
  have hΦi : Integrable Φ g := by
    have hci : Integrable hc g := (hs0.integrable_entropyAt.add hZi).add (hUi.const_mul b)
    exact (((hst.integrable_kineticAt.const_mul b).sub (hUi.const_mul b)).add hci).add hκ
  have hΦm : Measurable Φ := by
    have hK : Measurable (kineticAt volume energyNR m (A t) (ρ t)) := by
      have h1 : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyNR z.2.2 (z.1 - A t z.2.1) * ρ t z :=
        (hε.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.sub (hAm.comp (measurable_fst.comp measurable_snd))))).mul hst.measurable
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    have hU : Measurable (refEnergyNR b) := by unfold refEnergyNR; fun_prop
    have hE : Measurable (entropyAt (volume : Measure (Mom 2)) m (ρ 0)) :=
      (hs0.measurable.mul hs0.measurable.log).stronglyMeasurable.integral_prod_right'.measurable
    have hcm : Measurable hc := (hE.add hε.measurable_partitionFn.log).add (hU.const_mul b)
    exact (((hK.const_mul b).sub (hU.const_mul b)).add hcm).add (monotone_coldPenalty.measurable.comp hcm)
  -- the inequality at almost every `P`, for every heating factor
  have hpoint : ∀ᵐ P, ∀ θ : ℝ, 1 ≤ θ → -(heatSlack (θ - 1) + θ * (Real.log θ - (1 - 1 / θ))
      + θ * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyNR (b / θ) m (A t) P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR (b / θ) P))) ≤ Φ P := by
    refine ae_of_ae_beamMomentum hε hfin ?_
    filter_upwards [hst.mass, hst.finite_energy.prod_right_ae, hst.finite_entropy.prod_right_ae, hsol.entropy t ht] with P h3 h4 h5 h6 θ hθ
    have hθ0 : 0 < θ := by linarith
    have h7 := release_at hb hθ (energyLaw_NR 2 (div_pos hb hθ0)) hAm hM hst.nonneg h3 h4 h5 h6 (refEnergyNR b P)
      (Real.log (partitionFn (volume : Measure (Mom 2)) energyNR b P))
    have h8 : Real.log (partitionFn (volume : Measure (Mom 2)) energyNR (b / θ) P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyNR b P) - b * (1 - 1 / θ) * refEnergyNR b P = Real.log θ - (1 - 1 / θ) := by
      have hpi := Real.pi_pos
      rw [log_partitionFn_NR_two hb, log_partitionFn_NR_two (div_pos hb hθ0), refEnergyNR,
        show 2 * π / (b / θ) = 2 * π / b * θ by field_simp, Real.log_mul (by positivity) hθ0.ne']
      field_simp
      ring
    rw [h8] at h7
    exact h7
  -- each beam
  obtain ⟨hj, heq⟩ := integral_beamMomentum hε hΦm hΦi
  obtain ⟨hjP, _⟩ := integral_beamMomentum hε (φ := fun P => |P|) measurable_id.abs hPi
  have hbeam : ∀ᵐ u ∂ν, -(b * abar * u + b ^ 2 * S / 2 * u ^ 2) ≤ ∫ P, beamDensity (volume : Measure (Mom 2)) energyNR b u P * Φ P := by
    filter_upwards [hj.prod_right_ae, hjP.prod_right_ae] with u hu1 hu2
    set θ := √(1 + b ^ 2 * u ^ 2 * S) with hθdef
    have hθ2 : θ ^ 2 = 1 + b ^ 2 * u ^ 2 * S := Real.sq_sqrt (by positivity)
    have hθ : 1 ≤ θ := Real.one_le_sqrt.2 (by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg u)) hS0])
    have hθ0 : 0 < θ := by linarith
    have hβ := div_pos hb hθ0
    have hdi : Integrable (beamDensity (volume : Measure (Mom 2)) energyNR b u) := (beamFinite_NR 2 hb u).div_const _
    have h9 := beam_release_ge (c := fun _ => Real.log θ - (1 - 1 / θ)) (w := heatSlack (θ - 1)) hb hθ hε (energyLaw_NR 2 hβ)
      (beamFinite_NR 2 hb u) hAm hM (shift_NR hb hβ (div_le_self hb.le hθ) u) hu2 (hdi.mul_const _) hu1
      (hpoint.mono fun P hP => hP θ hθ)
    refine le_trans ?_ h9
    rw [integral_mul_const, integral_beamDensity hε (beamFinite_NR 2 hb u), one_mul]
    have hexp : ∫ x, Real.exp (b / θ * u * A t x) ∂m = Real.exp (b / θ * u * abar) * ∫ x, Real.exp (b / θ * u * (A t x - abar)) ∂m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    have hA0 : ∫ x, (A t x - abar) ∂m = 0 := by
      have hAi : Integrable (A t) m := Integrable.of_bound (C := M) hAm.aestronglyMeasurable (Eventually.of_forall hM)
      rw [integral_sub hAi (integrable_const _)]
      simp [habar]
    have hpos : 0 < ∫ x, Real.exp (b / θ * u * (A t x - abar)) ∂m := by
      obtain ⟨M', hM'⟩ := ((hsol.potential t ht).sub_const abar).bounded h₁ h₂
      exact integral_exp_pos (integrable_exp_mul (hAm.sub_const abar) hM' _)
    have h10 := mul_log_mean_exp_le h₁ h₂ hℓ₁ hℓ₂ ((hsol.potential t ht).sub_const abar) hA0 (s := b / θ * u) hθ (le_of_eq (by
      rw [← hm, ← hS, hθ2]
      field_simp
      ring))
    rw [hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    have h11 : θ * (b / θ * u * abar) = b * abar * u := by field_simp
    have h12 : θ * (Real.log θ - (1 - 1 / θ)) = θ * Real.log θ - θ + 1 := by field_simp; ring
    rw [h12, mul_add, h11, heatSlack, add_sub_cancel]
    nlinarith
  -- average over the beams: zero mean drift removes the mean of `A`
  have hν1 : Integrable (fun u : ℝ => u) ν := by
    refine ((integrable_const (1 : ℝ)).add hν2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, id]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]
  have h13 := integral_mono_ae ((hν1.const_mul (b * abar)).add (hν2.const_mul (b ^ 2 * S / 2))).neg hj.integral_prod_left hbeam
  rw [heq]
  refine le_trans (le_of_eq ?_) h13
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [integral_neg, integral_add (hν1.const_mul _) (hν2.const_mul _), integral_const_mul, integral_const_mul, hν0]
  ring

end WeibelThreshold
