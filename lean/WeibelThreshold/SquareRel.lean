-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SquareRel.lean - the exact threshold in a rectangular box for relativistic beams with a symmetric distribution of drifts
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Slowdown

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u : ℝ}

/-! ### The reference state -/

theorem log_partitionFn_Rel_two {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    Real.log (partitionFn (volume : Measure (Mom 2)) energyRel β P)
      = Real.log (2 * π / β ^ 2) + Real.log (1 + β * relMass P) - β * (relMass P - 1) := by
  have hpi := Real.pi_pos
  have hM := relMass_pos P
  rw [partitionFn_Rel_two hβ, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

/-- What the heating of one beam costs, bounded by a linear function of `c = T/(T + M)`. -/
theorem heat_cost_le (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (P : ℝ) :
    Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / (1 + t)) P) - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P)
        - b * (1 - 1 / (1 + t)) * refEnergyRel b P
      ≤ (Real.log (1 + t) - (1 - 1 / (1 + t))) + (t - (1 - 1 / (1 + t))) * (1 / b / (1 / b + relMass P)) := by
  have hpi := Real.pi_pos
  have hM := relMass_pos P
  have hθ : 0 < 1 + t := by linarith
  have hB : 0 < 1 + b * relMass P := by positivity
  have hc : 1 / b / (1 / b + relMass P) = 1 / (1 + b * relMass P) := by field_simp
  have h1 : Real.log (2 * π / (b / (1 + t)) ^ 2) + Real.log (1 + b / (1 + t) * relMass P)
      = Real.log (2 * π / b ^ 2) + Real.log (1 + b * relMass P) + Real.log (1 + t) + Real.log (1 + t * (1 / (1 + b * relMass P))) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h2 : Real.log (1 + t * (1 / (1 + b * relMass P))) ≤ t * (1 / (1 + b * relMass P)) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t * (1 / (1 + b * relMass P)) by positivity)
    linarith
  have h3 : -(b / (1 + t)) * (relMass P - 1) + b * (relMass P - 1) - b * (1 - 1 / (1 + t)) * refEnergyRel b P
      = -(1 - 1 / (1 + t)) - (1 - 1 / (1 + t)) * (1 / (1 + b * relMass P)) := by
    unfold refEnergyRel
    field_simp
    ring
  rw [log_partitionFn_Rel_two (div_pos hb hθ), log_partitionFn_Rel_two hb, hc]
  linarith

/-! ### The shift inequality for relativistic beams -/

/-- `ψ_β(P) = β P / (1/β + M)`, the derivative of `-ln Z_β`. -/
noncomputable def psi (β P : ℝ) : ℝ := β * (P / (1 / β + relMass P))

theorem hasDerivAt_log_mass {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    HasDerivAt (fun P => β * relMass P - Real.log (1 / β + relMass P)) (psi β P) P := by
  have hM := relMass_pos P
  have h1 : 0 < 1 / β + relMass P := by positivity
  have h2 := ((hasDerivAt_relMass P).const_mul β).sub (((hasDerivAt_relMass P).const_add (1 / β)).log h1.ne')
  refine h2.congr_deriv ?_
  unfold psi
  field_simp
  ring

theorem hasDerivAt_psi {β : ℝ} (hβ : 0 < β) (P : ℝ) :
    HasDerivAt (psi β) ((1 + β / relMass P) / (1 / β + relMass P) ^ 2) P := by
  have hM := relMass_pos P
  have h1 : 0 < 1 / β + relMass P := by positivity
  have h2 := ((hasDerivAt_id P).div ((hasDerivAt_relMass P).const_add (1 / β)) h1.ne').const_mul β
  refine h2.congr_deriv ?_
  have h3 := relMass_sq P
  simp only [id]
  rw [mul_div_assoc']
  congr 1
  field_simp
  linear_combination β * h3

theorem abs_psi_le {β : ℝ} (hβ : 0 < β) (P : ℝ) : |psi β P| ≤ β := by
  have hM := relMass_pos P
  have h1 : 0 < 1 / β + relMass P := by positivity
  rw [psi, abs_mul, abs_of_pos hβ, abs_div, abs_of_pos h1]
  have h2 : |P| / (1 / β + relMass P) ≤ 1 := by
    rw [div_le_one h1]
    have := abs_le_relMass P
    have : 0 < 1 / β := by positivity
    linarith
  calc _ ≤ β * 1 := mul_le_mul_of_nonneg_left h2 hβ.le
    _ = β := mul_one β

theorem shiftData_Rel (hb : 0 < b) (hu : |u| < 1) {β : ℝ} (hβ : 0 < β) (hβb : β ≤ b) :
    ShiftData (fun P => β * relMass P - Real.log (1 / β + relMass P)) (psi β)
      (fun P => b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
      (fun P => b * u - psi b P + psi β P) β ∧
    ∀ P, Real.exp ((b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
      - (β * relMass P - Real.log (1 / β + relMass P))) = beamDensity (volume : Measure (Mom 2)) energyRel b u P := by
  have hN := jnorm_pos hb hu
  have hdens : ∀ P, Real.exp ((b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
      - (β * relMass P - Real.log (1 / β + relMass P))) = beamDensity (volume : Measure (Mom 2)) energyRel b u P := by
    intro P
    have hM := relMass_pos P
    have h1 : 0 < 1 / b + relMass P := by positivity
    rw [beamDensity_Rel hb, show (b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
      - (β * relMass P - Real.log (1 / β + relMass P)) = Real.log (1 / b + relMass P) + -b * (relMass P - u * P) - Real.log (jnorm b u) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log h1, Real.exp_log hN]
    rfl
  have hfin := beamFinite_Rel 2 hb hu
  refine ⟨⟨hasDerivAt_log_mass hβ, fun P => ?_, ?_, ?_, abs_psi_le hβ, ?_, ?_⟩, hdens⟩
  · have h1 : HasDerivAt (fun P : ℝ => b * u * P) (b * u) P := by simpa using (hasDerivAt_id P).const_mul (b * u)
    exact ((h1.sub (hasDerivAt_log_mass hb P)).add (hasDerivAt_log_mass hβ P)).sub_const _
  · refine monotone_of_hasDerivAt_nonneg (hasDerivAt_psi hβ) fun P => ?_
    have := relMass_pos P
    simp only [Pi.zero_apply]
    positivity
  · refine antitone_of_hasDerivAt_nonpos (fun P => ((hasDerivAt_psi hb P).const_sub (b * u)).add (hasDerivAt_psi hβ P)) fun P => ?_
    have hM := relMass_pos P
    have h1 : 1 / b ≤ 1 / β := one_div_le_one_div_of_le hβ hβb
    have h2 : 0 < 1 / b := by positivity
    have h3 : (1 + β / relMass P) / (1 / β + relMass P) ^ 2 ≤ (1 + b / relMass P) / (1 / b + relMass P) ^ 2 := by
      gcongr
    simp only [Pi.zero_apply]
    linarith
  · simp_rw [hdens]
    exact hfin.div_const _
  · simp_rw [hdens]
    exact integral_beamDensity (energyLaw_Rel 2 hb) hfin

/-- The shift after heating by the factor `θ ≥ 1`, with the velocity `u_θ` of the heated beam. -/
theorem shift_Rel (hb : 0 < b) (hu : |u| < 1) {θ : ℝ} (hθ : 1 ≤ θ) (a : ℝ) :
    Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P
      * (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) (P - a) / partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P)) ∧
    ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P
      * (partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) (P - a) / partitionFn (volume : Measure (Mom 2)) energyRel (b / θ) P)
        ≤ Real.exp (b / θ * slowDrift b θ u * a) := by
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := by linarith
  have hβ : 0 < b / θ := div_pos hb hθ0
  obtain ⟨hd, hdens⟩ := shiftData_Rel hb hu hβ (div_le_self hb.le hθ)
  set β := b / θ with hβdef
  have hZ : ∀ P, partitionFn (volume : Measure (Mom 2)) energyRel β P
      = 2 * π / β * Real.exp β * Real.exp (-(β * relMass P - Real.log (1 / β + relMass P))) := by
    intro P
    have hM := relMass_pos P
    have h1 : 0 < 1 / β + relMass P := by positivity
    rw [partitionFn_Rel_two' hβ, show -(β * relMass P - Real.log (1 / β + relMass P)) = Real.log (1 / β + relMass P) + -β * relMass P by ring,
      Real.exp_add, Real.exp_log h1]
  have hform : ∀ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P
      * (partitionFn (volume : Measure (Mom 2)) energyRel β (P - a) / partitionFn (volume : Measure (Mom 2)) energyRel β P)
        = Real.exp ((b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
          - (β * relMass (P - a) - Real.log (1 / β + relMass (P - a)))) := by
    intro P
    rw [hZ, hZ, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, ← hdens P, ← Real.exp_add]
    congr 1
    ring
  have hmean : ∫ P, Real.exp ((b * u * P - (b * relMass P - Real.log (1 / b + relMass P)) + (β * relMass P - Real.log (1 / β + relMass P)) - Real.log (jnorm b u))
      - (β * relMass P - Real.log (1 / β + relMass P))) * psi β P = β * slowDrift b θ u := by
    unfold slowDrift
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only
    rw [hdens, psi, show 1 / β = θ / b by rw [hβdef]; field_simp]
    ring
  simp_rw [hform]
  refine ⟨hd.integrable_shift a, ?_⟩
  have h := hd.shift_le a
  rw [hmean] at h
  unfold shiftMean at h
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

theorem integrable_beam_abs (hb : 0 < b) (hu : |u| < 1) :
    Integrable fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * |P| := by
  have hMc := continuous_relMass
  have hT : 0 < 1 / b := by positivity
  have h1 : Integrable fun P => (1 / b + relMass P) * |P| * jexp b u P := by
    refine integrable_mul_jexp hb hu (by fun_prop) (C := 1 / b + 1) fun P => ?_
    have hM := relMass_pos P
    rw [abs_mul, abs_abs, abs_of_pos (by positivity)]
    have h2 := relMass_le_sq P
    have h4 : (1 / b + relMass P) * |P| ≤ (1 / b + relMass P) * relMass P := mul_le_mul_of_nonneg_left (abs_le_relMass P) (by positivity)
    have h5 : 1 / b * relMass P ≤ 1 / b * relMass P ^ 2 := mul_le_mul_of_nonneg_left h2 hT.le
    nlinarith
  refine (h1.div_const (jnorm b u)).congr (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel hb]
  ring

theorem integrable_beam_frac (hb : 0 < b) (hu : |u| < 1) :
    Integrable fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (1 / b / (1 / b + relMass P)) := by
  refine (((int_one hb hu).const_mul (1 / b)).div_const (jnorm b u)).congr (Eventually.of_forall fun P => ?_)
  have hM := relMass_pos P
  have h2 : (1 / b + relMass P) * (1 / (1 / b + relMass P)) = 1 := mul_one_div_cancel (by positivity)
  simp only
  rw [beamDensity_Rel hb]
  linear_combination -(1 / b * jexp b u P / jnorm b u) * h2

/-! ### Finite energy controls the mean of `|P|` -/

theorem IsBoxState.integrable_abs {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] {ε : W → ℝ → ℝ} (hε : EnergyLaw μ ε b)
    {X : Type*} [MeasurableSpace X] {m : Measure X} [SFinite m] {g : Measure ℝ} [IsProbabilityMeasure g] {A : X → ℝ} {M : ℝ} (hM : ∀ x, |A x| ≤ M)
    {ρ : ℝ × X × W → ℝ} (hs : IsBoxState μ ε g m A ρ) : Integrable (fun P : ℝ => |P|) g := by
  have hρi : Integrable ρ (g.prod (m.prod μ)) := by
    have := (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun _ => 1) measurable_const).2 (integrable_const _)
    simpa using this
  refine (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun P => |P|) measurable_id.abs).1 ?_
  refine (hs.finite_energy.add (hρi.const_mul (1 + M))).mono' ((measurable_fst.abs).mul hs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hs.nonneg z))]
  have h1 := hε.moment z.2.2 (z.1 - A z.2.1)
  have h2 : |z.1| ≤ |z.1 - A z.2.1| + |A z.2.1| := by
    have := abs_add_le (z.1 - A z.2.1) (A z.2.1)
    rwa [sub_add_cancel] at this
  have h3 : |z.1| ≤ ε z.2.2 (z.1 - A z.2.1) + (1 + M) := by linarith [hM z.2.1]
  have h4 := mul_le_mul_of_nonneg_right h3 (hs.nonneg z)
  simp only [Pi.add_apply]
  linarith

theorem continuous_refEnergyRel (hb : 0 < b) : Continuous (refEnergyRel b) := by
  have hMc := continuous_relMass
  unfold refEnergyRel
  refine ((hMc.sub continuous_const).sub (hMc.div (by fun_prop) fun P => ?_)).add continuous_const
  have := relMass_pos P
  positivity

theorem integrable_reference (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g] (hP : Integrable (fun P : ℝ => |P|) g) :
    Integrable (refEnergyRel b) g ∧ Integrable (fun P => Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P)) g := by
  have hMc := continuous_relMass
  constructor
  · refine ((integrable_const (3 + 3 / b)).add hP).mono' (continuous_refEnergyRel hb).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    have h1 := one_le_relMass P
    have h2 := relMass_le P
    have h3 : 0 ≤ relMass P / (1 + b * relMass P) := by positivity
    have h4 : relMass P / (1 + b * relMass P) ≤ 1 / b := by
      rw [div_le_div_iff₀ (by positivity) hb]
      linarith
    have h5 : 3 / b = 1 / b + 2 / b := by ring
    have h6 : 0 < 1 / b := by positivity
    have h7 : 0 < 2 / b := by positivity
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, refEnergyRel, abs_le]
    constructor <;> linarith [abs_nonneg P]
  · refine ((integrable_const (|Real.log (2 * π / b ^ 2)| + 1 + 2 * b)).add (hP.const_mul (2 * b))).mono'
      (energyLaw_Rel 2 hb).measurable_partitionFn.log.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    have h1 := one_le_relMass P
    have h2 := relMass_le P
    have h3 : 0 ≤ Real.log (1 + b * relMass P) := Real.log_nonneg (by nlinarith)
    have h4 : Real.log (1 + b * relMass P) ≤ b * relMass P := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + b * relMass P by positivity)
      linarith
    have h5 := abs_le.1 (le_refl |Real.log (2 * π / b ^ 2)|)
    have h6 : b * relMass P ≤ b * (1 + |P|) := mul_le_mul_of_nonneg_left h2 hb.le
    have h7 : 0 ≤ b * (relMass P - 1) := mul_nonneg hb.le (by linarith)
    have h8 : 0 ≤ b * |P| := by positivity
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, log_partitionFn_Rel_two hb, abs_le]
    constructor <;> nlinarith

/-- The heating factor: `t ≥ 0` with `(t² + 2t) (1 + c t/2)² = Q`. -/
theorem exists_heating {c Q : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q) : ∃ t, 0 ≤ t ∧ (t ^ 2 + 2 * t) * (1 + t * c / 2) ^ 2 = Q := by
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2 + 2 * t) * (1 + t * c / 2) ^ 2) (Set.Icc 0 Q) := by fun_prop
  have h := intermediate_value_Icc hQ hcont
  have hmem : Q ∈ Set.Icc ((fun t : ℝ => (t ^ 2 + 2 * t) * (1 + t * c / 2) ^ 2) 0) ((fun t : ℝ => (t ^ 2 + 2 * t) * (1 + t * c / 2) ^ 2) Q) := by
    constructor
    · simpa using hQ
    · have h1 : 1 ≤ (1 + Q * c / 2) ^ 2 := one_le_pow₀ (by have := mul_nonneg hQ hc; linarith)
      have h2 : Q ≤ Q ^ 2 + 2 * Q := by nlinarith
      calc Q ≤ (Q ^ 2 + 2 * Q) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨t, ht, hQt⟩ := h hmem
  exact ⟨t, ht.1, hQt⟩

/-- **Exact threshold in a rectangular box, relativistic beams.** The electrons are any mixture of drifting Maxwell-Jüttner beams with common
parameter `b = m c² / T` (units `m = c = 1`) and drift velocities `|u| < 1`, with a distribution `ν` that is symmetric under `u → -u`. The momentum
`w` has two components in the plane of the box `(0, L₁] × (0, L₂]`. Let `ℓ` be at least as long as both sides, `k₁ = 2π/ℓ`. If `(k₁ λ)² > b ⟨u²⟩`,
then at every amplitude and every time of the solution the field energy is at most `(B + ⟨κ(h_P)⟩ / b) / (1 - b ⟨u²⟩ / (k₁ λ)²)`, for any initial fields. -/
theorem square_threshold_relativistic (hb : 0 < b) {L₁ L₂ ℓ lam : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| < 1) (hsym : Measure.map (fun u : ℝ => -u) ν = ν)
    {I : Set ℝ} {Em : ℝ → ℝ} {A Ax Ay : ℝ → ℝ × ℝ → ℝ} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hsol : IsBoxEvolution volume energyRel (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) L₁ L₂ lam I Em A Ax Ay ρ)
    (hκ : Integrable (fun P => coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P))
      (beamMomentum (volume : Measure (Mom 2)) energyRel b ν))
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ (boxBudget volume energyRel b (beamMomentum (volume : Measure (Mom 2)) energyRel b ν) (rectMeasure L₁ L₂) (Em 0) (A 0) (ρ 0)
        + (∫ P, coldPenalty (coldness volume energyRel b (refEnergyRel b) (rectMeasure L₁ L₂) (ρ 0) P)
            ∂beamMomentum (volume : Measure (Mom 2)) energyRel b ν) / b)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / ℓ * lam) ^ 2) := by
  have hε := energyLaw_Rel 2 hb
  have hfin : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom 2)) energyRel b u := hν.mono fun u hu => beamFinite_Rel 2 hb hu
  have hgp := beamMomentum_isProbability hε hfin
  have := rectMeasure_isProbability h₁ h₂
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
  refine box_bound hb h₁ h₂ (h₁.trans_le hℓ₁) hsol hUi hZi hκ (integral_nonneg fun u => sq_nonneg u) hthr ht ?_
  -- the energy released by the beams
  obtain ⟨M, hM⟩ := (hsol.potential t ht).bounded h₁ h₂
  have hAm := (hsol.potential t ht).cont.measurable
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax t x ^ 2 + Ay t x ^ 2) ∂m with hS
  have hS0 : 0 ≤ S := mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  set abar := ∫ x, A t x ∂m with habar
  set hc : ℝ → ℝ := coldness volume energyRel b (refEnergyRel b) m (ρ 0) with hhc
  set Φ : ℝ → ℝ := fun P => b * kineticAt volume energyRel m (A t) (ρ t) P - b * refEnergyRel b P + hc P + coldPenalty (hc P) with hΦ
  have hΦi : Integrable Φ g := by
    have hci : Integrable hc g := (hs0.integrable_entropyAt.add hZi).add (hUi.const_mul b)
    exact (((hst.integrable_kineticAt.const_mul b).sub (hUi.const_mul b)).add hci).add hκ
  have hΦm : Measurable Φ := by
    have hK : Measurable (kineticAt volume energyRel m (A t) (ρ t)) := by
      have h1 : Measurable fun z : ℝ × (ℝ × ℝ) × Mom 2 => energyRel z.2.2 (z.1 - A t z.2.1) * ρ t z :=
        (hε.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.sub (hAm.comp (measurable_fst.comp measurable_snd))))).mul hst.measurable
      exact h1.stronglyMeasurable.integral_prod_right'.measurable
    have hU : Measurable (refEnergyRel b) := (continuous_refEnergyRel hb).measurable
    have hE : Measurable (entropyAt (volume : Measure (Mom 2)) m (ρ 0)) :=
      (hs0.measurable.mul hs0.measurable.log).stronglyMeasurable.integral_prod_right'.measurable
    have hcm : Measurable hc := (hE.add hε.measurable_partitionFn.log).add (hU.const_mul b)
    exact (((hK.const_mul b).sub (hU.const_mul b)).add hcm).add (monotone_coldPenalty.measurable.comp hcm)
  -- the inequality at almost every `P`, for every heating factor `θ = 1 + s`
  have hpoint : ∀ᵐ P, ∀ s : ℝ, 0 ≤ s → -(heatSlack s + (1 + s) * ((Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * (1 / b / (1 / b + relMass P)))
      + (1 + s) * (Real.log (shiftedPartition (volume : Measure (Mom 2)) energyRel (b / (1 + s)) m (A t) P)
        - Real.log (partitionFn (volume : Measure (Mom 2)) energyRel (b / (1 + s)) P))) ≤ Φ P := by
    refine ae_of_ae_beamMomentum hε hfin ?_
    filter_upwards [hst.mass, hst.finite_energy.prod_right_ae, hst.finite_entropy.prod_right_ae, hsol.entropy t ht] with P h3 h4 h5 h6 s hs
    have hθ0 : 0 < 1 + s := by linarith
    have h7 := release_at hb (by linarith : 1 ≤ 1 + s) (energyLaw_Rel 2 (div_pos hb hθ0)) hAm hM hst.nonneg h3 h4 h5 h6 (refEnergyRel b P)
      (Real.log (partitionFn (volume : Measure (Mom 2)) energyRel b P))
    rw [add_sub_cancel_left] at h7
    refine le_trans ?_ h7
    have h8 := mul_le_mul_of_nonneg_left (heat_cost_le hb hs P) hθ0.le
    linarith
  -- one beam
  obtain ⟨hj, heq⟩ := integral_beamMomentum hε hΦm hΦi
  set F : ℝ → ℝ := fun u => ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P with hF
  have hone : ∀ u, |u| < 1 → Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P) → ∀ s, 0 ≤ s →
      (b * slowDrift b (1 + s) u) ^ 2 * S ≤ (1 + s) ^ 2 - 1 →
        -(b * abar * slowDrift b (1 + s) u + (s + s ^ 2 / 2 + s ^ 2 * heatFrac b u)) ≤ F u := by
    intro u hu hui s hs hsS
    have hθ : 1 ≤ 1 + s := by linarith
    have hθ0 : 0 < 1 + s := by linarith
    have hβ := div_pos hb hθ0
    set v := slowDrift b (1 + s) u with hv
    have hdi : Integrable (beamDensity (volume : Measure (Mom 2)) energyRel b u) := (beamFinite_Rel 2 hb hu).div_const _
    have hfr := integrable_beam_frac hb hu
    have hci : Integrable fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P
        * ((Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * (1 / b / (1 / b + relMass P))) := by
      refine ((hdi.mul_const (Real.log (1 + s) - (1 - 1 / (1 + s)))).add (hfr.const_mul (s - (1 - 1 / (1 + s))))).congr (Eventually.of_forall fun P => ?_)
      simp only [Pi.add_apply]
      ring
    have hcv : ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P
        * ((Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * (1 / b / (1 / b + relMass P)))
          = (Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * heatFrac b u := by
      have h1 : (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P
          * ((Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * (1 / b / (1 / b + relMass P))))
            = fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (Real.log (1 + s) - (1 - 1 / (1 + s)))
              + (s - (1 - 1 / (1 + s))) * (beamDensity (volume : Measure (Mom 2)) energyRel b u P * (1 / b / (1 / b + relMass P))) := by
        ext P
        ring
      rw [h1, integral_add (hdi.mul_const _) (hfr.const_mul _), integral_mul_const, integral_const_mul,
        integral_beamDensity hε (beamFinite_Rel 2 hb hu), one_mul]
      rfl
    have h9 := beam_release_ge (w := heatSlack s) hb hθ hε (energyLaw_Rel 2 hβ) (beamFinite_Rel 2 hb hu) hAm hM (shift_Rel hb hu hθ)
      (integrable_beam_abs hb hu) hci hui (hpoint.mono fun P hP => hP s hs)
    rw [hcv] at h9
    refine le_trans ?_ h9
    have hexp : ∫ x, Real.exp (b / (1 + s) * v * A t x) ∂m
        = Real.exp (b / (1 + s) * v * abar) * ∫ x, Real.exp (b / (1 + s) * v * (A t x - abar)) ∂m := by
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
    have hpos : 0 < ∫ x, Real.exp (b / (1 + s) * v * (A t x - abar)) ∂m := by
      obtain ⟨M', hM'⟩ := ((hsol.potential t ht).sub_const abar).bounded h₁ h₂
      exact integral_exp_pos (integrable_exp_mul (hAm.sub_const abar) hM' _)
    have h10 := mul_log_mean_exp_le h₁ h₂ hℓ₁ hℓ₂ ((hsol.potential t ht).sub_const abar) hA0 (s := b / (1 + s) * v) hθ (by
      rw [← hm, ← hS, show (1 + s) * (b / (1 + s) * v) = b * v by field_simp]
      exact hsS)
    rw [hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    have h11 : (1 + s) * (b / (1 + s) * v * abar) = b * abar * v := by field_simp
    have h12 : heatSlack s + (1 + s) * ((Real.log (1 + s) - (1 - 1 / (1 + s))) + (s - (1 - 1 / (1 + s))) * heatFrac b u)
        = s ^ 2 / 2 + s ^ 2 * heatFrac b u := by
      unfold heatSlack
      field_simp
      ring
    rw [h12, mul_add, h11]
    linarith
  -- a pair of beams with opposite drifts: the mean of `A` cancels
  have hpair0 : ∀ u, 0 ≤ u → |u| < 1 → Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P) →
      Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b (-u) P * Φ P) → -(b ^ 2 * S * u ^ 2) ≤ F u + F (-u) := by
    intro u hu0 hu hi1 hi2
    have hcf := heatFrac_nonneg hb hu
    obtain ⟨s, hs, hsQ⟩ := exists_heating hcf (Q := b ^ 2 * u ^ 2 * S) (by positivity)
    obtain ⟨hv0, hv1⟩ := slowDrift_le hb hu hu0 hs
    set v := slowDrift b (1 + s) u with hv
    set c := heatFrac b u with hcdef
    have hk : 0 < 1 + s * c / 2 := by positivity
    have hsS : (b * v) ^ 2 * S ≤ (1 + s) ^ 2 - 1 := by
      have h1 : (v * (1 + s * c / 2)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (mul_nonneg hv0 hk.le) hv1 2
      have h2 : (b * v) ^ 2 * S * (1 + s * c / 2) ^ 2 ≤ ((1 + s) ^ 2 - 1) * (1 + s * c / 2) ^ 2 := by
        calc _ = b ^ 2 * S * (v * (1 + s * c / 2)) ^ 2 := by ring
          _ ≤ b ^ 2 * S * u ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (s ^ 2 + 2 * s) * (1 + s * c / 2) ^ 2 := by rw [hsQ]; ring
          _ = _ := by ring
      exact le_of_mul_le_mul_right h2 (by positivity)
    have h3 := hone u hu hi1 s hs hsS
    have h4 := hone (-u) (by rwa [abs_neg]) hi2 s hs (by rw [slowDrift_neg hb, ← hv, mul_neg, neg_sq]; exact hsS)
    rw [slowDrift_neg hb, heatFrac_neg hb] at h4
    simp only [← hv, ← hcdef] at h3 h4
    have h5 : 2 * (s + s ^ 2 / 2 + s ^ 2 * c) ≤ b ^ 2 * S * u ^ 2 := by
      have h6 : b ^ 2 * S * u ^ 2 = (s ^ 2 + 2 * s) * (1 + s * c / 2) ^ 2 := by rw [hsQ]; ring
      rw [h6]
      have h7 : 0 ≤ s ^ 3 * c := by positivity
      have h8 : 0 ≤ (s ^ 2 + 2 * s) * (s * c / 2) ^ 2 := by positivity
      nlinarith
    linarith
  have hpair : ∀ᵐ u ∂ν, -(b ^ 2 * S * u ^ 2) ≤ F u + F (-u) := by
    have h1 := hj.prod_right_ae
    have h2 : ∀ᵐ u ∂ν, Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b (-u) P * Φ P) := by
      have h3 : ∀ᵐ u ∂Measure.map (fun u : ℝ => -u) ν, Integrable (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * Φ P) := by
        rw [hsym]
        exact h1
      exact ae_of_ae_map measurable_neg.aemeasurable h3
    filter_upwards [hν, h1, h2] with u hu hu1 hu2
    rcases le_total 0 u with h0 | h0
    · exact hpair0 u h0 hu hu1 hu2
    · have h := hpair0 (-u) (by linarith) (by rwa [abs_neg]) hu2 (by simpa using hu1)
      rw [neg_neg, neg_sq] at h
      linarith
  -- average over the beams
  have hFi : Integrable F ν := hj.integral_prod_left
  have hFm : AEStronglyMeasurable F (Measure.map (fun u : ℝ => -u) ν) := by rw [hsym]; exact hFi.aestronglyMeasurable
  have hFn : Integrable (fun u => F (-u)) ν := by
    have h1 : Integrable F (Measure.map (fun u : ℝ => -u) ν) := by rw [hsym]; exact hFi
    exact (integrable_map_measure hFm measurable_neg.aemeasurable).1 h1
  have hFe : ∫ u, F (-u) ∂ν = ∫ u, F u ∂ν := by
    have h1 := integral_map measurable_neg.aemeasurable hFm
    rw [hsym] at h1
    exact h1.symm
  have h13 := integral_mono_ae (hν2.const_mul (b ^ 2 * S)).neg (hFi.add hFn) hpair
  simp only [Pi.neg_apply, Pi.add_apply] at h13
  rw [integral_neg, integral_const_mul, integral_add hFi hFn, hFe] at h13
  rw [heq]
  have h14 : b ^ 2 * (∫ u, u ^ 2 ∂ν) / 2 * S = b ^ 2 * S * (∫ u, u ^ 2 ∂ν) / 2 := by ring
  rw [h14]
  linarith

end WeibelThreshold
