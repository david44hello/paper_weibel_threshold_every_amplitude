-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialBudget.lean - the budget of the trial state is negative up to its magnetic energy
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.TrialBox

@[expose] public section

open MeasureTheory Filter Set
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X}
variable {g : Measure ℝ} [IsProbabilityMeasure g] {a K gain c : ℝ} {ϱ ψ : ℝ → ℝ} {χ : X → ℝ} {J₀ J₁ : Set X}
variable [SFinite μ] [NeZero μ] [IsProbabilityMeasure m]

/-- `r ln r - r ln (Z(P - aχ) / Z(P))`. -/
noncomputable def trialGain (μ : Measure W) (ε : W → ℝ → ℝ) (b a : ℝ) (ϱ : ℝ → ℝ) (χ : X → ℝ) (c : ℝ) (q : ℝ × X) : ℝ :=
  trialFree μ ε b a ϱ χ c q + trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b q.1)

variable (hE : EnergyLaw μ ε b) (hE2 : EnergyLaw μ ε (b / 2)) (hb : 0 < b) (hψ : EnergyGrowth ε g a ψ)
  (hϱ : TrialProfile μ ε b g a ϱ K gain) (hχ : TrialBump m χ J₀ J₁ K c)

include hE hb hψ in
omit [SFinite μ] in
theorem abs_log_partitionFn_le (P : ℝ) : |Real.log (partitionFn μ ε b P)| ≤ |Real.log (partitionFn μ ε b 0)| + b * ψ P := by
  have h1 := hψ.log_zero_le hE hb P
  have h2 := abs_add_le (Real.log (partitionFn μ ε b P) - Real.log (partitionFn μ ε b 0)) (Real.log (partitionFn μ ε b 0))
  rw [sub_add_cancel] at h2
  linarith

include hE hb hψ in
theorem integrable_log_partitionFn : Integrable (fun P => Real.log (partitionFn μ ε b P)) g :=
  ((integrable_const |Real.log (partitionFn μ ε b 0)|).add (hψ.integrable.const_mul b)).mono' hE.measurable_partitionFn.log.aestronglyMeasurable
    (Eventually.of_forall (abs_log_partitionFn_le hE hb hψ))

include hE hb hψ hϱ hχ in
/-- The reference term `ln Z(P)`, written as an integral over `P` and `x`. -/
theorem trial_reference :
    Integrable (fun q : ℝ × X => trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b q.1)) (g.prod m) ∧
      ∫ q : ℝ × X, trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b q.1) ∂g.prod m = ∫ P, Real.log (partitionFn μ ε b P) ∂g := by
  have hi : Integrable (fun q : ℝ × X => trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b q.1)) (g.prod m) := by
    refine (((integrable_log_partitionFn hE hb hψ).comp_fst m).norm.const_mul (K + 2)).mono'
      ((measurable_trialWeight hϱ hχ).mul (hE.measurable_partitionFn.log.comp measurable_fst)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (trialWeight_nonneg hϱ hχ _ _)]
    exact mul_le_mul_of_nonneg_right (trialWeight_le hϱ hχ _ _) (norm_nonneg _)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [integral_mul_const, integral_trialWeight_box hϱ hχ, one_mul]

include hE hb hψ hϱ hχ in
theorem integrable_trialGain : Integrable (trialGain μ ε b a ϱ χ c) (g.prod m) :=
  (integrable_trialFree hE hb hψ hϱ hχ).add (trial_reference hE hb hψ hϱ hχ).1

include hE hE2 hb hψ hϱ hχ in
/-- The budget of the trial state is its field energy plus the mean of `trialGain`. -/
theorem trial_budget_eq (Em : ℝ) :
    b * boxBudget μ ε b g m Em (fun x => a * χ x) (trialState μ ε b a ϱ χ c) = b * Em + ∫ q, trialGain μ ε b a ϱ χ c q ∂g.prod m := by
  obtain ⟨hsi, hs⟩ := trial_entropy hE hE2 hb hψ hϱ hχ
  obtain ⟨hri, hr⟩ := trial_reference hE hb hψ hϱ hχ
  have he := integrable_trial_energy hE hE2 hb hψ hϱ hχ
  have hst := trialState_isBoxState hE hE2 hb hψ hϱ hχ
  have h1 : ∫ P, kineticAt μ ε m (fun x => a * χ x) (trialState μ ε b a ϱ χ c) P ∂g
      = ∫ z : ℝ × X × W, ε z.2.2 (z.1 - a * χ z.2.1) * trialState μ ε b a ϱ χ c z ∂g.prod (m.prod μ) := (integral_prod _ he).symm
  have h2 : ∫ P, entropyAt μ m (trialState μ ε b a ϱ χ c) P ∂g
      = ∫ z, trialState μ ε b a ϱ χ c z * Real.log (trialState μ ε b a ϱ χ c z) ∂g.prod (m.prod μ) := (integral_prod _ hsi).symm
  unfold trialGain
  rw [boxBudget, integral_add hst.integrable_entropyAt (integrable_log_partitionFn hE hb hψ), h1, h2, hs,
    integral_add (integrable_trialFree hE hb hψ hϱ hχ) hri, hr]
  field_simp
  ring

/-! ### Bounds at one point of the box -/

omit [IsProbabilityMeasure g] [SFinite μ] [NeZero μ] [IsProbabilityMeasure m] in
theorem trialGain_eq (P : ℝ) (x : X) : trialGain μ ε b a ϱ χ c (P, x) = trialWeight ϱ χ c P x * Real.log (trialWeight ϱ χ c P x)
    - trialWeight ϱ χ c P x * (Real.log (partitionFn μ ε b (P - a * χ x)) - Real.log (partitionFn μ ε b P)) := by
  simp only [trialGain, trialFree]
  ring

include hE hb hψ hϱ hχ in
omit [IsProbabilityMeasure g] [SFinite μ] in
/-- At every point the integrand is bounded. -/
theorem trialGain_le (P : ℝ) (x : X) :
    trialGain μ ε b a ϱ χ c (P, x) ≤ (ϱ P - 1) * (χ x - c) + ((K + 1) ^ 2 + (K + 2) * (2 * b * ψ P)) := by
  have h0 := trialWeight_nonneg hϱ hχ P x
  have h1 := mul_log_le h0
  have h2 : (trialWeight ϱ χ c P x - 1) ^ 2 ≤ (K + 1) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_weight_sub_one_le hϱ hχ P x) 2
  have h3 := (abs_le.1 (hψ.log_ratio_le hE hb (hχ.abs_potential_le (a := a) x) P)).1
  have h4 : 0 ≤ 2 * b * ψ P := by have := hψ.nonneg P; positivity
  have h5 : -(trialWeight ϱ χ c P x * (Real.log (partitionFn μ ε b (P - a * χ x)) - Real.log (partitionFn μ ε b P))) ≤ (K + 2) * (2 * b * ψ P) := by
    calc _ = trialWeight ϱ χ c P x * -(Real.log (partitionFn μ ε b (P - a * χ x)) - Real.log (partitionFn μ ε b P)) := by ring
      _ ≤ trialWeight ϱ χ c P x * (2 * b * ψ P) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ ≤ _ := mul_le_mul_of_nonneg_right (trialWeight_le hϱ hχ P x) h4
  have h6 : trialWeight ϱ χ c P x - 1 = (ϱ P - 1) * (χ x - c) := by unfold trialWeight; ring
  rw [trialGain_eq]
  linarith

include hϱ hχ in
omit [IsProbabilityMeasure g] [SFinite μ] [NeZero μ] in
/-- Where the potential is zero, the integrand is of second order. -/
theorem trialGain_le_zero {x : X} (hx : χ x = 0) (P : ℝ) : trialGain μ ε b a ϱ χ c (P, x) ≤ (ϱ P - 1) * (χ x - c) + c ^ 2 * (K + 1) ^ 2 := by
  have h1 := mul_log_le (trialWeight_nonneg hϱ hχ P x)
  have h2 : (ϱ P - 1) ^ 2 ≤ (K + 1) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_profile_sub_one_le hϱ P) 2
  have h3 : trialWeight ϱ χ c P x - 1 = (ϱ P - 1) * (χ x - c) := by unfold trialWeight; ring
  have h4 : (trialWeight ϱ χ c P x - 1) ^ 2 ≤ c ^ 2 * (K + 1) ^ 2 := by
    rw [h3, hx]
    calc _ = c ^ 2 * (ϱ P - 1) ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [trialGain_eq, hx, mul_zero, sub_zero, sub_self, mul_zero, sub_zero, ← hx, ← h3]
  linarith

include hE hb hψ hϱ hχ in
omit [IsProbabilityMeasure g] [SFinite μ] in
/-- Where the potential is `a`, the integrand has the mean `-gain` up to terms of order `c`. -/
theorem trialGain_le_one {x : X} (hx : χ x = 1) (P : ℝ) : trialGain μ ε b a ϱ χ c (P, x) ≤ -((1 - c) * gain) * ϱ P + c * (2 * b * ψ P) := by
  have hc0 := hχ.mean_nonneg
  have hc1 := hχ.mean_le_one
  have hr : trialWeight ϱ χ c P x = (1 - c) * ϱ P + c * 1 := by unfold trialWeight; rw [hx]; ring
  have h1 : trialWeight ϱ χ c P x * Real.log (trialWeight ϱ χ c P x) ≤ (1 - c) * (ϱ P * Real.log (ϱ P)) := by
    have h := Real.convexOn_mul_log.2 (mem_Ici.2 (hϱ.nonneg P)) (mem_Ici.2 zero_le_one) (sub_nonneg.2 hc1) hc0 (sub_add_cancel 1 c)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
    rw [hr]
    exact h
  have h2 := (abs_le.1 (hψ.log_ratio_le hE hb (s := a) le_rfl P)).1
  rw [trialGain_eq, hx, mul_one]
  rw [hϱ.log_eq] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hc0
  set l := Real.log (partitionFn μ ε b (P - a)) - Real.log (partitionFn μ ε b P)
  have h4 : trialWeight ϱ χ c P x * l = (1 - c) * (ϱ P * l) + c * l := by rw [hr]; ring
  rw [h4]
  linarith

/-! ### The mean over the box -/

/-- The constant in the bounds: it depends on the profile, not on the box. -/
noncomputable def trialConst (b K : ℝ) (g : Measure ℝ) (ψ : ℝ → ℝ) : ℝ := (K + 1) ^ 2 + (K + 2) * (2 * b * ∫ P, ψ P ∂g)

include hb hψ hϱ in
omit [IsProbabilityMeasure g] [SFinite μ] [NeZero μ] in
theorem trialConst_bounds : 0 ≤ trialConst b K g ψ ∧ (K + 1) ^ 2 ≤ trialConst b K g ψ ∧ 2 * b * ∫ P, ψ P ∂g ≤ trialConst b K g ψ := by
  have hK := hϱ.K_nonneg
  have h1 : 0 ≤ 2 * b * ∫ P, ψ P ∂g := by
    have : 0 ≤ ∫ P, ψ P ∂g := integral_nonneg fun P => hψ.nonneg P
    positivity
  have h2 : 0 ≤ (K + 1) * (2 * b * ∫ P, ψ P ∂g) := by positivity
  have h3 := sq_nonneg (K + 1)
  unfold trialConst
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

include hE hb hψ hϱ hχ in
/-- The mean over `P` at almost every point of the box. -/
theorem ae_integral_trialGain_le : ∀ᵐ x ∂m, ∫ P, trialGain μ ε b a ϱ χ c (P, x) ∂g
    ≤ (-((1 - c) * gain) + c * trialConst b K g ψ) * J₁.indicator 1 x
      + trialConst b K g ψ * (J₀.indicator 1 x - J₁.indicator 1 x) + c ^ 2 * trialConst b K g ψ := by
  obtain ⟨hC0, hC1, hC2⟩ := trialConst_bounds hb hψ hϱ
  have hc0 := hχ.mean_nonneg
  have hϱi := integrable_profile hϱ
  have hϱ1 : Integrable (fun P => ϱ P - 1) g := hϱi.sub (integrable_const 1)
  have hz := integral_profile_sub_one hϱ
  filter_upwards [(integrable_trialGain hE hb hψ hϱ hχ).prod_left_ae, hχ.eq_one, hχ.eq_zero] with x hi h1 h0
  have hcC : 0 ≤ c ^ 2 * trialConst b K g ψ := by positivity
  by_cases hx1 : x ∈ J₁
  · have hx0 := hχ.subset hx1
    have hbi : Integrable (fun P => -((1 - c) * gain) * ϱ P + c * (2 * b * ψ P)) g :=
      (hϱi.const_mul _).add ((hψ.integrable.const_mul _).const_mul _)
    have h := integral_mono hi hbi (trialGain_le_one hE hb hψ hϱ hχ (h1 hx1))
    rw [integral_add (hϱi.const_mul _) ((hψ.integrable.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
      hϱ.mean_one] at h
    have h3 := mul_le_mul_of_nonneg_left hC2 hc0
    rw [indicator_of_mem hx1, indicator_of_mem hx0]
    simp only [Pi.one_apply]
    linarith
  · rw [indicator_of_notMem hx1]
    by_cases hx0 : x ∈ J₀
    · have hbi : Integrable (fun P => (K + 1) ^ 2 + (K + 2) * (2 * b * ψ P)) g :=
        (integrable_const _).add ((hψ.integrable.const_mul _).const_mul _)
      have h := integral_mono hi ((hϱ1.mul_const _).add hbi) (fun P => trialGain_le hE hb hψ hϱ hχ P x)
      simp only [Pi.add_apply] at h
      rw [integral_add (hϱ1.mul_const _) hbi, integral_mul_const, hz, integral_add (integrable_const _) ((hψ.integrable.const_mul _).const_mul _),
        integral_const_mul, integral_const_mul] at h
      rw [indicator_of_mem hx0]
      simp only [Pi.one_apply, integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] at h ⊢
      unfold trialConst at *
      linarith
    · have h := integral_mono hi ((hϱ1.mul_const _).add (integrable_const _)) (fun P => trialGain_le_zero hϱ hχ (h0 hx0) P)
      simp only [Pi.add_apply] at h
      rw [integral_add (hϱ1.mul_const _) (integrable_const _), integral_mul_const, hz] at h
      have h3 := mul_le_mul_of_nonneg_left hC1 (sq_nonneg c)
      rw [indicator_of_notMem hx0]
      simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] at h ⊢
      linarith

include hE hb hψ hϱ hχ in
theorem integral_trialGain_le : ∫ q, trialGain μ ε b a ϱ χ c q ∂g.prod m
    ≤ (-((1 - c) * gain) + c * trialConst b K g ψ) * m.real J₁ + trialConst b K g ψ * (m.real J₀ - m.real J₁) + c ^ 2 * trialConst b K g ψ := by
  have hi := integrable_trialGain hE hb hψ hϱ hχ
  have h1 : Integrable (J₁.indicator (1 : X → ℝ)) m := (integrable_const (1 : ℝ)).indicator hχ.meas₁
  have h0 : Integrable (J₀.indicator (1 : X → ℝ)) m := (integrable_const (1 : ℝ)).indicator hχ.meas₀
  rw [integral_prod_symm _ hi]
  have h01 : Integrable (fun x => J₀.indicator (1 : X → ℝ) x - J₁.indicator (1 : X → ℝ) x) m := h0.sub h1
  have h2 : Integrable (fun x => (-((1 - c) * gain) + c * trialConst b K g ψ) * J₁.indicator (1 : X → ℝ) x
      + trialConst b K g ψ * (J₀.indicator (1 : X → ℝ) x - J₁.indicator (1 : X → ℝ) x)) m := (h1.const_mul _).add (h01.const_mul _)
  refine (integral_mono_ae hi.integral_prod_right (h2.add (integrable_const _)) (ae_integral_trialGain_le hE hb hψ hϱ hχ)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h2 (integrable_const _), integral_add (h1.const_mul _) (h01.const_mul _), integral_const_mul, integral_const_mul, integral_sub h0 h1,
    integral_indicator_one hχ.meas₁, integral_indicator_one hχ.meas₀]
  simp

/-- The choice of the width `θ` of the bump. -/
theorem trial_width {θ C : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hC : 0 ≤ C) (hgain : 0 < gain) (hc0 : 0 ≤ c) (hc : c ≤ θ) (hθ : θ * (2 * gain + 3 * C) ≤ gain / 2) :
    (-((1 - c) * gain) + c * C) * ((1 - θ) * θ) + C * (θ - (1 - θ) * θ) + c ^ 2 * C ≤ -(θ * gain / 2) := by
  have h2 : -((1 - c) * gain) + c * C ≤ -gain + θ * (gain + C) := by nlinarith
  have h3 : 0 ≤ (1 - θ) * θ := mul_nonneg (by linarith) h0.le
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : c ^ 2 * C ≤ θ ^ 2 * C := by gcongr
  have h6 : 0 ≤ θ ^ 3 * (gain + C) := by positivity
  have h7 := mul_le_mul_of_nonneg_left hθ h0.le
  nlinarith

include hE hE2 hb hψ hϱ hχ in
/-- **The budget of the trial state**: for a bump of width `θ` it is at most the field energy minus `θ gain / (2b)`. -/
theorem trial_budget_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hθ : θ * (2 * gain + 3 * trialConst b K g ψ) ≤ gain / 2) (hJ₀ : m.real J₀ = θ)
    (hJ₁ : m.real J₁ = (1 - θ) * θ) (Em : ℝ) :
    b * boxBudget μ ε b g m Em (fun x => a * χ x) (trialState μ ε b a ϱ χ c) ≤ b * Em - θ * gain / 2 := by
  have h2 := integral_trialGain_le hE hb hψ hϱ hχ
  rw [hJ₀, hJ₁] at h2
  have h3 := trial_width h0 h1 (trialConst_bounds hb hψ hϱ).1 hϱ.gain_pos hχ.mean_nonneg (hχ.mean_le.trans_eq hJ₀) hθ
  rw [trial_budget_eq hE hE2 hb hψ hϱ hχ]
  linarith

end WeibelThreshold
