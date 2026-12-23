-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
FreeEnergy.lean - the free-energy inequality at one time
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Defs

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}

theorem boxMeasure_isProbability {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (boxMeasure L) := by
  constructor
  rw [boxMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hL.le), inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]

theorem integral_boxMeasure {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) : ∫ x, f x ∂boxMeasure L = mean L f := by
  rw [boxMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hL.le), mean,
    intervalIntegral.integral_of_le hL.le, smul_eq_mul]

namespace EnergyLaw

variable (hε : EnergyLaw μ ε b)
include hε

theorem measurable_partitionFn [SFinite μ] : Measurable (partitionFn μ ε b) := by
  have h : Measurable (Function.uncurry fun (p : ℝ) (w : W) => Real.exp (-b * ε w p)) :=
    ((hε.measurable.comp measurable_swap).const_mul (-b)).exp
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem partitionFn_pos [NeZero μ] (p : ℝ) : 0 < partitionFn μ ε b p :=
  integral_exp_pos (hε.integrable_exp p)

theorem partitionFn_le (hb : 0 < b) {p q c : ℝ} (h : ∀ w, |ε w p - ε w q| ≤ c) :
    partitionFn μ ε b p ≤ Real.exp (b * c) * partitionFn μ ε b q := by
  unfold partitionFn
  rw [← integral_const_mul]
  refine integral_mono (hε.integrable_exp p) ((hε.integrable_exp q).const_mul _) fun w => ?_
  simp only
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have := (abs_le.1 (h w)).1
  nlinarith

theorem abs_log_partitionFn_sub_le [NeZero μ] (hb : 0 < b) {p q c : ℝ} (h : ∀ w, |ε w p - ε w q| ≤ c) :
    |Real.log (partitionFn μ ε b p) - Real.log (partitionFn μ ε b q)| ≤ b * c := by
  have hp := hε.partitionFn_pos p
  have hq := hε.partitionFn_pos q
  have key : ∀ {r s : ℝ}, (∀ w, |ε w r - ε w s| ≤ c) →
      Real.log (partitionFn μ ε b r) ≤ b * c + Real.log (partitionFn μ ε b s) := by
    intro r s hrs
    have h1 := Real.log_le_log (hε.partitionFn_pos r) (hε.partitionFn_le hb hrs)
    rwa [Real.log_mul (Real.exp_pos _).ne' (hε.partitionFn_pos s).ne', Real.log_exp] at h1
  rw [abs_le]
  constructor
  · have := key (r := q) (s := p) (fun w => by rw [abs_sub_comm]; exact h w)
    linarith
  · have := key h
    linarith

end EnergyLaw

section Fiber

variable {Y : Type*} [MeasurableSpace Y] {κ : Measure Y} [SFinite κ] {g : Measure ℝ} [SFinite g] {ρ : ℝ × Y → ℝ}

/-- A function of `P` alone can be integrated against `g` or against the full phase-space density. -/
theorem fiber_integrable_iff (hm : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∀ᵐ P ∂g, ∫ y, ρ (P, y) ∂κ = 1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable (fun z : ℝ × Y => φ z.1 * ρ z) (g.prod κ) ↔ Integrable φ g := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Y => φ z.1 * ρ z) (g.prod κ) :=
    ((hφ.comp measurable_fst).mul hm).aestronglyMeasurable
  have hfib : ∀ᵐ P ∂g, Integrable (fun y => ρ (P, y)) κ := by
    filter_upwards [h1] with P hP
    by_contra hcon
    rw [integral_undef hcon] at hP
    exact zero_ne_one hP
  have hnorm : (fun P => ∫ y, ‖φ P * ρ (P, y)‖ ∂κ) =ᵐ[g] fun P => ‖φ P‖ := by
    filter_upwards [h1] with P hP
    simp_rw [norm_mul, Real.norm_of_nonneg (h0 _)]
    rw [integral_const_mul, hP, mul_one]
  rw [integrable_prod_iff hmeas]
  constructor
  · rintro ⟨_, h⟩
    exact (integrable_norm_iff hφ.aestronglyMeasurable).1 (h.congr hnorm)
  · intro h
    refine ⟨?_, h.norm.congr hnorm.symm⟩
    filter_upwards [hfib] with P hP
    exact hP.const_mul _

theorem fiber_integral (hm : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∀ᵐ P ∂g, ∫ y, ρ (P, y) ∂κ = 1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hi : Integrable φ g) :
    ∫ z, φ z.1 * ρ z ∂g.prod κ = ∫ P, φ P ∂g := by
  rw [integral_prod _ ((fiber_integrable_iff hm h0 h1 hφ).2 hi)]
  refine integral_congr_ae ?_
  filter_upwards [h1] with P hP
  change ∫ y, φ P * ρ (P, y) ∂κ = φ P
  rw [integral_const_mul, hP, mul_one]

end Fiber

/-- `Q(P) = ⟨Z(P - A)⟩`. -/
noncomputable def meanPartitionFn (μ : Measure W) (ε : W → ℝ → ℝ) (b L : ℝ) (A : ℝ → ℝ) (P : ℝ) : ℝ :=
  ∫ x, partitionFn μ ε b (P - A x) ∂boxMeasure L

section OneTime

variable [SFinite μ] [NeZero μ] {L : ℝ} {A : ℝ → ℝ} {M : ℝ}

theorem EnergyLaw.shift_le (hε : EnergyLaw μ ε b) (hM : ∀ x, |A x| ≤ M) (w : W) (P x : ℝ) :
    |ε w (P - A x) - ε w P| ≤ M * (|P| + M + 1) := by
  have h0 : 0 ≤ |A x| := abs_nonneg _
  have hP : 0 ≤ |P| := abs_nonneg _
  have hMx := hM x
  have hM0 : 0 ≤ M := h0.trans hMx
  calc _ ≤ |A x| * (|P| + |A x| + 1) := hε.shift w P (A x)
    _ ≤ M * (|P| + M + 1) := by gcongr

theorem integrable_partitionFn_shift (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (P : ℝ) : Integrable (fun x => partitionFn μ ε b (P - A x)) (boxMeasure L) := by
  have := boxMeasure_isProbability hL
  refine Integrable.of_bound (C := Real.exp (b * (M * (|P| + M + 1))) * partitionFn μ ε b P)
    (hε.measurable_partitionFn.comp (measurable_const.sub hA)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hε.partitionFn_pos _).le]
  exact hε.partitionFn_le hb fun w => hε.shift_le hM w P x

theorem measurable_meanPartitionFn (hε : EnergyLaw μ ε b) (hL : 0 < L) (hA : Measurable A) :
    Measurable (meanPartitionFn μ ε b L A) := by
  have := boxMeasure_isProbability hL
  have h : Measurable (Function.uncurry fun (P x : ℝ) => partitionFn μ ε b (P - A x)) :=
    hε.measurable_partitionFn.comp (measurable_fst.sub (hA.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem meanPartitionFn_bounds (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    Real.exp (-(b * (M * (|P| + M + 1)))) * partitionFn μ ε b P ≤ meanPartitionFn μ ε b L A P ∧
      meanPartitionFn μ ε b L A P ≤ Real.exp (b * (M * (|P| + M + 1))) * partitionFn μ ε b P := by
  have := boxMeasure_isProbability hL
  have hint := integrable_partitionFn_shift hε hb hL hA hM P
  have hlow : ∀ x, Real.exp (-(b * (M * (|P| + M + 1)))) * partitionFn μ ε b P ≤ partitionFn μ ε b (P - A x) := by
    intro x
    have h := hε.partitionFn_le hb (p := P) (q := P - A x) (c := M * (|P| + M + 1))
      fun w => by rw [abs_sub_comm]; exact hε.shift_le hM w P x
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h
  constructor
  · have h := integral_mono (integrable_const _) hint hlow
    have h' : ∫ _x : ℝ, Real.exp (-(b * (M * (|P| + M + 1)))) * partitionFn μ ε b P ∂boxMeasure L
        = Real.exp (-(b * (M * (|P| + M + 1)))) * partitionFn μ ε b P := by simp
    exact h'.symm.trans_le h
  · have h := integral_mono hint (integrable_const _) fun x =>
      hε.partitionFn_le hb fun w => hε.shift_le hM w P x
    have h' : ∫ _x : ℝ, Real.exp (b * (M * (|P| + M + 1))) * partitionFn μ ε b P ∂boxMeasure L
        = Real.exp (b * (M * (|P| + M + 1))) * partitionFn μ ε b P := by simp
    exact h.trans_eq h'

theorem meanPartitionFn_pos (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (P : ℝ) : 0 < meanPartitionFn μ ε b L A P :=
  (mul_pos (Real.exp_pos _) (hε.partitionFn_pos P)).trans_le (meanPartitionFn_bounds hε hb hL hA hM P).1

theorem abs_log_meanPartitionFn_sub_le (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    |Real.log (meanPartitionFn μ ε b L A P) - Real.log (partitionFn μ ε b P)| ≤ b * (M * (|P| + M + 1)) := by
  obtain ⟨h1, h2⟩ := meanPartitionFn_bounds hε hb hL hA hM P
  have hZ := hε.partitionFn_pos P
  have hQ := meanPartitionFn_pos hε hb hL hA hM P
  have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) h1
  have h4 := Real.log_le_log hQ h2
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- The local equilibrium `exp (-b ε(w, P - A(x))) / Q(P)`. -/
noncomputable def localEq (μ : Measure W) (ε : W → ℝ → ℝ) (b L : ℝ) (A : ℝ → ℝ) (z : ℝ × ℝ × W) : ℝ :=
  Real.exp (-b * ε z.2.2 (z.1 - A z.2.1)) / meanPartitionFn μ ε b L A z.1

theorem measurable_localEq (hε : EnergyLaw μ ε b) (hL : 0 < L) (hA : Measurable A) :
    Measurable (localEq μ ε b L A) := by
  have h1 : Measurable fun z : ℝ × ℝ × W => ε z.2.2 (z.1 - A z.2.1) :=
    hε.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.sub (hA.comp (measurable_fst.comp measurable_snd))))
  exact ((h1.const_mul (-b)).exp).div ((measurable_meanPartitionFn hε hL hA).comp measurable_fst)

theorem localEq_mass (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) (P : ℝ) : ∫ y, localEq μ ε b L A (P, y) ∂(boxMeasure L).prod μ = 1 := by
  have := boxMeasure_isProbability hL
  have hQ := meanPartitionFn_pos hε hb hL hA hM P
  have hmeas : Measurable fun y : ℝ × W => Real.exp (-b * ε y.2 (P - A y.1)) := by
    have h1 : Measurable fun y : ℝ × W => ε y.2 (P - A y.1) :=
      hε.measurable.comp (measurable_snd.prodMk (measurable_const.sub (hA.comp measurable_fst)))
    exact (h1.const_mul (-b)).exp
  have hint : Integrable (fun y : ℝ × W => Real.exp (-b * ε y.2 (P - A y.1))) ((boxMeasure L).prod μ) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => hε.integrable_exp (P - A x), ?_⟩
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact integrable_partitionFn_shift hε hb hL hA hM P
  simp only [localEq]
  rw [integral_div, integral_prod _ hint]
  exact div_self hQ.ne'

/-- **Free-energy inequality at one time**: `∫ ρ ln ρ + b K + ∫ ln Q dg ≥ 0`. -/
theorem free_energy_nonneg (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : Measurable A)
    (hM : ∀ x, |A x| ≤ M) {g : Measure ℝ} [IsProbabilityMeasure g] {ρ : ℝ × ℝ × W → ℝ}
    (hs : IsState μ ε g L A ρ) (hQi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L A P)) g) :
    0 ≤ entropyIntegral μ g L ρ + b * kineticEnergy μ ε g L A ρ
        + ∫ P, Real.log (meanPartitionFn μ ε b L A P) ∂g := by
  have := boxMeasure_isProbability hL
  have hQm := measurable_meanPartitionFn hε hL hA
  have hR0 : ∀ z, 0 ≤ localEq μ ε b L A z := fun z =>
    div_nonneg (Real.exp_pos _).le (meanPartitionFn_pos hε hb hL hA hM _).le
  have hRm := measurable_localEq hε hL hA
  have hR1 : ∀ᵐ P ∂g, ∫ y, localEq μ ε b L A (P, y) ∂(boxMeasure L).prod μ = 1 :=
    Eventually.of_forall (localEq_mass hε hb hL hA hM)
  have hρi : Integrable ρ (phaseMeasure μ g L) := by
    have := (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun _ => 1) measurable_const).2
      (integrable_const _)
    simpa [phaseMeasure] using this
  have hRi : Integrable (localEq μ ε b L A) (phaseMeasure μ g L) := by
    have := (fiber_integrable_iff hRm hR0 hR1 (φ := fun _ => 1) measurable_const).2 (integrable_const _)
    simpa [phaseMeasure] using this
  have hρ1 : ∫ z, ρ z ∂phaseMeasure μ g L = 1 := by
    have := fiber_integral hs.measurable hs.nonneg hs.mass (φ := fun _ => 1) measurable_const (integrable_const _)
    simpa [phaseMeasure] using this
  have hR1' : ∫ z, localEq μ ε b L A z ∂phaseMeasure μ g L = 1 := by
    have := fiber_integral hRm hR0 hR1 (φ := fun _ => 1) measurable_const (integrable_const _)
    simpa [phaseMeasure] using this
  have hLi : Integrable (fun z : ℝ × ℝ × W => Real.log (meanPartitionFn μ ε b L A z.1) * ρ z) (phaseMeasure μ g L) :=
    (fiber_integrable_iff hs.measurable hs.nonneg hs.mass hQm.log).2 hQi
  have hL1 : ∫ z, Real.log (meanPartitionFn μ ε b L A z.1) * ρ z ∂phaseMeasure μ g L
      = ∫ P, Real.log (meanPartitionFn μ ε b L A P) ∂g :=
    fiber_integral hs.measurable hs.nonneg hs.mass hQm.log hQi
  have hpt : ∀ z, ρ z - localEq μ ε b L A z ≤ ρ z * Real.log (ρ z)
      + b * (ε z.2.2 (z.1 - A z.2.1) * ρ z) + Real.log (meanPartitionFn μ ε b L A z.1) * ρ z := by
    intro z
    have hQ := meanPartitionFn_pos hε hb hL hA hM z.1
    have hRpos : 0 < localEq μ ε b L A z := div_pos (Real.exp_pos _) hQ
    rcases (hs.nonneg z).eq_or_lt with h | h
    · rw [← h]
      simpa using hRpos.le
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hRpos h)
      have h2 : Real.log (localEq μ ε b L A z)
          = -b * ε z.2.2 (z.1 - A z.2.1) - Real.log (meanPartitionFn μ ε b L A z.1) := by
        rw [localEq, Real.log_div (Real.exp_pos _).ne' hQ.ne', Real.log_exp]
      rw [Real.log_div hRpos.ne' h.ne', h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 h.le
      have h4 : ρ z * (localEq μ ε b L A z / ρ z - 1) = localEq μ ε b L A z - ρ z := by
        field_simp
      rw [h4] at h3
      nlinarith
  have h := integral_mono (hρi.sub hRi)
    ((hs.finite_entropy.add (hs.finite_energy.const_mul b)).add hLi) hpt
  have h5 : ∫ z, (ρ z - localEq μ ε b L A z) ∂phaseMeasure μ g L = 0 := by
    rw [integral_sub hρi hRi, hρ1, hR1', sub_self]
  have h6 : ∫ z, (ρ z * Real.log (ρ z) + b * (ε z.2.2 (z.1 - A z.2.1) * ρ z)
      + Real.log (meanPartitionFn μ ε b L A z.1) * ρ z) ∂phaseMeasure μ g L
      = entropyIntegral μ g L ρ + b * kineticEnergy μ ε g L A ρ
        + ∫ P, Real.log (meanPartitionFn μ ε b L A P) ∂g := by
    have h12 : Integrable (fun z => ρ z * Real.log (ρ z) + b * (ε z.2.2 (z.1 - A z.2.1) * ρ z)) (phaseMeasure μ g L) :=
      hs.finite_entropy.add (hs.finite_energy.const_mul b)
    rw [integral_add h12 hLi, integral_add hs.finite_entropy (hs.finite_energy.const_mul b), integral_const_mul, hL1]
    rfl
  calc (0 : ℝ) = _ := h5.symm
    _ ≤ _ := h
    _ = _ := h6

end OneTime

end WeibelThreshold
