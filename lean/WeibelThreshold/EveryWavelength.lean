-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
EveryWavelength.lean - a bound with factor one at every wavelength, for narrow distributions of the canonical momentum
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Bridge
public import WeibelThreshold.ColdBeams

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

section General

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}
  {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {g : Measure ℝ} [IsProbabilityMeasure g] {A : X → ℝ} {ρ : ℝ × X × W → ℝ}

/-- Finite energy of a state with bounded `A` makes `|P|` and `ln Z(P)` integrable with respect to `g`. -/
theorem box_integrable_abs_and_log (hε : EnergyLaw μ ε b) (hb : 0 < b) {M : ℝ} (hM : ∀ x, |A x| ≤ M)
    (hs : IsBoxState μ ε g m A ρ) :
    Integrable (fun P : ℝ => |P|) g ∧ Integrable (fun P => Real.log (partitionFn μ ε b P)) g := by
  have hZm := hε.measurable_partitionFn
  have hρi : Integrable ρ (g.prod (m.prod μ)) := by
    have := (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun _ => 1) measurable_const).2
      (integrable_const _)
    simpa using this
  have hP : Integrable (fun P : ℝ => |P|) g := by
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
  refine ⟨hP, ?_⟩
  have hφ : Measurable fun P => Real.log (partitionFn μ ε b P) - Real.log (partitionFn μ ε b 0) := hZm.log.sub_const _
  have hPρ : Integrable (fun z : ℝ × X × W => |z.1| * ρ z) (g.prod (m.prod μ)) :=
    (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun P => |P|) measurable_id.abs).2 hP
  have h : Integrable (fun P => Real.log (partitionFn μ ε b P) - Real.log (partitionFn μ ε b 0)) g := by
    refine (fiber_integrable_iff hs.measurable hs.nonneg hs.mass hφ).1 ?_
    refine (((hs.finite_energy.add hρi).const_mul b).add
      ((hPρ.const_mul (b * M)).add (hρi.const_mul (b * M * (M + 1))))).mono'
      ((hφ.comp measurable_fst).mul hs.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hs.nonneg z), Real.norm_eq_abs]
    have h1 := hε.abs_log_partitionFn_sub_le hb (p := z.1 - A z.2.1) (q := 0) (c := ε z.2.2 (z.1 - A z.2.1) + 1)
      fun w => hε.growth w z.2.2 (z.1 - A z.2.1)
    have h2 := hε.abs_log_partitionFn_sub_le hb (p := z.1) (q := z.1 - A z.2.1) (c := M * (|z.1| + M + 1))
      fun w => by rw [abs_sub_comm]; exact box_shift_le hε hM w z.1 z.2.1
    have h3 : |Real.log (partitionFn μ ε b z.1) - Real.log (partitionFn μ ε b 0)|
        ≤ b * (ε z.2.2 (z.1 - A z.2.1) + 1) + (b * M * |z.1| + b * M * (M + 1)) := by
      have := abs_sub_le (Real.log (partitionFn μ ε b z.1)) (Real.log (partitionFn μ ε b (z.1 - A z.2.1)))
        (Real.log (partitionFn μ ε b 0))
      calc _ ≤ _ := this
        _ ≤ b * (M * (|z.1| + M + 1)) + b * (ε z.2.2 (z.1 - A z.2.1) + 1) := add_le_add h2 h1
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_right h3 (hs.nonneg z)
    simp only [Pi.add_apply]
    calc _ ≤ _ := h4
      _ = _ := by ring
  exact (h.add (integrable_const (Real.log (partitionFn μ ε b 0)))).congr
    (Eventually.of_forall fun P => sub_add_cancel _ _)


/-- If `E[Z(P - a) / Z(P)] ≤ 1` for every `a`, no potential gains free energy (Jensen's inequality). -/
theorem gain_nonpos (hε : EnergyLaw μ ε b) (hb : 0 < b) (hA : Measurable A) {M : ℝ} (hM : ∀ x, |A x| ≤ M)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn μ ε b (P - a) / partitionFn μ ε b P) ∂g ≤ 1)
    (hi : Integrable (fun P => Real.log (shiftedPartition μ ε b m A P) - Real.log (partitionFn μ ε b P)) g) :
    ∫ P, (Real.log (shiftedPartition μ ε b m A P) - Real.log (partitionFn μ ε b P)) ∂g ≤ 0 := by
  have hZ := hε.partitionFn_pos
  have hZm := hε.measurable_partitionFn
  have hQ := shiftedPartition_pos (m := m) hε hb hA hM
  set R : ℝ → ℝ := fun P => shiftedPartition μ ε b m A P / partitionFn μ ε b P with hR
  have hR0 : ∀ P, 0 ≤ R P := fun P => (div_pos (hQ P) (hZ P)).le
  have hRm : Measurable R := (measurable_shiftedPartition hε hA).div hZm
  have hjoint : Measurable (Function.uncurry fun (P : ℝ) (x : X) => ENNReal.ofReal (partitionFn μ ε b (P - A x) / partitionFn μ ε b P)) :=
    ((hZm.comp (measurable_fst.sub (hA.comp measurable_snd))).div (hZm.comp measurable_fst)).ennreal_ofReal
  have hle : ∫⁻ P, ENNReal.ofReal (R P) ∂g ≤ 1 := by
    have h1 : ∀ P, ENNReal.ofReal (R P) = ∫⁻ x, ENNReal.ofReal (partitionFn μ ε b (P - A x) / partitionFn μ ε b P) ∂m := fun P => by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_box_partition hε hb hA hM P).div_const _)
        (Eventually.of_forall fun x => (div_pos (hZ _) (hZ P)).le), integral_div]
      rfl
    simp_rw [h1]
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    calc _ ≤ ∫⁻ _x : X, 1 ∂m := lintegral_mono fun x => hg (A x)
      _ = 1 := by simp
  have hRi : Integrable R g := by
    refine ⟨hRm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hR0)]
    exact hle.trans_lt ENNReal.one_lt_top
  have hR1 : ∫ P, R P ∂g ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hR0) hRm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  calc _ ≤ ∫ P, (R P - 1) ∂g := by
        refine integral_mono hi (hRi.sub (integrable_const 1)) fun P => ?_
        have h := Real.log_le_sub_one_of_pos (div_pos (hQ P) (hZ P))
        rwa [Real.log_div (hQ P).ne' (hZ P).ne'] at h
    _ = ∫ P, R P ∂g - 1 := by rw [integral_sub hRi (integrable_const 1)]; simp
    _ ≤ 0 := by linarith

/-- The logarithm of `⟨Z(P - A)⟩ / Z(P)` is integrable. -/
theorem integrable_gain (hε : EnergyLaw μ ε b) (hb : 0 < b) (hA : Measurable A) {M : ℝ} (hM : ∀ x, |A x| ≤ M) (hP : Integrable (fun P : ℝ => |P|) g) :
    Integrable (fun P => Real.log (shiftedPartition μ ε b m A P) - Real.log (partitionFn μ ε b P)) g := by
  refine (((hP.add (integrable_const (M + 1))).const_mul (b * M))).mono'
    ((measurable_shiftedPartition hε hA).log.sub hε.measurable_partitionFn.log).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_log_ratio_le hε hb hA hM P).trans_eq ?_
  simp only [Pi.add_apply]
  ring

end General

section Solutions

variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {b lam : ℝ}

theorem energyLaw_of {d : ℕ} {ε : Mom d → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) : EnergyLaw volume ε b := by
  rcases hε with rfl | rfl
  · exact energyLaw_NR d hb
  · exact energyLaw_Rel d hb

/-- **Theorem 6(a), one dimension.** -/
theorem every_wavelength_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L : ℝ} (hL : 0 < L)
    {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} (hsol : IsSolution1 ε g L lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) := by
  have hE := energyLaw_of hε hb
  have hev := hsol.isEvolution hε hL
  have := boxMeasure_isProbability hL
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic_A t ht) (hsol.smooth_A.cont ht)
  obtain ⟨M0, hM0⟩ := periodic_bounded hL (hsol.periodic_A 0 hsol.zero_mem) (hsol.smooth_A.cont hsol.zero_mem)
  have hPi := (integrable_abs_and_log hE hb hL hM0 (hev.state 0 hsol.zero_mem)).1
  have hAm := (hsol.smooth_A.cont ht).measurable
  have h1 := gain_nonpos (m := boxMeasure L) hE hb hAm hM hg (integrable_gain hE hb hAm hM hPi)
  have h2 := field_le_budget_add_gain hE hb hL hev ht
  exact le_of_mul_le_mul_left (h2.trans (add_le_of_nonpos_right h1)) hb

/-- **Theorem 6(a), two dimensions.** -/
theorem every_wavelength_2 {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ)
    (hg : ∀ a : ℝ, ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g ≤ 1) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t ≤ boxBudget volume ε b g (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0) := by
  have hE := energyLaw_of hε hb
  have hev := hsol.isBoxEvolution hε h₁ h₂
  have := rectMeasure_isProbability h₁ h₂
  have hst := hev.state t ht
  have hs0 := hev.state 0 hsol.zero_mem
  obtain ⟨M, hM⟩ := (hev.potential t ht).bounded h₁ h₂
  obtain ⟨M0, hM0⟩ := (hev.potential 0 hsol.zero_mem).bounded h₁ h₂
  obtain ⟨hPi, hZi⟩ := box_integrable_abs_and_log hE hb hM0 hs0
  have hAm := (hsol.smooth_A.cont ht).measurable
  have hGi := integrable_gain (m := rectMeasure L₁ L₂) hE hb hAm hM hPi
  have h1 := gain_nonpos (m := rectMeasure L₁ L₂) hE hb hAm hM hg hGi
  have hKi := hst.integrable_kineticAt
  have hSi := hst.integrable_entropyAt
  have hS0 := hs0.integrable_entropyAt
  have h3 : 0 ≤ ∫ P, (entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P + b * kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P
      + ((Real.log (shiftedPartition volume ε b (rectMeasure L₁ L₂) (Φ.A t) P) - Real.log (partitionFn volume ε b P)) + Real.log (partitionFn volume ε b P))) ∂g := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hst.mass, hst.finite_energy.prod_right_ae, hst.finite_entropy.prod_right_ae, hev.entropy t ht] with P h4 h5 h6 h7
    have h8 := box_fiber_free_energy hE hb hAm hM hst.nonneg h4 h5 h6
    simp only [Pi.zero_apply]
    linarith
  have h10 : Integrable (fun P => entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P + b * kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P) g :=
    hS0.add (hKi.const_mul b)
  have h11 : Integrable (fun P => (Real.log (shiftedPartition volume ε b (rectMeasure L₁ L₂) (Φ.A t) P) - Real.log (partitionFn volume ε b P))
      + Real.log (partitionFn volume ε b P)) g := hGi.add hZi
  rw [integral_add h10 h11, integral_add hS0 (hKi.const_mul b), integral_add hGi hZi, integral_const_mul] at h3
  have hen := mul_le_mul_of_nonneg_left (hev.energy t ht) hb.le
  refine le_of_mul_le_mul_left ?_ hb
  have h9 : b * boxBudget volume ε b g (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
      = b * (Φ.energy I L₁ L₂ lam 0 + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A 0) (ρ 0) P ∂g)
        + (∫ P, entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P ∂g + ∫ P, Real.log (partitionFn volume ε b P) ∂g) := by
    rw [boxBudget, integral_add hS0 hZi]
    field_simp
  rw [h9]
  linarith

end Solutions

end WeibelThreshold
