-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Main.lean - the exact nonlinear Weibel threshold in one dimension
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Beams

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}

theorem periodic_bounded {L : ℝ} (hL : 0 < L) {A : ℝ → ℝ} (hper : Function.Periodic A L) (hc : Continuous A) :
    ∃ M, ∀ x, |A x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hL x
  rw [hxy]
  exact hM y (Set.Ico_subset_Icc_self hy)

section InitialState

variable {g : Measure ℝ} [IsProbabilityMeasure g] {L : ℝ} {A : ℝ → ℝ} {ρ : ℝ × ℝ × W → ℝ}

/-- Finite energy of a state with bounded `A` makes `|P|` and `ln Z(P)` integrable with respect to `g`. -/
theorem integrable_abs_and_log (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) {M : ℝ} (hM : ∀ x, |A x| ≤ M)
    (hs : IsState μ ε g L A ρ) :
    Integrable (fun P : ℝ => |P|) g ∧ Integrable (fun P => Real.log (partitionFn μ ε b P)) g := by
  have := boxMeasure_isProbability hL
  have hZm := hε.measurable_partitionFn
  have hρi : Integrable ρ (phaseMeasure μ g L) := by
    have := (fiber_integrable_iff hs.measurable hs.nonneg hs.mass (φ := fun _ => 1) measurable_const).2
      (integrable_const _)
    simpa [phaseMeasure] using this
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
  have hPρ : Integrable (fun z : ℝ × ℝ × W => |z.1| * ρ z) (phaseMeasure μ g L) :=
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
      fun w => by rw [abs_sub_comm]; exact hε.shift_le hM w z.1 z.2.1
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

/-- The relative entropy splits into entropy, energy and `∫ ln Z dg`. -/
theorem relativeEntropy_eq (hε : EnergyLaw μ ε b) (hL : 0 < L) (hA : ∀ x, A x = 0)
    (hs : IsState μ ε g L A ρ) (hZi : Integrable (fun P => Real.log (partitionFn μ ε b P)) g) :
    relativeEntropy μ ε b g L ρ = entropyIntegral μ g L ρ + b * kineticEnergy μ ε g L A ρ
      + ∫ P, Real.log (partitionFn μ ε b P) ∂g := by
  have := boxMeasure_isProbability hL
  have hZm := hε.measurable_partitionFn
  have hLi : Integrable (fun z : ℝ × ℝ × W => Real.log (partitionFn μ ε b z.1) * ρ z) (phaseMeasure μ g L) :=
    (fiber_integrable_iff hs.measurable hs.nonneg hs.mass hZm.log).2 hZi
  have hL1 : ∫ z, Real.log (partitionFn μ ε b z.1) * ρ z ∂phaseMeasure μ g L = ∫ P, Real.log (partitionFn μ ε b P) ∂g :=
    fiber_integral hs.measurable hs.nonneg hs.mass hZm.log hZi
  have h12 : Integrable (fun z => ρ z * Real.log (ρ z) + b * (ε z.2.2 (z.1 - A z.2.1) * ρ z)) (phaseMeasure μ g L) :=
    hs.finite_entropy.add (hs.finite_energy.const_mul b)
  rw [← hL1, entropyIntegral, kineticEnergy, ← integral_const_mul,
    ← integral_add hs.finite_entropy (hs.finite_energy.const_mul b), ← integral_add h12 hLi, relativeEntropy]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hA, sub_zero]
  have hZ := hε.partitionFn_pos z.1
  rcases (hs.nonneg z).eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [Real.log_div h.ne' (div_pos (Real.exp_pos _) hZ).ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring

/-- `H₀ ≥ 0`. -/
theorem relativeEntropy_nonneg (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : ∀ x, A x = 0)
    (hs : IsState μ ε g L A ρ) : 0 ≤ relativeEntropy μ ε b g L ρ := by
  have := boxMeasure_isProbability hL
  obtain ⟨_, hZi⟩ := integrable_abs_and_log hε hb hL (M := 0) (fun x => by simp [hA]) hs
  have hAm : Measurable A := by
    have : A = fun _ => 0 := funext hA
    rw [this]
    exact measurable_const
  have hQ : meanPartitionFn μ ε b L A = partitionFn μ ε b := by
    ext P
    simp [meanPartitionFn, hA]
  have h := free_energy_nonneg hε hb hL hAm (M := 0) (fun x => by simp [hA]) hs (by rw [hQ]; exact hZi)
  rw [hQ, ← relativeEntropy_eq hε hL hA hs hZi] at h
  exact h

omit [SFinite μ] in
/-- `H₀ = 0` for the uniform reference state, that is, if only the fields are disturbed. -/
theorem relativeEntropy_reference (hε : EnergyLaw μ ε b) :
    relativeEntropy μ ε b g L (fun z => Real.exp (-b * ε z.2.2 z.1) / partitionFn μ ε b z.1) = 0 := by
  unfold relativeEntropy
  have : ∀ z : ℝ × ℝ × W, Real.exp (-b * ε z.2.2 z.1) / partitionFn μ ε b z.1 ≠ 0 := fun z =>
    (div_pos (Real.exp_pos _) (hε.partitionFn_pos _)).ne'
  simp [div_self (this _)]

/-- For `A(x,0) = 0` the budget is `Em(0) + H₀/b`. -/
theorem budget_eq (hε : EnergyLaw μ ε b) (hb : 0 < b) (hL : 0 < L) (hA : ∀ x, A x = 0) (hs : IsState μ ε g L A ρ) (Em0 : ℝ) :
    budget μ ε b g L Em0 A ρ = Em0 + relativeEntropy μ ε b g L ρ / b := by
  obtain ⟨_, hZi⟩ := integrable_abs_and_log hε hb hL (M := 0) (fun x => by simp [hA]) hs
  rw [budget, relativeEntropy_eq hε hL hA hs hZi]
  field_simp
  ring

end InitialState

/-- **Exact nonlinear threshold in one dimension**, for any energy law, any mixture `ν` of drifting thermal beams with
common parameter `b = 1/T` and zero net current, and any initial potential. With `k = 2π/L`: if `(k λ)² > b ⟨u²⟩`, then at every
amplitude and at every time of the solution, `Em(t) ≤ B / (1 - b ⟨u²⟩ / (k λ)²)` with the budget `B` of the initial state.
At `t = 0` this says `B ≥ (1 - b ⟨u²⟩ / (k λ)²) Em(0)`. -/
theorem weibel_threshold (hε : EnergyLaw μ ε b) (hb : 0 < b) {L lam : ℝ} (hL : 0 < L)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, BeamFinite μ ε b u)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × W → ℝ}
    (hsol : IsEvolution μ ε (beamMomentum μ ε b ν) L lam I Em A A' ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget μ ε b (beamMomentum μ ε b ν) L (Em 0) (A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  have hgp := beamMomentum_isProbability hε hν
  have := boxMeasure_isProbability hL
  set g := beamMomentum μ ε b ν with hg
  set U : ℝ := ∫ u, u ^ 2 ∂ν with hU
  have hU0 : 0 ≤ U := integral_nonneg fun u => sq_nonneg u
  have hAc : Continuous (A t) := continuous_iff_continuousAt.2 fun x => (hsol.deriv t ht x).continuousAt
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic t ht) hAc
  have hs0 := hsol.state 0 hsol.zero_mem
  obtain ⟨M0, hM0⟩ := periodic_bounded hL (hsol.periodic 0 hsol.zero_mem)
    (continuous_iff_continuousAt.2 fun x => (hsol.deriv 0 hsol.zero_mem x).continuousAt)
  obtain ⟨hPi, hZi⟩ := integrable_abs_and_log hε hb hL hM0 hs0
  have hDm : Measurable fun P => Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P) :=
    (measurable_meanPartitionFn hε hL hAc.measurable).log.sub hε.measurable_partitionFn.log
  have hDi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P)) g := by
    refine (((hPi.add (integrable_const (M + 1))).const_mul (b * M))).mono' hDm.aestronglyMeasurable
      (Eventually.of_forall fun P => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_log_meanPartitionFn_sub_le hε hb hL hAc.measurable hM P).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  have hQi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L (A t) P)) g := by
    exact (hDi.add hZi).congr (Eventually.of_forall fun P => sub_add_cancel _ _)
  have hfree := free_energy_nonneg hε hb hL hAc.measurable hM (hsol.state t ht) hQi
  have hbeams := beams_bound hε hb hL (hsol.periodic t ht) (hsol.deriv t ht) (hsol.deriv_cont t ht) hM hν hν2 hν0 hDi
  rw [← hg, integral_sub hQi hZi, ← hU] at hbeams
  have hen := hsol.energy t ht
  have hent := hsol.entropy t ht
  have hfield := hsol.field t ht
  set D := mean L (fun x => A' t x ^ 2)
  set Kt := kineticEnergy μ ε g L (A t) (ρ t)
  set K0 := kineticEnergy μ ε g L (A 0) (ρ 0) with hK0
  set S0 := entropyIntegral μ g L (ρ 0) with hS0
  set Z0 := ∫ P, Real.log (partitionFn μ ε b P) ∂g with hZ0
  set q : ℝ := (2 * π / L * lam) ^ 2 with hq
  have hq0 : 0 < q := lt_of_le_of_lt (mul_nonneg hb.le hU0) hthr
  have hlam : lam ≠ 0 := by
    rintro rfl
    simp [hq] at hq0
  have hpi := Real.pi_pos
  have hrel : (L / (2 * π)) ^ 2 / 2 * b ^ 2 * U * D = b * (b * U / q) * (lam ^ 2 / 2 * D) := by
    rw [hq]
    field_simp
  have hr0 : 0 ≤ b * U / q := by positivity
  have hr1 : 0 < 1 - b * U / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hthr
  have hstep : (L / (2 * π)) ^ 2 / 2 * b ^ 2 * U * D ≤ b * (b * U / q * Em t) := by
    rw [hrel, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfield hr0) hb.le
  rw [le_div_iff₀ hr1]
  have hen' : b * (Em t + Kt) ≤ b * (Em 0 + K0) := mul_le_mul_of_nonneg_left hen hb.le
  have hfin : b * Em t ≤ b * (Em 0 + K0) + S0 + Z0 + b * (b * U / q * Em t) := by linarith
  have hdiv : b * (Em t * (1 - b * U / q)) ≤ b * budget μ ε b g L (Em 0) (A 0) (ρ 0) := by
    have : b * budget μ ε b g L (Em 0) (A 0) (ρ 0) = b * (Em 0 + K0) + S0 + Z0 := by
      rw [budget, ← hK0, ← hS0, ← hZ0]
      field_simp
      ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left hdiv hb

end WeibelThreshold
