-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SquareBox.lean - energy release in a rectangular box, with one heating factor per beam
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Rectangle
public import WeibelThreshold.Beams

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

/-! ### The penalty for electrons that start colder than the reference state -/

theorem heatSlack_lower {t : ℝ} (ht : 0 ≤ t) :
    t + t ^ 2 / 2 - (1 + t) * ((1 + t) / 4 + Real.log 4 - 1) ≤ heatSlack t := by
  have h1 : 0 < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h1 (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div h1.ne' (by norm_num)] at h
  unfold heatSlack
  nlinarith

theorem bddAbove_penalty (h : ℝ) : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) => (t : ℝ) * h - heatSlack t) := by
  set c := h - 1 + 1 / 2 + Real.log 4 - 1 with hc
  refine ⟨c ^ 2 + 1 / 4 + Real.log 4 - 1, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have h1 := heatSlack_lower (Set.mem_Ici.1 ht)
  have h2 : t * c = t * h - t + t / 2 + t * Real.log 4 - t := by rw [hc]; ring
  simp only
  nlinarith [sq_nonneg (t / 2 - c)]

theorem mul_sub_heatSlack_le (h : ℝ) {t : ℝ} (ht : 0 ≤ t) : t * h - heatSlack t ≤ coldPenalty h :=
  le_ciSup (bddAbove_penalty h) (⟨t, ht⟩ : Set.Ici (0 : ℝ))

theorem monotone_coldPenalty : Monotone coldPenalty := by
  intro h h' hh
  refine ciSup_mono (bddAbove_penalty h') fun t => ?_
  have : (t : ℝ) * h ≤ t * h' := mul_le_mul_of_nonneg_left hh t.2
  linarith

theorem coldPenalty_nonneg (h : ℝ) : 0 ≤ coldPenalty h := by
  simpa [heatSlack] using mul_sub_heatSlack_le h le_rfl

/-! ### The Gibbs inequality at one value of `P` -/

theorem fiber_free_energy {Y : Type*} [MeasurableSpace Y] {κ : Measure Y} {r E : Y → ℝ} {β Q : ℝ} (h0 : ∀ y, 0 ≤ r y)
    (h1 : ∫ y, r y ∂κ = 1) (he : Integrable (fun y => E y * r y) κ) (hs : Integrable (fun y => r y * Real.log (r y)) κ)
    (hQi : Integrable (fun y => Real.exp (-β * E y)) κ) (hQ : ∫ y, Real.exp (-β * E y) ∂κ = Q) (hQ0 : 0 < Q) :
    0 ≤ ∫ y, r y * Real.log (r y) ∂κ + β * ∫ y, E y * r y ∂κ + Real.log Q := by
  have hri : Integrable r κ := by
    by_contra hcon
    rw [integral_undef hcon] at h1
    exact zero_ne_one h1
  have hpt : ∀ y, r y - Real.exp (-β * E y) / Q ≤ r y * Real.log (r y) + β * (E y * r y) + Real.log Q * r y := by
    intro y
    rcases (h0 y).eq_or_lt with h | h
    · rw [← h]
      simpa using (div_pos (Real.exp_pos _) hQ0).le
    · have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (-β * E y)) hQ0) h)
      rw [Real.log_div (div_pos (Real.exp_pos _) hQ0).ne' h.ne', Real.log_div (Real.exp_pos _).ne' hQ0.ne', Real.log_exp] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h.le
      have h4 : r y * (Real.exp (-β * E y) / Q / r y - 1) = Real.exp (-β * E y) / Q - r y := by field_simp
      rw [h4] at h3
      nlinarith
  have h2 := integral_mono (hri.sub (hQi.div_const Q)) ((hs.add (he.const_mul β)).add (hri.const_mul (Real.log Q))) hpt
  have h3 : ∫ y, (r y - Real.exp (-β * E y) / Q) ∂κ = 0 := by
    rw [integral_sub hri (hQi.div_const Q), integral_div, hQ, h1, div_self hQ0.ne', sub_self]
  have h4 : ∫ y, (r y * Real.log (r y) + β * (E y * r y) + Real.log Q * r y) ∂κ
      = ∫ y, r y * Real.log (r y) ∂κ + β * ∫ y, E y * r y ∂κ + Real.log Q := by
    have h12 : Integrable (fun y => r y * Real.log (r y) + β * (E y * r y)) κ := hs.add (he.const_mul β)
    rw [integral_add h12 (hri.const_mul _), integral_add hs (he.const_mul β), integral_const_mul, integral_const_mul, h1, mul_one]
  exact h3.symm.trans_le (h2.trans_eq h4)

section Box

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X} {A : X → ℝ} {M b β : ℝ}

/-- `Q(P) = ⟨Z(P - A)⟩` for a box of any dimension; `m` is the normalized measure of the box. -/
noncomputable def shiftedPartition (μ : Measure W) (ε : W → ℝ → ℝ) (β : ℝ) (m : Measure X) (A : X → ℝ) (P : ℝ) : ℝ :=
  ∫ x, partitionFn μ ε β (P - A x) ∂m

theorem box_shift_le (hε : EnergyLaw μ ε β) (hM : ∀ x, |A x| ≤ M) (w : W) (P : ℝ) (x : X) :
    |ε w (P - A x) - ε w P| ≤ M * (|P| + M + 1) := by
  have h0 : 0 ≤ |A x| := abs_nonneg _
  have hP : 0 ≤ |P| := abs_nonneg _
  have hMx := hM x
  have hM0 : 0 ≤ M := h0.trans hMx
  calc _ ≤ |A x| * (|P| + |A x| + 1) := hε.shift w P (A x)
    _ ≤ M * (|P| + M + 1) := by gcongr

variable [SFinite μ] [NeZero μ] [IsProbabilityMeasure m]

theorem box_ratio_bounds (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hM : ∀ x, |A x| ≤ M) (P : ℝ) (x : X) :
    Real.exp (-(β * (M * (|P| + M + 1)))) * partitionFn μ ε β P ≤ partitionFn μ ε β (P - A x) ∧
      partitionFn μ ε β (P - A x) ≤ Real.exp (β * (M * (|P| + M + 1))) * partitionFn μ ε β P := by
  constructor
  · have h := hε.partitionFn_le hβ (p := P) (q := P - A x) (c := M * (|P| + M + 1))
      fun w => by rw [abs_sub_comm]; exact box_shift_le hε hM w P x
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h
  · exact hε.partitionFn_le hβ fun w => box_shift_le hε hM w P x

theorem integrable_box_partition (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    Integrable (fun x => partitionFn μ ε β (P - A x)) m := by
  refine Integrable.of_bound (C := Real.exp (β * (M * (|P| + M + 1))) * partitionFn μ ε β P)
    (hε.measurable_partitionFn.comp (measurable_const.sub hA)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hε.partitionFn_pos _).le]
  exact (box_ratio_bounds hε hβ hM P x).2

theorem measurable_shiftedPartition (hε : EnergyLaw μ ε β) (hA : Measurable A) : Measurable (shiftedPartition μ ε β m A) := by
  have h : Measurable (Function.uncurry fun (P : ℝ) (x : X) => partitionFn μ ε β (P - A x)) :=
    hε.measurable_partitionFn.comp (measurable_fst.sub (hA.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem shiftedPartition_bounds (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    Real.exp (-(β * (M * (|P| + M + 1)))) * partitionFn μ ε β P ≤ shiftedPartition μ ε β m A P ∧
      shiftedPartition μ ε β m A P ≤ Real.exp (β * (M * (|P| + M + 1))) * partitionFn μ ε β P := by
  have hint := integrable_box_partition (m := m) hε hβ hA hM P
  constructor
  · have h := integral_mono (integrable_const _) hint fun x => (box_ratio_bounds hε hβ hM P x).1
    simpa [shiftedPartition] using h
  · have h := integral_mono hint (integrable_const _) fun x => (box_ratio_bounds hε hβ hM P x).2
    simpa [shiftedPartition] using h

theorem shiftedPartition_pos (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    0 < shiftedPartition μ ε β m A P :=
  (mul_pos (Real.exp_pos _) (hε.partitionFn_pos P)).trans_le (shiftedPartition_bounds hε hβ hA hM P).1

theorem abs_log_ratio_le (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M) (P : ℝ) :
    |Real.log (shiftedPartition μ ε β m A P) - Real.log (partitionFn μ ε β P)| ≤ β * (M * (|P| + M + 1)) := by
  obtain ⟨h1, h2⟩ := shiftedPartition_bounds (m := m) hε hβ hA hM P
  have hZ := hε.partitionFn_pos P
  have hQ := shiftedPartition_pos (m := m) hε hβ hA hM P
  have h3 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) h1
  have h4 := Real.log_le_log hQ h2
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- The free energy at one `P`: `S_P + β K_P + ln ⟨Z_β(P - A)⟩ ≥ 0`. -/
theorem box_fiber_free_energy (hε : EnergyLaw μ ε β) (hβ : 0 < β) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M) {ρ : ℝ × X × W → ℝ}
    {P : ℝ} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ y, ρ (P, y) ∂m.prod μ = 1)
    (he : Integrable (fun y : X × W => ε y.2 (P - A y.1) * ρ (P, y)) (m.prod μ))
    (hs : Integrable (fun y : X × W => ρ (P, y) * Real.log (ρ (P, y))) (m.prod μ)) :
    0 ≤ entropyAt μ m ρ P + β * kineticAt μ ε m A ρ P + Real.log (shiftedPartition μ ε β m A P) := by
  have hmeas : Measurable fun y : X × W => Real.exp (-β * ε y.2 (P - A y.1)) := by
    have h1 : Measurable fun y : X × W => ε y.2 (P - A y.1) :=
      hε.measurable.comp (measurable_snd.prodMk (measurable_const.sub (hA.comp measurable_fst)))
    exact (h1.const_mul (-β)).exp
  have hint : Integrable (fun y : X × W => Real.exp (-β * ε y.2 (P - A y.1))) (m.prod μ) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => hε.integrable_exp (P - A x), ?_⟩
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact integrable_box_partition hε hβ hA hM P
  exact fiber_free_energy (fun y => h0 (P, y)) h1 he hs hint (integral_prod _ hint) (shiftedPartition_pos hε hβ hA hM P)

/-- What the electrons with canonical momentum `P` can release, for one heating factor `θ ≥ 1`. `U` is any function; the sharp choice is the
mean energy of the reference state. `S0` is the entropy integral at the start. -/
theorem release_at (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) (hε : EnergyLaw μ ε (b / θ)) (hA : Measurable A) (hM : ∀ x, |A x| ≤ M)
    {ρ : ℝ × X × W → ℝ} {P : ℝ} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ y, ρ (P, y) ∂m.prod μ = 1)
    (he : Integrable (fun y : X × W => ε y.2 (P - A y.1) * ρ (P, y)) (m.prod μ))
    (hs : Integrable (fun y : X × W => ρ (P, y) * Real.log (ρ (P, y))) (m.prod μ)) {S0 : ℝ} (hS : entropyAt μ m ρ P ≤ S0) (U lZ : ℝ) :
    -(heatSlack (θ - 1) + θ * (Real.log (partitionFn μ ε (b / θ) P) - lZ - b * (1 - 1 / θ) * U)
        + θ * (Real.log (shiftedPartition μ ε (b / θ) m A P) - Real.log (partitionFn μ ε (b / θ) P)))
      ≤ b * kineticAt μ ε m A ρ P - b * U + (S0 + lZ + b * U) + coldPenalty (S0 + lZ + b * U) := by
  have hθ0 : 0 < θ := by linarith
  have h2 := box_fiber_free_energy hε (div_pos hb hθ0) hA hM h0 h1 he hs
  have h3 := mul_le_mul_of_nonneg_left h2 hθ0.le
  have h4 : θ * (entropyAt μ m ρ P + b / θ * kineticAt μ ε m A ρ P + Real.log (shiftedPartition μ ε (b / θ) m A P))
      = θ * entropyAt μ m ρ P + b * kineticAt μ ε m A ρ P + θ * Real.log (shiftedPartition μ ε (b / θ) m A P) := by
    field_simp
  rw [mul_zero, h4] at h3
  have h5 := mul_sub_heatSlack_le (S0 + lZ + b * U) (sub_nonneg.2 hθ)
  have h6 := mul_le_mul_of_nonneg_left hS hθ0.le
  have h7 : θ * (b * (1 - 1 / θ) * U) = θ * (b * U) - b * U := by
    field_simp
  nlinarith

end Box

end WeibelThreshold
