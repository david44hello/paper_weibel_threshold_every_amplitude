-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearTails.lean - the nonlinear estimate: tails of a density that is close to the uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearDistance
public import WeibelThreshold.OptimalNonlinearCutoff

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S L : ℝ} {g : Measure ℝ}

/-- A density on phase space with mass one at almost every canonical momentum. -/
structure Dens (g : Measure ℝ) (L : ℝ) (r : ℝ × ℝ × Mom (n + 1) → ℝ) : Prop where
  meas : Measurable r
  nonneg : ∀ z, 0 ≤ r z
  mass : ∀ᵐ P ∂g, ∫ y, r (P, y) ∂(boxMeasure L).prod volume = 1

theorem Setting.dens_ref (hS : Setting n ε h k b g S) (hL : 0 < L) : Dens g L (ref ε b : ℝ × ℝ × Mom (n + 1) → ℝ) :=
  ⟨hS.measurable_ref, fun z => (hS.ref_pos z).le, Eventually.of_forall (hS.ref_mass hL)⟩

section

variable (hS : Setting n ε h k b g S) (hL : 0 < L) {r : ℝ × ℝ × Mom (n + 1) → ℝ} (hr : Dens g L r)
include hS hL

include hr in
theorem Dens.integral_one_add_sq : Integrable (fun z => (1 + z.1 ^ 2) * r z) (phaseMeasure volume g L) := by
  have := hS.prob
  exact (density_moments hL hr.meas hr.nonneg hr.mass (φ := fun P => 1 + P ^ 2) (by fun_prop) ((integrable_const _).add hS.integrable_sq)).1

include hr in
/-- Integrability of a function of at most quadratic growth in `P`. -/
theorem Dens.int {φ : ℝ × ℝ × Mom (n + 1) → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C * (1 + z.1 ^ 2)) : Integrable (fun z => φ z * r z) (phaseMeasure volume g L) := by
  refine ((hr.integral_one_add_sq hS hL).const_mul C).mono' (hφ.mul hr.meas).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hr.nonneg z), Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC z) (hr.nonneg z)

include hr in
theorem Dens.integrable : Integrable r (phaseMeasure volume g L) := by
  have := hS.prob
  exact (density_mass hL hr.meas hr.nonneg hr.mass).1

/-- The tail of the uniform state, as an integral over phase space. -/
theorem tail_ref (R : ℝ) : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) * (1 + z.1 ^ 2) * ref ε b z) (phaseMeasure volume g L) ∧
    ∫ z : ℝ × ℝ × Mom (n + 1), far R (z.1, z.2.2) * (1 + z.1 ^ 2) * ref ε b z ∂phaseMeasure volume g L ≤ tail ε b g R := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have hmf : Measurable fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) := (measurable_far R).comp (by fun_prop)
  have i1 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) * (1 + z.1 ^ 2) * ref ε b z) (phaseMeasure volume g L) :=
    (hS.dens_ref hL).int hS hL (hmf.mul (by fun_prop)) (C := 1) fun z => by
      rw [abs_mul, abs_of_nonneg (far_nonneg _ _), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (far_le_one _ _) (by positivity)
  obtain ⟨i2, e2⟩ := hS.phase_integral hL (f := fun z => far R z.2 * wt z.2) ((integrable_far_wt hS.weight R).comp_snd (boxMeasure L))
  refine ⟨i1, ?_⟩
  have e3 : ∫ z : ℝ × (ℝ × Mom (n + 1)), far R z.2 * wt z.2 ∂(boxMeasure L).prod (uniformState ε b g) = tail ε b g R := by
    rw [integral_fun_snd (μ := boxMeasure L) (ν := uniformState ε b g) (f := fun q => far R q * wt q)]
    simp [tail]
  rw [← e3, ← e2]
  refine integral_mono i1 i2 fun z => ?_
  have h1 : 1 + z.1 ^ 2 ≤ wt (z.1, z.2.2) := by
    have hP := abs_nonneg z.1
    have hw : 1 ≤ (1 + ‖z.2.2‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg z.2.2])
    unfold wt
    simp only
    nlinarith [sq_abs z.1, sq_nonneg (1 + |z.1|)]
  have h2 := mul_le_mul_of_nonneg_left h1 (far_nonneg R (z.1, z.2.2))
  have h3 := mul_le_mul_of_nonneg_right h2 (hS.ref_pos z).le
  simp only
  linarith

include hr in
/-- **Tails.** The tail of a density close to the uniform state is small: large `|P|` by the common distribution of `P`, large `|w|` by the distance. -/
theorem Dens.tail_le (R : ℝ) (hi : Integrable (fun z => sqd (r z) (ref ε b z)) (phaseMeasure volume g L)) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) * (1 + z.1 ^ 2) * r z) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), far R (z.1, z.2.2) * (1 + z.1 ^ 2) * r z ∂phaseMeasure volume g L
        ≤ 3 * tail ε b g R + 2 * (1 + R ^ 2) * ∫ z, sqd (r z) (ref ε b z) ∂phaseMeasure volume g L := by
  have := hS.prob
  obtain ⟨i1, e1⟩ := tail_ref hS hL R
  have hmf : Measurable fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) := (measurable_far R).comp (by fun_prop)
  have i0 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) * (1 + z.1 ^ 2) * r z) (phaseMeasure volume g L) :=
    hr.int hS hL (hmf.mul (by fun_prop)) (C := 1) fun z => by
      rw [abs_mul, abs_of_nonneg (far_nonneg _ _), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (far_le_one _ _) (by positivity)
  -- large `|P|`
  set φ : ℝ → ℝ := fun P => ({P : ℝ | R < |P|}).indicator (fun P => 1 + P ^ 2) P with hφ
  have hs : MeasurableSet {P : ℝ | R < |P|} := measurableSet_lt measurable_const (by fun_prop)
  have hφm : Measurable φ := (by fun_prop : Measurable fun P : ℝ => 1 + P ^ 2).indicator hs
  have hφi : Integrable φ g := ((integrable_const _).add hS.integrable_sq).indicator hs
  have hφ0 : ∀ P, 0 ≤ φ P := fun P => indicator_nonneg (fun P _ => by positivity) P
  obtain ⟨i2, e2⟩ := density_moments hL hr.meas hr.nonneg hr.mass hφm hφi
  obtain ⟨i3, e3⟩ := density_moments hL (hS.dens_ref hL).meas (hS.dens_ref hL).nonneg (hS.dens_ref hL).mass hφm hφi
  have h1 : ∫ P, φ P ∂g ≤ tail ε b g R := by
    rw [← e3]
    refine (integral_mono i3 i1 fun z => mul_le_mul_of_nonneg_right ?_ (hS.ref_pos z).le).trans e1
    by_cases hP : R < |z.1|
    · rw [far_eq_one (q := (z.1, z.2.2)) (Or.inl hP), one_mul, hφ]
      simp only
      rw [indicator_of_mem (s := {P : ℝ | R < |P|}) hP]
    · rw [hφ]
      simp only
      rw [indicator_of_notMem (s := {P : ℝ | R < |P|}) hP]
      exact mul_nonneg (far_nonneg _ _) (by positivity)
  refine ⟨i0, ?_⟩
  have j := (i2.add (i1.const_mul 2)).add (hi.const_mul (2 * (1 + R ^ 2)))
  refine (integral_mono i0 j fun z => ?_).trans ?_
  · simp only [Pi.add_apply]
    have h0 := hr.nonneg z
    have hr0 := (hS.ref_pos z).le
    have hq := sqd_nonneg (r z) (ref ε b z)
    have hf0 := far_nonneg R (z.1, z.2.2)
    have hf1 := far_le_one R (z.1, z.2.2)
    by_cases hP : R < |z.1|
    · have h2 : φ z.1 = 1 + z.1 ^ 2 := indicator_of_mem (s := {P : ℝ | R < |P|}) hP _
      rw [far_eq_one (q := (z.1, z.2.2)) (Or.inl hP), h2]
      have h3 : 0 ≤ 2 * (1 * (1 + z.1 ^ 2) * ref ε b z) := by positivity
      have h4 : 0 ≤ 2 * (1 + R ^ 2) * sqd (r z) (ref ε b z) := by positivity
      linarith
    · have h3 := le_two_mul_add_sqd h0 hr0
      have h4 : 1 + z.1 ^ 2 ≤ 1 + R ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg z.1) (not_lt.1 hP) 2
        rw [sq_abs] at this
        linarith
      have h5 : far R (z.1, z.2.2) * (1 + z.1 ^ 2) * r z ≤ far R (z.1, z.2.2) * (1 + z.1 ^ 2) * (2 * ref ε b z + 2 * sqd (r z) (ref ε b z)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hf0 (by positivity))
      have h6 : far R (z.1, z.2.2) * (1 + z.1 ^ 2) * sqd (r z) (ref ε b z) ≤ (1 + R ^ 2) * sqd (r z) (ref ε b z) := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        calc _ ≤ 1 * (1 + z.1 ^ 2) := mul_le_mul_of_nonneg_right hf1 (by positivity)
          _ ≤ _ := by linarith
      have h7 := mul_nonneg (hφ0 z.1) h0
      linarith
  · rw [integral_add' (i2.add (i1.const_mul 2)) (hi.const_mul _), integral_add' i2 (i1.const_mul 2), integral_const_mul, integral_const_mul, e2]
    linarith

include hr in
/-- The deviation in the tail, with a velocity as a factor. -/
theorem Dens.dev_tail_le (R : ℝ) (hi : Integrable (fun z => sqd (r z) (ref ε b z)) (phaseMeasure volume g L)) {v : ℝ × ℝ × Mom (n + 1) → ℝ} (hv : Measurable v)
    (hv2 : ∀ z, v z ^ 2 ≤ 1 + z.1 ^ 2) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun z => far R (z.1, z.2.2) * |v z| * |r z - ref ε b z|) (phaseMeasure volume g L) ∧
      ∫ z, far R (z.1, z.2.2) * |v z| * |r z - ref ε b z| ∂phaseMeasure volume g L
        ≤ θ / 2 * ∫ z, sqd (r z) (ref ε b z) ∂phaseMeasure volume g L + (4 * tail ε b g R + 2 * (1 + R ^ 2) * ∫ z, sqd (r z) (ref ε b z) ∂phaseMeasure volume g L) / θ := by
  obtain ⟨i1, e1⟩ := tail_ref hS hL R
  obtain ⟨i2, e2⟩ := hr.tail_le hS hL R hi
  have hmf : Measurable fun z : ℝ × ℝ × Mom (n + 1) => far R (z.1, z.2.2) := (measurable_far R).comp (by fun_prop)
  have j := (hi.const_mul (θ / 2)).add ((i2.add i1).div_const θ)
  have hpt : ∀ z, far R (z.1, z.2.2) * |v z| * |r z - ref ε b z|
      ≤ θ / 2 * sqd (r z) (ref ε b z) + (far R (z.1, z.2.2) * (1 + z.1 ^ 2) * r z + far R (z.1, z.2.2) * (1 + z.1 ^ 2) * ref ε b z) / θ := fun z => by
    have hf0 := far_nonneg R (z.1, z.2.2)
    have hf1 := far_le_one R (z.1, z.2.2)
    have h0 := hr.nonneg z
    have hr0 := (hS.ref_pos z).le
    have h1 := abs_sub_le_sqd h0 hr0 hθ (far R (z.1, z.2.2) * v z)
    rw [abs_mul, abs_of_nonneg hf0] at h1
    refine h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hθ.le))
    have h2 : (far R (z.1, z.2.2) * v z) ^ 2 ≤ far R (z.1, z.2.2) * (1 + z.1 ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul (by nlinarith) (hv2 z) (sq_nonneg _) hf0
    have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg h0 hr0)
    linarith
  have i0 : Integrable (fun z => far R (z.1, z.2.2) * |v z| * |r z - ref ε b z|) (phaseMeasure volume g L) :=
    j.mono' ((hmf.mul hv.abs).mul (hr.meas.sub hS.measurable_ref).abs).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (far_nonneg _ _) (abs_nonneg _)) (abs_nonneg _))]
      exact hpt z)
  refine ⟨i0, (integral_mono i0 j hpt).trans ?_⟩
  rw [integral_add' (hi.const_mul _) ((i2.add i1).div_const θ), integral_const_mul, integral_div, integral_add' i2 i1]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hθ.le)

include hr in
/-- The deviation in the mean. -/
theorem Dens.dev_le (hi : Integrable (fun z => sqd (r z) (ref ε b z)) (phaseMeasure volume g L)) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun z => |r z - ref ε b z|) (phaseMeasure volume g L) ∧
      ∫ z, |r z - ref ε b z| ∂phaseMeasure volume g L ≤ θ / 2 * ∫ z, sqd (r z) (ref ε b z) ∂phaseMeasure volume g L + 2 / θ := by
  have := hS.prob
  obtain ⟨i1, e1⟩ := density_mass hL hr.meas hr.nonneg hr.mass
  obtain ⟨i2, e2⟩ := density_mass hL (hS.dens_ref hL).meas (hS.dens_ref hL).nonneg (hS.dens_ref hL).mass
  have i0 : Integrable (fun z => |r z - ref ε b z|) (phaseMeasure volume g L) := (i1.sub i2).abs
  have j := (hi.const_mul (θ / 2)).add ((i1.add i2).div_const θ)
  refine ⟨i0, (integral_mono i0 j fun z => ?_).trans_eq ?_⟩
  · have h1 := abs_sub_le_sqd (hr.nonneg z) (hS.ref_pos z).le hθ 1
    simpa using h1
  · rw [integral_add' (hi.const_mul _) ((i1.add i2).div_const θ), integral_const_mul, integral_div, integral_add' i1 i2, e1, e2]
    norm_num

/-- **Pairing with the cutoff.** The cutoff changes the pairing of a field with a moment of the uniform state by a tail. -/
theorem cut_pair_le {F : ℝ × (ℝ × Mom (n + 1)) → ℝ} (cF : Continuous F) {C : ℝ} (hC : ∀ x q, |F (x, q)| ≤ C * wt q) {B : ℝ → ℝ} (cB : Continuous B)
    (hB : ∃ M, ∀ x, |B x| ≤ M) {R N : ℝ} (hR : 0 < R) (hN : ∫ x, |B x| ∂boxMeasure L ≤ N) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * (cut R (z.1, z.2.2) * F (z.2.1, (z.1, z.2.2)) * B z.2.1)) (phaseMeasure volume g L) ∧
      |∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) * F (z.2.1, (z.1, z.2.2)) * B z.2.1) ∂phaseMeasure volume g L
        - ∫ x, B x * ∫ q, F (x, q) ∂uniformState ε b g ∂boxMeasure L| ≤ C * tail ε b g R * N := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  obtain ⟨M, hM⟩ := hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 0 (0, 0))
    exact nonneg_of_mul_nonneg_left h1 (zero_lt_one.trans_le (one_le_wt _))
  have c1 : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => cut R z.2 * F z * B z.1 := (((continuous_cut R).comp continuous_snd).mul cF).mul (cB.comp continuous_fst)
  have i1 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => cut R z.2 * F z * B z.1) ((boxMeasure L).prod (uniformState ε b g)) := by
    refine ((hS.weight.const_mul (C * M)).comp_snd (boxMeasure L)).mono' c1.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cut_nonneg _ _)]
    have h1 := hC z.1 z.2
    have h2 := zero_le_one.trans (one_le_wt z.2)
    calc _ ≤ 1 * (C * wt z.2) * M := mul_le_mul (mul_le_mul (cut_le_one _ _) h1 (abs_nonneg _) zero_le_one) (hM _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨i2, e2⟩ := hS.phase_integral hL i1
  refine ⟨i2, ?_⟩
  rw [e2, integral_prod _ i1]
  have cJ : ∀ {f : ℝ × (ℝ × Mom (n + 1)) → ℝ}, Continuous f → (∀ x q, |f (x, q)| ≤ C * wt q) → Continuous fun x => ∫ q, f (x, q) ∂uniformState ε b g := fun cf hf =>
    continuous_of_dominated (fun x => (cf.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (x, q))).aestronglyMeasurable)
      (fun x => Eventually.of_forall (hf x)) (hS.weight.const_mul C) (Eventually.of_forall fun q => cf.comp (by fun_prop : Continuous fun x : ℝ => (x, q)))
  have c2 : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => cut R z.2 * F z := ((continuous_cut R).comp continuous_snd).mul cF
  have hcF : ∀ x q, |cut R q * F (x, q)| ≤ C * wt q := fun x q => by
    rw [abs_mul, abs_of_nonneg (cut_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _)).trans (hC x q)
  have h1 := cJ cF hC
  have h2 := cJ c2 hcF
  have h3 : ∀ x, ∫ q, cut R q * F (x, q) * B x ∂uniformState ε b g = B x * ∫ q, cut R q * F (x, q) ∂uniformState ε b g := fun x => by rw [integral_mul_const, mul_comm]
  simp only [h3]
  have g1 : Integrable (fun x => B x * ∫ q, F (x, q) ∂uniformState ε b g) (boxMeasure L) := integrable_boxMeasure (cB.mul h1)
  have g2 : Integrable (fun x => B x * ∫ q, cut R q * F (x, q) ∂uniformState ε b g) (boxMeasure L) := integrable_boxMeasure (cB.mul h2)
  rw [← integral_sub g2 g1]
  have h4 : ∀ x, |B x * ∫ q, cut R q * F (x, q) ∂uniformState ε b g - B x * ∫ q, F (x, q) ∂uniformState ε b g| ≤ C * tail ε b g R * |B x| := fun x => by
    have h5 := abs_integral_cut_sub_le hS.weight hR (f := fun q => F (x, q)) (cF.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (x, q))).aestronglyMeasurable (hC x)
    rw [← mul_sub, abs_mul, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  refine abs_integral_le_integral_abs.trans ((integral_mono (g2.sub g1).abs ((integrable_boxMeasure cB.abs).const_mul _) h4).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hN (mul_nonneg hC0 (tail_nonneg R))

end

end WeibelThreshold.OptNL
