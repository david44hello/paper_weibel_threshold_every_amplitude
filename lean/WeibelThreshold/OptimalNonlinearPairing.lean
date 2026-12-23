-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearPairing.lean - the nonlinear estimate: the change of the pairing over the whole time interval
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBalance

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L m : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-! ### Size and measurability of the source -/

/-- The factor of `ρ⁰` in the rate of the shifted uniform state. -/
noncomputable def rateFactor (ε k : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (Φ : Fields1 n) (I : Set ℝ) (t P x : ℝ) (w : Mom (n + 1)) : ℝ :=
  b * velZ ε w P * dt I Φ.A t x + velW ε 0 w (P - Φ.A t x) * (b * velZ ε w P * dx Φ.A t x)
    + gam ε Φ t P x w * (-b * velW ε 0 w P * (1 + b * velZ ε w P * Φ.A t x) + b * (P * (w 0 * k w P)) * Φ.A t x)

theorem pairS_split (V : LinearBack ε b g lam κ t₁) (R t : ℝ) (z : ℝ × ℝ × Mom (n + 1)) : pairS k V R Φ I ρ t z
    = -(ref ε b z * (rateFactor ε k b Φ I t z.1 z.2.1 z.2.2 * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2)))) + ρ t z * testRate V R Φ t z.1 z.2.1 z.2.2
      - ref ε b z * ((1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1) * testRate V R Φ t z.1 z.2.1 z.2.2) := by
  simp only [pairS, shiftedRate, rateFactor, shifted, ref]
  ring

theorem pairU_split (V : LinearBack ε b g lam κ t₁) (R t : ℝ) (z : ℝ × ℝ × Mom (n + 1)) : pairU V R Φ ρ t z
    = ρ t z * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2)) - ref ε b z * ((1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1) * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2))) := by
  simp only [pairU, shifted, ref]
  ring

section Continuity

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc 0 t₁ ⊆ I) (R : ℝ)
include hS hsol hab

theorem cont_shift : ContinuousOn (fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => 1 + b * velZ ε q.2.2.2 q.2.1 * Φ.A q.1 q.2.2.1) (Icc 0 t₁ ×ˢ univ) := by
  have cz : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => velZ ε q.2.2.2 q.2.1 := hS.kin.continuous_velZ_prod.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.2.1, q.2.2.2))
  exact continuousOn_const.add ((continuous_const.mul cz).continuousOn.mul (continuousOn_field hab hsol.smooth_A (n + 1)))

theorem cont_gam : ContinuousOn (fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => gam ε Φ q.1 q.2.1 q.2.2.1 q.2.2.2) (Icc 0 t₁ ×ˢ univ) :=
  ((continuousOn_velocity hab hsol.smooth_A hS.kin.continuous_velZ).mul (continuousOn_field hab hsol.smooth_By (n + 1))).sub (continuousOn_field hab hsol.smooth_Ex (n + 1))

theorem cont_rateFactor : ContinuousOn (fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => rateFactor ε k b Φ I q.1 q.2.1 q.2.2.1 q.2.2.2) (Icc 0 t₁ ×ˢ univ) := by
  have cp : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.2.1, q.2.2.2) := by fun_prop
  have cz : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => velZ ε q.2.2.2 q.2.1 := hS.kin.continuous_velZ_prod.comp cp
  have c0 : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => velW ε 0 q.2.2.2 q.2.1 := (hS.kin.continuous_velW_prod 0).comp cp
  have ck : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => k q.2.2.2 q.2.1 := hS.kin.cont_k.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.2.2.2, q.2.1))
  have cw : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => b * (q.2.1 * (q.2.2.2 0 * k q.2.2.2 q.2.1)) :=
    continuous_const.mul ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => q.2.1).mul ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => q.2.2.2 0).mul ck))
  have cA := continuousOn_field hab hsol.smooth_A (n + 1)
  exact (((continuous_const.mul cz).continuousOn.mul (continuousOn_field hab hsol.smooth_Ez (n + 1))).add
    ((continuousOn_velocity hab hsol.smooth_A (hS.kin.continuous_velW 0)).mul ((continuous_const.mul cz).continuousOn.mul (continuousOn_field hab hsol.smooth_By (n + 1))))).add
    ((cont_gam hS hsol hab).mul (((continuous_const.mul c0).continuousOn.mul (cont_shift hS hsol hab)).add (cw.continuousOn.mul cA)))

omit hS hsol hab in
theorem cont_test : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => cut R (q.2.1, q.2.2.2) * zf V q.1 q.2.2.1 (q.2.1, q.2.2.2) :=
  ((continuous_cut R).comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.2.1, q.2.2.2))).mul
    ((cont_zf V).comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.1, q.2.2.1, (q.2.1, q.2.2.2))))

theorem cont_testRate : ContinuousOn (fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => testRate V R Φ q.1 q.2.1 q.2.2.1 q.2.2.2) (Icc 0 t₁ ×ˢ univ) := by
  have cp : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => (q.1, q.2.2.1, (q.2.1, q.2.2.2)) := by fun_prop
  have cχ : Continuous fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => cut R (q.2.1, q.2.2.2) := (continuous_cut R).comp (by fun_prop)
  exact ((cχ.continuousOn.mul ((cont_zt hS V).comp cp.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩)).add
    ((continuousOn_velocity hab hsol.smooth_A (hS.kin.continuous_velW 0)).mul (cχ.mul ((cont_zx V).comp cp)).continuousOn)).add
    ((cont_gam hS hsol hab).mul ((cont_zw V R 0).comp cp).continuousOn)

end Continuity

/-- A continuous function that is zero for large momenta is bounded over the box. -/
theorem exists_phase_bound {F : ℝ × (ℝ × ℝ × Mom (n + 1)) → ℝ} (hF : ContinuousOn F (Icc 0 t₁ ×ˢ univ)) {R : ℝ}
    (h0 : ∀ t (z : ℝ × ℝ × Mom (n + 1)), 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖ → F (t, z) = 0) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 t₁, ∀ z : ℝ × ℝ × Mom (n + 1), z.2.1 ∈ Icc 0 L → |F (t, z)| ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) t₁ ×ˢ (Metric.closedBall (0 : ℝ) (2 * R) ×ˢ (Icc (0 : ℝ) L ×ˢ Metric.closedBall (0 : Mom (n + 1)) (2 * R)))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.mono (prod_mono_right (subset_univ _)))
  refine ⟨|C|, abs_nonneg C, fun t ht z hz => ?_⟩
  by_cases h : 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖
  · rw [h0 t z h, abs_zero]
    exact abs_nonneg C
  · push Not at h
    exact (hC (t, z) ⟨ht, by simpa using h.1, hz, by simpa using h.2⟩).trans (le_abs_self C)

section Total

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (hN : Near ε b g L lam I Φ ρ t₁ m) (ht₁ : 0 ≤ t₁)
  {R : ℝ} (hR : 0 < R)

theorem testRate_eq_zero (hR : 0 < R) (t : ℝ) {z : ℝ × ℝ × Mom (n + 1)} (h : 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖) : testRate V R Φ t z.1 z.2.1 z.2.2 = 0 := by
  simp only [testRate, zw, cut_eq_zero (q := (z.1, z.2.2)) hR h, cutD_eq_zero (q := (z.1, z.2.2)) hR 0 h]
  ring

include hS hN hR in
/-- The source and the pairing are at most a multiple of `ρ + ρ⁰`, for a given solution. -/
theorem exists_source_bound (L' : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 t₁, ∀ z : ℝ × ℝ × Mom (n + 1), z.2.1 ∈ Icc 0 L' →
    |pairS k V R Φ I ρ t z| ≤ C * (ρ t z + ref ε b z) ∧ |pairU V R Φ ρ t z| ≤ C * (ρ t z + ref ε b z) := by
  have hsol := hN.sol
  have hab := hN.sub
  have z1 : ∀ (t : ℝ) (z : ℝ × ℝ × Mom (n + 1)), 2 * R < |z.1| ∨ 2 * R < ‖z.2.2‖ → cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2) = 0 := fun t z hz => by
    rw [cut_eq_zero (q := (z.1, z.2.2)) hR hz, zero_mul]
  obtain ⟨C1, p1, h1⟩ := exists_phase_bound ((cont_rateFactor hS hsol hab).mul (cont_test V R).continuousOn) (fun t z hz => by simp only [Pi.mul_apply]; rw [z1 t z hz, mul_zero]) L'
  obtain ⟨C2, p2, h2⟩ := exists_phase_bound (cont_testRate hS V hsol hab R) (fun t z hz => testRate_eq_zero V hR t hz) L'
  obtain ⟨C3, p3, h3⟩ := exists_phase_bound ((cont_shift hS hsol hab).mul (cont_testRate hS V hsol hab R)) (fun t z hz => by simp only [Pi.mul_apply]; rw [testRate_eq_zero V hR t hz, mul_zero]) L'
  obtain ⟨C4, p4, h4⟩ := exists_phase_bound (t₁ := t₁) (cont_test V R).continuousOn (fun t z hz => z1 t z hz) L'
  obtain ⟨C5, p5, h5⟩ := exists_phase_bound ((cont_shift hS hsol hab).mul (cont_test V R).continuousOn) (fun t z hz => by simp only [Pi.mul_apply]; rw [z1 t z hz, mul_zero]) L'
  refine ⟨C1 + C2 + C3 + C4 + C5, by positivity, fun t ht z hz => ?_⟩
  have hρ := hsol.nonneg t (hab ht) z
  have hr := (hS.ref_pos z).le
  have a1 := h1 t ht z hz
  have a2 := h2 t ht z hz
  have a3 := h3 t ht z hz
  have a4 := h4 t ht z hz
  have a5 := h5 t ht z hz
  simp only [Pi.mul_apply] at a1 a2 a3 a4 a5
  constructor
  · rw [pairS_split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _)) le_rfl).trans ?_)
    rw [abs_neg, abs_mul (ref ε b z), abs_mul (ρ t z), abs_mul (ref ε b z), abs_of_nonneg hρ, abs_of_nonneg hr]
    have b1 := mul_le_mul_of_nonneg_left a1 hr
    have b2 := mul_le_mul_of_nonneg_left a2 hρ
    have b3 := mul_le_mul_of_nonneg_left a3 hr
    nlinarith [mul_nonneg p1 hρ, mul_nonneg p2 hr, mul_nonneg p3 hρ, mul_nonneg p4 hρ, mul_nonneg p4 hr, mul_nonneg p5 hρ, mul_nonneg p5 hr]
  · rw [pairU_split]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (ρ t z), abs_mul (ref ε b z), abs_of_nonneg hρ, abs_of_nonneg hr]
    have b1 := mul_le_mul_of_nonneg_left a4 hρ
    have b2 := mul_le_mul_of_nonneg_left a5 hr
    nlinarith [mul_nonneg p1 hρ, mul_nonneg p1 hr, mul_nonneg p2 hρ, mul_nonneg p2 hr, mul_nonneg p3 hρ, mul_nonneg p3 hr, mul_nonneg p4 hr, mul_nonneg p5 hρ]

theorem ae_box_phase [SFinite g] : ∀ᵐ z ∂phaseMeasure (volume : Measure (Mom (n + 1))) g L, z.2.1 ∈ Icc 0 L := by
  have h1 : ∀ᵐ x ∂boxMeasure L, x ∈ Icc 0 L := by
    rw [← boxMeasure_restrict_Icc L]
    exact ae_restrict_mem measurableSet_Icc
  have : SFinite (boxMeasure L) := by unfold boxMeasure; infer_instance
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h1)

include hS hL hN hR in
/-- The source is integrable over time and phase space. -/
theorem integrable_source : Integrable (Function.uncurry (pairS k V R Φ I ρ)) ((volume.restrict (Icc 0 t₁)).prod (phaseMeasure volume g L)) := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have hsf : SFinite (phaseMeasure (volume : Measure (Mom (n + 1))) g L) := by unfold phaseMeasure; infer_instance
  have hsol := hN.sol
  have hab := hN.sub
  obtain ⟨C, hC0, hC⟩ := exists_source_bound hS V hN hR L
  have hfst : ∀ᵐ q ∂(volume.restrict (Icc 0 t₁)).prod (phaseMeasure (volume : Measure (Mom (n + 1))) g L), q.1 ∈ Icc 0 t₁ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hsnd : ∀ᵐ q ∂(volume.restrict (Icc 0 t₁)).prod (phaseMeasure (volume : Measure (Mom (n + 1))) g L), q.2.2.1 ∈ Icc 0 L :=
    Measure.quasiMeasurePreserving_snd.ae ae_box_phase
  -- the two densities
  have iρ : Integrable (Function.uncurry ρ) ((volume.restrict (Icc 0 t₁)).prod (phaseMeasure volume g L)) := by
    rw [integrable_prod_iff hsol.measurable.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => (hN.dens ht).integrable hS hL), ?_⟩
    refine Integrable.of_bound (C := 1) hsol.measurable.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
    have h1 := hN.dens ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry, Real.norm_of_nonneg (h1.nonneg _)]
    exact (density_mass hL h1.meas h1.nonneg h1.mass).2.le
  have ir : Integrable (fun q : ℝ × (ℝ × ℝ × Mom (n + 1)) => ref ε b q.2) ((volume.restrict (Icc 0 t₁)).prod (phaseMeasure volume g L)) :=
    ((hS.dens_ref hL).integrable hS hL).comp_snd _
  have mm : ∀ {F : ℝ × (ℝ × ℝ × Mom (n + 1)) → ℝ}, ContinuousOn F (Icc 0 t₁ ×ˢ univ) → AEStronglyMeasurable F ((volume.restrict (Icc 0 t₁)).prod (phaseMeasure volume g L)) :=
    fun hF => aestronglyMeasurable_of_continuousOn measurableSet_Icc hF
  have hmeas : AEStronglyMeasurable (Function.uncurry (pairS k V R Φ I ρ)) ((volume.restrict (Icc 0 t₁)).prod (phaseMeasure volume g L)) := by
    refine AEStronglyMeasurable.congr (((ir.1.mul (mm ((cont_rateFactor hS hsol hab).mul (cont_test V R).continuousOn))).neg.add (iρ.1.mul (mm (cont_testRate hS V hsol hab R)))).sub
      (ir.1.mul (mm ((cont_shift hS hsol hab).mul (cont_testRate hS V hsol hab R))))) (Eventually.of_forall fun q => ?_)
    exact (pairS_split V R q.1 q.2).symm
  refine ((iρ.add ir).const_mul C).mono' hmeas ?_
  filter_upwards [hfst, hsnd] with q h1 h2
  exact (hC q.1 h1 q.2 h2).1

include hS hL hN hR in
theorem integrable_pairU {t : ℝ} (ht : t ∈ Icc 0 t₁) : Integrable (pairU V R Φ ρ t) (phaseMeasure volume g L) := by
  have := hS.prob
  have hsol := hN.sol
  have hab := hN.sub
  obtain ⟨C, hC0, hC⟩ := exists_source_bound hS V hN hR L
  have h1 := hN.dens ht
  have cs : ∀ {F : ℝ × (ℝ × ℝ × Mom (n + 1)) → ℝ}, ContinuousOn F (Icc 0 t₁ ×ˢ univ) → Continuous fun z => F (t, z) := fun hF =>
    hF.comp_continuous (f := fun z : ℝ × ℝ × Mom (n + 1) => (t, z)) (by fun_prop) fun z => ⟨ht, mem_univ _⟩
  have c1 := cs (cont_test V R).continuousOn
  have c2 := cs ((cont_shift hS hsol hab).mul (cont_test V R).continuousOn)
  refine (((h1.integrable hS hL).add ((hS.dens_ref hL).integrable hS hL)).const_mul C).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have h2 : pairU V R Φ ρ t = fun z => ρ t z * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2)) - ref ε b z * ((1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1) * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2))) :=
      funext (pairU_split V R t)
    rw [h2]
    exact (h1.meas.mul c1.measurable).sub (hS.measurable_ref.mul c2.measurable)
  · filter_upwards [ae_box_phase] with z hz using (hC t ht z hz).2

include hS hL hκ hlam hN ht₁ hR in
/-- **The change of the kinetic part of the pairing** is the time integral of the source over phase space. -/
theorem pairU_change : ∫ z, pairU V R Φ ρ t₁ z ∂phaseMeasure volume g L - ∫ z, pairU V R Φ ρ 0 z ∂phaseMeasure volume g L
    = ∫ t in (0 : ℝ)..t₁, ∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have hF := integrable_source hS V hL hN hR
  have i1 := integrable_pairU hS V hL hN hR (right_mem_Icc.2 ht₁)
  have i0 := integrable_pairU hS V hL hN hR (left_mem_Icc.2 ht₁)
  have h1 : ∫ z, pairU V R Φ ρ t₁ z ∂phaseMeasure volume g L - ∫ z, pairU V R Φ ρ 0 z ∂phaseMeasure volume g L
      = ∫ P, (∫ t in Icc 0 t₁, ∫ y, pairS k V R Φ I ρ t (P, y) ∂(boxMeasure L).prod volume) ∂g := by
    unfold phaseMeasure at i1 i0 ⊢
    rw [integral_prod _ i1, integral_prod _ i0, ← integral_sub i1.integral_prod_left i0.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [OneDim.ae_regularAt hN.sol] with P hP
    rw [pair_fibre hS V hL hκ hlam hN.sol hN.sub hP hN.no_Et hN.no_Bt ht₁ hR, intervalIntegral.integral_of_le ht₁, integral_Icc_eq_integral_Ioc]
  rw [h1, intervalIntegral.integral_of_le ht₁, ← integral_Icc_eq_integral_Ioc]
  -- the order of the integrals over `P` and over time
  unfold phaseMeasure at hF ⊢
  have h2 : Integrable (fun q : (ℝ × ℝ) × (ℝ × Mom (n + 1)) => pairS k V R Φ I ρ q.1.1 (q.1.2, q.2)) (((volume.restrict (Icc 0 t₁)).prod g).prod ((boxMeasure L).prod volume)) :=
    ((measurePreserving_prodAssoc (volume.restrict (Icc 0 t₁)) g ((boxMeasure L).prod volume)).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hF
  have h3 : Integrable (Function.uncurry fun (t P : ℝ) => ∫ y, pairS k V R Φ I ρ t (P, y) ∂(boxMeasure L).prod volume) ((volume.restrict (Icc 0 t₁)).prod g) := h2.integral_prod_left
  rw [← integral_integral_swap h3]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae] with t ht
  exact (integral_prod _ ht).symm

end Total

end WeibelThreshold.OptNL
