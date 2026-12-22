-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearBalance.lean - the nonlinear estimate: the rate of the pairing at one time, all linear terms cancelled
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBracket

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L m : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- The part of the pairing that contains the potential and its time derivative. -/
noncomputable def fieldF (V : LinearBack ε b g lam κ t₁) (S L : ℝ) (I : Set ℝ) (Φ : Fields1 n) (t : ℝ) : ℝ :=
  ∫ x, (lam ^ 2 * V.ad t * dt I Φ.A t x + ((κ * lam) ^ 2 - S) * V.a t * Φ.A t x) * Real.cos (κ * x) ∂boxMeasure L

/-- Its rate of change. -/
noncomputable def fieldR (V : LinearBack ε b g lam κ t₁) (S L : ℝ) (I : Set ℝ) (Φ : Fields1 n) (t : ℝ) : ℝ :=
  ∫ x, (lam ^ 2 * (V.add t * dt I Φ.A t x + V.ad t * dt I (dt I Φ.A) t x) + ((κ * lam) ^ 2 - S) * (V.ad t * Φ.A t x + V.a t * dt I Φ.A t x)) * Real.cos (κ * x) ∂boxMeasure L

section

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (hN : Near ε b g L lam I Φ ρ t₁ m) {t : ℝ}

include hS hL hκ hN in
/-- The rate of the field part, by Ampère's law. -/
theorem fieldR_eq (ht : t ∈ Icc 0 t₁) : fieldR V S L I Φ t
    = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * ∫ x, dt I Φ.A t x * Real.cos (κ * x) ∂boxMeasure L
      + V.ad t * (∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * velZ ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z ∂phaseMeasure volume g L
        - S * ∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L) := by
  have hI := hN.sub ht
  have hsol := hN.sol
  have cA : Continuous (Φ.A t) := hsol.smooth_A.cont hI
  have cAt : Continuous (dt I Φ.A t) := hsol.smooth_Ez.cont hI
  have cAtt : Continuous (dt I (dt I Φ.A) t) := hsol.smooth_Ez.continuous_dt hsol.interval hsol.nontrivial hI
  have h1 := ampere_wave hS hL hκ hN ht
  have h2 : ∀ x, (lam ^ 2 * (V.add t * dt I Φ.A t x + V.ad t * dt I (dt I Φ.A) t x) + ((κ * lam) ^ 2 - S) * (V.ad t * Φ.A t x + V.a t * dt I Φ.A t x)) * Real.cos (κ * x)
      = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * (dt I Φ.A t x * Real.cos (κ * x))
        + (V.ad t * lam ^ 2 * (dt I (dt I Φ.A) t x * Real.cos (κ * x)) + V.ad t * ((κ * lam) ^ 2 - S) * (Φ.A t x * Real.cos (κ * x))) := fun x => by ring
  have i1 : Integrable (fun x => (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * (dt I Φ.A t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => V.ad t * lam ^ 2 * (dt I (dt I Φ.A) t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i3 : Integrable (fun x => V.ad t * ((κ * lam) ^ 2 - S) * (Φ.A t x * Real.cos (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i4 : Integrable (fun x => V.ad t * lam ^ 2 * (dt I (dt I Φ.A) t x * Real.cos (κ * x)) + V.ad t * ((κ * lam) ^ 2 - S) * (Φ.A t x * Real.cos (κ * x))) (boxMeasure L) := i2.add i3
  rw [fieldR]
  simp only [h2]
  rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul, integral_const_mul]
  linear_combination V.ad t * h1

include hS hL hN hκ hlam in
/-- **The linear terms cancel.** What remains are tails, and squares of the deviation. -/
theorem lin_rate_le {G : ℝ} (hG : ∀ t ∈ Icc 0 t₁, |V.ad t| ≤ G ∧ |edot V t / κ| ≤ G ∧ ∀ x q, |velZ ε q.2 q.1 * zf V t x q| ≤ G * wt q ∧ |velW ε 0 q.2 q.1 * zf V t x q| ≤ G * wt q)
    (ht : t ∈ Ioo 0 t₁) (hm : 0 < m) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Integrable (pairLin V R Φ I ρ t) (phaseMeasure volume g L) ∧
      |fieldR V S L I Φ t + 1 / b * ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L|
        ≤ 2 * (G * tail ε b g R * m) + G * (tailBound ε b g R θ m + 9 * m ^ 2) + G * tailBound ε b g R θ m := by
  have htc := Ioo_subset_Icc_self ht
  have hI := hN.sub htc
  have hsol := hN.sol
  have hb := hS.b_pos
  have hκ0 := (box_wave hL hκ).1
  obtain ⟨g1, g2, g3⟩ := hG t htc
  have hG0 : 0 ≤ G := (abs_nonneg _).trans g1
  have cAt : Continuous (dt I Φ.A t) := hsol.smooth_Ez.cont hI
  have cE : Continuous (Φ.Ex t) := hsol.smooth_Ex.cont hI
  have cz : Continuous fun z : ℝ × ℝ × Mom (n + 1) => velZ ε z.2.2 z.1 := hS.kin.continuous_velZ_prod.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2))
  have cc : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) := by fun_prop
  have cχ : Continuous fun z : ℝ × ℝ × Mom (n + 1) => cut R (z.1, z.2.2) := (continuous_cut R).comp (by fun_prop)
  have cZ : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => zf V t z.1 z.2 := (cont_zf V).comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (t, z.1, z.2))
  -- the two pairings with the uniform state
  obtain ⟨i1, e1⟩ := cut_pair_le hS hL (F := fun z => velZ ε z.2.2 z.2.1 * zf V t z.1 z.2) ((hS.kin.continuous_velZ_prod.comp continuous_snd).mul cZ) (fun x q => (g3 x q).1) cAt
    (periodic_bounded hL (OneDim.periodic_dt hsol.periodic_A t hI) cAt) hR (mean_abs_le hL cAt hm.le (hN.At_sq t htc))
  obtain ⟨i2, e2⟩ := cut_pair_le hS hL (F := fun z => velW ε 0 z.2.2 z.2.1 * zf V t z.1 z.2) (((hS.kin.continuous_velW_prod 0).comp continuous_snd).mul cZ) (fun x q => (g3 x q).2) cE
    (periodic_bounded hL (hsol.periodic_Ex t hI) cE) hR (mean_abs_le hL cE hm.le (hN.E_sq t htc))
  -- the two moments of the deviation
  have i3 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)) (phaseMeasure volume g L) :=
    int_dev hS hL hN htc (cc.mul (cχ.mul cz)) fun z => by
      rw [abs_mul, abs_mul, abs_of_nonneg (cut_nonneg _ _)]
      refine (mul_le_of_le_one_left (mul_nonneg (cut_nonneg _ _) (abs_nonneg _)) (Real.abs_cos_le_one _)).trans ((mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _)).trans ?_)
      linarith [hS.velZ_le z.2.2 z.1]
  have i4 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)) (phaseMeasure volume g L) :=
    int_dev hS hL hN htc (cc.mul (cχ.mul continuous_const)) fun z => by
      rw [abs_mul, mul_one, abs_of_nonneg (cut_nonneg _ _)]
      exact (mul_le_one₀ (Real.abs_cos_le_one _) (cut_nonneg _ _) (cut_le_one _ _)).trans (by linarith [abs_nonneg z.1])
  have h1 : pairLin V R Φ I ρ t = fun z : ℝ × ℝ × Mom (n + 1) =>
      (-b * (ref ε b z * (cut R (z.1, z.2.2) * (velZ ε z.2.2 z.1 * zf V t z.2.1 (z.1, z.2.2)) * dt I Φ.A t z.2.1))
        + -b * (ref ε b z * (cut R (z.1, z.2.2) * (velW ε 0 z.2.2 z.1 * zf V t z.2.1 (z.1, z.2.2)) * Φ.Ex t z.2.1)))
      + (-(b * V.ad t) * (Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2))
        + -(b * (edot V t / κ)) * (Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2))) := by
    funext z
    simp only [pairLin]
    ring
  have j1 := i1.const_mul (-b)
  have j2 := i2.const_mul (-b)
  have j3 := i3.const_mul (-(b * V.ad t))
  have j4 := i4.const_mul (-(b * (edot V t / κ)))
  have hlin := integral_add' (j1.add j2) (j3.add j4)
  rw [integral_add' j1 j2, integral_add' j3 j4, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hlin
  refine ⟨by rw [h1]; exact (j1.add j2).add (j3.add j4), ?_⟩
  -- the values of the pairings without cutoff
  have v1 : ∫ x, dt I Φ.A t x * ∫ q : ℝ × Mom (n + 1), velZ ε q.2 q.1 * zf V t x q ∂uniformState ε b g ∂boxMeasure L
      = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * ∫ x, dt I Φ.A t x * Real.cos (κ * x) ∂boxMeasure L := by
    simp only [int_vz_zf hS V htc]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have v2 : ∫ x, Φ.Ex t x * ∫ q : ℝ × Mom (n + 1), velW ε 0 q.2 q.1 * zf V t x q ∂uniformState ε b g ∂boxMeasure L
      = lam ^ 2 * edot V t * ∫ x, Φ.Ex t x * Real.sin (κ * x) ∂boxMeasure L := by
    simp only [int_v0_zf hS V hκ0 hlam ht]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  simp only at e1 e2
  rw [v1] at e1
  rw [v2] at e2
  have r1 := restZ_le hS hL hκ hN htc hR hθ hm
  have r2 := restQ_le hS hL hκ hN htc hR hθ
  have hF := fieldR_eq hS V hL hκ hN htc
  have hQ := gauss_wave hS hL hκ hN htc
  rw [restZ] at r1
  rw [restQ, hQ] at r2
  have hlin' : ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L = _ := (congrArg (fun f : ℝ × ℝ × Mom (n + 1) → ℝ => ∫ z, f z ∂phaseMeasure volume g L) h1).trans hlin
  rw [hF, hlin']
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) * (velZ ε z.2.2 z.1 * zf V t z.2.1 (z.1, z.2.2)) * dt I Φ.A t z.2.1) ∂phaseMeasure volume g L = T1 at *
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) * (velW ε 0 z.2.2 z.1 * zf V t z.2.1 (z.1, z.2.2)) * Φ.Ex t z.2.1) ∂phaseMeasure volume g L = T2 at *
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) ∂phaseMeasure volume g L = Dz at *
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) ∂phaseMeasure volume g L = Dq at *
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * velZ ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z ∂phaseMeasure volume g L = J at *
  generalize ∫ x, dt I Φ.A t x * Real.cos (κ * x) ∂boxMeasure L = α' at *
  generalize ∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L = α at *
  generalize ∫ x, Φ.Ex t x * Real.sin (κ * x) ∂boxMeasure L = β at *
  have key : (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * α' + V.ad t * (J - S * α) + 1 / b * (-b * T1 + -b * T2 + (-(b * V.ad t) * Dz + -(b * (edot V t / κ)) * Dq))
      = (-(T1 - (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * α') - (T2 - lam ^ 2 * edot V t * β)) + (V.ad t * (J - Dz - S * α) + edot V t / κ * (-(lam ^ 2 * κ * β) - Dq)) := by
    field_simp
    ring
  rw [key]
  have s1 : |V.ad t * (J - Dz - S * α)| ≤ G * (tailBound ε b g R θ m + 9 * m ^ 2) := by rw [abs_mul]; exact mul_le_mul g1 r1 (abs_nonneg _) hG0
  have s2 : |edot V t / κ * (-(lam ^ 2 * κ * β) - Dq)| ≤ G * tailBound ε b g R θ m := by rw [abs_mul]; exact mul_le_mul g2 r2 (abs_nonneg _) hG0
  have s3 := abs_sub (-(T1 - (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * α')) (T2 - lam ^ 2 * edot V t * β)
  rw [abs_neg] at s3
  have s4 := abs_add_le (V.ad t * (J - Dz - S * α)) (edot V t / κ * (-(lam ^ 2 * κ * β) - Dq))
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### The remainder -/

include hS in
/-- The density of the uniform state is at most `1 / Z(P)`. -/
theorem Setting.ref_le (z : ℝ × ℝ × Mom (n + 1)) : ref ε b z ≤ 1 / partitionFn volume ε b z.1 := by
  have hZ := hS.law.partitionFn_pos z.1
  refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hZ.le
  have := mul_nonneg hS.b_pos.le (hS.law.nonneg z.2.2 z.1)
  linarith

/-- The momentum volume of the box of the cutoff. -/
noncomputable def nearVol (n : ℕ) (g : Measure ℝ) (R : ℝ) : ℝ := ∫ q : ℝ × Mom (n + 1), near R q ∂g.prod volume

theorem integrable_near [IsProbabilityMeasure g] (R : ℝ) : Integrable (near (d := n + 1) R) (g.prod volume) :=
  (integrable_indicator_iff (measurableSet_closedBall.prod measurableSet_closedBall)).2
    (integrableOn_const ((isCompact_closedBall (0 : ℝ) (2 * R)).prod (isCompact_closedBall (0 : Mom (n + 1)) (2 * R))).measure_lt_top.ne)

theorem nearVol_nonneg (R : ℝ) : 0 ≤ nearVol n g R := integral_nonneg fun q => near_nonneg R q

include hL in
theorem near_field [IsProbabilityMeasure g] (R : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => near R (z.1, z.2.2) * f z.2.1) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), near R (z.1, z.2.2) * f z.2.1 ∂phaseMeasure volume g L = nearVol n g R * ∫ x, f x ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have hT := measurePreserving_reorder (m := boxMeasure L) (κ := (volume : Measure (Mom (n + 1)))) (g := g)
  have i1 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => f z.1 * near R z.2) ((boxMeasure L).prod (g.prod volume)) := (integrable_boxMeasure hf).mul_prod (integrable_near R)
  have i2 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => near R (z.1, z.2.2) * f z.2.1) (phaseMeasure volume g L) :=
    (hT.integrable_comp_emb (reorder ℝ (Mom (n + 1))).measurableEmbedding).1 (i1.congr (Eventually.of_forall fun z => mul_comm _ _))
  refine ⟨i2, (integral_reorder i2).trans ?_⟩
  have h1 : ∀ x, ∫ q : ℝ × Mom (n + 1), near R (q.1, q.2) * f x ∂g.prod volume = nearVol n g R * f x := fun x => integral_mul_const _ _
  simp only [h1]
  exact integral_const_mul _ _

include hS hL in
/-- **The remainder is quadratic in the deviation,** after integration over phase space. -/
theorem exists_remainder_integral (hκ0 : 0 < κ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (m : ℝ), m ≤ 1 → Near ε b g L lam I Φ ρ t₁ m → ∀ t ∈ Icc 0 t₁,
      Integrable (pairS k V R Φ I ρ t) (phaseMeasure volume g L) → Integrable (pairLin V R Φ I ρ t) (phaseMeasure volume g L) →
      |∫ z, pairS k V R Φ I ρ t z ∂phaseMeasure volume g L - ∫ z, pairLin V R Φ I ρ t z ∂phaseMeasure volume g L| ≤ C * m ^ 2 := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  obtain ⟨C, hC0, hC⟩ := exists_remainder_bound hS V hκ0 hR
  have cZ : Continuous (partitionFn (volume : Measure (Mom (n + 1))) ε b) := (OptStart.smooth_partitionFn hS.energy hS.b_pos).continuous
  obtain ⟨D, hD⟩ := exists_near_bound (d := n + 1) R (f := fun q => Real.exp 2 / partitionFn volume ε b q.1) (continuous_const.div (cZ.comp continuous_fst) fun q => (hS.law.partitionFn_pos _).ne')
  have hv := nearVol_nonneg (n := n) (g := g) R
  refine ⟨C * (4 * |D| + nearVol n g R * 3), by positivity, fun I Φ ρ m hm1 hN t ht iS iL => ?_⟩
  have hI := hN.sub ht
  have hsol := hN.sol
  have cA : Continuous (Φ.A t) := hsol.smooth_A.cont hI
  have cAx : Continuous (dx Φ.A t) := hsol.smooth_By.cont hI
  have cE : Continuous (Φ.Ex t) := hsol.smooth_Ex.cont hI
  obtain ⟨hdi, hd⟩ := hN.dist t ht
  have cdev : Continuous (dev Φ t) := ((cA.pow 2).add (cAx.pow 2)).add (cE.pow 2)
  obtain ⟨i1, e1⟩ := near_field (n := n) (g := g) hL R cdev
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hN.A_le t ht 0)
  have hdev : ∫ x, dev Φ t x ∂boxMeasure L ≤ 3 * m ^ 2 := by
    have a1 : Integrable (fun x => Φ.A t x ^ 2) (boxMeasure L) := integrable_boxMeasure (cA.pow 2)
    have a2 : Integrable (fun x => dx Φ.A t x ^ 2) (boxMeasure L) := integrable_boxMeasure (cAx.pow 2)
    have a3 : Integrable (fun x => Φ.Ex t x ^ 2) (boxMeasure L) := integrable_boxMeasure (cE.pow 2)
    have a4 : ∫ x, Φ.A t x ^ 2 ∂boxMeasure L ≤ m ^ 2 := by
      have a5 := integral_mono a1 (integrable_const (m ^ 2)) fun x => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hN.A_le t ht x) 2
        rwa [sq_abs] at this
      simpa using a5
    have a6 : ∫ x, dev Φ t x ∂boxMeasure L = ∫ x, Φ.A t x ^ 2 ∂boxMeasure L + ∫ x, dx Φ.A t x ^ 2 ∂boxMeasure L + ∫ x, Φ.Ex t x ^ 2 ∂boxMeasure L := by
      have := integral_add' (a1.add a2) a3
      rw [integral_add' a1 a2] at this
      exact this
    rw [a6]
    linarith [hN.Ax_sq t ht, hN.E_sq t ht]
  rw [← integral_sub iS iL]
  have j := ((hdi.const_mul (4 * |D|)).add i1).const_mul C
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (iS.sub iL).abs j ?_).trans ?_)
  · filter_upwards [hN.top t ht] with z hz
    refine (hC Φ I ρ t ht z ((hN.A_le t ht _).trans hm1)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hq := sqd_nonneg (ρ t z) (ref ε b z)
    simp only [Pi.add_apply]
    rcases near_cases R (z.1, z.2.2) with ⟨hn, hP, hw⟩ | ⟨hn, -⟩
    · rw [hn, one_mul, one_mul]
      refine add_le_add ?_ le_rfl
      have h1 : Real.exp 2 / partitionFn volume ε b z.1 ≤ |D| := ((le_abs_self _).trans (hD (z.1, z.2.2) hP hw)).trans (le_abs_self D)
      have h2 : ref ε b z ≤ Real.exp 2 / partitionFn volume ε b z.1 :=
        (hS.ref_le z).trans (div_le_div_of_nonneg_right (Real.one_le_exp (by norm_num)) (hS.law.partitionFn_pos _).le)
      exact sq_sub_le_sqd (hsol.nonneg t hI z) (hS.ref_pos z).le (hz.trans h1) (h2.trans h1)
    · rw [hn, zero_mul, zero_mul, add_zero]
      positivity
  · rw [integral_const_mul, integral_add' (hdi.const_mul _) i1, integral_const_mul, e1]
    have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * |D|)
    have h2 := mul_le_mul_of_nonneg_left hdev hv
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0
    linarith

end

end WeibelThreshold.OptNL
