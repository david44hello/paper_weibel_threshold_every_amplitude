-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearBudget.lean - the nonlinear estimate: budget of the start, and its pairing with the linear solution
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearSeed
public import WeibelThreshold.OptimalNonlinearBalance

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}

/-- The value of the quadratic form of the linear solution at time zero, without the potential. -/
noncomputable def formZero (V : LinearBack ε b g lam κ t₁) (L : ℝ) : ℝ := lam ^ 2 * (V.ad 0 ^ 2 + V.e 0 ^ 2) / 2 + 1 / b * sqY V L 0

section

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (ht₁ : 0 ≤ t₁) {R : ℝ} (hR : 0 < R)

include hS hL hR in
/-- The square of the cutoff changes an integral against the uniform state by at most two tails. -/
theorem cut_sq_le {F : ℝ × (ℝ × Mom (n + 1)) → ℝ} (cF : Continuous F) {C : ℝ} (hC : ∀ x q, |F (x, q)| ≤ C * wt q) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * (cut R (z.1, z.2.2) ^ 2 * F (z.2.1, (z.1, z.2.2)))) (phaseMeasure volume g L) ∧
      |∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) ^ 2 * F (z.2.1, (z.1, z.2.2))) ∂phaseMeasure volume g L - ∫ z, F z ∂(boxMeasure L).prod (uniformState ε b g)|
        ≤ 2 * C * tail ε b g R := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have i1 := hS.dom2 hL cF hC
  have c2 : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => cut R z.2 ^ 2 * F z := (((continuous_cut R).comp continuous_snd).pow 2).mul cF
  have i2 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => cut R z.2 ^ 2 * F z) ((boxMeasure L).prod (uniformState ε b g)) := hS.dom2 hL c2 fun x q => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (cut_nonneg _ _) (cut_le_one _ _))).trans (hC x q)
  obtain ⟨i3, e3⟩ := hS.phase_integral hL i2
  refine ⟨i3, ?_⟩
  rw [e3, ← integral_sub i2 i1]
  have i4 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => 2 * C * (far R z.2 * wt z.2)) ((boxMeasure L).prod (uniformState ε b g)) :=
    ((integrable_far_wt hS.weight R).comp_snd (boxMeasure L)).const_mul _
  have e4 : ∫ z : ℝ × (ℝ × Mom (n + 1)), 2 * C * (far R z.2 * wt z.2) ∂(boxMeasure L).prod (uniformState ε b g) = 2 * C * tail ε b g R := by
    rw [integral_const_mul, integral_fun_snd (μ := boxMeasure L) (ν := uniformState ε b g) (f := fun q => far R q * wt q)]
    simp [tail]
  rw [← e4]
  refine abs_integral_le_integral_abs.trans (integral_mono (i2.sub i1).abs i4 fun z => ?_)
  have h0 := cut_nonneg R z.2
  have h1 := cut_le_one R z.2
  have h2 := one_sub_cut_le hR z.2
  have h3 : cut R z.2 ^ 2 * F z - F z = -((1 - cut R z.2) * (1 + cut R z.2)) * F z := by ring
  simp only
  rw [h3, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  have h4 : (1 - cut R z.2) * (1 + cut R z.2) ≤ far R z.2 * 2 := mul_le_mul h2 (by linarith) (by linarith) (far_nonneg _ _)
  have h5 := mul_le_mul h4 (hC z.1 z.2) (abs_nonneg _) (mul_nonneg (far_nonneg _ _) (by norm_num))
  linarith

/-! ### The electrostatic field of the start -/

include hS in
theorem unif_integral {φ : ℝ × Mom (n + 1) → ℝ} (hi : Integrable φ (uniformState ε b g)) :
    Integrable (fun q : ℝ × Mom (n + 1) => gibbsAt volume ε b q.1 q.2 * φ q) (g.prod volume) ∧ ∫ q : ℝ × Mom (n + 1), gibbsAt volume ε b q.1 q.2 * φ q ∂g.prod volume = ∫ q, φ q ∂uniformState ε b g := by
  have := hS.prob
  have h1 := (integrable_uniformState_iff hS.law).1 hi
  exact ⟨h1, (integral_prod _ h1).trans (integral_uniformState hS.law hi).symm⟩

variable {K c : ℝ} (hK : ∀ z, |dirY V R z| ≤ K) (hc : 0 ≤ c) (hcK : c * K ≤ 1 / 2)

include hS hL hκ hR ht₁ hK hc hcK in
/-- The charge density of the start. -/
theorem start_charge (x : ℝ) : |1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) x - c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * x))|
    ≤ c * (con V * tail ε b g R) + 4 * (c * K) ^ 2 := by
  have := hS.prob
  have := hS.facts.prob
  have ht0 := left_mem_Icc.2 ht₁
  have hp := pert_dir hS V hL hκ hR hK hc
  have cu : Continuous fun q : ℝ × Mom (n + 1) => dirY V R (q.1, x, q.2) := (contDiff_dirY V R).continuous.comp (by fun_prop)
  have iu : Integrable (fun q : ℝ × Mom (n + 1) => dirY V R (q.1, x, q.2)) (uniformState ε b g) := Integrable.of_bound cu.aestronglyMeasurable K (Eventually.of_forall fun q => hK _)
  obtain ⟨i1, e1⟩ := unif_integral hS (integrable_const (1 : ℝ))
  obtain ⟨i2, e2⟩ := unif_integral hS iu
  have i0 := hp.integrable_density (g := g) x
  have h1 : 1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) x
      = -(c * ∫ q : ℝ × Mom (n + 1), dirY V R (q.1, x, q.2) ∂uniformState ε b g)
        - ∫ q : ℝ × Mom (n + 1), (perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2)
          - (gibbsAt volume ε b q.1 q.2 * 1 + c * (gibbsAt volume ε b q.1 q.2 * dirY V R (q.1, x, q.2)))) ∂g.prod volume := by
    have h2 := integral_sub' i0 (i1.add (i2.const_mul c))
    rw [integral_add' i1 (i2.const_mul c), integral_const_mul, e1, e2] at h2
    have h3 : ∫ _q : ℝ × Mom (n + 1), (1 : ℝ) ∂uniformState ε b g = 1 := by simp
    rw [h3] at h2
    have h4 : moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) x
        = ∫ q : ℝ × Mom (n + 1), perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2) ∂g.prod volume := by simp only [moment, one_mul]
    rw [h4]
    have h5 : ∫ q : ℝ × Mom (n + 1), (perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2)
          - (gibbsAt volume ε b q.1 q.2 * 1 + c * (gibbsAt volume ε b q.1 q.2 * dirY V R (q.1, x, q.2)))) ∂g.prod volume = _ := h2
    rw [h5]
    ring
  -- the remainder
  have h6 : |∫ q : ℝ × Mom (n + 1), (perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2)
          - (gibbsAt volume ε b q.1 q.2 * 1 + c * (gibbsAt volume ε b q.1 q.2 * dirY V R (q.1, x, q.2)))) ∂g.prod volume| ≤ 4 * (c * K) ^ 2 := by
    refine (abs_integral_le_integral_abs.trans (integral_mono (i0.sub (i1.add (i2.const_mul c))).abs (i1.const_mul (4 * (c * K) ^ 2)) fun q => ?_)).trans_eq ?_
    · have h7 := density_expand hS V hL hκ hR hK ht₁ hc hcK (q.1, x, q.2)
      have h8 : perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2) - (gibbsAt volume ε b q.1 q.2 * 1 + c * (gibbsAt volume ε b q.1 q.2 * dirY V R (q.1, x, q.2)))
          = perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2) - ref ε b (q.1, x, q.2) * (1 + c * dirY V R (q.1, x, q.2)) := by simp only [ref]; ring
      change |_ - (_ + _)| ≤ 4 * (c * K) ^ 2 * (gibbsAt volume ε b q.1 q.2 * 1)
      rw [h8, mul_one]
      exact h7
    · rw [integral_const_mul, e1]
      simp
  -- the linear term
  have h9 := abs_integral_cut_sub_le hS.weight hR (cont_Y_slice V 0 x).aestronglyMeasurable (Y_wt V ht0 x)
  rw [charge_eq hS V ht0 x] at h9
  have h10 : ∫ q, cut R q * V.Y 0 x q ∂uniformState ε b g = ∫ q : ℝ × Mom (n + 1), dirY V R (q.1, x, q.2) ∂uniformState ε b g := rfl
  rw [h10] at h9
  rw [h1]
  generalize ∫ q : ℝ × Mom (n + 1), dirY V R (q.1, x, q.2) ∂uniformState ε b g = J at *
  generalize ∫ q : ℝ × Mom (n + 1), (perturbedDensity ε b L (fun z => c * dirY V R z) (q.1, x, q.2)
          - (gibbsAt volume ε b q.1 q.2 * 1 + c * (gibbsAt volume ε b q.1 q.2 * dirY V R (q.1, x, q.2)))) ∂g.prod volume = E at *
  have h11 : -(c * J) - E - c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * x)) = c * (-(lam ^ 2 * κ * V.e 0 * Real.cos (κ * x)) - J) - E := by ring
  rw [h11]
  refine (abs_sub _ _).trans (add_le_add ?_ h6)
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h9 hc

include hS hL hκ hlam hR ht₁ hK hc hcK in
/-- The electrostatic field of the start is `c e sin κx`, up to tails and second order. -/
theorem start_ex {x : ℝ} (hx : x ∈ Icc 0 L) :
    |(startOf ε b g L lam (fun z => c * dirY V R z) (fun x => c * dirE V x)).ex x - c * (V.e 0 * Real.sin (κ * x))| ≤ L / lam ^ 2 * (c * (con V * tail ε b g R) + 4 * (c * K) ^ 2) := by
  have := hS.prob
  have hκ0 := (box_wave hL hκ).1
  have hp := pert_dir hS V hL hκ hR hK hc
  have cn : Continuous (moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) fun _ _ => 1) := (hp.smooth_charge (g := g)).continuous
  have h1 : ∫ r in (0 : ℝ)..x, c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r)) = lam ^ 2 * (c * (V.e 0 * Real.sin (κ * x))) := by
    have h2 : ∀ r : ℝ, HasDerivAt (fun r => lam ^ 2 * (c * (V.e 0 * Real.sin (κ * r)))) (c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r))) r := fun r => by
      have h3 : HasDerivAt (fun r : ℝ => κ * r) κ r := by simpa using (hasDerivAt_id r).const_mul κ
      exact (((h3.sin.const_mul (V.e 0)).const_mul c).const_mul (lam ^ 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h2 r) ((by fun_prop : Continuous fun r : ℝ => c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r))).intervalIntegrable _ _)]
    simp
  have h4 : (startOf ε b g L lam (fun z => c * dirY V R z) (fun x => c * dirE V x)).ex x - c * (V.e 0 * Real.sin (κ * x))
      = 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) r - c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r))) := by
    have j1 : IntervalIntegrable (fun r => 1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) r) volume 0 x := (continuous_const.sub cn).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun r : ℝ => c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r))) volume 0 x := (by fun_prop : Continuous fun r : ℝ => c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub j1 j2, h1, mul_sub]
    change 1 / lam ^ 2 * _ - _ = _
    field_simp
  have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun r => 1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) r - c * (lam ^ 2 * κ * V.e 0 * Real.cos (κ * r)))
    fun r _ => start_charge hS V hL hκ ht₁ hR hK hc hcK r
  rw [sub_zero, abs_of_nonneg hx.1, Real.norm_eq_abs] at h5
  have h6 : 0 ≤ c * (con V * tail ε b g R) + 4 * (c * K) ^ 2 := (abs_nonneg _).trans (start_charge hS V hL hκ ht₁ hR hK hc hcK 0)
  rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 1 / lam ^ 2)]
  calc _ ≤ 1 / lam ^ 2 * ((c * (con V * tail ε b g R) + 4 * (c * K) ^ 2) * L) := mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left hx.2 h6)) (by positivity)
    _ = _ := by ring

/-! ### The relative entropy of the start -/

include hS hL hκ hR ht₁ hK hc in
theorem start_entropy (hcK8 : c * K ≤ 1 / 8) :
    |relativeEntropy volume ε b g L (perturbedDensity ε b L fun z => c * dirY V R z) - c ^ 2 / 2 * sqY V L 0| ≤ c ^ 2 * (con V ^ 2 * tail ε b g R) + 19 * (c * K) ^ 3 := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have ht0 := left_mem_Icc.2 ht₁
  have hp := pert_dir hS V hL hκ hR hK hc
  have hd := dens_start hS V hL hκ hR hK hc
  obtain ⟨i1, e1⟩ := density_mass hL hd.meas hd.nonneg hd.mass
  obtain ⟨i2, e2⟩ := density_mass hL (hS.dens_ref (g := g) hL).meas (hS.dens_ref (g := g) hL).nonneg (hS.dens_ref hL).mass
  have cY : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y 0 z.1 z.2 ^ 2 := (V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => ((0 : ℝ), z.1, z.2))).pow 2
  obtain ⟨i3, e3⟩ := cut_sq_le hS hL hR cY (Y_sq_wt V ht0)
  set p := perturbedDensity ε b L fun z => c * dirY V R z with hpdef
  have hpt : ∀ z, |p z * Real.log (p z / ref ε b z) - (p z - ref ε b z) - ref ε b z * (c * dirY V R z) ^ 2 / 2| ≤ 19 * (c * K) ^ 3 * ref ε b z := fun z =>
    entropy_point (hS.ref_pos z) (hp.bound z) hcK8 (density_expand hS V hL hκ hR hK ht₁ hc (by linarith) z)
  have h1 : ∀ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (c * dirY V R z) ^ 2 / 2 = c ^ 2 / 2 * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2)) := fun z => by
    simp only [dirY]; ring
  simp only [h1] at hpt
  have i4 := (i1.sub i2).add (i3.const_mul (c ^ 2 / 2))
  have hrest : Integrable (fun z => p z * Real.log (p z / ref ε b z) - (p z - ref ε b z) - c ^ 2 / 2 * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2))) (phaseMeasure volume g L) := by
    refine (i2.const_mul (19 * (c * K) ^ 3)).mono' ?_ (Eventually.of_forall hpt)
    exact (((hd.meas.mul (Real.measurable_log.comp (hd.meas.div hS.measurable_ref))).aestronglyMeasurable).sub (i1.sub i2).1).sub (i3.const_mul (c ^ 2 / 2)).1
  have h2 : relativeEntropy volume ε b g L p = ∫ z, (p z * Real.log (p z / ref ε b z) - (p z - ref ε b z) - c ^ 2 / 2 * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2))) ∂phaseMeasure volume g L
      + c ^ 2 / 2 * ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2) ∂phaseMeasure volume g L := by
    have h3 := integral_add' hrest i4
    rw [integral_add' (i1.sub i2) (i3.const_mul _), integral_sub' i1 i2, e1, e2, integral_const_mul, sub_self, zero_add] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    change p z * Real.log (p z / ref ε b z) = _
    ring
  have h4 : |∫ z, (p z * Real.log (p z / ref ε b z) - (p z - ref ε b z) - c ^ 2 / 2 * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2))) ∂phaseMeasure volume g L| ≤ 19 * (c * K) ^ 3 := by
    refine (abs_integral_le_integral_abs.trans (integral_mono hrest.abs (i2.const_mul (19 * (c * K) ^ 3)) hpt)).trans_eq ?_
    rw [integral_const_mul, e2, mul_one]
  have h5 : ∫ z, V.Y 0 z.1 z.2 ^ 2 ∂(boxMeasure L).prod (uniformState ε b g) = sqY V L 0 := rfl
  simp only at e3
  rw [h5] at e3
  rw [h2]
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2) ∂phaseMeasure volume g L = J at *
  generalize ∫ z, (p z * Real.log (p z / ref ε b z) - (p z - ref ε b z) - c ^ 2 / 2 * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * V.Y 0 z.2.1 (z.1, z.2.2) ^ 2))) ∂phaseMeasure volume g L = E at *
  have h6 : E + c ^ 2 / 2 * J - c ^ 2 / 2 * sqY V L 0 = c ^ 2 / 2 * (J - sqY V L 0) + E := by ring
  rw [h6]
  refine (abs_add_le _ _).trans (add_le_add ?_ h4)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ c ^ 2 / 2 * (2 * con V ^ 2 * tail ε b g R) := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = _ := by ring

end

end WeibelThreshold.OptNL
