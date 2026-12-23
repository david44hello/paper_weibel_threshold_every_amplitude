-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalSmooth.lean - smooth dependence on parameters: integrals with compact support, and the partition function
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalDefs
public import WeibelThreshold.TrialState

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real ContDiff

namespace WeibelThreshold.OptStart

/-- An integral over a compact set depends smoothly on a parameter, if the integrand is smooth in both variables. The measure is arbitrary, but finite on compact sets. -/
theorem contDiff_integral_param {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsLocallyFiniteMeasure μ] {k : Set G} (hk : IsCompact k) {f : E × G → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ p x, x ∉ k → f (p, x) = 0) :
    ContDiff ℝ ∞ fun p => ∫ x, f (p, x) ∂μ := by
  have h1 := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := μ) (n := ⊤) (f := fun _ : G => (1 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
    (g := fun (p : E) (x : G) => f (p, -x)) (s := univ) (k := -k) isOpen_univ hk.neg (fun p x _ hx => h0 p _ (by simpa using hx))
    (locallyIntegrable_const 1) (by
      have : ContDiff ℝ ∞ fun q : E × G => f (q.1, -q.2) := hf.comp (contDiff_fst.prodMk contDiff_snd.neg)
      exact this.contDiffOn)
  rw [univ_prod_univ, contDiffOn_univ] at h1
  have h2 : ContDiff ℝ ∞ fun p : E => (p, (0 : G)) := contDiff_id.prodMk contDiff_const
  have h3 : (fun p => ∫ x, f (p, x) ∂μ)
      = (fun q : E × G => convolution (fun _ : G => (1 : ℝ)) (fun x => f (q.1, -x)) (ContinuousLinearMap.mul ℝ ℝ) μ q.2) ∘ fun p : E => (p, (0 : G)) := by
    funext p
    simp [convolution]
  rw [h3]
  exact h1.comp h2

variable {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ}

theorem smooth_energy (hε : ε = energyNR ∨ ε = energyRel) : ContDiff ℝ ∞ (Function.uncurry ε) := by
  rcases hε with rfl | rfl
  · unfold energyNR Function.uncurry
    exact ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow 2)).div_const 2
  · unfold energyRel Function.uncurry
    refine ContDiff.sub (ContDiff.sqrt ((contDiff_const.add (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.pow 2)) fun z => ?_) contDiff_const
    exact (lorentz_arg_pos z.1 z.2).ne'

/-- `√(1 + |w|²)`. -/
noncomputable def restGamma (w : Mom d) : ℝ := √(1 + ‖w‖ ^ 2)

theorem Iio_subset_expSet : Iio (0 : ℝ) ⊆ interior (integrableExpSet (restGamma (d := d)) volume) := by
  refine interior_maximal (fun t ht => ?_) isOpen_Iio
  have ht' : 0 < -t := neg_pos.2 ht
  refine (integrable_exp_neg_norm (volume : Measure (Mom d)) ht').mono' (by unfold restGamma; fun_prop) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (le_of_lt ht))
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The relativistic partition function: with `s = √(1 + P²)` it is `e^b s^d ∫ exp (-b s √(1 + |w|²)) dw`. -/
theorem partitionFn_Rel_eq (P : ℝ) :
    partitionFn (volume : Measure (Mom d)) energyRel b P = Real.exp b * (√(1 + P ^ 2) ^ d * mgf (restGamma (d := d)) volume (-b * √(1 + P ^ 2))) := by
  have hs : 0 < √(1 + P ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
  set s := √(1 + P ^ 2)
  have h1 := Measure.integral_comp_smul (volume : Measure (Mom d)) (fun w => Real.exp (-b * energyRel w P)) s
  have h2 : ∀ w : Mom d, Real.exp (-b * energyRel (s • w) P) = Real.exp b * Real.exp (-b * s * restGamma w) := fun w => by
    have h3 : √(1 + ‖s • w‖ ^ 2 + P ^ 2) = s * restGamma w := by
      rw [restGamma, norm_smul, Real.norm_of_nonneg hs.le, show 1 + (s * ‖w‖) ^ 2 + P ^ 2 = s ^ 2 * (1 + ‖w‖ ^ 2) by rw [mul_pow, hs2]; ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    rw [energyRel, h3, ← Real.exp_add]
    congr 1
    ring
  simp only [h2] at h1
  rw [integral_const_mul, finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)] at h1
  have h4 : 0 < s ^ d := by positivity
  have h5 : partitionFn (volume : Measure (Mom d)) energyRel b P = s ^ d * ((s ^ d)⁻¹ * ∫ w : Mom d, Real.exp (-b * energyRel w P)) := by
    rw [mul_inv_cancel_left₀ h4.ne']
    rfl
  rw [h5, ← h1]
  change _ = Real.exp b * (s ^ d * ∫ w : Mom d, Real.exp (-b * s * restGamma w))
  ring

/-- The partition function is smooth. -/
theorem smooth_partitionFn (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) : ContDiff ℝ ∞ (partitionFn volume ε b) := by
  rcases hε with rfl | rfl
  · have h1 : partitionFn (volume : Measure (Mom d)) energyNR b = fun p => Real.exp (-(b / 2) * p ^ 2) * partitionFn (volume : Measure (Mom d)) energyNR b 0 :=
      funext fun p => partitionFn_NR d b p
    rw [h1]
    fun_prop
  · have h1 : partitionFn (volume : Measure (Mom d)) energyRel b
        = fun P => Real.exp b * (√(1 + P ^ 2) ^ d * mgf (restGamma (d := d)) volume (-b * √(1 + P ^ 2))) := funext partitionFn_Rel_eq
    have h2 : ContDiff ℝ ∞ fun P : ℝ => √(1 + P ^ 2) := (contDiff_const.add (contDiff_id.pow 2)).sqrt fun P => by positivity
    have h3 : ContDiff ℝ ∞ fun P : ℝ => mgf (restGamma (d := d)) volume (-b * √(1 + P ^ 2)) := by
      refine contDiff_iff_contDiffAt.2 fun P => ?_
      have h4 : -b * √(1 + P ^ 2) ∈ Iio (0 : ℝ) := by
        have : 0 < √(1 + P ^ 2) := Real.sqrt_pos.2 (by positivity)
        simp only [mem_Iio]
        nlinarith
      have h5 : ContDiffAt ℝ ∞ (mgf (restGamma (d := d)) volume) (-b * √(1 + P ^ 2)) := (analyticAt_mgf (Iio_subset_expSet h4)).contDiffAt
      have h6 : ContDiffAt ℝ ∞ (fun P : ℝ => -b * √(1 + P ^ 2)) P := (contDiff_const.mul h2).contDiffAt
      exact ContDiffAt.comp (g := mgf (restGamma (d := d)) volume) (f := fun P : ℝ => -b * √(1 + P ^ 2)) P h5 h6
    rw [h1]
    exact contDiff_const.mul ((h2.pow d).mul h3)

end WeibelThreshold.OptStart
