-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialSmooth.lean - the kinetic energies and the partition function are continuously differentiable
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Kinetics

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ}

theorem contDiff_energy (hε : ε = energyNR ∨ ε = energyRel) : ContDiff ℝ 1 (Function.uncurry ε) := by
  rcases hε with rfl | rfl
  · unfold energyNR Function.uncurry
    exact ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow 2)).div_const 2
  · unfold energyRel Function.uncurry
    refine ContDiff.sub (ContDiff.sqrt ((contDiff_const.add (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.pow 2)) fun z => ?_) contDiff_const
    exact (lorentz_arg_pos z.1 z.2).ne'

/-- The integrand of `Z'`. -/
theorem partition_bound {h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (hE : EnergyLaw volume ε b) (hb : 0 < b) {p q : ℝ} (hq : |q - p| ≤ 1) (w : Mom d) :
    ‖-b * (q * h w q) * Real.exp (-b * ε w q)‖ ≤ b * (|p| + 1) * Real.exp (b * (|p| + 2)) * Real.exp (-b * ε w p) := by
  have hs := hE.shift w p (p - q)
  rw [sub_sub_cancel, abs_sub_comm p q] at hs
  have hs2 : |q - p| * (|p| + |q - p| + 1) ≤ |p| + 2 := by
    calc _ ≤ 1 * (|p| + 1 + 1) := by gcongr
      _ = _ := by ring
  have h1 : Real.exp (-b * ε w q) ≤ Real.exp (b * (|p| + 2)) * Real.exp (-b * ε w p) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hs.trans hs2)).1
    nlinarith
  have h2 : |q| ≤ |p| + 1 := by
    have := abs_add_le (q - p) p
    rw [sub_add_cancel] at this
    linarith
  have h3 : |q * h w q| ≤ |p| + 1 := by
    rw [abs_mul, abs_of_nonneg (hK.h_nonneg w q)]
    calc |q| * h w q ≤ |q| * 1 := by gcongr; exact hK.h_le_one w q
      _ ≤ _ := by linarith
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hb]
  calc b * |q * h w q| * Real.exp (-b * ε w q) ≤ b * (|p| + 1) * (Real.exp (b * (|p| + 2)) * Real.exp (-b * ε w p)) := by gcongr
    _ = _ := by ring

theorem continuous_partition_integrand {h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) :
    Continuous fun z : Mom d × ℝ => -b * (z.2 * h z.1 z.2) * Real.exp (-b * ε z.1 z.2) := by
  have h1 : Continuous fun z : Mom d × ℝ => h z.1 z.2 := hK.cont_h
  have h2 : Continuous fun z : Mom d × ℝ => ε z.1 z.2 := hK.cont_ε
  fun_prop

theorem hasDerivAt_partitionFn {h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (hE : EnergyLaw volume ε b) (hb : 0 < b) (p : ℝ) :
    HasDerivAt (partitionFn volume ε b) (∫ w, -b * (p * h w p) * Real.exp (-b * ε w p)) p := by
  have hmeas : ∀ q : ℝ, AEStronglyMeasurable (fun w : Mom d => -b * (q * h w q) * Real.exp (-b * ε w q)) volume := fun q =>
    ((continuous_partition_integrand (b := b) hK).comp (by fun_prop : Continuous fun w : Mom d => (w, q))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall p 1) (Metric.closedBall_mem_nhds p one_pos)
    (F := fun q w => Real.exp (-b * ε w q)) (F' := fun q w => -b * (q * h w q) * Real.exp (-b * ε w q))
    (bound := fun w => b * (|p| + 1) * Real.exp (b * (|p| + 2)) * Real.exp (-b * ε w p))
    (Eventually.of_forall fun q => (hE.integrable_exp q).aestronglyMeasurable) (hE.integrable_exp p) (hmeas p) ?_
    ((hE.integrable_exp p).const_mul _) ?_).2
  · refine Eventually.of_forall fun w q hq => partition_bound hK hE hb ?_ w
    simpa [Real.dist_eq] using hq
  · refine Eventually.of_forall fun w q _ => ?_
    refine (((hK.deriv_ε_p w q).const_mul (-b)).exp).congr_deriv ?_
    ring

theorem continuous_partitionFn_deriv {h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (hE : EnergyLaw volume ε b) (hb : 0 < b) :
    Continuous fun p : ℝ => ∫ w, -b * (p * h w p) * Real.exp (-b * ε w p) := by
  have hc := continuous_partition_integrand (b := b) hK
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated (bound := fun w => b * (|p| + 1) * Real.exp (b * (|p| + 2)) * Real.exp (-b * ε w p))
    (Eventually.of_forall fun q => (hc.comp (by fun_prop : Continuous fun w : Mom d => (w, q))).aestronglyMeasurable) ?_
    ((hE.integrable_exp p).const_mul _) (Eventually.of_forall fun w => ?_)
  · filter_upwards [Metric.closedBall_mem_nhds p one_pos] with q hq
    refine Eventually.of_forall fun w => partition_bound hK hE hb ?_ w
    simpa [Real.dist_eq] using hq
  · exact (hc.comp (by fun_prop : Continuous fun q : ℝ => (w, q))).continuousAt

/-- The partition function `Z` is continuously differentiable. -/
theorem contDiff_partitionFn (hε : ε = energyNR ∨ ε = energyRel) (hE : EnergyLaw volume ε b) (hb : 0 < b) : ContDiff ℝ 1 (partitionFn volume ε b) := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  have hd := hasDerivAt_partitionFn hK hE hb
  rw [contDiff_one_iff_deriv]
  refine ⟨fun p => (hd p).differentiableAt, ?_⟩
  rw [show deriv (partitionFn volume ε b) = _ from funext fun p => (hd p).deriv]
  exact continuous_partitionFn_deriv hK hE hb

end WeibelThreshold
