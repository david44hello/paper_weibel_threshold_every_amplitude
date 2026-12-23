-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearFacts.lean - drifting beams: the moments of the uniform state, and the velocities as smooth functions of the momenta
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalDefs
public import WeibelThreshold.Linear
public import WeibelThreshold.Consistency

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real ContDiff NNReal

namespace WeibelThreshold.OptLinear

/-! ### Moments of nonrelativistic beams -/

/-- Mean and second moment of one beam. -/
theorem beam_moments_NR (d : ℕ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P = u ∧
    ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P ^ 2 = 1 / b + u ^ 2 := by
  set v : ℝ≥0 := ⟨1 / b, by positivity⟩ with hv
  have hv0 : v ≠ 0 := fun h => by
    have h1 : (1 / b : ℝ) = 0 := congrArg NNReal.toReal h
    exact (one_div_pos.2 hb).ne' h1
  have hcoe : (v : ℝ) = 1 / b := rfl
  have hd : ∀ P, beamDensity (volume : Measure (Mom d)) energyNR b u P = gaussianPDFReal u v P := fun P => by
    rw [beamDensity_NR d hb, gaussianPDFReal_def, hcoe]
    have h1 : √(b / (2 * π)) = (√(2 * π * (1 / b)))⁻¹ := by
      rw [← Real.sqrt_inv]
      congr 1
      field_simp
    rw [h1]
    congr 2
    field_simp
  have h1 : ∀ f : ℝ → ℝ, ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * f P = ∫ P, f P ∂gaussianReal u v := fun f => by
    rw [integral_gaussianReal_eq_integral_smul hv0]
    simp only [hd, smul_eq_mul]
  have h2 : ∫ P, P ∂gaussianReal u v = u := integral_id_gaussianReal
  refine ⟨(h1 fun P => P).trans h2, (h1 fun P => P ^ 2).trans ?_⟩
  have h3 := variance_eq_sub (memLp_id_gaussianReal (μ := u) (v := v) 2)
  rw [variance_id_gaussianReal] at h3
  simp only [Pi.pow_apply, id_eq] at h3
  rw [h2, hcoe] at h3
  linarith

/-- Mean and mean square of the canonical momentum of nonrelativistic beams. -/
theorem beams_moments {d : ℕ} {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν)
    (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧ Integrable (fun P => P ^ 2) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧
      ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 ∧
      b * ∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν - 1 = b * ∫ u, u ^ 2 ∂ν := by
  have hE := energyLaw_NR d hb
  have hp := beamMomentum_isProbability (ν := ν) hE (Eventually.of_forall (beamFinite_NR _ hb))
  have hP2 := integrable_sq_beamMomentum_NR d hb hν2
  have hP1 : Integrable (fun P : ℝ => P) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hP2).integrable one_le_two
  have h1 := (integral_beamMomentum hE measurable_id hP1).2
  have h2 := (integral_beamMomentum hE (φ := fun P => P ^ 2) (by fun_prop) hP2).2
  simp only [id_eq, (beam_moments_NR d hb _).1] at h1
  simp only [(beam_moments_NR d hb _).2] at h2
  rw [integral_add (integrable_const _) hν2] at h2
  refine ⟨hp, hP2, h1.trans hν0, ?_⟩
  rw [h2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- What the linear theory uses about the uniform state, for both kinds of beams. -/
theorem uniformFacts_beams {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hb : 0 < b)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    UniformFacts n ε b (beamMomentum volume ε b ν) (b * ∫ u, u ^ 2 ∂ν) := by
  rcases hε with ⟨rfl, hu2⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
  · have hE := energyLaw_NR (n + 1) hb
    have hp := beamMomentum_isProbability (ν := ν) hE (Eventually.of_forall (beamFinite_NR _ hb))
    have hP2 := integrable_sq_beamMomentum_NR (n + 1) hb hu2
    have hP1 : Integrable (fun P : ℝ => P) (beamMomentum (volume : Measure (Mom (n + 1))) energyNR b ν) :=
      ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hP2).integrable one_le_two
    have h1 := (integral_beamMomentum hE measurable_id hP1).2
    have h2 := (integral_beamMomentum hE (φ := fun P => P ^ 2) (by fun_prop) hP2).2
    simp only [id_eq, (beam_moments_NR (n + 1) hb _).1] at h1
    simp only [(beam_moments_NR (n + 1) hb _).2] at h2
    rw [integral_add (integrable_const _) hu2] at h2
    have h3 := uniformFacts_NR n hb hP2 (h1.trans hν0)
    rw [h2] at h3
    convert h3 using 1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
    ring
  · exact uniformFacts_Rel n hb (hu.mono fun u hu => by linarith) hν0

/-! ### The velocities -/

theorem norm_flipW {d : ℕ} (j : Fin d) (w : Mom d) : ‖flipW j w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    simp [flipW]
  · simp [flipW, hi]

/-- The velocities `v₀` along the box and `v_z` as functions of `(P, w)`, with their derivatives along the momentum components. -/
structure VelFacts {n : ℕ} (v0 vz : ℝ × Mom (n + 1) → ℝ) (d0 dz : Fin (n + 1) → ℝ × Mom (n + 1) → ℝ) : Prop where
  smooth0 : ContDiff ℝ ∞ v0
  smoothz : ContDiff ℝ ∞ vz
  cont_d0 : ∀ i, Continuous (d0 i)
  cont_dz : ∀ i, Continuous (dz i)
  deriv0 : ∀ i P w, HasLineDerivAt ℝ (fun w' => v0 (P, w')) (d0 i (P, w)) w (EuclideanSpace.single i 1)
  derivz : ∀ i P w, HasLineDerivAt ℝ (fun w' => vz (P, w')) (dz i (P, w)) w (EuclideanSpace.single i 1)
  le_d0 : ∀ i q, |d0 i q| ≤ 2
  le_dz : ∀ i q, |dz i q| ≤ 2
  le0 : ∀ P w, |v0 (P, w)| ≤ ‖w‖
  lez : ∀ P w, |vz (P, w)| ≤ |P|
  flip0 : ∀ P w, v0 (P, flipW 0 w) = -v0 (P, w)
  flipt : ∀ (i : Fin n) P w, v0 (P, flipW (Fin.succ i) w) = v0 (P, w)
  flipz : ∀ j P w, vz (P, flipW j w) = vz (P, w)

theorem hasLineDerivAt_coord {d : ℕ} (i j : Fin d) (w : Mom d) :
    HasLineDerivAt ℝ (fun w' : Mom d => w' j) (if j = i then 1 else 0) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun t : ℝ => w j + t * (if j = i then 1 else 0)) (if j = i then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (w j)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp

/-- Velocities of the form `w h`, `p h`, if the derivatives of `h` are small enough. -/
theorem velFacts_of_kinetic {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} (hK : Kinetic ε h k) (hr : IsRadial h) (hs : ContDiff ℝ ∞ fun q : ℝ × Mom (n + 1) => h q.2 q.1)
    (h0 : ∀ i w p, |w 0 * (w i * k w p)| ≤ 1) (hz : ∀ (i : Fin (n + 1)) w p, |p * (w i * k w p)| ≤ 1) :
    ∃ d0 dz, VelFacts (fun q : ℝ × Mom (n + 1) => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) d0 dz := by
  have hch : Continuous fun q : ℝ × Mom (n + 1) => h q.2 q.1 := hs.continuous
  have hck : Continuous fun q : ℝ × Mom (n + 1) => k q.2 q.1 := hK.cont_k.comp continuous_swap
  have hh : ∀ w p, |h w p| ≤ 1 := fun w p => by
    rw [abs_of_nonneg (hK.h_nonneg w p)]
    exact hK.h_le_one w p
  have hcoord : ∀ i : Fin (n + 1), ContDiff ℝ ∞ fun q : ℝ × Mom (n + 1) => q.2 i := fun i => by fun_prop
  simp only [hK.velW_eq, hK.velZ_eq]
  refine ⟨fun i q => (if (0 : Fin (n + 1)) = i then 1 else 0) * h q.2 q.1 + q.2 0 * (q.2 i * k q.2 q.1), fun i q => q.1 * (q.2 i * k q.2 q.1), ?_⟩
  refine ⟨(hcoord 0).mul hs, contDiff_fst.mul hs, fun i => ?_, fun i => ?_, fun i P w => ?_, fun i P w => ?_, fun i q => ?_, fun i q => ?_, fun P w => ?_, fun P w => ?_,
    fun P w => ?_, fun i P w => ?_, fun j P w => ?_⟩
  · exact (continuous_const.mul hch).add ((hcoord 0).continuous.mul ((hcoord i).continuous.mul hck))
  · exact continuous_fst.mul ((hcoord i).continuous.mul hck)
  · have h1 : HasDerivAt (fun t : ℝ => (w + t • EuclideanSpace.single i (1 : ℝ)) 0) (if (0 : Fin (n + 1)) = i then 1 else 0) 0 := hasLineDerivAt_coord i 0 w
    have h2 : HasDerivAt (fun t : ℝ => h (w + t • EuclideanSpace.single i (1 : ℝ)) P) (w i * k w P) 0 := hK.deriv_h_w i w P
    have h3 := h1.mul h2
    simp only [zero_smul, add_zero] at h3
    exact h3
  · have h2 : HasDerivAt (fun t : ℝ => h (w + t • EuclideanSpace.single i (1 : ℝ)) P) (w i * k w P) 0 := hK.deriv_h_w i w P
    exact h2.const_mul P
  · have h1 : |(if (0 : Fin (n + 1)) = i then (1 : ℝ) else 0) * h q.2 q.1| ≤ 1 := by
      split_ifs
      · rw [one_mul]
        exact hh _ _
      · simp
    exact (abs_add_le _ _).trans (by linarith [h0 i q.2 q.1])
  · exact (hz i q.2 q.1).trans one_le_two
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh _ _)).trans (abs_coord_le 0 w)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh _ _)
  · simp only [hr _ _ P (norm_flipW 0 w)]
    simp [flipW]
  · simp only [hr _ _ P (norm_flipW (Fin.succ i) w)]
    simp [flipW, (Fin.succ_ne_zero i).symm]
  · simp only [hr _ _ P (norm_flipW j w)]

theorem velFacts {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) :
    ∃ d0 dz, VelFacts (fun q : ℝ × Mom (n + 1) => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) d0 dz := by
  rcases hε with rfl | rfl
  · exact velFacts_of_kinetic kinetic_NR (fun _ _ _ _ => rfl) contDiff_const (fun i w p => by simp) (fun i w p => by simp)
  · have hγ1 : ∀ (w : Mom (n + 1)) p, 1 ≤ lorentz w p := fun w p => Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖, sq_nonneg p])
    have hw : ∀ (i : Fin (n + 1)) (w : Mom (n + 1)) p, |w i| ≤ lorentz w p := fun i w p =>
      (abs_coord_le i w).trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
    have hp : ∀ (w : Mom (n + 1)) p, |p| ≤ lorentz w p := fun w p => Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖w‖])
    have key : ∀ {r s γ : ℝ}, 1 ≤ γ → |r| ≤ γ → |s| ≤ γ → |r * (s * -(1 / γ ^ 3))| ≤ 1 := fun {r s γ} h1 hr hs => by
      have h0 : 0 < γ := by linarith
      have h2 : |r * (s * -(1 / γ ^ 3))| = |r| * |s| / γ ^ 3 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / γ ^ 3)]
        ring
      rw [h2, div_le_one (by positivity)]
      calc |r| * |s| ≤ γ * γ := by gcongr
        _ ≤ γ * γ * γ := le_mul_of_one_le_right (by positivity) h1
        _ = γ ^ 3 := by ring
    refine velFacts_of_kinetic kinetic_Rel (isRadial_lorentz_inv _) ?_ (fun i w p => key (hγ1 w p) (hw 0 w p) (hw i w p)) (fun i w p => key (hγ1 w p) (hp w p) (hw i w p))
    refine contDiff_const.div ?_ fun q => (lorentz_pos _ _).ne'
    exact ContDiff.sqrt ((contDiff_const.add (contDiff_snd.norm_sq ℝ)).add (contDiff_fst.pow 2)) fun q => (lorentz_arg_pos q.2 q.1).ne'

end WeibelThreshold.OptLinear

namespace WeibelThreshold

/-- For the nonrelativistic beams of Theorem 2 the last two theorems apply, and their threshold is `b ⟨u²⟩`. -/
theorem beams_mean_square {d : ℕ} {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧ Integrable (fun P => P ^ 2) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) ∧
      ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 ∧
      b * ∫ P, P ^ 2 ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν - 1 = b * ∫ u, u ^ 2 ∂ν :=
  OptLinear.beams_moments hb hν2 hν0

end WeibelThreshold
