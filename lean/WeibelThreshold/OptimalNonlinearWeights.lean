-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearWeights.lean - the nonlinear estimate: the test function and the shifted uniform state as weights along the motion of the electrons
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearForm
public import WeibelThreshold.OptimalNonlinearDistance

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

/-! ### Building weights -/

section Build

variable {d : ℕ} {L₁ L₂ t₀ t₁ : ℝ}

/-- A weight that does not depend on the second position; its rate is computed from its derivatives. -/
noncomputable def weightOf (D : TransportData d L₁ L₂ t₀ t₁) (e et e1 : ℝ → ℝ × Mom d → ℝ) (ew : Fin d → ℝ → ℝ × Mom d → ℝ)
    (ce : ContinuousOn (Function.uncurry e) (Icc t₀ t₁ ×ˢ univ)) (cet : ContinuousOn (Function.uncurry et) (Icc t₀ t₁ ×ˢ univ))
    (ce1 : ContinuousOn (Function.uncurry e1) (Icc t₀ t₁ ×ˢ univ)) (cew : ∀ i, ContinuousOn (Function.uncurry (ew i)) (Icc t₀ t₁ ×ˢ univ))
    (dt' : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => e s y) (et t y) t) (d1' : ∀ t ∈ Icc t₀ t₁, ∀ x w, HasDerivAt (fun r => e t (r, w)) (e1 t (x, w)) x)
    (dw' : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x w, HasLineDerivAt ℝ (fun w' => e t (x, w')) (ew i t (x, w)) w (EuclideanSpace.single i 1))
    (per : ∀ t ∈ Icc t₀ t₁, ∀ x w, e t (x + L₁, w) = e t (x, w)) : Weight D where
  e t y := e t (y.1.1, y.2)
  et t y := et t (y.1.1, y.2)
  e1 t y := e1 t (y.1.1, y.2)
  e2 _ _ := 0
  R t y := et t (y.1.1, y.2) + D.a1 t y * e1 t (y.1.1, y.2) + ∑ i, D.F i t y * ew i t (y.1.1, y.2)
  ew i t y := ew i t (y.1.1, y.2)
  cont_e := OneDim.continuousOn_lift ce subset_rfl
  cont_et := OneDim.continuousOn_lift cet subset_rfl
  cont_e1 := OneDim.continuousOn_lift ce1 subset_rfl
  cont_e2 := continuousOn_const
  cont_ew i := OneDim.continuousOn_lift (cew i) subset_rfl
  cont_R := ((OneDim.continuousOn_lift cet subset_rfl).add (D.cont_a1.mul (OneDim.continuousOn_lift ce1 subset_rfl))).add
    (continuousOn_finsetSum _ fun i _ => (D.cont_F i).mul (OneDim.continuousOn_lift (cew i) subset_rfl))
  deriv_t t ht y := dt' t ht (y.1.1, y.2)
  deriv_1 t ht x₁ _ w := d1' t ht x₁ w
  deriv_2 t _ x₁ x₂ w := hasDerivAt_const x₂ (e t (x₁, w))
  deriv_w i t ht x w := dw' i t ht x.1 w
  per_1 t ht x₁ _ w := per t ht x₁ w
  per_2 _ _ _ _ _ := rfl
  equation t _ y := by ring

/-- The difference of two weights. -/
def subWeight {D : TransportData d L₁ L₂ t₀ t₁} (V W : Weight D) : Weight D where
  e t y := V.e t y - W.e t y
  et t y := V.et t y - W.et t y
  e1 t y := V.e1 t y - W.e1 t y
  e2 t y := V.e2 t y - W.e2 t y
  R t y := V.R t y - W.R t y
  ew i t y := V.ew i t y - W.ew i t y
  cont_e := V.cont_e.sub W.cont_e
  cont_et := V.cont_et.sub W.cont_et
  cont_e1 := V.cont_e1.sub W.cont_e1
  cont_e2 := V.cont_e2.sub W.cont_e2
  cont_ew i := (V.cont_ew i).sub (W.cont_ew i)
  cont_R := V.cont_R.sub W.cont_R
  deriv_t t ht y := (V.deriv_t t ht y).sub (W.deriv_t t ht y)
  deriv_1 t ht x₁ x₂ w := (V.deriv_1 t ht x₁ x₂ w).sub (W.deriv_1 t ht x₁ x₂ w)
  deriv_2 t ht x₁ x₂ w := (V.deriv_2 t ht x₁ x₂ w).sub (W.deriv_2 t ht x₁ x₂ w)
  deriv_w i t ht x w := HasDerivAt.sub (V.deriv_w i t ht x w) (W.deriv_w i t ht x w)
  per_1 t ht x₁ x₂ w := by rw [V.per_1 t ht, W.per_1 t ht]
  per_2 t ht x₁ x₂ w := by rw [V.per_2 t ht, W.per_2 t ht]
  equation t ht y := by
    have hsum : ∑ i, D.F i t y * (V.ew i t y - W.ew i t y) = ∑ i, D.F i t y * V.ew i t y - ∑ i, D.F i t y * W.ew i t y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, ← V.equation t ht y, ← W.equation t ht y]
    ring

end Build

/-! ### The cutoff outside its support -/

theorem deriv_step_eq_zero {R s : ℝ} (hR : 0 < R) (hs : 2 * R ^ 2 < s) : deriv (step R) s = 0 := by
  have h1 : step R =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hs] with r hr using step_eq_zero hR (le_of_lt hr)
  rw [h1.deriv_eq, deriv_const]

theorem cutD_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin d) {q : ℝ × Mom d} (h : 2 * R < |q.1| ∨ 2 * R < ‖q.2‖) : cutD R i q = 0 := by
  rcases h with h | h
  · rw [cutD, step_eq_zero (s := q.1 ^ 2) hR (by rw [← sq_abs q.1]; nlinarith), zero_mul]
  · rw [cutD, deriv_step_eq_zero (s := ‖q.2‖ ^ 2) hR (by nlinarith), zero_mul, mul_zero]

/-! ### The test function -/

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}

/-- `Z = Y - (b/κ) e cos κx`. -/
noncomputable def zf (V : LinearBack ε b g lam κ t₁) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ := V.Y t x q - b / κ * V.e t * Real.cos (κ * x)

/-- The space derivative of `Z`. -/
noncomputable def zx (V : LinearBack ε b g lam κ t₁) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ := V.Yx t x q + b * V.e t * Real.sin (κ * x)

/-- The time derivative of `Z`. -/
noncomputable def zt (V : LinearBack ε b g lam κ t₁) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ := V.Yt t x q - b / κ * edot V t * Real.cos (κ * x)

/-- The derivative of `χ Z` in the momentum component `w i`. -/
noncomputable def zw (V : LinearBack ε b g lam κ t₁) (R : ℝ) (i : Fin (n + 1)) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ := cutD R i q * zf V t x q + cut R q * V.Yw i t x q

section Test

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁)

theorem cont_zf : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => zf V z.1 z.2.1 z.2.2 := by
  have h1 := V.cont_Y
  have h2 := V.cont_e
  unfold zf
  fun_prop

theorem cont_zx : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => zx V z.1 z.2.1 z.2.2 := by
  have h1 := V.cont_Yx
  have h2 := V.cont_e
  unfold zx
  fun_prop

theorem cont_zw (R : ℝ) (i : Fin (n + 1)) : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => zw V R i z.1 z.2.1 z.2.2 := by
  have h1 := V.cont_Yw i
  have h2 := cont_zf V
  have h3 := continuous_cutD R i
  have h4 := continuous_cut (d := n + 1) R
  unfold zw
  exact ((h3.comp (by fun_prop)).mul h2).add ((h4.comp (by fun_prop)).mul h1)

include hS in
theorem cont_zt : ContinuousOn (fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => zt V z.1 z.2.1 z.2.2) (Icc 0 t₁ ×ˢ univ) := by
  have h1 := V.cont_Yt
  have h2 : ContinuousOn (fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => edot V z.1) (Icc 0 t₁ ×ˢ univ) := (continuousOn_edot hS V).comp (by fun_prop) fun z hz => hz.1
  unfold zt
  exact h1.continuousOn.sub ((continuousOn_const.mul h2).mul (by fun_prop))

theorem hasDerivAt_zx (hκ0 : 0 < κ) (t x : ℝ) (q : ℝ × Mom (n + 1)) : HasDerivAt (fun r => zf V t r q) (zx V t x q) x := by
  have h1 : HasDerivAt (fun x : ℝ => κ * x) κ x := by simpa using (hasDerivAt_id x).const_mul κ
  refine ((V.deriv_Yx t x q).sub (h1.cos.const_mul (b / κ * V.e t))).congr_deriv ?_
  unfold zx
  field_simp
  ring

include hS in
theorem hasDerivAt_zt (hκ0 : 0 < κ) (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Ioo 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : HasDerivAt (fun s => zf V s x q) (zt V t x q) t :=
  (V.deriv_Yt t x q).sub (((deriv_e hS V hκ0 hlam ht).1.const_mul (b / κ)).mul_const (Real.cos (κ * x)))

theorem hasLineDerivAt_zw (R : ℝ) (i : Fin (n + 1)) (t x P : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => cut R (P, w') * zf V t x (P, w')) (zw V R i t x (P, w)) w (EuclideanSpace.single i 1) := by
  have h1 := HasDerivAt.sub_const (b / κ * V.e t * Real.cos (κ * x)) (V.deriv_Yw i t x P w)
  have h2 := HasDerivAt.fun_mul (hasLineDerivAt_cut R i P w) h1
  simp only [zero_smul, add_zero] at h2
  exact h2

/-- Along the free motion `Z` changes only by the two source terms that contain neither `v₀` nor `Y`. -/
theorem zt_add (hκ0 : 0 < κ) (t x : ℝ) (q : ℝ × Mom (n + 1)) :
    zt V t x q + velW ε 0 q.2 q.1 * zx V t x q = -(b * velZ ε q.2 q.1 * V.ad t + b / κ * edot V t) * Real.cos (κ * x) := by
  unfold zt zx
  linear_combination V.vlasov t x q.1 q.2

theorem zf_per (hL : 0 < L) (hκ : κ = 2 * π / L) (t x : ℝ) (q : ℝ × Mom (n + 1)) : zf V t (x + L) q = zf V t x q := by
  have h1 := V.periodic t x q
  rw [(box_wave hL hκ).2.2] at h1
  have h2 : κ * (x + L) = κ * x + 2 * π := by rw [mul_add, (box_wave hL hκ).2.1]
  rw [zf, zf, h1, h2, Real.cos_add_two_pi]

end Test

/-! ### The shifted uniform state `ρ⁰ (1 + b v_z A)` -/

section Shifted

variable (hS : Setting n ε h k b g S)
include hS

theorem Setting.hasLineDerivAt_gibbs (i : Fin (n + 1)) (P : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => gibbsAt volume ε b P w') (-b * velW ε i w P * gibbsAt volume ε b P w) w (EuclideanSpace.single i 1) := by
  have h1 := (((hS.kin.deriv_ε_w i w P).const_mul (-b)).exp).div_const (partitionFn volume ε b P)
  simp only [zero_smul, add_zero] at h1
  refine h1.congr_deriv ?_
  rw [hS.kin.velW_eq, gibbsAt]
  ring

theorem Setting.hasLineDerivAt_velZ (i : Fin (n + 1)) (P : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => velZ ε w' P) (P * (w i * k w P)) w (EuclideanSpace.single i 1) := by
  simp only [hS.kin.velZ_eq]
  exact HasDerivAt.const_mul P (hS.kin.deriv_h_w i w P)

/-- The derivative of `ρ⁰ (1 + b v_z A)` in the momentum component `w i`. -/
theorem Setting.hasLineDerivAt_shifted (i : Fin (n + 1)) (P A : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => gibbsAt volume ε b P w' * (1 + b * velZ ε w' P * A))
      (gibbsAt volume ε b P w * (-b * velW ε i w P * (1 + b * velZ ε w P * A) + b * (P * (w i * k w P)) * A)) w (EuclideanSpace.single i 1) := by
  have h1 := HasDerivAt.fun_mul (hS.hasLineDerivAt_gibbs i P w) ((((hS.hasLineDerivAt_velZ i P w).const_mul b).mul_const A).const_add 1)
  simp only [zero_smul, add_zero] at h1
  exact h1.congr_deriv (by ring)

theorem Setting.continuous_gibbs : Continuous fun q : ℝ × Mom (n + 1) => gibbsAt volume ε b q.1 q.2 := by
  have h1 : Continuous fun q : ℝ × Mom (n + 1) => ε q.2 q.1 := hS.kin.cont_ε.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (q.2, q.1))
  have h2 : Continuous (partitionFn (volume : Measure (Mom (n + 1))) ε b) := (OptStart.smooth_partitionFn hS.energy hS.b_pos).continuous
  exact (continuous_const.mul h1).rexp.div (h2.comp continuous_fst) fun q => (hS.law.partitionFn_pos _).ne'

end Shifted

end WeibelThreshold.OptNL
