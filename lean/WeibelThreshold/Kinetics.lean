-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Kinetics.lean - velocities of nonrelativistic and relativistic electrons, and what the conservation laws use about them
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.VlasovMaxwell

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-- Both kinetic energies have velocities `w i · h` and `p · h` with one factor `h = 1/γ`, whose derivatives are `w i · k` and `p · k`.
Nonrelativistic: `h = 1`, `k = 0`. Relativistic: `h = 1/γ`, `k = -1/γ³`. -/
structure Kinetic {d : ℕ} (ε h k : Mom d → ℝ → ℝ) : Prop where
  cont_ε : Continuous (Function.uncurry ε)
  cont_h : Continuous (Function.uncurry h)
  cont_k : Continuous (Function.uncurry k)
  deriv_ε_p : ∀ w p, HasDerivAt (ε w) (p * h w p) p
  deriv_ε_w : ∀ i w p, HasLineDerivAt ℝ (fun w' => ε w' p) (w i * h w p) w (EuclideanSpace.single i 1)
  deriv_h_p : ∀ w p, HasDerivAt (h w) (p * k w p) p
  deriv_h_w : ∀ i w p, HasLineDerivAt ℝ (fun w' => h w' p) (w i * k w p) w (EuclideanSpace.single i 1)
  h_nonneg : ∀ w p, 0 ≤ h w p
  h_le_one : ∀ w p, h w p ≤ 1
  ε_nonneg : ∀ w p, 0 ≤ ε w p
  w_le : ∀ i w p, |w i * h w p| ≤ 1 + ε w p
  p_le : ∀ w p, |p * h w p| ≤ 1 + ε w p

variable {d : ℕ}

theorem Kinetic.velZ_eq {ε h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (w : Mom d) (p : ℝ) : velZ ε w p = p * h w p :=
  (hK.deriv_ε_p w p).deriv

theorem Kinetic.velW_eq {ε h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (i : Fin d) (w : Mom d) (p : ℝ) : velW ε i w p = w i * h w p :=
  (hK.deriv_ε_w i w p).lineDeriv

theorem abs_coord_le (i : Fin d) (w : Mom d) : |w i| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w i

/-- `‖w‖²` along a coordinate direction. -/
theorem hasLineDerivAt_normSq (i : Fin d) (w : Mom d) : HasLineDerivAt ℝ (fun w' : Mom d => ‖w'‖ ^ 2) (2 * w i) w (EuclideanSpace.single i 1) := by
  have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  convert h using 1
  simp [EuclideanSpace.inner_single_right]

theorem kinetic_NR : Kinetic (energyNR (d := d)) (fun _ _ => 1) (fun _ _ => 0) where
  cont_ε := by unfold energyNR Function.uncurry; fun_prop
  cont_h := continuous_const
  cont_k := continuous_const
  deriv_ε_p w p := by
    have h : HasDerivAt (fun x : ℝ => (‖w‖ ^ 2 + x ^ 2) / 2) (2 * p / 2) p := by
      simpa using ((hasDerivAt_pow 2 p).const_add (‖w‖ ^ 2)).div_const 2
    exact h.congr_deriv (by ring)
  deriv_ε_w i w p := by
    have h1 : HasDerivAt (fun t : ℝ => ‖w + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * w i) 0 := hasLineDerivAt_normSq i w
    have h2 : HasDerivAt (fun t : ℝ => (‖w + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 + p ^ 2) / 2) (2 * w i / 2) 0 := (h1.add_const (p ^ 2)).div_const 2
    exact h2.congr_deriv (by ring)
  deriv_h_p w p := by simpa using hasDerivAt_const p (1 : ℝ)
  deriv_h_w i w p := by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  h_nonneg _ _ := zero_le_one
  h_le_one _ _ := le_rfl
  ε_nonneg w p := by unfold energyNR; positivity
  w_le i w p := by
    have := abs_coord_le i w
    unfold energyNR
    rw [mul_one]
    nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg p, norm_nonneg w]
  p_le w p := by
    unfold energyNR
    rw [mul_one]
    nlinarith [sq_nonneg (|p| - 1), sq_abs p, sq_nonneg ‖w‖, abs_nonneg p]

/-- The Lorentz factor `γ = √(1 + |w|² + p²)`. -/
noncomputable def lorentz (w : Mom d) (p : ℝ) : ℝ := √(1 + ‖w‖ ^ 2 + p ^ 2)

theorem lorentz_arg_pos (w : Mom d) (p : ℝ) : 0 < 1 + ‖w‖ ^ 2 + p ^ 2 := by positivity

theorem lorentz_pos (w : Mom d) (p : ℝ) : 0 < lorentz w p := Real.sqrt_pos.2 (lorentz_arg_pos w p)

theorem lorentz_sq (w : Mom d) (p : ℝ) : lorentz w p ^ 2 = 1 + ‖w‖ ^ 2 + p ^ 2 := Real.sq_sqrt (lorentz_arg_pos w p).le

theorem hasDerivAt_lorentz (w : Mom d) (p : ℝ) : HasDerivAt (lorentz w) (p * (1 / lorentz w p)) p := by
  have h0 : HasDerivAt (fun x : ℝ => 1 + ‖w‖ ^ 2 + x ^ 2) (2 * p) p := by simpa using (hasDerivAt_pow 2 p).const_add (1 + ‖w‖ ^ 2)
  have h : HasDerivAt (lorentz w) (2 * p / (2 * lorentz w p)) p := h0.sqrt (lorentz_arg_pos w p).ne'
  have := (lorentz_pos w p).ne'
  exact h.congr_deriv (by field_simp)

theorem hasLineDerivAt_lorentz (i : Fin d) (w : Mom d) (p : ℝ) :
    HasLineDerivAt ℝ (fun w' => lorentz w' p) (w i * (1 / lorentz w p)) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + ‖w + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 + p ^ 2) (2 * w i) 0 :=
    ((hasLineDerivAt_normSq i w).const_add 1).add_const (p ^ 2)
  have h := h1.sqrt (by simpa using (lorentz_arg_pos w p).ne')
  have h0 : √(1 + ‖w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 + p ^ 2) = lorentz w p := by simp [lorentz]
  rw [h0] at h
  have := (lorentz_pos w p).ne'
  exact h.congr_deriv (by field_simp)

theorem kinetic_Rel : Kinetic (energyRel (d := d)) (fun w p => 1 / lorentz w p) (fun w p => -(1 / lorentz w p ^ 3)) where
  cont_ε := by unfold energyRel Function.uncurry; fun_prop
  cont_h := by
    have : Continuous (Function.uncurry (lorentz (d := d))) := by unfold lorentz Function.uncurry; fun_prop
    exact continuous_const.div this fun z => (lorentz_pos _ _).ne'
  cont_k := by
    have : Continuous (Function.uncurry (lorentz (d := d))) := by unfold lorentz Function.uncurry; fun_prop
    exact (continuous_const.div (this.pow 3) fun z => (pow_pos (lorentz_pos _ _) 3).ne').neg
  deriv_ε_p w p := (hasDerivAt_lorentz w p).sub_const 1
  deriv_ε_w i w p := (hasLineDerivAt_lorentz i w p).sub_const 1
  deriv_h_p w p := by
    have hne := (lorentz_pos w p).ne'
    have h := (hasDerivAt_const p (1 : ℝ)).div (hasDerivAt_lorentz w p) hne
    convert h using 1
    field_simp
    ring
  deriv_h_w i w p := by
    have hne := (lorentz_pos w p).ne'
    have h0 : lorentz (w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) p = lorentz w p := by simp
    have h1 : HasDerivAt (fun t : ℝ => lorentz (w + t • EuclideanSpace.single i (1 : ℝ)) p) (w i * (1 / lorentz w p)) 0 := hasLineDerivAt_lorentz i w p
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by rw [h0]; exact hne)
    rw [h0] at h
    exact h.congr_deriv (by field_simp; ring)
  h_nonneg w p := (one_div_pos.2 (lorentz_pos w p)).le
  h_le_one w p := by
    rw [div_le_one (lorentz_pos w p)]
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖, sq_nonneg p])
  ε_nonneg w p := (energyLaw_Rel d one_pos).nonneg w p
  w_le i w p := by
    have hγ := lorentz_pos w p
    have h1 : |w i| ≤ lorentz w p := (abs_coord_le i w).trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
    have h2 := (energyLaw_Rel d one_pos).nonneg w p
    rw [abs_mul, abs_of_pos (one_div_pos.2 hγ), mul_one_div]
    exact ((div_le_one hγ).2 h1).trans (by linarith)
  p_le w p := by
    have hγ := lorentz_pos w p
    have h1 : |p| ≤ lorentz w p := Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖w‖])
    have h2 := (energyLaw_Rel d one_pos).nonneg w p
    rw [abs_mul, abs_of_pos (one_div_pos.2 hγ), mul_one_div]
    exact ((div_le_one hγ).2 h1).trans (by linarith)

theorem exists_kinetic {ε : Mom d → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) : ∃ h k, Kinetic ε h k := by
  rcases hε with rfl | rfl
  · exact ⟨_, _, kinetic_NR⟩
  · exact ⟨_, _, kinetic_Rel⟩

end WeibelThreshold
