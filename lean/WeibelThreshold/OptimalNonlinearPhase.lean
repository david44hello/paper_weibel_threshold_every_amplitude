-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearPhase.lean - the nonlinear estimate: integrals over phase space against the uniform state, and the distance of a solution from it
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearLinear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff ENNReal

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S L lam : ℝ} {g : Measure ℝ}

/-- The uniform density as a function on phase space, points `(P, x, w)`. -/
noncomputable def ref {d : ℕ} (ε : Mom d → ℝ → ℝ) (b : ℝ) (z : ℝ × ℝ × Mom d) : ℝ := gibbsAt volume ε b z.1 z.2.2

section Reference

variable (hS : Setting n ε h k b g S)
include hS

theorem Setting.ref_pos (z : ℝ × ℝ × Mom (n + 1)) : 0 < ref ε b z := gibbsAt_pos hS.law _ _

theorem Setting.measurable_ref : Measurable (ref ε b : ℝ × ℝ × Mom (n + 1) → ℝ) :=
  (measurable_gibbsAt hS.law measurable_id).comp (by fun_prop : Measurable fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2))

theorem Setting.ref_mass (hL : 0 < L) (P : ℝ) : ∫ y : ℝ × Mom (n + 1), ref ε b (P, y) ∂(boxMeasure L).prod volume = 1 := by
  have := boxMeasure_isProbability hL
  simp only [ref]
  rw [integral_fun_snd (μ := boxMeasure L) (ν := (volume : Measure (Mom (n + 1)))) (f := fun w => gibbsAt volume ε b P w), integral_gibbsAt hS.law P]
  simp

/-- Integrals over phase space against the uniform density are integrals over the box and the uniform state. -/
theorem Setting.phase_integral (hL : 0 < L) {f : ℝ × (ℝ × Mom (n + 1)) → ℝ} (hi : Integrable f ((boxMeasure L).prod (uniformState ε b g))) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * f (z.2.1, (z.1, z.2.2))) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * f (z.2.1, (z.1, z.2.2)) ∂phaseMeasure volume g L = ∫ z, f z ∂(boxMeasure L).prod (uniformState ε b g) := by
  have := boxMeasure_isProbability hL
  have := hS.prob
  have hum := (measurable_uniformDensity (d := n + 1) hS.law).ennreal_ofReal
  have hm : Measurable fun z : ℝ × (ℝ × Mom (n + 1)) => ENNReal.ofReal (uniformDensity ε b z.2) := hum.comp measurable_snd
  have h1 : (boxMeasure L).prod (uniformState ε b g) = ((boxMeasure L).prod (g.prod (volume : Measure (Mom (n + 1))))).withDensity fun z => ENNReal.ofReal (uniformDensity ε b z.2) :=
    prod_withDensity_right hum
  have hfin : ∀ᵐ z ∂(boxMeasure L).prod (g.prod (volume : Measure (Mom (n + 1)))), ENNReal.ofReal (uniformDensity ε b z.2) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h2 : ∀ z : ℝ × (ℝ × Mom (n + 1)), (ENNReal.ofReal (uniformDensity ε b z.2)).toReal • f z = uniformDensity ε b z.2 * f z := fun z => by
    rw [ENNReal.toReal_ofReal (uniformDensity_nonneg hS.law _), smul_eq_mul]
  have hT := measurePreserving_reorder (m := boxMeasure L) (κ := (volume : Measure (Mom (n + 1)))) (g := g)
  have h3 : ∀ z : ℝ × (ℝ × Mom (n + 1)), uniformDensity ε b z.2 * f z
      = (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * f (z.2.1, (z.1, z.2.2))) (reorder ℝ (Mom (n + 1)) z) := fun z => rfl
  rw [h1] at hi ⊢
  have h4 := (integrable_withDensity_iff_integrable_smul' hm hfin).1 hi
  simp only [h2, h3] at h4
  refine ⟨(hT.integrable_comp_emb (reorder ℝ (Mom (n + 1))).measurableEmbedding).1 h4, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  simp only [h2, h3]
  exact (hT.integral_comp' (g := fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * f (z.2.1, (z.1, z.2.2)))).symm

/-- `P²` has a finite mean. -/
theorem Setting.integrable_sq : Integrable (fun P : ℝ => P ^ 2) g := by
  have := hS.prob
  have h1 : Integrable (fun q : ℝ × Mom (n + 1) => q.1 ^ 2) (uniformState ε b g) := hS.dom (by fun_prop) (C := 1) fun q => by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
    have hP : 1 ≤ 1 + |q.1| := by linarith [abs_nonneg q.1]
    have hw : 1 ≤ (1 + ‖q.2‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg q.2])
    unfold wt
    nlinarith [sq_abs q.1, abs_nonneg q.1, sq_nonneg (1 + |q.1|)]
  exact ((measurePreserving_uniformState_fst (g := g) hS.law).integrable_comp (g := fun P : ℝ => P ^ 2) (by fun_prop)).1 h1

theorem Setting.integrable_abs : Integrable (fun P : ℝ => |P|) g := by
  have := hS.prob
  exact ((memLp_two_iff_integrable_sq (f := fun P : ℝ => P) (by fun_prop)).2 hS.integrable_sq |>.integrable one_le_two).abs

end Reference

/-! ### The distance of square roots -/

/-- `(√r - √r₀)²`, the quantity that the relative entropy controls. -/
noncomputable def sqd (r r₀ : ℝ) : ℝ := (√r - √r₀) ^ 2

theorem sqd_nonneg (r r₀ : ℝ) : 0 ≤ sqd r r₀ := sq_nonneg _

theorem sqd_le_add {r r₀ : ℝ} (h : 0 ≤ r) (h₀ : 0 ≤ r₀) : sqd r r₀ ≤ r + r₀ := by
  have h1 := Real.sq_sqrt h
  have h2 := Real.sq_sqrt h₀
  unfold sqd
  nlinarith [mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg r₀)]

theorem le_two_mul_add_sqd {r r₀ : ℝ} (h : 0 ≤ r) (h₀ : 0 ≤ r₀) : r ≤ 2 * r₀ + 2 * sqd r r₀ := by
  have h1 := Real.sq_sqrt h
  have h2 := Real.sq_sqrt h₀
  unfold sqd
  nlinarith [sq_nonneg (√r - 2 * √r₀)]

/-- The difference of densities, by the arithmetic-geometric mean, with a parameter and a factor. -/
theorem abs_sub_le_sqd {r r₀ : ℝ} (h : 0 ≤ r) (h₀ : 0 ≤ r₀) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : |c| * |r - r₀| ≤ θ / 2 * sqd r r₀ + c ^ 2 * (r + r₀) / θ := by
  have h1 := Real.sq_sqrt h
  have h2 := Real.sq_sqrt h₀
  have h3 : r - r₀ = (√r - √r₀) * (√r + √r₀) := by rw [← Real.sq_sqrt h, ← Real.sq_sqrt h₀]; simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  have h4 : 0 ≤ √r + √r₀ := by positivity
  rw [h3, abs_mul, abs_of_nonneg h4, sqd]
  have h5 : (√r + √r₀) ^ 2 ≤ 2 * (r + r₀) := by nlinarith [sq_nonneg (√r - √r₀)]
  have h6 : |c| * (|√r - √r₀| * (√r + √r₀)) ≤ θ / 2 * |√r - √r₀| ^ 2 + (|c| * (√r + √r₀)) ^ 2 / (2 * θ) := by
    have h7 : θ / 2 * |√r - √r₀| ^ 2 + (|c| * (√r + √r₀)) ^ 2 / (2 * θ) - |c| * (|√r - √r₀| * (√r + √r₀)) = (θ * |√r - √r₀| - |c| * (√r + √r₀)) ^ 2 / (2 * θ) := by
      field_simp
      ring
    have h8 : 0 ≤ (θ * |√r - √r₀| - |c| * (√r + √r₀)) ^ 2 / (2 * θ) := by positivity
    linarith
  refine h6.trans ?_
  rw [sq_abs, mul_pow, sq_abs]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg (sq_nonneg c) hθ.le)]

/-- For densities below `C` the square of the difference is at most `4 C` times the distance of the square roots. -/
theorem sq_sub_le_sqd {r r₀ C : ℝ} (h : 0 ≤ r) (h₀ : 0 ≤ r₀) (hC : r ≤ C) (hC₀ : r₀ ≤ C) : (r - r₀) ^ 2 ≤ 4 * C * sqd r r₀ := by
  have h1 := Real.sq_sqrt h
  have h2 := Real.sq_sqrt h₀
  have h3 : r - r₀ = (√r - √r₀) * (√r + √r₀) := by rw [← Real.sq_sqrt h, ← Real.sq_sqrt h₀]; simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  have h5 : (√r + √r₀) ^ 2 ≤ 4 * C := by nlinarith [sq_nonneg (√r - √r₀)]
  rw [h3, mul_pow, sqd, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- The relative entropy bounds the squared distance of the square roots. -/
theorem sqd_le_entropy {r r₀ : ℝ} (h : 0 ≤ r) (h₀ : 0 < r₀) : sqd r r₀ ≤ r * Real.log r - r * Real.log r₀ - r + r₀ := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1
    simp [sqd, Real.sq_sqrt h₀.le]
  · have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 h₀) (Real.sqrt_pos.2 h1))
    rw [Real.log_div (Real.sqrt_pos.2 h₀).ne' (Real.sqrt_pos.2 h1).ne', Real.log_sqrt h₀.le, Real.log_sqrt h] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h
    have h4 : r * (√r₀ / √r - 1) = √r₀ * √r - r := by
      have h5 := (Real.sqrt_pos.2 h1).ne'
      nth_rewrite 1 [← Real.sq_sqrt h]
      nth_rewrite 4 [← Real.sq_sqrt h]
      field_simp
    rw [h4] at h3
    have h6 := Real.sq_sqrt h
    have h7 := Real.sq_sqrt h₀.le
    unfold sqd
    nlinarith

end WeibelThreshold.OptNL
