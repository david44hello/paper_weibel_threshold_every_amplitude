-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearForm.lean - the nonlinear estimate: the conserved quadratic form of the linear solution, and its mean over the box
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearCharge

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}
variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L)

include hL hκ in
theorem Y_per (t : ℝ) (q : ℝ × Mom (n + 1)) : V.Y t L q = V.Y t 0 q := by
  have h1 := V.periodic t 0 q
  rwa [(box_wave hL hκ).2.2, zero_add] at h1

include hL hκ in
/-- The mean of `Y` over the box is zero at the start, for every momentum. -/
theorem mean_Y_zero (ht₁ : 0 ≤ t₁) (q : ℝ × Mom (n + 1)) : ∫ x, V.Y 0 x q ∂boxMeasure L = 0 := by
  have := boxMeasure_isProbability hL
  have hcx : ∀ t, Continuous fun x => V.Y t x q := fun t => V.cont_Y.comp (by fun_prop : Continuous fun x : ℝ => (t, x, q))
  have hcxt : ∀ t, Continuous fun x => V.Yt t x q := fun t => V.cont_Yt.comp (by fun_prop : Continuous fun x : ℝ => (t, x, q))
  have hcxx : ∀ t, Continuous fun x => V.Yx t x q := fun t => V.cont_Yx.comp (by fun_prop : Continuous fun x : ℝ => (t, x, q))
  have h1 : ContinuousOn (fun t => ∫ x, V.Y t x q ∂boxMeasure L) (Icc 0 t₁) :=
    continuousOn_of_dominated (bound := fun _ => con V * wt q) (fun t _ => (hcx t).aestronglyMeasurable) (fun t ht => Eventually.of_forall fun x => Y_wt V ht x q)
      (integrable_const _) (Eventually.of_forall fun x => (V.cont_Y.comp (by fun_prop : Continuous fun t : ℝ => (t, x, q))).continuousOn)
  have h2 : ∀ t ∈ Ioo 0 t₁, HasDerivAt (fun t => ∫ x, V.Y t x q ∂boxMeasure L) 0 t := fun t ht => by
    have h3 := deriv_integral (μ := boxMeasure L) (F := fun t x => V.Y t x q) (F' := fun t x => V.Yt t x q) (B := fun _ => con V * wt q) (Ioo_mem_nhds ht.1 ht.2)
      (fun r => (hcx r).aestronglyMeasurable) (integrable_boxMeasure (hcx t)) (hcxt t).aestronglyMeasurable (fun r hr x => Yt_wt V (Ioo_subset_Icc_self hr) x q)
      (integrable_const _) fun r _ x => V.deriv_Yt r x q
    refine h3.congr_deriv ?_
    have h4 : ∀ x, V.Yt t x q = -velW ε 0 q.2 q.1 * V.Yx t x q + (-b * velW ε 0 q.2 q.1 * V.e t * Real.sin (κ * x) + -b * velZ ε q.2 q.1 * V.ad t * Real.cos (κ * x)) := fun x => by
      linear_combination V.vlasov t x q.1 q.2
    have i1 : Integrable (fun x => -velW ε 0 q.2 q.1 * V.Yx t x q) (boxMeasure L) := (integrable_boxMeasure (hcxx t)).const_mul _
    have i2 : Integrable (fun x => -b * velW ε 0 q.2 q.1 * V.e t * Real.sin (κ * x)) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
    have i3 : Integrable (fun x => -b * velZ ε q.2 q.1 * V.ad t * Real.cos (κ * x)) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
    have i4 : Integrable (fun x => -b * velW ε 0 q.2 q.1 * V.e t * Real.sin (κ * x) + -b * velZ ε q.2 q.1 * V.ad t * Real.cos (κ * x)) (boxMeasure L) := i2.add i3
    simp only [h4]
    rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul, integral_const_mul, integral_sin_box hL hκ, integral_cos_box hL hκ,
      integral_box_deriv_eq_zero hL (fun x => V.deriv_Yx t x q) (hcxx t) (Y_per V hL hκ t q)]
    ring
  rw [eq_of_deriv_zero ht₁ h1 h2]
  simp [V.end_Y]

/-- `∬ Y² f₀ dx`. -/
noncomputable def sqY (V : LinearBack ε b g lam κ t₁) (L t : ℝ) : ℝ := ∫ z, V.Y t z.1 z.2 ^ 2 ∂(boxMeasure L).prod (uniformState ε b g)

theorem Y_sq_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |V.Y t x q ^ 2| ≤ con V ^ 2 * wt q := by
  have h1 := Y_le V ht x q.1 q.2
  have h2 := (small_le_wt q.1 q.2).2.2.2.2.1
  have hP := abs_nonneg q.1
  have hw := norm_nonneg q.2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc _ ≤ (con V * ((1 + |q.1|) * (1 + ‖q.2‖))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = con V ^ 2 * (((1 + |q.1|) * (1 + ‖q.2‖)) * ((1 + |q.1|) * (1 + ‖q.2‖) ^ 1)) := by ring
    _ ≤ con V ^ 2 * (((1 + |q.1|) * (1 + ‖q.2‖)) * ((1 + |q.1|) * (1 + ‖q.2‖) ^ 2)) := by gcongr <;> first | linarith | norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

theorem YYt_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |2 * V.Y t x q * V.Yt t x q| ≤ 2 * con V ^ 2 * wt q := by
  have h1 := Y_le V ht x q.1 q.2
  have h2 := Yt_le V ht x q.1 q.2
  have h3 := (small_le_wt q.1 q.2).2.2.2.2.1
  have h4 := con_nonneg V
  rw [abs_mul, abs_mul, abs_two]
  calc _ ≤ 2 * (con V * ((1 + |q.1|) * (1 + ‖q.2‖))) * (con V * ((1 + |q.1|) * (1 + ‖q.2‖) ^ 2)) := by gcongr
    _ = 2 * con V ^ 2 * (((1 + |q.1|) * (1 + ‖q.2‖)) * ((1 + |q.1|) * (1 + ‖q.2‖) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

include hS in
theorem v0YYx_wt {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) (q : ℝ × Mom (n + 1)) : |velW ε 0 q.2 q.1 * (V.Y t x q * V.Yx t x q)| ≤ con V ^ 2 * wt q := by
  have h1 := Y_le V ht x q.1 q.2
  have h2 := Yx_le V ht x q.1 q.2
  have h3 := (small_le_wt q.1 q.2).2.2.2.2.1
  have h4 := con_nonneg V
  have h5 := hS.velW_le 0 q.2 q.1
  have hP := abs_nonneg q.1
  have hw := norm_nonneg q.2
  rw [abs_mul, abs_mul]
  calc _ ≤ ‖q.2‖ * ((con V * ((1 + |q.1|) * (1 + ‖q.2‖))) * (con V * ((1 + |q.1|) * (1 + ‖q.2‖)))) := by gcongr
    _ ≤ (1 + ‖q.2‖) * ((con V * ((1 + |q.1|) * (1 + ‖q.2‖))) * (con V * ((1 + |q.1|) * (1 + ‖q.2‖)))) := by gcongr; linarith
    _ = con V ^ 2 * (((1 + |q.1|) * (1 + ‖q.2‖)) * ((1 + |q.1|) * (1 + ‖q.2‖) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

include hS hL in
/-- Integrability over the box and the uniform state. -/
theorem Setting.dom2 {f : ℝ × (ℝ × Mom (n + 1)) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x q, |f (x, q)| ≤ C * wt q) :
    Integrable f ((boxMeasure L).prod (uniformState ε b g)) := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  exact ((hS.weight.const_mul C).comp_snd (boxMeasure L)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun z => hC z.1 z.2)

include hS hL hκ in
theorem hasDerivAt_sqY (hκ0 : 0 < κ) (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    HasDerivAt (sqY V L) (-b * (lam ^ 2 * V.e t * edot V t + V.ad t * (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t))) t := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have htc := Ioo_subset_Icc_self ht
  have cY : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y t z.1 z.2 := V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (t, z.1, z.2))
  have cYx : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Yx t z.1 z.2 := V.cont_Yx.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (t, z.1, z.2))
  have cYt : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Yt t z.1 z.2 := V.cont_Yt.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (t, z.1, z.2))
  have c0 : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => velW ε 0 z.2.2 z.2.1 := (hS.kin.continuous_velW_prod 0).comp continuous_snd
  have cz : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => velZ ε z.2.2 z.2.1 := hS.kin.continuous_velZ_prod.comp continuous_snd
  have hCYr : ∀ r, Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y r z.1 z.2 ^ 2 := fun r =>
    (V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (r, z.1, z.2))).pow 2
  have h1 := deriv_integral (μ := (boxMeasure L).prod (uniformState ε b g)) (F := fun r z => V.Y r z.1 z.2 ^ 2) (F' := fun r z => 2 * V.Y r z.1 z.2 * V.Yt r z.1 z.2)
    (B := fun z => 2 * con V ^ 2 * wt z.2) (Ioo_mem_nhds ht.1 ht.2) (fun r => (hCYr r).aestronglyMeasurable) (hS.dom2 hL (hCYr t) (Y_sq_wt V htc))
    ((continuous_const.mul cY).mul cYt).aestronglyMeasurable (fun r hr z => YYt_wt V (Ioo_subset_Icc_self hr) z.1 z.2) ((hS.weight.const_mul _).comp_snd _)
    fun r _ z => by simpa using (V.deriv_Yt r z.1 z.2).fun_pow 2
  refine h1.congr_deriv ?_
  -- three parts of `Y ∂ₜY`
  have i1 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => velW ε 0 z.2.2 z.2.1 * (V.Y t z.1 z.2 * V.Yx t z.1 z.2)) ((boxMeasure L).prod (uniformState ε b g)) :=
    hS.dom2 hL (c0.mul (cY.mul cYx)) (v0YYx_wt hS V htc)
  have i2 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => Real.sin (κ * z.1) * (velW ε 0 z.2.2 z.2.1 * V.Y t z.1 z.2)) ((boxMeasure L).prod (uniformState ε b g)) :=
    hS.dom2 hL ((by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => Real.sin (κ * z.1)).mul (c0.mul cY)) (C := con V) fun x q => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (v0Y_wt hS V htc x q)
  have i3 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => Real.cos (κ * z.1) * (velZ ε z.2.2 z.2.1 * V.Y t z.1 z.2)) ((boxMeasure L).prod (uniformState ε b g)) :=
    hS.dom2 hL ((by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => Real.cos (κ * z.1)).mul (cz.mul cY)) (C := con V) fun x q => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (vzY_wt hS V htc x q)
  have e1 : ∫ z : ℝ × (ℝ × Mom (n + 1)), velW ε 0 z.2.2 z.2.1 * (V.Y t z.1 z.2 * V.Yx t z.1 z.2) ∂(boxMeasure L).prod (uniformState ε b g) = 0 := by
    rw [integral_prod_symm _ i1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.zero_apply]
    have h2 : ∀ x, HasDerivAt (fun x => V.Y t x q ^ 2 / 2) (V.Y t x q * V.Yx t x q) x := fun x =>
      (((V.deriv_Yx t x q).fun_pow 2).div_const 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    rw [integral_const_mul, integral_box_deriv_eq_zero hL h2 ((cY.mul cYx).comp (by fun_prop : Continuous fun x : ℝ => (x, q))) (by simp only [Y_per V hL hκ t q]), mul_zero]
  have e2 : ∫ z : ℝ × (ℝ × Mom (n + 1)), Real.sin (κ * z.1) * (velW ε 0 z.2.2 z.2.1 * V.Y t z.1 z.2) ∂(boxMeasure L).prod (uniformState ε b g) = lam ^ 2 * edot V t / 2 := by
    rw [integral_prod _ i2]
    have h2 : ∀ x, ∫ q : ℝ × Mom (n + 1), Real.sin (κ * x) * (velW ε 0 q.2 q.1 * V.Y t x q) ∂uniformState ε b g = lam ^ 2 * edot V t * Real.sin (κ * x) ^ 2 := fun x => by
      rw [integral_const_mul]
      change Real.sin (κ * x) * cur V t x = _
      rw [(deriv_e hS V hκ0 hlam ht).2 x]
      ring
    simp only [h2]
    rw [integral_const_mul, integral_sin_sq_box hL hκ]
    ring
  have e3 : ∫ z : ℝ × (ℝ × Mom (n + 1)), Real.cos (κ * z.1) * (velZ ε z.2.2 z.2.1 * V.Y t z.1 z.2) ∂(boxMeasure L).prod (uniformState ε b g)
      = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) / 2 := by
    rw [integral_prod _ i3]
    have h2 : ∀ x, ∫ q : ℝ × Mom (n + 1), Real.cos (κ * x) * (velZ ε q.2 q.1 * V.Y t x q) ∂uniformState ε b g
        = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * Real.cos (κ * x) ^ 2 := fun x => by
      rw [integral_const_mul, currentZ_eq hS V htc x]
      ring
    simp only [h2]
    rw [integral_const_mul, integral_cos_sq_box hL hκ]
    ring
  have h3 : ∀ z : ℝ × (ℝ × Mom (n + 1)), 2 * V.Y t z.1 z.2 * V.Yt t z.1 z.2 = -2 * (velW ε 0 z.2.2 z.2.1 * (V.Y t z.1 z.2 * V.Yx t z.1 z.2))
      + (-(2 * b * V.e t) * (Real.sin (κ * z.1) * (velW ε 0 z.2.2 z.2.1 * V.Y t z.1 z.2)) + -(2 * b * V.ad t) * (Real.cos (κ * z.1) * (velZ ε z.2.2 z.2.1 * V.Y t z.1 z.2))) := fun z => by
    linear_combination 2 * V.Y t z.1 z.2 * V.vlasov t z.1 z.2.1 z.2.2
  have i4 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => -(2 * b * V.e t) * (Real.sin (κ * z.1) * (velW ε 0 z.2.2 z.2.1 * V.Y t z.1 z.2))
      + -(2 * b * V.ad t) * (Real.cos (κ * z.1) * (velZ ε z.2.2 z.2.1 * V.Y t z.1 z.2))) ((boxMeasure L).prod (uniformState ε b g)) := (i2.const_mul _).add (i3.const_mul _)
  simp only [h3]
  rw [integral_add (i1.const_mul _) i4, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3]
  ring

include hS hL in
theorem continuousOn_sqY : ContinuousOn (sqY V L) (Icc 0 t₁) := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have c1 : ∀ t, Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y t z.1 z.2 ^ 2 := fun t =>
    (V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => (t, z.1, z.2))).pow 2
  have c2 : ∀ z : ℝ × (ℝ × Mom (n + 1)), Continuous fun t => V.Y t z.1 z.2 ^ 2 := fun z => (V.cont_Y.comp (by fun_prop : Continuous fun t : ℝ => (t, z.1, z.2))).pow 2
  have h1 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => con V ^ 2 * wt z.2) ((boxMeasure L).prod (uniformState ε b g)) := (hS.weight.const_mul _).comp_snd _
  have h2 := continuousOn_of_dominated (F := fun t (z : ℝ × (ℝ × Mom (n + 1))) => V.Y t z.1 z.2 ^ 2) (s := Icc 0 t₁) (fun t _ => (c1 t).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun z => Y_sq_wt V ht z.1 z.2) h1 (Eventually.of_forall fun z => (c2 z).continuousOn)
  exact h2

/-- The constant quadratic form, for functions of time alone. -/
theorem quad_const {a ad add e ed W : ℝ → ℝ} {l D : ℝ} (hb : b ≠ 0) (ht₁ : 0 ≤ t₁) (ha : ∀ t, HasDerivAt a (ad t) t) (had : ∀ t, HasDerivAt ad (add t) t)
    (ce : Continuous e) (he : ∀ t ∈ Ioo 0 t₁, HasDerivAt e (ed t) t) (cW : ContinuousOn W (Icc 0 t₁))
    (hW : ∀ t ∈ Ioo 0 t₁, HasDerivAt W (-b * (l * e t * ed t + ad t * (l * add t + D * a t))) t) :
    l * (ad 0 ^ 2 + e 0 ^ 2) / 2 + D * a 0 ^ 2 / 2 + 1 / b * W 0 = l * (ad t₁ ^ 2 + e t₁ ^ 2) / 2 + D * a t₁ ^ 2 / 2 + 1 / b * W t₁ := by
  have ca : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have cad : Continuous ad := continuous_iff_continuousAt.2 fun t => (had t).continuousAt
  refine eq_of_deriv_zero (f := fun t => l * (ad t ^ 2 + e t ^ 2) / 2 + D * a t ^ 2 / 2 + 1 / b * W t) ht₁
    ((by fun_prop : Continuous fun t => l * (ad t ^ 2 + e t ^ 2) / 2 + D * a t ^ 2 / 2).continuousOn.add (continuousOn_const.mul cW)) fun t ht => ?_
  have h3 := ((((had t).fun_pow 2).add ((he t ht).fun_pow 2)).const_mul l).div_const 2
  have h4 := (((ha t).fun_pow 2).const_mul D).div_const 2
  refine ((h3.add h4).add ((hW t ht).const_mul (1 / b))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

include hS hL hκ in
/-- **The quadratic form of the linear solution is constant.** Its value is known at the end, where the state is `A = cos κx`. -/
theorem form_conserved (hlam : 0 < lam) (ht₁ : 0 ≤ t₁) :
    lam ^ 2 * (V.ad 0 ^ 2 + V.e 0 ^ 2) / 2 + ((κ * lam) ^ 2 - S) * V.a 0 ^ 2 / 2 + 1 / b * sqY V L 0 = ((κ * lam) ^ 2 - S) / 2 := by
  have hκ0 := (box_wave hL hκ).1
  have h5 : sqY V L t₁ = 0 := by simp [sqY, V.end_Y]
  have h2 := quad_const (l := lam ^ 2) (D := (κ * lam) ^ 2 - S) hS.b_pos.ne' ht₁ V.deriv_a V.deriv_ad V.cont_e (fun t ht => (deriv_e hS V hκ0 hlam ht).1)
    (continuousOn_sqY hS V hL) fun t ht => hasDerivAt_sqY hS V hL hκ hκ0 hlam ht
  rw [h2, h5, V.end_a, V.end_ad, V.end_e]
  ring

end WeibelThreshold.OptNL
