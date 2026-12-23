-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearBracket.lean - the nonlinear estimate: the rate of change of the pairing is small compared with the deviation
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearRate

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L m : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-! ### The test function against the uniform state -/

section Test

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁)

/-- Bounds for the coefficients of the linear solution on `[0, t₁]`. -/
theorem exists_coeff_bound (hκ0 : 0 < κ) (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ t ∈ Icc 0 t₁, |V.ad t| ≤ G ∧ |edot V t / κ| ≤ G ∧ ∀ x q, |velZ ε q.2 q.1 * zf V t x q| ≤ G * wt q ∧ |velW ε 0 q.2 q.1 * zf V t x q| ≤ G * wt q := by
  have cad : Continuous V.ad := continuous_iff_continuousAt.2 fun t => (V.deriv_ad t).continuousAt
  obtain ⟨C1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (cad.continuousOn (s := Icc 0 t₁))
  obtain ⟨C2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_edot hS V).div_const κ)
  obtain ⟨C3, h3⟩ := isCompact_Icc.exists_bound_of_continuousOn (V.cont_e.continuousOn (s := Icc 0 t₁))
  have hb := hS.b_pos
  have hc := con_nonneg V
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have a3 : 0 ≤ b / κ * |C3| := by positivity
  refine ⟨1 + |C1| + |C2| + (con V + b / κ * |C3|), by linarith, fun t ht => ⟨((h1 t ht).trans (le_abs_self _)).trans (by linarith), ((h2 t ht).trans (le_abs_self _)).trans (by linarith), fun x q => ?_⟩⟩
  have he : |b / κ * V.e t * Real.cos (κ * x)| ≤ b / κ * |C3| := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < b / κ)]
    have h4 := mul_le_mul_of_nonneg_left ((h3 t ht).trans (le_abs_self C3)) (by positivity : 0 ≤ b / κ)
    have h5 := mul_le_mul h4 (Real.abs_cos_le_one (κ * x)) (abs_nonneg _) a3
    rwa [mul_one] at h5
  have hw0 := zero_le_one.trans (one_le_wt q)
  obtain ⟨-, -, -, -, -, -, s1, s2⟩ := small_le_wt q.1 q.2
  have key : ∀ v Yv : ℝ, |v| ≤ wt q → |Yv| ≤ con V * wt q → Yv = v * V.Y t x q → |v * zf V t x q| ≤ (1 + |C1| + |C2| + (con V + b / κ * |C3|)) * wt q := fun v Yv hv hY hYv => by
    have h4 : v * zf V t x q = Yv - v * (b / κ * V.e t * Real.cos (κ * x)) := by rw [hYv, zf]; ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h5 := mul_le_mul hv he (abs_nonneg _) hw0
    have h6 : 0 ≤ (1 + |C1| + |C2|) * wt q := by positivity
    linarith
  exact ⟨key _ _ ((hS.velZ_le _ _).trans s1) (vzY_wt hS V ht x q) rfl, key _ _ ((hS.velW_le _ _ _).trans s2) (v0Y_wt hS V ht x q) rfl⟩

include hS in
theorem int_vz_zf {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) :
    ∫ q, velZ ε q.2 q.1 * zf V t x q ∂uniformState ε b g = (lam ^ 2 * V.add t + ((κ * lam) ^ 2 - S) * V.a t) * Real.cos (κ * x) := by
  have := hS.facts.prob
  have h1 : ∀ q : ℝ × Mom (n + 1), velZ ε q.2 q.1 * zf V t x q = velZ ε q.2 q.1 * V.Y t x q - b / κ * V.e t * Real.cos (κ * x) * velZ ε q.2 q.1 := fun q => by unfold zf; ring
  simp only [h1]
  rw [integral_sub (int_vzY hS V ht x) ((hS.facts.mem_z.integrable one_le_two).const_mul _), integral_const_mul, hS.facts.mean_z, currentZ_eq hS V ht x]
  ring

include hS in
theorem int_v0_zf (hκ0 : 0 < κ) (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Ioo 0 t₁) (x : ℝ) :
    ∫ q, velW ε 0 q.2 q.1 * zf V t x q ∂uniformState ε b g = lam ^ 2 * edot V t * Real.sin (κ * x) := by
  have := hS.facts.prob
  have h1 : ∀ q : ℝ × Mom (n + 1), velW ε 0 q.2 q.1 * zf V t x q = velW ε 0 q.2 q.1 * V.Y t x q - b / κ * V.e t * Real.cos (κ * x) * velW ε 0 q.2 q.1 := fun q => by unfold zf; ring
  simp only [h1]
  rw [integral_sub (int_v0Y hS V (Ioo_subset_Icc_self ht) x) (((hS.facts.mem_w 0).integrable one_le_two).const_mul _), integral_const_mul, hS.integral_velW, mul_zero, sub_zero]
  exact (deriv_e hS V hκ0 hlam ht).2 x

end Test

/-! ### The two remaining moments -/

section Moments

variable (hS : Setting n ε h k b g S) (hL : 0 < L) (hκ : κ = 2 * π / L) (hN : Near ε b g L lam I Φ ρ t₁ m) {t : ℝ} (ht : t ∈ Icc 0 t₁) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)

/-- The bound for the tail terms. -/
noncomputable def tailBound (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (R θ m : ℝ) : ℝ :=
  θ / 2 * m ^ 2 + (4 * tail ε b g R + 2 * (1 + R ^ 2) * m ^ 2) / θ + b * m * tail ε b g R

/-- The current that the cutoff leaves out, minus its linear value. -/
noncomputable def restZ (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (S L κ R : ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * velZ ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z ∂phaseMeasure volume g L
    - ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) ∂phaseMeasure volume g L
    - S * ∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L

/-- The charge that the cutoff leaves out. -/
noncomputable def restQ (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (L κ R : ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * 1 * ρ t z ∂phaseMeasure volume g L
    - ∫ z : ℝ × ℝ × Mom (n + 1), Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) ∂phaseMeasure volume g L

include hS hL hN ht in
/-- Integrability of `cos · v · (ρ - ρ⁰(1 + b v_z A))` for a factor `v` of at most linear growth. -/
theorem int_dev {v : ℝ × ℝ × Mom (n + 1) → ℝ} (cv : Continuous v) (hv : ∀ z, |v z| ≤ 1 + |z.1|) :
    Integrable (fun z => v z * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)) (phaseMeasure volume g L) := by
  have cA : Continuous (Φ.A t) := hN.sol.smooth_A.cont (hN.sub ht)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hN.A_le t ht 0)
  have hb := hS.b_pos
  have cz : Continuous fun z : ℝ × ℝ × Mom (n + 1) => velZ ε z.2.2 z.1 := hS.kin.continuous_velZ_prod.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2))
  have e1 : ∀ z : ℝ × ℝ × Mom (n + 1), 1 + |z.1| ≤ 2 * (1 + z.1 ^ 2) := fun z => by nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]
  have i1 := (hN.dens ht).int hS hL cv.measurable (C := 2) fun z => (hv z).trans (e1 z)
  have i2 := (hS.dens_ref hL).int hS hL (cv.mul (continuous_const.add ((continuous_const.mul cz).mul (cA.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => z.2.1))))).measurable
    (φ := fun z => v z * (1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1)) (C := 2 * (1 + b * m)) fun z => by
      have h1 : |1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1| ≤ 1 + b * m * |z.1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_mul, abs_of_pos hb]
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hS.velZ_le z.2.2 z.1) hb.le) (hN.A_le t ht z.2.1) (abs_nonneg _) (by positivity)
        linarith
      have h3 := mul_le_mul (hv z) h1 (abs_nonneg _) (by positivity)
      rw [abs_mul]
      refine h3.trans ?_
      have h4 : 0 ≤ b * m := by positivity
      have h5 := e1 z
      have h6 : |z.1| * (1 + |z.1|) ≤ 2 * (1 + z.1 ^ 2) := by nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]
      nlinarith [mul_le_mul_of_nonneg_left h6 h4]
  refine (i1.sub i2).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, shifted, ref]
  ring

include hS hL hN ht in
theorem int_wave {φ : ℝ × ℝ × Mom (n + 1) → ℝ} (cφ : Continuous φ) (hφ : ∀ z, |φ z| ≤ 1 + m + |z.1|) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * φ z * ρ t z) (phaseMeasure volume g L) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hN.A_le t ht 0)
  refine (hN.dens ht).int hS hL ((by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1)).mul cφ).measurable (C := 2 + m) fun z => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ((hφ z).trans ?_)
  have h3 : 0 ≤ m * z.1 ^ 2 := by positivity
  nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]

include hS hL hκ in
/-- `∫ cos f₀ = 0`. -/
theorem wave_ref : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * Real.cos (κ * z.2.1)) (phaseMeasure volume g L) ∧
    ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * Real.cos (κ * z.2.1) ∂phaseMeasure volume g L = 0 := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have hi : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => Real.cos (κ * z.1)) ((boxMeasure L).prod (uniformState ε b g)) :=
    (integrable_boxMeasure (f := fun x => Real.cos (κ * x)) (by fun_prop)).comp_fst _
  obtain ⟨h1, h2⟩ := hS.phase_integral hL hi
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_fun_fst (μ := boxMeasure L) (ν := uniformState ε b g) (f := fun x => Real.cos (κ * x)), integral_cos_box hL hκ, smul_zero]

include hS hL hκ hN ht hR hθ in
/-- The charge outside of the cutoff is small. -/
theorem restQ_le : |restQ ε b g L κ R Φ ρ t| ≤ tailBound ε b g R θ m := by
  have := hS.prob
  have hb := hS.b_pos
  have cA : Continuous (Φ.A t) := hN.sol.smooth_A.cont (hN.sub ht)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hN.A_le t ht 0)
  have hr := hN.dens ht
  obtain ⟨hdi, hd⟩ := hN.dist t ht
  have cc : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) := by fun_prop
  have cχ : Continuous fun z : ℝ × ℝ × Mom (n + 1) => cut R (z.1, z.2.2) := (continuous_cut R).comp (by fun_prop)
  have i1 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * 1 * ρ t z) (phaseMeasure volume g L) :=
    int_wave hS hL hN ht continuous_const fun z => by rw [abs_one]; linarith [abs_nonneg z.1]
  have i2 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)) (phaseMeasure volume g L) :=
    int_dev hS hL hN ht (cc.mul (cχ.mul continuous_const)) fun z => by
      rw [abs_mul, mul_one, abs_of_nonneg (cut_nonneg _ _)]
      exact (mul_le_one₀ (Real.abs_cos_le_one _) (cut_nonneg _ _) (cut_le_one _ _)).trans (by linarith [abs_nonneg z.1])
  -- two integrals that are zero
  obtain ⟨i3, e3⟩ := hS.integral_mean_z hL (A := fun x => Real.cos (κ * x) * Φ.A t x) (by fun_prop)
  obtain ⟨i4, e4⟩ := wave_ref hS hL hκ
  have e5 : restQ ε b g L κ R Φ ρ t = ∫ z : ℝ × ℝ × Mom (n + 1), (Real.cos (κ * z.2.1) * 1 * ρ t z
      - Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)
      - (b * (ref ε b z * (Real.cos (κ * z.2.1) * Φ.A t z.2.1 * velZ ε z.2.2 z.1)) + ref ε b z * Real.cos (κ * z.2.1))) ∂phaseMeasure volume g L := by
    have i12 := i1.sub i2
    have i34 := (i3.const_mul b).add i4
    have h1 := integral_sub' i12 i34
    rw [integral_sub' i1 i2, integral_add' (i3.const_mul b) i4, integral_const_mul, e3, e4, mul_zero, add_zero, sub_zero] at h1
    exact h1.symm
  obtain ⟨j1, f1⟩ := hr.dev_tail_le hS hL R hdi (v := fun _ => 1) measurable_const (fun z => by nlinarith [sq_nonneg z.1]) hθ
  obtain ⟨j2, f2⟩ := tail_ref hS hL R
  rw [e5]
  refine abs_integral_le_integral_abs.trans ((integral_mono (((i1.sub i2).sub ((i3.const_mul b).add i4))).abs (j1.add (j2.const_mul (b * m))) fun z => ?_).trans ?_)
  · have hc := Real.abs_cos_le_one (κ * z.2.1)
    have h1 := one_sub_cut_le hR (z.1, z.2.2)
    have h2 := cut_le_one R (z.1, z.2.2)
    have h0 := far_nonneg R (z.1, z.2.2)
    have hr0 := (hS.ref_pos z).le
    have hA := hN.A_le t ht z.2.1
    have h3 : Real.cos (κ * z.2.1) * 1 * ρ t z - Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * 1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)
        - (b * (ref ε b z * (Real.cos (κ * z.2.1) * Φ.A t z.2.1 * velZ ε z.2.2 z.1)) + ref ε b z * Real.cos (κ * z.2.1))
        = Real.cos (κ * z.2.1) * ((1 - cut R (z.1, z.2.2)) * (ρ t z - ref ε b z) - (1 - cut R (z.1, z.2.2)) * (b * (velZ ε z.2.2 z.1 * Φ.A t z.2.1) * ref ε b z)) := by
      simp only [shifted, ref]
      ring
    change |_ - _ - (_ + _)| ≤ far R (z.1, z.2.2) * |(1 : ℝ)| * |ρ t z - ref ε b z| + b * m * (far R (z.1, z.2.2) * (1 + z.1 ^ 2) * ref ε b z)
    rw [h3, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - cut R (z.1, z.2.2)), abs_one, mul_one]
    refine add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) ?_
    have h4 : |velZ ε z.2.2 z.1 * Φ.A t z.2.1| ≤ (1 + z.1 ^ 2) * m := by
      rw [abs_mul]
      refine mul_le_mul ((hS.velZ_le _ _).trans ?_) hA (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]
    have h5 : |b * (velZ ε z.2.2 z.1 * Φ.A t z.2.1) * ref ε b z| ≤ b * ((1 + z.1 ^ 2) * m) * ref ε b z := by
      rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hb.le) hr0
    have h6 := mul_le_mul h1 h5 (abs_nonneg _) h0
    linarith
  · rw [integral_add' j1 (j2.const_mul _), integral_const_mul, tailBound]
    have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ θ / 2)
    have h2 : 2 * (1 + R ^ 2) * ∫ z, sqd (ρ t z) (ref ε b z) ∂phaseMeasure volume g L ≤ 2 * (1 + R ^ 2) * m ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
    have h3 := div_le_div_of_nonneg_right (add_le_add (le_refl (4 * tail ε b g R)) h2) hθ.le
    have h4 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ b * m)
    linarith

include hS hL in
/-- The linear current of the potential in the uniform state. -/
theorem wave_source {A : ℝ → ℝ} (cA : Continuous A) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ref ε b z * (A z.2.1 * Real.cos (κ * z.2.1) * (b * velZ ε z.2.2 z.1 ^ 2 - deriv (velZ ε z.2.2) z.1))) (phaseMeasure volume g L) ∧
      ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (A z.2.1 * Real.cos (κ * z.2.1) * (b * velZ ε z.2.2 z.1 ^ 2 - deriv (velZ ε z.2.2) z.1)) ∂phaseMeasure volume g L
        = S * ∫ x, A x * Real.cos (κ * x) ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have := hS.facts.prob
  have i1 : Integrable (fun q : ℝ × Mom (n + 1) => b * velZ ε q.2 q.1 ^ 2 - deriv (velZ ε q.2) q.1) (uniformState ε b g) := (hS.facts.mem_z.integrable_sq.const_mul b).sub hS.facts.shift
  have hi : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => A z.1 * Real.cos (κ * z.1) * (b * velZ ε z.2.2 z.2.1 ^ 2 - deriv (velZ ε z.2.2) z.2.1)) ((boxMeasure L).prod (uniformState ε b g)) :=
    (integrable_boxMeasure (f := fun x => A x * Real.cos (κ * x)) (by fun_prop)).mul_prod i1
  obtain ⟨h1, h2⟩ := hS.phase_integral hL hi
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_prod_mul (fun x => A x * Real.cos (κ * x)) (fun q : ℝ × Mom (n + 1) => b * velZ ε q.2 q.1 ^ 2 - deriv (velZ ε q.2) q.1),
    integral_sub (hS.facts.mem_z.integrable_sq.const_mul b) hS.facts.shift, integral_const_mul, hS.facts.source, mul_comm]

include hS in
/-- The pointwise form of the remaining current. -/
theorem restZ_point (hR : 0 < R) {A r c : ℝ} (hc : |c| ≤ 1) (hA : |A| ≤ m) (P x : ℝ) (w : Mom (n + 1)) :
    |c * velZ ε w (P - A) * r - c * (cut R (P, w) * velZ ε w P) * (r - gibbsAt volume ε b P w * (1 + b * velZ ε w P * A))
        - (gibbsAt volume ε b P w * (A * c * (b * velZ ε w P ^ 2 - deriv (velZ ε w) P)) + gibbsAt volume ε b P w * (c * velZ ε w P))|
      ≤ far R (P, w) * |velZ ε w P| * |r - gibbsAt volume ε b P w| + m * |r - gibbsAt volume ε b P w| + 6 * m ^ 2 * gibbsAt volume ε b P w
        + b * m * (far R (P, w) * (1 + P ^ 2) * gibbsAt volume ε b P w) := by
  have hb := hS.b_pos
  have h1 := one_sub_cut_le hR (P, w)
  have h2 := cut_le_one R (P, w)
  have h0 := far_nonneg R (P, w)
  have hr0 : 0 ≤ gibbsAt volume ε b P w := (gibbsAt_pos hS.law P w).le
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hA
  have hs := (hS.slope w P A).trans hA
  have hq := hS.quad w P A
  have hv := hS.velZ_le w P
  have hv2 : velZ ε w P ^ 2 ≤ 1 + P ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs, sq_abs] at this
    linarith
  generalize gibbsAt volume ε b P w = r₀ at *
  generalize velZ ε w (P - A) = u at *
  generalize deriv (velZ ε w) P = d at *
  generalize velZ ε w P = v at *
  generalize cut R (P, w) = χ at *
  generalize far R (P, w) = f at *
  have h3 : c * u * r - c * (χ * v) * (r - r₀ * (1 + b * v * A)) - (r₀ * (A * c * (b * v ^ 2 - d)) + r₀ * (c * v))
      = c * ((1 - χ) * v * (r - r₀) + (u - v) * (r - r₀) + (u - v + A * d) * r₀ - (1 - χ) * (b * (v ^ 2 * A) * r₀)) := by ring
  rw [h3, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ((abs_sub _ _).trans ?_)
  have k1 : |(1 - χ) * v * (r - r₀)| ≤ f * |v| * |r - r₀| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ)]
    gcongr
  have k2 : |(u - v) * (r - r₀)| ≤ m * |r - r₀| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have k3 : |(u - v + A * d) * r₀| ≤ 6 * m ^ 2 * r₀ := by
    rw [abs_mul, abs_of_nonneg hr0]
    refine mul_le_mul_of_nonneg_right (hq.trans ?_) hr0
    have := pow_le_pow_left₀ (abs_nonneg _) hA 2
    rw [sq_abs] at this
    linarith
  have k4 : |(1 - χ) * (b * (v ^ 2 * A) * r₀)| ≤ b * m * (f * (1 + P ^ 2) * r₀) := by
    have h5 : |b * (v ^ 2 * A) * r₀| ≤ b * ((1 + P ^ 2) * m) * r₀ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg hr0, abs_of_nonneg (sq_nonneg v)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hv2 hA (abs_nonneg _) (by positivity)) hb.le) hr0
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ)]
    have h6 := mul_le_mul h1 h5 (abs_nonneg _) h0
    linarith
  have k5 := (abs_add_le ((1 - χ) * v * (r - r₀) + (u - v) * (r - r₀)) ((u - v + A * d) * r₀)).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

include hS hL hκ hN ht hR hθ in
/-- The current outside of the cutoff is small. -/
theorem restZ_le (hm : 0 < m) : |restZ ε b g S L κ R Φ ρ t| ≤ tailBound ε b g R θ m + 9 * m ^ 2 := by
  have := hS.prob
  have hb := hS.b_pos
  have cA : Continuous (Φ.A t) := hN.sol.smooth_A.cont (hN.sub ht)
  have hr := hN.dens ht
  obtain ⟨hdi, hd⟩ := hN.dist t ht
  have cc : Continuous fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) := by fun_prop
  have cχ : Continuous fun z : ℝ × ℝ × Mom (n + 1) => cut R (z.1, z.2.2) := (continuous_cut R).comp (by fun_prop)
  have cz : Continuous fun z : ℝ × ℝ × Mom (n + 1) => velZ ε z.2.2 z.1 := hS.kin.continuous_velZ_prod.comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2))
  have i1 := (wave_moment hS hL hκ hN ht hS.kin.continuous_velZ fun w p => (hS.velZ_le w p).trans (by linarith)).1
  have i2 : Integrable (fun z : ℝ × ℝ × Mom (n + 1) => Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)) (phaseMeasure volume g L) :=
    int_dev hS hL hN ht (cc.mul (cχ.mul cz)) fun z => by
      rw [abs_mul, abs_mul, abs_of_nonneg (cut_nonneg _ _)]
      refine (mul_le_of_le_one_left (mul_nonneg (cut_nonneg _ _) (abs_nonneg _)) (Real.abs_cos_le_one _)).trans ((mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _)).trans ?_)
      linarith [hS.velZ_le z.2.2 z.1]
  obtain ⟨i3, e3⟩ := wave_source (κ := κ) hS hL cA
  obtain ⟨i4, e4⟩ := hS.integral_mean_z hL (A := fun x => Real.cos (κ * x)) (by fun_prop)
  have i34 := i3.add i4
  have e5 : restZ ε b g S L κ R Φ ρ t = ∫ z : ℝ × ℝ × Mom (n + 1), (Real.cos (κ * z.2.1) * velZ ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z
      - Real.cos (κ * z.2.1) * (cut R (z.1, z.2.2) * velZ ε z.2.2 z.1) * (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2)
      - (ref ε b z * (Φ.A t z.2.1 * Real.cos (κ * z.2.1) * (b * velZ ε z.2.2 z.1 ^ 2 - deriv (velZ ε z.2.2) z.1)) + ref ε b z * (Real.cos (κ * z.2.1) * velZ ε z.2.2 z.1)))
        ∂phaseMeasure volume g L := by
    have h1 := integral_sub' (i1.sub i2) i34
    rw [integral_sub' i1 i2, integral_add' i3 i4, e3, e4, add_zero] at h1
    exact h1.symm
  obtain ⟨j1, f1⟩ := hr.dev_tail_le hS hL R hdi cz.measurable (fun z => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hS.velZ_le z.2.2 z.1) 2
    rw [sq_abs, sq_abs] at this
    linarith) hθ
  obtain ⟨j2, f2⟩ := tail_ref hS hL R
  obtain ⟨j3, f3⟩ := hr.dev_le hS hL hdi (one_div_pos.2 hm)
  obtain ⟨j4, f4⟩ := density_mass hL (hS.dens_ref (g := g) hL).meas (hS.dens_ref (g := g) hL).nonneg (hS.dens_ref hL).mass
  rw [e5]
  have j := ((j1.add (j3.const_mul m)).add (j4.const_mul (6 * m ^ 2))).add (j2.const_mul (b * m))
  refine abs_integral_le_integral_abs.trans ((integral_mono ((i1.sub i2).sub i34).abs j fun z =>
    restZ_point hS hR (Real.abs_cos_le_one _) (hN.A_le t ht z.2.1) z.1 z.2.1 z.2.2).trans ?_)
  rw [integral_add' ((j1.add (j3.const_mul m)).add (j4.const_mul (6 * m ^ 2))) (j2.const_mul (b * m)), integral_add' (j1.add (j3.const_mul m)) (j4.const_mul (6 * m ^ 2)),
    integral_add' j1 (j3.const_mul m), integral_const_mul, integral_const_mul, integral_const_mul, f4, tailBound]
  have h1 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ θ / 2)
  have h2 : 2 * (1 + R ^ 2) * ∫ z, sqd (ρ t z) (ref ε b z) ∂phaseMeasure volume g L ≤ 2 * (1 + R ^ 2) * m ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
  have h3 := div_le_div_of_nonneg_right (add_le_add (le_refl (4 * tail ε b g R)) h2) hθ.le
  have h4 := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ b * m)
  have h5 := mul_le_mul_of_nonneg_left (f3.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) le_rfl)) hm.le
  have h6 : m * (1 / m / 2 * m ^ 2 + 2 / (1 / m)) = 5 / 2 * m ^ 2 := by field_simp; ring
  rw [h6] at h5
  nlinarith [sq_nonneg m]

end Moments

end WeibelThreshold.OptNL
