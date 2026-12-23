-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBessel1.lean - drifting relativistic beams: derivatives of the moments in the drift and in the coldness, and their algebraic relations
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymDefs

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u : ℝ}

/-! ### Two bounds for the exponent -/

/-- In the frame of the beam the energy is at least `1`: `√(1 - u²) ≤ M - u P`. -/
theorem sqrt_le_relMass_sub (hu : |u| < 1) (P : ℝ) : √(1 - u ^ 2) ≤ relMass P - u * P := by
  have h1 : 0 ≤ relMass P - u * P := by
    have h2 : u * P ≤ |u| * |P| := by rw [← abs_mul]; exact le_abs_self _
    have h3 := abs_le_relMass P
    have h4 : |u| * |P| ≤ 1 * |P| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg P)
    linarith
  refine Real.sqrt_le_iff.2 ⟨h1, ?_⟩
  have h2 := relMass_sq P
  nlinarith [sq_nonneg (P - u * relMass P)]

theorem relMass_sub_nonneg (hu : |u| < 1) (P : ℝ) : 0 ≤ relMass P - u * P := (Real.sqrt_nonneg _).trans (sqrt_le_relMass_sub hu P)

theorem relMass_sub_le (hu : |u| < 1) (P : ℝ) : relMass P - u * P ≤ 2 * relMass P := by
  have h2 : -(u * P) ≤ |u| * |P| := by rw [← abs_mul]; exact neg_le_abs _
  have h3 := abs_le_relMass P
  have h4 : |u| * |P| ≤ 1 * |P| := mul_le_mul_of_nonneg_right hu.le (abs_nonneg P)
  linarith

theorem jexp_le_add (hb : 0 < b) {v r : ℝ} (hv : |v| ≤ r) (P : ℝ) : jexp b v P ≤ jexp b r P + jexp b (-r) P := by
  have h1 : v * P ≤ r * |P| := by
    have h2 : v * P ≤ |v| * |P| := by rw [← abs_mul]; exact le_abs_self _
    exact h2.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg P))
  rcases abs_cases P with ⟨h2, -⟩ | ⟨h2, -⟩
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (jexp_pos b (-r) P).le)
    rw [h2] at h1
    nlinarith
  · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (jexp_pos b r P).le)
    rw [h2] at h1
    nlinarith

theorem jexp_anti (hu : |u| < 1) {c d : ℝ} (hcd : c ≤ d) (P : ℝ) : jexp d u P ≤ jexp c u P := by
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right hcd (relMass_sub_nonneg hu P)
  linarith

/-! ### Derivatives under the integral -/

/-- Derivative of a moment with respect to the drift. -/
theorem hasDerivAt_mom_drift (hb : 0 < b) (hu : |u| < 1) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ P, |f P| ≤ C * relMass P) :
    HasDerivAt (fun v => mom b v f) (b * mom b u (fun P => P * f P)) u := by
  set r : ℝ := (1 + |u|) / 2 with hr
  have hur : |u| < r := by rw [hr]; linarith
  have hr1 : |r| < 1 := by
    rw [abs_of_pos ((abs_nonneg u).trans_lt hur), hr]
    linarith
  have hr1n : |-r| < 1 := by rwa [abs_neg]
  have hd : ∀ P v : ℝ, HasDerivAt (fun v => f P * jexp b v P) (f P * (b * P * jexp b v P)) v := by
    intro P v
    have h1 : HasDerivAt (fun v : ℝ => -b * (relMass P - v * P)) (b * P) v := by
      have h2 := (((hasDerivAt_id v).mul_const P).const_sub (relMass P)).const_mul (-b)
      refine h2.congr_deriv ?_
      ring
    refine (h1.exp.const_mul (f P)).congr_deriv ?_
    simp only [jexp]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := u) (s := Metric.ball 0 r)
    (F := fun v P => f P * jexp b v P) (F' := fun v P => f P * (b * P * jexp b v P))
    (bound := fun P => b * C * (relMass P ^ 2 * jexp b r P + relMass P ^ 2 * jexp b (-r) P))
    (Metric.isOpen_ball.mem_nhds (by simpa using hur))
    (Eventually.of_forall fun v => (hf.mul (continuous_jexp b v)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_).2
  · refine h.congr_deriv ?_
    rw [mom, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only
    ring
  · refine integrable_mul_jexp hb hu hf (C := C) fun P => (hC P).trans ?_
    have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC P)) (relMass_pos P)
    exact mul_le_mul_of_nonneg_left (relMass_le_sq P) h0
  · exact (hf.mul ((continuous_const.mul continuous_id).mul (continuous_jexp b u))).aestronglyMeasurable
  · refine Eventually.of_forall fun P v hv => ?_
    have hv' : |v| ≤ r := by simpa using (Metric.mem_ball.1 hv).le
    have h1 := jexp_le_add hb hv' P
    have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC P)) (relMass_pos P)
    have h2 := abs_le_relMass P
    have h3 := relMass_pos P
    calc ‖f P * (b * P * jexp b v P)‖ = |f P| * (b * |P| * jexp b v P) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (jexp_pos b v P)]
      _ ≤ C * relMass P * (b * relMass P * (jexp b r P + jexp b (-r) P)) := by
          have h4 := hC P
          have h5 := jexp_pos b v P
          gcongr
      _ = _ := by ring
  · exact ((integrable_sq_jexp hb hr1).add (integrable_sq_jexp hb hr1n)).const_mul _
  · exact Eventually.of_forall fun P v _ => hd P v

/-- Derivative of a moment with respect to the coldness `b`. -/
theorem hasDerivAt_mom_cold (hb : 0 < b) (hu : |u| < 1) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ P, |f P| ≤ C * relMass P) :
    HasDerivAt (fun c => mom c u f) (-mom b u (fun P => (relMass P - u * P) * f P)) b := by
  have hMc := continuous_relMass
  have hb2 : 0 < b / 2 := by positivity
  have hd : ∀ P c : ℝ, HasDerivAt (fun c => f P * jexp c u P) (f P * (-(relMass P - u * P) * jexp c u P)) c := by
    intro P c
    have h1 : HasDerivAt (fun c : ℝ => -c * (relMass P - u * P)) (-(relMass P - u * P)) c := by
      refine ((hasDerivAt_id c).neg.mul_const (relMass P - u * P)).congr_deriv ?_
      ring
    refine (h1.exp.const_mul (f P)).congr_deriv ?_
    simp only [jexp]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := b) (s := Ioi (b / 2))
    (F := fun c P => f P * jexp c u P) (F' := fun c P => f P * (-(relMass P - u * P) * jexp c u P))
    (bound := fun P => 2 * C * (relMass P ^ 2 * jexp (b / 2) u P))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun c => (hf.mul (continuous_jexp c u)).aestronglyMeasurable)
    ?_ ?_ ?_ ?_ ?_).2
  · refine h.congr_deriv ?_
    rw [mom, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only
    ring
  · refine integrable_mul_jexp hb hu hf (C := C) fun P => (hC P).trans ?_
    have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC P)) (relMass_pos P)
    exact mul_le_mul_of_nonneg_left (relMass_le_sq P) h0
  · have := continuous_jexp b u
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun P c hc => ?_
    have h1 := jexp_anti hu (le_of_lt hc) P
    have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC P)) (relMass_pos P)
    have h2 := relMass_sub_le hu P
    have h3 := relMass_pos P
    have h6 := relMass_sub_nonneg hu P
    calc ‖f P * (-(relMass P - u * P) * jexp c u P)‖ = |f P| * ((relMass P - u * P) * jexp c u P) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg h6, abs_of_pos (jexp_pos c u P)]
      _ ≤ C * relMass P * (2 * relMass P * jexp (b / 2) u P) := by
          have h4 := hC P
          have h5 := jexp_pos c u P
          gcongr
      _ = _ := by ring
  · exact (integrable_sq_jexp hb2 hu).const_mul _
  · exact Eventually.of_forall fun P c _ => hd P c

/-! ### Relations between the moments -/

/-- `∫ (P/M) e = u ∫ e`. -/
theorem mom_quot (hb : 0 < b) (hu : |u| < 1) : mom b u (fun P => P * (relMass P)⁻¹) = u * mom b u (fun _ => 1) := by
  have h := mom_parts hb hu (f := fun _ => 1) (f' := fun _ => 0) (fun P => hasDerivAt_const P 1) continuous_const (C := 1) (C' := 0)
    (fun P => by simpa using one_le_relMass_sq P) (fun P => by simp)
  have hq : Continuous fun P => P * (relMass P)⁻¹ := continuous_id.mul (continuous_relMass.inv₀ fun P => (relMass_pos P).ne')
  have i1 : Integrable fun P => P * (relMass P)⁻¹ * jexp b u P := integrable_mul_jexp hb hu hq (C := 1) fun P => by
    rw [← div_eq_mul_inv, one_mul]
    exact (abs_div_relMass_le P).trans (one_le_relMass_sq P)
  have h2 : mom b u (fun P => 0 - b * (P / relMass P - u) * 1) = -b * (mom b u (fun P => P * (relMass P)⁻¹) - u * mom b u (fun _ => 1)) := by
    unfold mom
    rw [← integral_const_mul, ← integral_sub i1 ((int_one hb hu).const_mul u), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only
    ring
  rw [h2] at h
  have h3 := (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hb.ne')
  linarith

/-- `N = γ² (2 T I₀ + J)`. -/
theorem jnorm_relation (hb : 0 < b) (hu : |u| < 1) :
    (1 - u ^ 2) * jnorm b u = 2 / b * mom b u (fun _ => 1) + mom b u (fun P => (relMass P)⁻¹) := by
  have e1 := mom_drift hb hu
  have e2 := mom_parts_one hb hu
  rw [jnorm_eq hb hu]
  set I0 := mom b u (fun _ => 1)
  set I1 := mom b u relMass
  set J := mom b u (fun P => (relMass P)⁻¹)
  set K := mom b u (fun P => P)
  rw [e1] at e2
  field_simp at e2 ⊢
  linear_combination -e2

theorem mom_inv_pos (hb : 0 < b) (hu : |u| < 1) : 0 < mom b u fun P => (relMass P)⁻¹ := by
  have h0 := mom_one_pos hb hu
  have h1 := mom_mass_pos hb hu
  have h2 := mom_cauchy hb hu
  exact pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos h0 2) h2) h1.le

/-- `∫ (T + M) P e = T u γ² (4 T N + I₀) / T`: the momentum of the beam. -/
theorem mom_flux (hb : 0 < b) (hu : |u| < 1) :
    (1 - u ^ 2) * (1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P)) = u * (4 / b * jnorm b u + mom b u (fun _ => 1)) := by
  have e1 := mom_drift hb hu
  have e2 := mom_parts_one hb hu
  have e3 := mom_parts_two hb hu
  have e4 := mom_parts_three hb hu
  rw [jnorm_eq hb hu]
  set I0 := mom b u (fun _ => 1)
  set I1 := mom b u relMass
  set J := mom b u (fun P => (relMass P)⁻¹)
  set K := mom b u (fun P => P)
  set L := mom b u (fun P => P * relMass P)
  set N := mom b u (fun P => relMass P ^ 2)
  set T := 1 / b with hT
  have hbT : b * T = 1 := by rw [hT]; field_simp
  have h4 : 4 / b = 4 * T := by rw [hT]; ring
  have hJ : J = (1 - u ^ 2) * I1 - T * (1 + u ^ 2) * I0 := by
    linear_combination T * e2 + (I1 - J - u * K) * hbT - u * e1
  have hL : (1 - u ^ 2) * L = u * ((4 * T - T * (1 - u ^ 2)) * I1 + (1 + T ^ 2 * (3 + u ^ 2)) * I0) := by
    linear_combination -T * e3 - u * T * e4 + (-L + u * N - u * (N - I0 - u * L)) * hbT + 2 * T * e1 - u * T * hJ
  rw [h4]
  linear_combination hL + T * (1 - u ^ 2) * e1

/-! ### The differential equations -/

theorem abs_one_le_relMass (P : ℝ) : |(1 : ℝ)| ≤ 1 * relMass P := by simpa using one_le_relMass P

theorem abs_inv_relMass_le (P : ℝ) : |(relMass P)⁻¹| ≤ 1 * relMass P := by
  rw [abs_of_pos (inv_pos.2 (relMass_pos P)), one_mul]
  exact (inv_le_one_of_one_le₀ (one_le_relMass P)).trans (one_le_relMass P)

theorem continuous_inv_relMass : Continuous fun P => (relMass P)⁻¹ := continuous_relMass.inv₀ fun P => (relMass_pos P).ne'

/-- `dI₀/du = b u N`. -/
theorem hasDerivAt_one_drift (hb : 0 < b) (hu : |u| < 1) : HasDerivAt (fun v => mom b v fun _ => 1) (b * (u * jnorm b u)) u := by
  refine (hasDerivAt_mom_drift hb hu continuous_const abs_one_le_relMass).congr_deriv ?_
  rw [jnorm_eq hb hu, ← mom_drift hb hu]
  simp only [mul_one]

/-- `dJ/du = b u I₀`. -/
theorem hasDerivAt_inv_drift (hb : 0 < b) (hu : |u| < 1) :
    HasDerivAt (fun v => mom b v fun P => (relMass P)⁻¹) (b * (u * mom b u fun _ => 1)) u := by
  refine (hasDerivAt_mom_drift hb hu continuous_inv_relMass abs_inv_relMass_le).congr_deriv ?_
  rw [mom_quot hb hu]

/-- `dI₀/db = -(J + I₀/b)`. -/
theorem hasDerivAt_one_cold (hb : 0 < b) (hu : |u| < 1) :
    HasDerivAt (fun c => mom c u fun _ => 1) (-(mom b u (fun P => (relMass P)⁻¹) + mom b u (fun _ => 1) / b)) b := by
  refine (hasDerivAt_mom_cold hb hu continuous_const abs_one_le_relMass).congr_deriv ?_
  have h := mom_lin hb hu 0 1 0 (-u) 0 0
  have h1 : (fun P => (relMass P - u * P) * 1) = fun P => 0 * 1 + 1 * relMass P + 0 * (relMass P)⁻¹ + -u * P + 0 * (P * relMass P) + 0 * relMass P ^ 2 := by
    ext P
    ring
  have e2 := mom_parts_one hb hu
  rw [h1, h]
  set J := mom b u (fun P => (relMass P)⁻¹)
  field_simp
  linear_combination e2

/-- `dJ/db = -(1 - u²) I₀`. -/
theorem hasDerivAt_inv_cold (hb : 0 < b) (hu : |u| < 1) :
    HasDerivAt (fun c => mom c u fun P => (relMass P)⁻¹) (-((1 - u ^ 2) * mom b u (fun _ => 1))) b := by
  refine (hasDerivAt_mom_cold hb hu continuous_inv_relMass abs_inv_relMass_le).congr_deriv ?_
  have hq := mom_quot hb hu
  have i1 : Integrable fun P => P * (relMass P)⁻¹ * jexp b u P :=
    integrable_mul_jexp hb hu (continuous_id.mul continuous_inv_relMass) (C := 1) fun P => by
      rw [one_mul]
      change |P * (relMass P)⁻¹| ≤ _
      rw [← div_eq_mul_inv]
      exact (abs_div_relMass_le P).trans (one_le_relMass_sq P)
  have h : mom b u (fun P => (relMass P - u * P) * (relMass P)⁻¹) = mom b u (fun _ => 1) - u * mom b u (fun P => P * (relMass P)⁻¹) := by
    unfold mom
    rw [← integral_const_mul, ← integral_sub (int_one hb hu) (i1.const_mul u)]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    have := (relMass_pos P).ne'
    simp only
    field_simp
  rw [h, hq]
  ring

/-- The moments vanish for `b → ∞`. -/
theorem tendsto_one_cold (hu : |u| < 1) : Tendsto (fun c => mom c u fun _ => 1) atTop (𝓝 0) := by
  have hs : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 (by nlinarith [abs_nonneg u, sq_abs u])
  have h1 : Tendsto (fun c : ℝ => Real.exp (-((c - 1) * √(1 - u ^ 2))) * mom 1 u fun _ => 1) atTop (𝓝 0) := by
    have h2 : Tendsto (fun c : ℝ => (c - 1) * √(1 - u ^ 2)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).atTop_mul_const hs
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).mul_const (mom 1 u fun _ => 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc using (mom_one_pos hc hu).le
  · filter_upwards [eventually_ge_atTop 1] with c hc
    have hc0 : 0 < c := by linarith
    unfold mom
    rw [← integral_const_mul]
    refine integral_mono (int_one hc0 hu) ((int_one one_pos hu).const_mul _) fun P => ?_
    simp only [one_mul]
    rw [jexp, jexp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left (sqrt_le_relMass_sub hu P) (sub_nonneg.2 hc)
    linarith

theorem tendsto_inv_cold (hu : |u| < 1) : Tendsto (fun c => mom c u fun P => (relMass P)⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_one_cold hu) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc using (mom_inv_pos hc hu).le
  · filter_upwards [eventually_gt_atTop 0] with c hc
    exact integral_mono (int_inv hc hu) (int_one hc hu) fun P =>
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_relMass P)) (jexp_pos c u P).le

end WeibelThreshold
