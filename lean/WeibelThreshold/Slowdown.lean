-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Slowdown.lean - heating slows a relativistic beam: 1/r ≥ 1 + t c̄/2
-/
-- version 1.2, December 2026
module

public import WeibelThreshold.Juettner
public import WeibelThreshold.Shift

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u : ℝ}

/-! ### Moments of `exp (-b (M - u P))` -/

/-- `∫ f(P) exp (-b (M - u P)) dP`. -/
noncomputable def mom (b u : ℝ) (f : ℝ → ℝ) : ℝ := ∫ P, f P * jexp b u P

theorem relMass_le_sq (P : ℝ) : relMass P ≤ relMass P ^ 2 := by nlinarith [one_le_relMass P]

theorem one_le_relMass_sq (P : ℝ) : 1 ≤ relMass P ^ 2 := by nlinarith [one_le_relMass P]

theorem abs_div_relMass_le (P : ℝ) : |P / relMass P| ≤ 1 := by
  rw [abs_div, abs_of_pos (relMass_pos P), div_le_one (relMass_pos P)]
  exact abs_le_relMass P

section Moments

variable (hb : 0 < b) (hu : |u| < 1)
include hb hu

theorem int_one : Integrable fun P => (1 : ℝ) * jexp b u P :=
  integrable_mul_jexp hb hu continuous_const (C := 1) fun P => by simpa using one_le_relMass_sq P

theorem int_mass : Integrable fun P => relMass P * jexp b u P :=
  integrable_mul_jexp hb hu continuous_relMass (C := 1) fun P => by
    rw [abs_of_pos (relMass_pos P), one_mul]
    exact relMass_le_sq P

theorem int_inv : Integrable fun P => (relMass P)⁻¹ * jexp b u P :=
  integrable_mul_jexp hb hu (continuous_relMass.inv₀ fun P => (relMass_pos P).ne') (C := 1) fun P => by
    rw [abs_of_pos (inv_pos.2 (relMass_pos P)), one_mul]
    exact (inv_le_one_of_one_le₀ (one_le_relMass P)).trans (one_le_relMass_sq P)

theorem int_mom : Integrable fun P => P * jexp b u P :=
  integrable_mul_jexp hb hu continuous_id (C := 1) fun P => by
    rw [one_mul]
    exact (abs_le_relMass P).trans (relMass_le_sq P)

theorem int_mom_mass : Integrable fun P => P * relMass P * jexp b u P :=
  integrable_mul_jexp hb hu (continuous_id.mul continuous_relMass) (C := 1) fun P => by
    rw [abs_mul, abs_of_pos (relMass_pos P), one_mul, sq]
    exact mul_le_mul_of_nonneg_right (abs_le_relMass P) (relMass_pos P).le

/-- Integrals of linear combinations. -/
theorem mom_lin (c0 c1 c2 c3 c4 c5 : ℝ) :
    mom b u (fun P => c0 * 1 + c1 * relMass P + c2 * (relMass P)⁻¹ + c3 * P + c4 * (P * relMass P) + c5 * relMass P ^ 2)
      = c0 * mom b u (fun _ => 1) + c1 * mom b u relMass + c2 * mom b u (fun P => (relMass P)⁻¹) + c3 * mom b u (fun P => P)
        + c4 * mom b u (fun P => P * relMass P) + c5 * mom b u (fun P => relMass P ^ 2) := by
  have i0 := (int_one hb hu).const_mul c0
  have i1 := (int_mass hb hu).const_mul c1
  have i2 := (int_inv hb hu).const_mul c2
  have i3 := (int_mom hb hu).const_mul c3
  have i4 := (int_mom_mass hb hu).const_mul c4
  have i5 := (integrable_sq_jexp hb hu).const_mul c5
  have h : (fun P => (c0 * 1 + c1 * relMass P + c2 * (relMass P)⁻¹ + c3 * P + c4 * (P * relMass P) + c5 * relMass P ^ 2) * jexp b u P)
      = fun P => c0 * (1 * jexp b u P) + c1 * (relMass P * jexp b u P) + c2 * ((relMass P)⁻¹ * jexp b u P) + c3 * (P * jexp b u P)
        + c4 * (P * relMass P * jexp b u P) + c5 * (relMass P ^ 2 * jexp b u P) := by
    ext P
    ring
  have s1 : Integrable fun P => c0 * (1 * jexp b u P) + c1 * (relMass P * jexp b u P) := i0.add i1
  have s2 : Integrable fun P => c0 * (1 * jexp b u P) + c1 * (relMass P * jexp b u P) + c2 * ((relMass P)⁻¹ * jexp b u P) := s1.add i2
  have s3 : Integrable fun P => c0 * (1 * jexp b u P) + c1 * (relMass P * jexp b u P) + c2 * ((relMass P)⁻¹ * jexp b u P)
      + c3 * (P * jexp b u P) := s2.add i3
  have s4 : Integrable fun P => c0 * (1 * jexp b u P) + c1 * (relMass P * jexp b u P) + c2 * ((relMass P)⁻¹ * jexp b u P)
      + c3 * (P * jexp b u P) + c4 * (P * relMass P * jexp b u P) := s3.add i4
  unfold mom
  rw [h, integral_add s4 i5, integral_add s3 i4, integral_add s2 i3, integral_add s1 i2, integral_add i0 i1]
  simp only [integral_const_mul]

/-- Integration by parts: `∫ (f' - b (P/M - u) f) exp (-b (M - u P)) dP = 0`. -/
theorem mom_parts {f f' : ℝ → ℝ} (hf : ∀ P, HasDerivAt f (f' P) P) (hf' : Continuous f') {C C' : ℝ}
    (hC : ∀ P, |f P| ≤ C * relMass P ^ 2) (hC' : ∀ P, |f' P| ≤ C' * relMass P ^ 2) :
    mom b u (fun P => f' P - b * (P / relMass P - u) * f P) = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun P => (hf P).continuousAt
  have hMc := continuous_relMass
  have hq : Continuous fun P => P / relMass P := continuous_id.div hMc fun P => (relMass_pos P).ne'
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun P => f P * jexp b u P) (fun P => ?_) ?_ (integrable_mul_jexp hb hu hfc hC)
  · refine ((hf P).mul (hasDerivAt_jexp b u P)).congr_deriv ?_
    ring
  · refine integrable_mul_jexp hb hu (hf'.sub ((continuous_const.mul (hq.sub continuous_const)).mul hfc)) (C := C' + b * 2 * C) fun P => ?_
    have h1 := abs_div_relMass_le P
    have h2 : |P / relMass P - u| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have h3 := hC P
    calc |f' P - b * (P / relMass P - u) * f P| ≤ |f' P| + |b * (P / relMass P - u) * f P| := abs_sub _ _
      _ = |f' P| + b * |P / relMass P - u| * |f P| := by rw [abs_mul, abs_mul, abs_of_pos hb]
      _ ≤ C' * relMass P ^ 2 + b * 2 * (C * relMass P ^ 2) := by
          have := hC' P
          gcongr
      _ = _ := by ring

/-- The mean velocity: `∫ P e = u ∫ (T + M) e`. -/
theorem mom_drift : mom b u (fun P => P) = u * (1 / b * mom b u (fun _ => 1) + mom b u relMass) := by
  have hMc := continuous_relMass
  have h := mom_parts hb hu (f := fun P => 1 / b + relMass P) (f' := fun P => P / relMass P)
    (fun P => (hasDerivAt_relMass P).const_add _) (continuous_id.div hMc fun P => (relMass_pos P).ne') (C := 1 / b + 1) (C' := 1)
    (fun P => by
      have := relMass_pos P
      rw [abs_of_pos (by positivity)]
      have h1 := relMass_le_sq P
      have h2 := one_le_relMass_sq P
      have h3 : 1 / b * 1 ≤ 1 / b * relMass P ^ 2 := by gcongr
      linarith)
    (fun P => (abs_div_relMass_le P).trans (by simpa using one_le_relMass_sq P))
  have h1 : (fun P => P / relMass P - b * (P / relMass P - u) * (1 / b + relMass P))
      = fun P => u * 1 + b * u * relMass P + 0 * (relMass P)⁻¹ + -b * P + 0 * (P * relMass P) + 0 * relMass P ^ 2 := by
    ext P
    have := (relMass_pos P).ne'
    field_simp
    ring
  rw [h1, mom_lin hb hu] at h
  have hb' := hb.ne'
  field_simp
  linarith

theorem mom_parts_one : mom b u (fun _ => 1) - b * mom b u relMass + b * mom b u (fun P => (relMass P)⁻¹) + b * u * mom b u (fun P => P) = 0 := by
  have h := mom_parts hb hu (f := fun P => P) (f' := fun _ => 1) (fun P => hasDerivAt_id P) continuous_const (C := 1) (C' := 1)
    (fun P => by rw [one_mul]; exact (abs_le_relMass P).trans (relMass_le_sq P)) (fun P => by simpa using one_le_relMass_sq P)
  have h1 : (fun P => 1 - b * (P / relMass P - u) * P)
      = fun P => 1 * 1 + -b * relMass P + b * (relMass P)⁻¹ + b * u * P + 0 * (P * relMass P) + 0 * relMass P ^ 2 := by
    ext P
    have h2 := (relMass_pos P).ne'
    have h3 := relMass_sq P
    have h4 : P / relMass P * P = relMass P - (relMass P)⁻¹ := by
      field_simp
      linarith
    linear_combination -b * h4
  rw [h1, mom_lin hb hu] at h
  linarith

theorem mom_parts_two : 2 * mom b u (fun P => P) - b * mom b u (fun P => P * relMass P) + b * u * mom b u (fun P => relMass P ^ 2) = 0 := by
  have hd : ∀ P, HasDerivAt (fun P => relMass P ^ 2) (2 * P) P := fun P => by
    refine ((hasDerivAt_relMass P).pow 2).congr_deriv ?_
    have := (relMass_pos P).ne'
    field_simp
    push_cast
    ring
  have h := mom_parts hb hu hd (by fun_prop) (C := 1) (C' := 2)
    (fun P => by rw [abs_of_nonneg (sq_nonneg _), one_mul])
    (fun P => by
      rw [abs_mul, abs_two]
      linarith [abs_le_relMass P, relMass_le_sq P])
  have h1 : (fun P => 2 * P - b * (P / relMass P - u) * relMass P ^ 2)
      = fun P => 0 * 1 + 0 * relMass P + 0 * (relMass P)⁻¹ + 2 * P + -b * (P * relMass P) + b * u * relMass P ^ 2 := by
    ext P
    have := (relMass_pos P).ne'
    field_simp
    ring
  rw [h1, mom_lin hb hu] at h
  linarith

theorem mom_parts_three : 2 * mom b u relMass - mom b u (fun P => (relMass P)⁻¹) - b * mom b u (fun P => relMass P ^ 2) + b * mom b u (fun _ => 1)
    + b * u * mom b u (fun P => P * relMass P) = 0 := by
  have hMc := continuous_relMass
  have hq : Continuous fun P => P / relMass P := continuous_id.div hMc fun P => (relMass_pos P).ne'
  have hd : ∀ P, HasDerivAt (fun P => P * relMass P) (relMass P + P * (P / relMass P)) P := fun P => by
    refine ((hasDerivAt_id P).mul (hasDerivAt_relMass P)).congr_deriv ?_
    simp
  have h := mom_parts hb hu hd (hMc.add (continuous_id.mul hq)) (C := 1) (C' := 2)
    (fun P => by
      rw [abs_mul, abs_of_pos (relMass_pos P), one_mul, sq]
      exact mul_le_mul_of_nonneg_right (abs_le_relMass P) (relMass_pos P).le)
    (fun P => by
      have h1 := abs_div_relMass_le P
      have h2 := relMass_pos P
      have h3 := relMass_le_sq P
      calc |relMass P + P * (P / relMass P)| ≤ |relMass P| + |P * (P / relMass P)| := abs_add_le _ _
        _ = relMass P + |P| * |P / relMass P| := by rw [abs_mul, abs_of_pos h2]
        _ ≤ relMass P + relMass P * 1 := by
            have := abs_le_relMass P
            gcongr
        _ ≤ _ := by linarith)
  have h1 : (fun P => relMass P + P * (P / relMass P) - b * (P / relMass P - u) * (P * relMass P))
      = fun P => b * 1 + 2 * relMass P + -1 * (relMass P)⁻¹ + 0 * P + b * u * (P * relMass P) + -b * relMass P ^ 2 := by
    ext P
    have h2 := (relMass_pos P).ne'
    have h3 := relMass_sq P
    have h4 : P * (P / relMass P) = relMass P - (relMass P)⁻¹ := by
      field_simp
      linarith
    have h5 : P / relMass P * relMass P = P := by field_simp
    linear_combination h4 - b * P * h5 + b * h3
  rw [h1, mom_lin hb hu] at h
  linarith

theorem mom_one_pos : 0 < mom b u fun _ => 1 := by
  refine (integral_pos_iff_support_of_nonneg (fun P => ?_) (int_one hb hu)).2 ?_
  · simpa using (jexp_pos b u P).le
  · have : Function.support (fun P => 1 * jexp b u P) = Set.univ := by
      ext P
      simp [(jexp_pos b u P).ne']
    rw [this]
    simp

theorem mom_mass_pos : 0 < mom b u relMass := by
  refine (mom_one_pos hb hu).trans_le (integral_mono (int_one hb hu) (int_mass hb hu) fun P => ?_)
  exact mul_le_mul_of_nonneg_right (one_le_relMass P) (jexp_pos b u P).le

/-- Cauchy-Schwarz: `(∫ e)² ≤ ∫ M⁻¹ e · ∫ M e`. -/
theorem mom_cauchy : mom b u (fun _ => 1) ^ 2 ≤ mom b u (fun P => (relMass P)⁻¹) * mom b u relMass := by
  have h1 := mom_mass_pos hb hu
  set x := mom b u (fun _ => 1) / mom b u relMass with hx
  have h2 : 0 ≤ mom b u (fun P => -2 * x * 1 + x ^ 2 * relMass P + 1 * (relMass P)⁻¹ + 0 * P + 0 * (P * relMass P) + 0 * relMass P ^ 2) := by
    refine integral_nonneg fun P => mul_nonneg ?_ (jexp_pos b u P).le
    have h3 := relMass_pos P
    have h4 : -2 * x * 1 + x ^ 2 * relMass P + 1 * (relMass P)⁻¹ + 0 * P + 0 * (P * relMass P) + 0 * relMass P ^ 2
        = (x * relMass P - 1) ^ 2 * (relMass P)⁻¹ := by
      field_simp
      ring
    refine le_of_le_of_eq ?_ h4.symm
    positivity
  rw [mom_lin hb hu] at h2
  have h5 : -2 * x * mom b u (fun _ => 1) + x ^ 2 * mom b u relMass = -(mom b u (fun _ => 1) ^ 2 / mom b u relMass) := by
    rw [hx]
    field_simp
    ring
  have h6 : mom b u (fun _ => 1) ^ 2 / mom b u relMass ≤ mom b u (fun P => (relMass P)⁻¹) := by linarith
  rwa [div_le_iff₀ h1] at h6

/-- The inequality `K₁ K₃ ≤ 2 K₂²` in terms of moments: `E[1/(T+M)] E[P] ≤ 2 u`. -/
theorem mom_turan (hu0 : 0 ≤ u) : mom b u (fun _ => 1) * (1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P))
    ≤ 2 * mom b u (fun P => P) * (1 / b * mom b u (fun _ => 1) + mom b u relMass) := by
  have e1 := mom_drift hb hu
  have e2 := mom_parts_one hb hu
  have e3 := mom_parts_two hb hu
  have e4 := mom_parts_three hb hu
  have hcs := mom_cauchy hb hu
  have p0 := mom_one_pos hb hu
  have p1 := mom_mass_pos hb hu
  set I0 := mom b u (fun _ => 1)
  set I1 := mom b u relMass
  set J := mom b u (fun P => (relMass P)⁻¹)
  set K := mom b u (fun P => P)
  set L := mom b u (fun P => P * relMass P)
  set N := mom b u (fun P => relMass P ^ 2)
  set T := 1 / b with hT
  have hT0 : 0 < T := by positivity
  have hbT : b * T = 1 := by rw [hT]; field_simp
  have hw : 0 < 1 - u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
  have hJ : J = (1 - u ^ 2) * I1 - T * (1 + u ^ 2) * I0 := by
    linear_combination T * e2 + (I1 - J - u * K) * hbT - u * e1
  have hL : (1 - u ^ 2) * L = u * ((4 * T - T * (1 - u ^ 2)) * I1 + (1 + T ^ 2 * (3 + u ^ 2)) * I0) := by
    linear_combination -T * e3 - u * T * e4 + (-L + u * N - u * (N - I0 - u * L)) * hbT + 2 * T * e1 - u * T * hJ
  have hJ0 : 0 < J := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) p1.le
    nlinarith
  have hX : 0 ≤ (1 - u ^ 2) * (2 * K * (T * I0 + I1) - I0 * (T * K + L)) := by
    have h1 : (1 - u ^ 2) * (2 * K * (T * I0 + I1) - I0 * (T * K + L))
        = u * (2 * (J * I1 - I0 ^ 2) + I0 ^ 2 + 2 * T * I0 * J) := by
      rw [hJ, e1]
      linear_combination -I0 * hL
    rw [h1]
    have := mul_pos (mul_pos hT0 p0) hJ0
    exact mul_nonneg hu0 (by nlinarith [sq_nonneg I0])
  have := nonneg_of_mul_nonneg_right hX hw
  linarith

end Moments

/-! ### Odd functions -/

/-- For odd `F` only the odd part `sinh (b u P)` of `exp (b u P)` contributes. -/
theorem integral_odd {F : ℝ → ℝ} (hF : ∀ P, F (-P) = -F P) (hi : Integrable fun P => F P * jexp b u P) :
    Integrable (fun P => F P * (Real.sinh (b * u * P) * jexp b 0 P)) ∧ ∫ P, F P * (Real.sinh (b * u * P) * jexp b 0 P) = mom b u F := by
  have h1 : ∀ P, F P * (Real.sinh (b * u * P) * jexp b 0 P) = 1 / 2 * (F P * jexp b u P) + 1 / 2 * (F (-P) * jexp b u (-P)) := by
    intro P
    have h2 : jexp b u P = Real.exp (b * u * P) * jexp b 0 P := by
      rw [jexp, jexp, ← Real.exp_add]
      congr 1
      ring
    have h3 : jexp b u (-P) = Real.exp (-(b * u * P)) * jexp b 0 P := by
      rw [jexp, jexp, relMass_neg, ← Real.exp_add]
      congr 1
      ring
    rw [hF, h2, h3, Real.sinh_eq]
    ring
  have hi2 : Integrable fun P => F (-P) * jexp b u (-P) := hi.comp_neg
  simp_rw [h1]
  refine ⟨(hi.const_mul _).add (hi2.const_mul _), ?_⟩
  rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_neg_eq_self (fun P => F P * jexp b u P) volume, mom]
  ring

/-! ### The slowdown -/

/-- `u_θ = E_u [P / (θ T + M)]`: mean velocity of the beam after heating by the factor `θ`. -/
noncomputable def slowDrift (b θ u : ℝ) : ℝ := ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * (P / (θ / b + relMass P))

/-- `c̄ = E_u [T / (T + M)]`. -/
noncomputable def heatFrac (b u : ℝ) : ℝ := ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * (1 / b / (1 / b + relMass P))

theorem jnorm_eq (hb : 0 < b) (hu : |u| < 1) : jnorm b u = 1 / b * mom b u (fun _ => 1) + mom b u relMass := by
  have h := mom_lin hb hu (1 / b) 1 0 0 0 0
  rw [one_mul, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, add_zero] at h
  rw [← h]
  unfold jnorm mom
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  ring

theorem jnorm_pos (hb : 0 < b) (hu : |u| < 1) : 0 < jnorm b u := by
  rw [jnorm_eq hb hu]
  have := mom_one_pos hb hu
  have := mom_mass_pos hb hu
  positivity

theorem heatFrac_eq (hb : 0 < b) : heatFrac b u = 1 / b * mom b u (fun _ => 1) / jnorm b u := by
  unfold heatFrac mom
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel hb]
  have h1 := relMass_pos P
  have h2 : 1 / b + relMass P ≠ 0 := by positivity
  field_simp

theorem heatFrac_nonneg (hb : 0 < b) (hu : |u| < 1) : 0 ≤ heatFrac b u := by
  rw [heatFrac_eq hb]
  have := mom_one_pos hb hu
  have := jnorm_pos hb hu
  positivity

theorem beamDensity_Rel_neg (hb : 0 < b) (P : ℝ) :
    beamDensity (volume : Measure (Mom 2)) energyRel b (-u) P = beamDensity (volume : Measure (Mom 2)) energyRel b u (-P) := by
  have h : jnorm b (-u) = jnorm b u := by
    unfold jnorm
    rw [← integral_neg_eq_self (fun P => (1 / b + relMass P) * jexp b u P) volume]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [relMass_neg, jexp_neg]
  rw [beamDensity_Rel hb, beamDensity_Rel hb, relMass_neg, jexp_neg, h]

theorem slowDrift_neg (hb : 0 < b) (θ : ℝ) : slowDrift b θ (-u) = -slowDrift b θ u := by
  unfold slowDrift
  rw [← integral_neg_eq_self (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (P / (θ / b + relMass P))) volume, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel_neg hb, relMass_neg]
  ring

theorem heatFrac_neg (hb : 0 < b) : heatFrac b (-u) = heatFrac b u := by
  unfold heatFrac
  rw [← integral_neg_eq_self (fun P => beamDensity (volume : Measure (Mom 2)) energyRel b u P * (1 / b / (1 / b + relMass P))) volume]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel_neg hb, relMass_neg]

/-- **Heating slows the beam**: `0 ≤ u_θ` and `u_θ (1 + t c̄/2) ≤ u` for `θ = 1 + t`, `0 ≤ u < 1`. No derivative in `θ` is needed. -/
theorem slowDrift_le (hb : 0 < b) (hu : |u| < 1) (hu0 : 0 ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ slowDrift b (1 + t) u ∧ slowDrift b (1 + t) u * (1 + t * heatFrac b u / 2) ≤ u := by
  have hMc := continuous_relMass
  have hT : 0 < 1 / b := by positivity
  have hA : ∀ P, 0 < 1 / b + relMass P := fun P => add_pos hT (relMass_pos P)
  have hB : ∀ P, 0 < (1 + t) / b + relMass P := fun P => add_pos (by positivity) (relMass_pos P)
  have hAi : ∀ P, (1 / b + relMass P) * (1 / (1 / b + relMass P)) = 1 := fun P => mul_one_div_cancel (hA P).ne'
  have hBi : ∀ P, ((1 + t) / b + relMass P) * (1 / ((1 + t) / b + relMass P)) = 1 := fun P => mul_one_div_cancel (hB P).ne'
  have hN := jnorm_pos hb hu
  have hNe := jnorm_eq hb hu
  -- the four odd functions
  set F0 : ℝ → ℝ := fun P => (1 / b + relMass P) * P with hF0
  set F2 : ℝ → ℝ := fun P => (1 / b + relMass P) / ((1 + t) / b + relMass P) * P with hF2
  set F3 : ℝ → ℝ := fun P => 1 / ((1 + t) / b + relMass P) * P with hF3
  have hcA : Continuous fun P => 1 / b + relMass P := by fun_prop
  have hcB : Continuous fun P => (1 + t) / b + relMass P := by fun_prop
  have hle : ∀ P, (1 / b + relMass P) / ((1 + t) / b + relMass P) ≤ 1 := fun P => by
    rw [div_le_one (hB P)]
    have : 1 / b ≤ (1 + t) / b := by gcongr; linarith
    linarith
  have i0 : Integrable fun P => F0 P * jexp b u P := by
    refine integrable_mul_jexp hb hu (hcA.mul continuous_id) (C := 1 / b + 1) fun P => ?_
    rw [abs_mul, abs_of_pos (hA P)]
    have h1 := abs_le_relMass P
    have h2 := relMass_le_sq P
    have h3 := relMass_pos P
    have h4 : (1 / b + relMass P) * |P| ≤ (1 / b + relMass P) * relMass P := mul_le_mul_of_nonneg_left h1 (hA P).le
    have h5 : 1 / b * relMass P ≤ 1 / b * relMass P ^ 2 := mul_le_mul_of_nonneg_left h2 hT.le
    nlinarith
  have i1 := int_mom hb hu
  have i2 : Integrable fun P => F2 P * jexp b u P := by
    refine integrable_mul_jexp hb hu ((hcA.div hcB fun P => (hB P).ne').mul continuous_id) (C := 1) fun P => ?_
    rw [abs_mul, abs_of_pos (div_pos (hA P) (hB P))]
    exact mul_le_mul (hle P) ((abs_le_relMass P).trans (relMass_le_sq P)) (abs_nonneg _) zero_le_one
  have i3 : Integrable fun P => F3 P * jexp b u P := by
    refine integrable_mul_jexp hb hu ((continuous_const.div hcB fun P => (hB P).ne').mul continuous_id) (C := 1) fun P => ?_
    rw [abs_mul, abs_of_pos (div_pos one_pos (hB P))]
    refine mul_le_mul ?_ ((abs_le_relMass P).trans (relMass_le_sq P)) (abs_nonneg _) zero_le_one
    rw [div_le_one (hB P)]
    have := one_le_relMass P
    have : 0 ≤ (1 + t) / b := by positivity
    linarith
  obtain ⟨j0, e0⟩ := integral_odd (F := F0) (fun P => by simp only [hF0, relMass_neg]; ring) i0
  obtain ⟨j1, e1⟩ := integral_odd (F := fun P => P) (fun P => rfl) i1
  obtain ⟨j2, e2⟩ := integral_odd (F := F2) (fun P => by simp only [hF2, relMass_neg]; ring) i2
  obtain ⟨j3, e3⟩ := integral_odd (F := F3) (fun P => by simp only [hF3, relMass_neg]; ring) i3
  -- the positive weight
  have hs : ∀ P, 0 ≤ P * (Real.sinh (b * u * P) * jexp b 0 P) := fun P => by
    have h1 : 0 ≤ P * Real.sinh (b * u * P) := by
      rcases le_total 0 P with hP | hP
      · exact mul_nonneg hP (Real.sinh_nonneg_iff.2 (by positivity))
      · exact mul_nonneg_of_nonpos_of_nonpos hP (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP))
    rw [← mul_assoc]
    exact mul_nonneg h1 (jexp_pos _ _ _).le
  have hF3n : 0 ≤ mom b u F3 := by
    rw [← e3]
    refine integral_nonneg fun P => ?_
    simp only [hF3]
    rw [mul_assoc]
    exact mul_nonneg (div_pos one_pos (hB P)).le (hs P)
  have hF2n : 0 ≤ mom b u F2 := by
    rw [← e2]
    refine integral_nonneg fun P => ?_
    simp only [hF2]
    rw [mul_assoc]
    exact mul_nonneg (div_pos (hA P) (hB P)).le (hs P)
  have hcheb := chebyshev_integral (w := fun P => F0 P * (Real.sinh (b * u * P) * jexp b 0 P)) (f := fun P => 1 / (1 / b + relMass P))
    (g := fun P => 1 / ((1 + t) / b + relMass P))
    (fun P => by simp only [hF0]; rw [mul_assoc]; exact mul_nonneg (hA P).le (hs P))
    (fun x y => by
      have h1 : (1 / (1 / b + relMass x) - 1 / (1 / b + relMass y)) * (1 / ((1 + t) / b + relMass x) - 1 / ((1 + t) / b + relMass y))
          = (relMass y - relMass x) ^ 2 / ((1 / b + relMass x) * (1 / b + relMass y) * (((1 + t) / b + relMass x) * ((1 + t) / b + relMass y))) := by
        rw [div_sub_div _ _ (hA x).ne' (hA y).ne', div_sub_div _ _ (hB x).ne' (hB y).ne', div_mul_div_comm]
        congr 1
        ring
      rw [h1]
      exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos (hA x) (hA y)) (mul_pos (hB x) (hB y))).le) j0
    (j1.congr (Eventually.of_forall fun P => by
      simp only [hF0]
      linear_combination -(P * (Real.sinh (b * u * P) * jexp b 0 P)) * hAi P))
    (j2.congr (Eventually.of_forall fun P => by
      simp only [hF0, hF2]
      ring))
    (j3.congr (Eventually.of_forall fun P => by
      simp only [hF0, hF3]
      linear_combination -(1 / ((1 + t) / b + relMass P) * P * (Real.sinh (b * u * P) * jexp b 0 P)) * hAi P))
  have c1 : ∫ P, F0 P * (Real.sinh (b * u * P) * jexp b 0 P) * (1 / (1 / b + relMass P)) = mom b u fun P => P := by
    rw [← e1]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [hF0]
    linear_combination (P * (Real.sinh (b * u * P) * jexp b 0 P)) * hAi P
  have c2 : ∫ P, F0 P * (Real.sinh (b * u * P) * jexp b 0 P) * (1 / ((1 + t) / b + relMass P)) = mom b u F2 := by
    rw [← e2]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [hF0, hF2]
    ring
  have c3 : ∫ P, F0 P * (Real.sinh (b * u * P) * jexp b 0 P) * (1 / (1 / b + relMass P) * (1 / ((1 + t) / b + relMass P))) = mom b u F3 := by
    rw [← e3]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [hF0, hF3]
    linear_combination (1 / ((1 + t) / b + relMass P) * P * (Real.sinh (b * u * P) * jexp b 0 P)) * hAi P
  rw [c1, c2, c3, e0] at hcheb
  have hF0m : mom b u F0 = 1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P) := by
    have h := mom_lin hb hu 0 0 0 (1 / b) 1 0
    simp only [zero_mul, one_mul, zero_add, add_zero] at h
    rw [← h]
    congr 1
    ext P
    simp only [hF0]
    ring
  have hdiff : mom b u (fun P => P) - mom b u F2 = t / b * mom b u F3 := by
    unfold mom
    rw [← integral_sub i1 i2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [hF2, hF3]
    linear_combination -(P * jexp b u P) * hBi P
  have hslow : slowDrift b (1 + t) u = mom b u F2 / jnorm b u := by
    unfold slowDrift mom
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only [hF2]
    rw [beamDensity_Rel hb]
    ring
  have hturan := mom_turan hb hu hu0
  have hdrift := mom_drift hb hu
  have p0 := mom_one_pos hb hu
  rw [← hNe] at hturan hdrift
  rw [← hF0m] at hturan
  rw [hslow, heatFrac_eq hb]
  set K := mom b u (fun P => P)
  set V := mom b u F2
  set H := mom b u F3
  set E := mom b u F0
  set I0 := mom b u (fun _ => 1)
  set N := jnorm b u
  refine ⟨div_nonneg hF2n hN.le, ?_⟩
  have htb : 0 ≤ t / b := by positivity
  have hdiff0 : 0 ≤ K - V := by rw [hdiff]; positivity
  have h1 : t / b * (I0 * (K * V)) ≤ 2 * K * N * (K - V) := by
    have h2 : I0 * (K * V) ≤ I0 * E * H := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcheb p0.le
    have h3 : I0 * E * H ≤ 2 * K * N * H := mul_le_mul_of_nonneg_right hturan hF3n
    calc _ ≤ t / b * (2 * K * N * H) := mul_le_mul_of_nonneg_left (h2.trans h3) htb
      _ = 2 * K * N * (K - V) := by rw [hdiff]; ring
  have h4 : t / b * I0 * V ≤ 2 * N * (K - V) := by
    rcases hu0.eq_or_lt with h5 | h5
    · have hK : K = 0 := by rw [hdrift, ← h5, zero_mul]
      have hV : V = 0 := le_antisymm (by linarith) hF2n
      rw [hK, hV]
      simp
    · have hK : 0 < K := by rw [hdrift]; positivity
      refine le_of_mul_le_mul_left ?_ hK
      linarith
  have h6 : V / N * (1 + t * (1 / b * I0 / N) / 2) = (2 * N * V + t / b * I0 * V) / (2 * N ^ 2) := by
    field_simp
  rw [h6, div_le_iff₀ (by positivity)]
  nlinarith

end WeibelThreshold
