-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBessel4.lean - drifting relativistic beams: two-sided bounds of the slowing by heat
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymBessel3

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b v t : ℝ}

/-! ### Moments of odd functions -/

/-- For an even nonnegative function `G` and a drift `v ≥ 0` the moment of `P G(P)` is nonnegative. -/
theorem mom_even_nonneg (hb : 0 < b) (hv0 : 0 ≤ v) (hv : |v| < 1) {G : ℝ → ℝ} (hG : Continuous G) (heven : ∀ P, G (-P) = G P)
    (hG0 : ∀ P, 0 ≤ G P) {C : ℝ} (hC : ∀ P, |G P| ≤ C * relMass P) : 0 ≤ mom b v fun P => P * G P := by
  have hi : Integrable fun P => P * G P * jexp b v P := by
    refine integrable_mul_jexp hb hv (continuous_id.mul hG) (C := C) fun P => ?_
    have h1 := abs_le_relMass P
    calc |P * G P| = |P| * |G P| := abs_mul _ _
      _ ≤ relMass P * (C * relMass P) := mul_le_mul h1 (hC P) (abs_nonneg _) (relMass_pos P).le
      _ = C * relMass P ^ 2 := by ring
  rw [← (integral_odd (F := fun P => P * G P) (fun P => by simp only [heven]; ring) hi).2]
  refine integral_nonneg fun P => ?_
  have h1 : 0 ≤ P * Real.sinh (b * v * P) := by
    rcases le_total 0 P with hP | hP
    · exact mul_nonneg hP (Real.sinh_nonneg_iff.2 (by positivity))
    · exact mul_nonneg_of_nonpos_of_nonpos hP (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hP))
  have h2 : P * G P * (Real.sinh (b * v * P) * jexp b 0 P) = G P * (P * Real.sinh (b * v * P)) * jexp b 0 P := by ring
  simp only [h2]
  exact mul_nonneg (mul_nonneg (hG0 P) h1) (jexp_pos _ _ _).le

theorem mom_add_three {f g h : ℝ → ℝ} (hf : Integrable fun P => f P * jexp b v P) (hg : Integrable fun P => g P * jexp b v P)
    (hh : Integrable fun P => h P * jexp b v P) (x y z : ℝ) :
    mom b v (fun P => x * f P + y * g P + z * h P) = x * mom b v f + y * mom b v g + z * mom b v h := by
  have h1 : (fun P => (x * f P + y * g P + z * h P) * jexp b v P)
      = fun P => x * (f P * jexp b v P) + y * (g P * jexp b v P) + z * (h P * jexp b v P) := by
    ext P
    ring
  have s1 : Integrable fun P => x * (f P * jexp b v P) + y * (g P * jexp b v P) := (hf.const_mul x).add (hg.const_mul y)
  unfold mom
  rw [h1, integral_add s1 (hh.const_mul z), integral_add (hf.const_mul x) (hg.const_mul y)]
  simp only [integral_const_mul]

/-! ### The heated beam -/

/-- `T + M`. -/
noncomputable def massA (b P : ℝ) : ℝ := 1 / b + relMass P

/-- `1 / (θ T + M)` with `θ = 1 + t`. -/
noncomputable def heatQ (b t P : ℝ) : ℝ := 1 / ((1 + t) / b + relMass P)

theorem massA_pos (hb : 0 < b) (P : ℝ) : 0 < massA b P := add_pos (by positivity) (relMass_pos P)

theorem massA_le (hb : 0 < b) (P : ℝ) : massA b P ≤ (1 / b + 1) * relMass P := by
  have h1 : 1 / b * 1 ≤ 1 / b * relMass P := mul_le_mul_of_nonneg_left (one_le_relMass P) (by positivity)
  unfold massA
  linarith

theorem continuous_massA (b : ℝ) : Continuous (massA b) := continuous_const.add continuous_relMass

theorem heatDen_pos (hb : 0 < b) (ht : -1 < t) (P : ℝ) : 1 ≤ (1 + t) / b + relMass P := by
  have h1 : 0 ≤ (1 + t) / b := div_nonneg (by linarith) hb.le
  linarith [one_le_relMass P]

theorem heatQ_pos (hb : 0 < b) (ht : -1 < t) (P : ℝ) : 0 < heatQ b t P := one_div_pos.2 (zero_lt_one.trans_le (heatDen_pos hb ht P))

theorem heatQ_le_one (hb : 0 < b) (ht : -1 < t) (P : ℝ) : heatQ b t P ≤ 1 := by
  have h := heatDen_pos hb ht P
  exact (div_le_one (zero_lt_one.trans_le h)).2 h

theorem continuous_heatQ (hb : 0 < b) (ht : -1 < t) : Continuous (heatQ b t) :=
  continuous_const.div (continuous_const.add continuous_relMass) fun P => (zero_lt_one.trans_le (heatDen_pos hb ht P)).ne'

theorem relMass_mul_heatQ_le (hb : 0 < b) (ht : -1 < t) (P : ℝ) : relMass P * heatQ b t P ≤ 1 := by
  have h := heatDen_pos hb ht P
  have h1 : 0 ≤ (1 + t) / b := div_nonneg (by linarith) hb.le
  rw [heatQ, mul_one_div]
  exact (div_le_one (zero_lt_one.trans_le h)).2 (by linarith)

theorem abs_massA_heatQ_le (hb : 0 < b) (ht : -1 < t) (P : ℝ) : |massA b P * heatQ b t P| ≤ (1 / b + 1) * relMass P := by
  rw [abs_of_pos (mul_pos (massA_pos hb P) (heatQ_pos hb ht P))]
  exact (mul_le_of_le_one_right (massA_pos hb P).le (heatQ_le_one hb ht P)).trans (massA_le hb P)

theorem abs_massA_heatQ_sq_le (hb : 0 < b) (ht : -1 < t) (P : ℝ) : |massA b P * heatQ b t P ^ 2| ≤ (1 / b + 1) * relMass P := by
  have h1 := heatQ_pos hb ht P
  rw [abs_of_pos (mul_pos (massA_pos hb P) (pow_pos h1 2))]
  exact (mul_le_of_le_one_right (massA_pos hb P).le (pow_le_one₀ h1.le (heatQ_le_one hb ht P))).trans (massA_le hb P)

/-- `P G(P)` is integrable for the beam if `|G| ≤ C M`. -/
theorem integrable_mom_mul (hb : 0 < b) (hv : |v| < 1) {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ P, |G P| ≤ C * relMass P) :
    Integrable fun P => P * G P * jexp b v P := by
  refine integrable_mul_jexp hb hv (continuous_id.mul hG) (C := C) fun P => ?_
  calc |P * G P| = |P| * |G P| := abs_mul _ _
    _ ≤ relMass P * (C * relMass P) := mul_le_mul (abs_le_relMass P) (hC P) (abs_nonneg _) (relMass_pos P).le
    _ = C * relMass P ^ 2 := by ring

/-- `N E_v [P / (θ T + M)]`. -/
noncomputable def slowMom (b v t : ℝ) : ℝ := mom b v fun P => P * (massA b P * heatQ b t P)

/-- `N E_v [P / (θ T + M)²]`. -/
noncomputable def slowMomTwo (b v t : ℝ) : ℝ := mom b v fun P => P * (massA b P * heatQ b t P ^ 2)

/-- `N E_v P`. -/
noncomputable def fluxMom (b v : ℝ) : ℝ := mom b v fun P => P * massA b P

theorem slowDrift_eq_slowMom (hb : 0 < b) (v t : ℝ) : slowDrift b (1 + t) v = slowMom b v t / jnorm b v := by
  unfold slowDrift slowMom mom
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel hb, massA, heatQ]
  ring

theorem fluxMom_eq (hb : 0 < b) (hv : |v| < 1) : fluxMom b v = 1 / b * mom b v (fun P => P) + mom b v (fun P => P * relMass P) := by
  have h := mom_lin hb hv 0 0 0 (1 / b) 1 0
  simp only [zero_mul, one_mul, zero_add, add_zero] at h
  rw [← h, fluxMom]
  congr 1
  ext P
  unfold massA
  ring

theorem mom_id_eq (hb : 0 < b) (hv : |v| < 1) : mom b v (fun P => P) = v * jnorm b v := by rw [mom_drift hb hv, jnorm_eq hb hv]

theorem slowMom_zero (hb : 0 < b) (hv : |v| < 1) : slowMom b v 0 = v * jnorm b v := by
  rw [← mom_id_eq hb hv, slowMom]
  congr 1
  ext P
  have h := (massA_pos hb P).ne'
  rw [heatQ, add_zero, ← massA, mul_one_div_cancel h, mul_one]

/-! ### The lower bound -/

/-- `v N ≤ N v_θ (1 + t m)`: Jensen's inequality for `ξ = 1/M`, by a tangent. -/
theorem slowMom_lower (hb : 0 < b) (hv0 : 0 ≤ v) (hv : |v| < 1) (ht : 0 ≤ t) :
    v * jnorm b v ≤ slowMom b v t * (1 + t * mF b v (beamRatio b v)) := by
  have hN := jnorm_pos hb hv
  have hx := heatFrac_pos hb hv
  have hxN : 1 / b * mom b v (fun _ => 1) = heatFrac b v * jnorm b v := by rw [heatFrac_eq hb]; field_simp
  rw [mF_eq hb hv]
  set x := heatFrac b v
  have hB : 0 < 1 + t := by linarith
  have ht1 : -1 < t := by linarith
  have hk0 : 0 < 1 + (1 + t) * x := by positivity
  set k := 1 / (1 + (1 + t) * x) with hk
  have hkk : k * (1 + (1 + t) * x) = 1 := by rw [hk]; field_simp
  set α := 1 / (1 + t) + t / (1 + t) * (2 * k - k ^ 2) with hα
  set β := t * (1 / b) * k ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hG0 : ∀ P, 1 * (massA b P * heatQ b t P) + -α * 1 + β * (relMass P)⁻¹
      = t / (1 + t) * (1 - k * (((1 + t) / b + relMass P) / relMass P)) ^ 2 * (relMass P * heatQ b t P) := by
    intro P
    have h1 := relMass_pos P
    have h2 := zero_lt_one.trans_le (heatDen_pos hb ht1 P)
    rw [hα, hβ, massA, heatQ]
    have h3 : 0 < 1 + t + b * relMass P := by positivity
    have h4 : (1 + t) / b + relMass P = (1 + t + b * relMass P) / b := by field_simp
    rw [h4]
    clear_value k
    field_simp
    ring
  have h := mom_even_nonneg hb hv0 hv (G := fun P => 1 * (massA b P * heatQ b t P) + -α * 1 + β * (relMass P)⁻¹) (C := 1 / b + 1 + |α| + β)
    (((continuous_const.mul ((continuous_massA b).mul (continuous_heatQ hb ht1))).add continuous_const).add
      (continuous_const.mul continuous_inv_relMass))
    (fun P => by simp only [massA, heatQ, relMass_neg])
    (fun P => by
      rw [hG0]
      have h1 := relMass_pos P
      have h2 := heatQ_pos hb ht1 P
      positivity)
    (fun P => by
      have h1 := abs_massA_heatQ_le hb ht1 P
      have h2 := abs_inv_relMass_le P
      have h3 := one_le_relMass P
      calc |1 * (massA b P * heatQ b t P) + -α * 1 + β * (relMass P)⁻¹|
          ≤ |1 * (massA b P * heatQ b t P)| + |-α * 1| + |β * (relMass P)⁻¹| := abs_add_three _ _ _
        _ = |massA b P * heatQ b t P| + |α| * 1 + β * |(relMass P)⁻¹| := by
            rw [one_mul, mul_one, mul_one, abs_neg, abs_mul β, abs_of_nonneg hβ0]
        _ ≤ (1 / b + 1) * relMass P + |α| * relMass P + β * (1 * relMass P) := by gcongr
        _ = _ := by ring)
  have j1 : Integrable fun P => P * (massA b P * heatQ b t P) * jexp b v P :=
    integrable_mom_mul hb hv ((continuous_massA b).mul (continuous_heatQ hb ht1)) (abs_massA_heatQ_le hb ht1)
  have j2 : Integrable fun P => P * (relMass P)⁻¹ * jexp b v P := integrable_mom_mul hb hv continuous_inv_relMass abs_inv_relMass_le
  have hsplit : mom b v (fun P => P * (1 * (massA b P * heatQ b t P) + -α * 1 + β * (relMass P)⁻¹))
      = 1 * slowMom b v t + -α * mom b v (fun P => P) + β * mom b v (fun P => P * (relMass P)⁻¹) := by
    rw [slowMom, ← mom_add_three j1 (int_mom hb hv) j2]
    congr 1
    ext P
    ring
  rw [hsplit, mom_id_eq hb hv, mom_quot hb hv] at h
  have h1 : v * jnorm b v * (α - t * k ^ 2 * x) ≤ slowMom b v t := by
    have h2 : β * (v * mom b v fun _ => 1) = v * (t * k ^ 2) * (x * jnorm b v) := by
      rw [← hxN, hβ]
      ring
    rw [h2] at h
    linarith
  have h2 : α - t * k ^ 2 * x = (1 + x) * k := by
    have h3 : (1 + t) * (α - t * k ^ 2 * x) = 1 + t * (2 * k - k * (k * (1 + (1 + t) * x))) := by
      rw [hα]
      field_simp
      ring
    rw [hkk] at h3
    refine mul_left_cancel₀ hB.ne' (h3.trans ?_)
    linear_combination -hkk
  rw [h2] at h1
  have h4 : (1 + x) * k * (1 + t * (x / (1 + x))) = 1 := by
    have h5 : (1 + x) * (1 + t * (x / (1 + x))) = 1 + (1 + t) * x := by
      field_simp
      ring
    calc _ = k * ((1 + x) * (1 + t * (x / (1 + x)))) := by ring
      _ = 1 := by rw [h5, hkk]
  have h6 : 0 ≤ 1 + t * (x / (1 + x)) := by positivity
  calc v * jnorm b v = v * jnorm b v * ((1 + x) * k) * (1 + t * (x / (1 + x))) := by rw [mul_assoc, h4, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h6

/-! ### The upper bound -/

/-- Derivative in the temperature. -/
theorem hasDerivAt_slowMom (hb : 0 < b) (hv : |v| < 1) (ht : -1 < t) : HasDerivAt (slowMom b v) (-(1 / b) * slowMomTwo b v t) t := by
  have hd : ∀ P s : ℝ, -1 < s → HasDerivAt (fun s => P * (massA b P * heatQ b s P) * jexp b v P)
      (-(1 / b) * (P * (massA b P * heatQ b s P ^ 2)) * jexp b v P) s := by
    intro P s hs
    have h0 := zero_lt_one.trans_le (heatDen_pos hb hs P)
    have h1 : HasDerivAt (fun s : ℝ => (1 + s) / b + relMass P) (1 / b) s := (((hasDerivAt_id s).const_add 1).div_const b).add_const _
    have h2 : HasDerivAt (fun s => heatQ b s P) (-(1 / b) * heatQ b s P ^ 2) s := by
      unfold heatQ
      simp only [one_div ((1 + _) / b + relMass P)]
      refine (h1.inv h0.ne').congr_deriv ?_
      field_simp
    refine (((h2.const_mul (massA b P)).const_mul P).mul_const (jexp b v P)).congr_deriv ?_
    ring
  have hT : 0 < 1 / b := by positivity
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t) (s := Ioi (-1))
    (F := fun s P => P * (massA b P * heatQ b s P) * jexp b v P) (F' := fun s P => -(1 / b) * (P * (massA b P * heatQ b s P ^ 2)) * jexp b v P)
    (bound := fun P => 1 / b * (1 / b + 1) * (relMass P ^ 2 * jexp b v P))
    (Ioi_mem_nhds ht) ?_ (integrable_mom_mul hb hv ((continuous_massA b).mul (continuous_heatQ hb ht)) (abs_massA_heatQ_le hb ht)) ?_ ?_ ?_ ?_).2
  · refine h.congr_deriv ?_
    rw [slowMomTwo, mom, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun P => ?_)
    simp only
    ring
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (integrable_mom_mul hb hv ((continuous_massA b).mul (continuous_heatQ hb hs)) (abs_massA_heatQ_le hb hs)).aestronglyMeasurable
  · have h1 := continuous_massA b
    have h2 := continuous_heatQ hb ht
    have h3 := continuous_jexp b v
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun P s hs => ?_
    have h1 := abs_massA_heatQ_sq_le hb hs P
    have h2 := abs_le_relMass P
    have h3 := jexp_pos b v P
    have h4 := relMass_pos P
    calc ‖-(1 / b) * (P * (massA b P * heatQ b s P ^ 2)) * jexp b v P‖ = 1 / b * (|P| * |massA b P * heatQ b s P ^ 2|) * jexp b v P := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul P, abs_neg, abs_of_pos hT, abs_of_pos h3]
      _ ≤ 1 / b * (relMass P * ((1 / b + 1) * relMass P)) * jexp b v P := by gcongr
      _ = _ := by ring
  · exact (integrable_sq_jexp hb hv).const_mul _
  · exact Eventually.of_forall fun P s hs => hd P s hs

/-- Cauchy-Schwarz: `(E [P q])² ≤ E P · E [P q²]` with `q = 1/(θ T + M)`. -/
theorem slowMom_cauchy (hb : 0 < b) (hv0 : 0 ≤ v) (hv : |v| < 1) (ht : -1 < t) (hpos : 0 < slowMom b v t) :
    slowMom b v t ^ 2 ≤ fluxMom b v * slowMomTwo b v t := by
  have hAc := continuous_massA b
  have hQc := continuous_heatQ hb ht
  have i1 : Integrable fun P => P * (massA b P * heatQ b t P ^ 2) * jexp b v P :=
    integrable_mom_mul hb hv (hAc.mul (hQc.pow 2)) (abs_massA_heatQ_sq_le hb ht)
  have i2 : Integrable fun P => P * (massA b P * heatQ b t P) * jexp b v P := integrable_mom_mul hb hv (hAc.mul hQc) (abs_massA_heatQ_le hb ht)
  have hAb : ∀ P, |massA b P| ≤ (1 / b + 1) * relMass P := fun P => by rw [abs_of_pos (massA_pos hb P)]; exact massA_le hb P
  have i3 := integrable_mom_mul hb hv hAc hAb
  have key : ∀ x : ℝ, 0 ≤ x ^ 2 * slowMomTwo b v t + -2 * x * slowMom b v t + 1 * fluxMom b v := by
    intro x
    have h := mom_even_nonneg hb hv0 hv (G := fun P => massA b P * (x * heatQ b t P - 1) ^ 2) (C := (1 / b + 1) * (|x| + 1) ^ 2)
      (hAc.mul (((continuous_const.mul hQc).sub continuous_const).pow 2)) (fun P => by simp only [massA, heatQ, relMass_neg])
      (fun P => mul_nonneg (massA_pos hb P).le (sq_nonneg _)) (fun P => by
        have h1 := heatQ_pos hb ht P
        have h2 := heatQ_le_one hb ht P
        have h3 : |x * heatQ b t P - 1| ≤ |x| + 1 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos h1, abs_one]
          have := mul_le_of_le_one_right (abs_nonneg x) h2
          linarith
        have h4 := relMass_pos P
        calc |massA b P * (x * heatQ b t P - 1) ^ 2| = |massA b P| * |x * heatQ b t P - 1| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ (1 / b + 1) * relMass P * (|x| + 1) ^ 2 := by
              have := hAb P
              gcongr
          _ = _ := by ring)
    have h1 : mom b v (fun P => P * (massA b P * (x * heatQ b t P - 1) ^ 2))
        = x ^ 2 * slowMomTwo b v t + -2 * x * slowMom b v t + 1 * fluxMom b v := by
      rw [slowMomTwo, slowMom, fluxMom, ← mom_add_three i1 i2 i3]
      congr 1
      ext P
      ring
    rwa [h1] at h
  have h := key (fluxMom b v / slowMom b v t)
  set S0 := fluxMom b v
  set S1 := slowMom b v t
  set S2 := slowMomTwo b v t
  have h1 : (S0 / S1) ^ 2 * S2 + -2 * (S0 / S1) * S1 + 1 * S0 = S0 * (S0 * S2 - S1 ^ 2) / S1 ^ 2 := by
    field_simp
    ring
  rw [h1] at h
  have h2 : 0 ≤ S0 * (S0 * S2 - S1 ^ 2) := by
    by_contra hcon
    exact absurd h (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hcon) (by positivity)))
  have h3 : 0 ≤ S0 := by have := key 0; simpa using this
  rcases h3.eq_or_lt with h4 | h4
  · -- `S₀ = 0` is impossible because `S₁ > 0`
    exfalso
    have h5 : ∀ x : ℝ, 0 ≤ x ^ 2 * S2 + -2 * x * S1 := fun x => by have := key x; rw [← h4] at this; simpa using this
    have h6 : 0 < |S2| + 1 := by positivity
    have h7 := h5 (S1 / (|S2| + 1))
    have h8 : (S1 / (|S2| + 1)) ^ 2 * S2 + -2 * (S1 / (|S2| + 1)) * S1 = S1 ^ 2 * (S2 - 2 * (|S2| + 1)) / (|S2| + 1) ^ 2 := by
      field_simp
      ring
    rw [h8] at h7
    have h9 : S2 - 2 * (|S2| + 1) < 0 := by linarith [le_abs_self S2, abs_nonneg S2]
    exact absurd h7 (not_le.2 (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h9) (by positivity)))
  · have := nonneg_of_mul_nonneg_right h2 h4
    linarith

/-- `N v_θ (1 + t m)^p ≤ v N`. -/
theorem slowMom_upper (hb : 0 < b) (hv0 : 0 < v) (hv1 : v < 1) (ht : 0 ≤ t) :
    slowMom b v t * (1 + t * mF b v (beamRatio b v)) ^ pF b v (beamRatio b v) ≤ v * jnorm b v := by
  have hv : |v| < 1 := abs_lt_one_of_mem ⟨hv0.le, hv1⟩
  have hN := jnorm_pos hb hv
  have hm := mF_nonneg hb hv
  have hlow : ∀ s : ℝ, 0 ≤ s → v * jnorm b v ≤ slowMom b v s * (1 + s * mF b v (beamRatio b v)) := fun s hs => slowMom_lower hb hv0.le hv hs
  have hmp := mF_mul_pF hb hv
  rw [← fluxMom_eq hb hv] at hmp
  set m := mF b v (beamRatio b v)
  set p := pF b v (beamRatio b v)
  have hX : ∀ s : ℝ, 0 ≤ s → 0 < 1 + s * m := fun s hs => by positivity
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => slowMom b v s * (1 + s * m) ^ p)
      (-(1 / b) * slowMomTwo b v s * (1 + s * m) ^ p + slowMom b v s * (m * p * (1 + s * m) ^ (p - 1))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s * m) m s := by
      refine (((hasDerivAt_id s).mul_const m).const_add 1).congr_deriv ?_
      ring
    exact (hasDerivAt_slowMom hb hv (by linarith)).mul (h1.rpow_const (Or.inl (hX s hs).ne'))
  have hanti : AntitoneOn (fun s => slowMom b v s * (1 + s * m) ^ p) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have hXs := hX s hs0
    have hl := hlow s hs0
    have hS1 : 0 < slowMom b v s := pos_of_mul_pos_left ((mul_pos hv0 hN).trans_le hl) hXs.le
    have hcs := slowMom_cauchy hb hv0.le hv (by linarith) hS1
    rw [(hd s hs0).deriv, Real.rpow_sub_one hXs.ne']
    set S0 := fluxMom b v
    set S1 := slowMom b v s
    set S2 := slowMomTwo b v s
    set X := 1 + s * m
    have hXp : 0 < X ^ p := Real.rpow_pos_of_pos hXs p
    have hS0 : 0 < S0 := by
      have h1 : 0 < m * p * S0 := by rw [hmp]; positivity
      have h2 : 0 ≤ m * p := mul_nonneg hm (pF_nonneg hb hv)
      exact pos_of_mul_pos_right h1 h2
    have h3 : S1 * (m * p) ≤ 1 / b * S2 * X := by
      refine le_of_mul_le_mul_right ?_ hS0
      have h4 : S1 * (v * jnorm b v) ≤ S1 * (S1 * X) := mul_le_mul_of_nonneg_left hl hS1.le
      have h5 : S1 ^ 2 * X ≤ S0 * S2 * X := mul_le_mul_of_nonneg_right hcs hXs.le
      have hT : 0 < 1 / b := by positivity
      calc S1 * (m * p) * S0 = 1 / b * (S1 * (v * jnorm b v)) := by rw [mul_assoc, hmp]; ring
        _ ≤ 1 / b * (S0 * S2 * X) := mul_le_mul_of_nonneg_left (h4.trans (by linarith)) hT.le
        _ = _ := by ring
    have h6 : -(1 / b) * S2 * X ^ p + S1 * (m * p * (X ^ p / X)) = -((1 / b * S2 * X - S1 * (m * p)) * (X ^ p / X)) := by
      field_simp
      ring
    rw [h6]
    exact neg_nonpos.2 (mul_nonneg (sub_nonneg.2 h3) (by positivity))
  have h := hanti self_mem_Ici ht ht
  simpa [slowMom_zero hb hv] using h

/-! ### The two bounds for the drift -/

/-- `v ≤ v_θ (1 + t m)`. -/
theorem slowDrift_lower (hb : 0 < b) (hv0 : 0 ≤ v) (hv1 : v < 1) (ht : 0 ≤ t) :
    v ≤ slowDrift b (1 + t) v * (1 + t * mF b v (beamRatio b v)) := by
  have hv : |v| < 1 := abs_lt_one_of_mem ⟨hv0, hv1⟩
  have hN := jnorm_pos hb hv
  rw [slowDrift_eq_slowMom hb, div_mul_eq_mul_div, le_div_iff₀ hN]
  exact slowMom_lower hb hv0 hv ht

/-- `v_θ (1 + t m)^p ≤ v`. -/
theorem slowDrift_upper (hb : 0 < b) (hv0 : 0 < v) (hv1 : v < 1) (ht : 0 ≤ t) :
    slowDrift b (1 + t) v * (1 + t * mF b v (beamRatio b v)) ^ pF b v (beamRatio b v) ≤ v := by
  have hv : |v| < 1 := abs_lt_one_of_mem ⟨hv0.le, hv1⟩
  have hN := jnorm_pos hb hv
  rw [slowDrift_eq_slowMom hb, div_mul_eq_mul_div, div_le_iff₀ hN]
  exact slowMom_upper hb hv0 hv1 ht

/-- **Bessel ratio and slowing by heat**, with the ratio `y = beamRatio b u`. -/
theorem beam_ratio_aux (hb : 0 < b) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    RatioBounds (driftZeta b u) (beamRatio b u) ∧ heatFrac b u = chiF b u (beamRatio b u) ∧
      ∀ v : ℝ, 0 < v → v < 1 → ∀ t : ℝ, 0 ≤ t →
        (u ≤ v → v ≤ slowDrift b (1 + t) v * (1 + t * mF b u (beamRatio b u))) ∧
        (v ≤ u → slowDrift b (1 + t) v * (1 + t * mF b u (beamRatio b u)) ^ pF b u (beamRatio b u) ≤ v) := by
  have hu' : |u| < 1 := abs_lt_one_of_mem ⟨hu.le, hu1⟩
  refine ⟨ratioBounds_beamRatio hb hu', heatFrac_eq_chiF hb hu', fun v hv hv1 t ht => ?_⟩
  have hv' : |v| < 1 := abs_lt_one_of_mem ⟨hv.le, hv1⟩
  have hs := (slowDrift_le hb hv' hv.le ht).1
  refine ⟨fun huv => (slowDrift_lower hb hv.le hv1 ht).trans ?_, fun hvu => le_trans ?_ (slowDrift_upper hb hv hv1 ht)⟩
  · have := mF_anti hb hu.le huv hv1
    gcongr
  · have h1 := mF_anti hb hv.le hvu hu1
    have h2 := pF_anti hb hv.le hvu hu1
    have h3 := mF_nonneg hb hu'
    have h4 := pF_nonneg hb hu'
    have h5 : 1 ≤ 1 + t * mF b v (beamRatio b v) := by
      have := mul_nonneg ht (mF_nonneg hb hv')
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hs
    exact (Real.rpow_le_rpow (by positivity) (by gcongr) h4).trans (Real.rpow_le_rpow_of_exponent_le h5 h2)

end WeibelThreshold
