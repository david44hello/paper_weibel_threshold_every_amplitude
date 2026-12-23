-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBessel3.lean - drifting relativistic beams: heat fraction and Turan ratio as functions of the drift
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymBessel2

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u v : ℝ}

theorem driftGamma_sq (hu : |u| < 1) : driftGamma u ^ 2 = 1 / (1 - u ^ 2) := by
  rw [driftGamma, div_pow, one_pow, Real.sq_sqrt (one_sub_sq_pos hu).le]

theorem driftGamma_pos (hu : |u| < 1) : 0 < driftGamma u := one_div_pos.2 (Real.sqrt_pos.2 (one_sub_sq_pos hu))

theorem driftZeta_sq (hu : |u| < 1) : driftZeta b u ^ 2 = b ^ 2 * (1 - u ^ 2) := by
  rw [driftZeta, mul_pow, Real.sq_sqrt (one_sub_sq_pos hu).le]

theorem driftZeta_pos (hb : 0 < b) (hu : |u| < 1) : 0 < driftZeta b u := mul_pos hb (Real.sqrt_pos.2 (one_sub_sq_pos hu))

/-- `r = ζ K₀(ζ) / K₁(ζ) = b J / I₀`. -/
noncomputable def ratioR (b u : ℝ) : ℝ := b * mom b u (fun P => (relMass P)⁻¹) / mom b u fun _ => 1

theorem zeta_mul_beamRatio (hu : |u| < 1) : driftZeta b u * beamRatio b u = ratioR b u := by
  have hs : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hu)
  unfold driftZeta beamRatio ratioR
  rw [mul_div_assoc', mul_assoc b, mul_left_comm, mul_div_mul_left _ _ hs.ne']

/-- `0 < r ≤ ζ` and `0 ≤ r² + r - ζ² ≤ 2`, with `ζ² = b² (1 - u²)`. -/
theorem ratioR_facts (hb : 0 < b) (hu : |u| < 1) :
    0 < ratioR b u ∧ ratioR b u ^ 2 ≤ b ^ 2 * (1 - u ^ 2) ∧ b ^ 2 * (1 - u ^ 2) ≤ ratioR b u ^ 2 + ratioR b u ∧
      ratioR b u ^ 2 + ratioR b u ≤ b ^ 2 * (1 - u ^ 2) + 2 := by
  have hz := driftZeta_pos hb hu
  obtain ⟨h1, h2, h3, h4⟩ := ratio_algebra hz (ratioBounds_beamRatio hb hu)
  rw [zeta_mul_beamRatio hu] at h1 h2 h3 h4
  rw [driftZeta_sq hu] at h3 h4
  refine ⟨h1, ?_, h3, h4⟩
  rw [← driftZeta_sq hu]
  exact pow_le_pow_left₀ h1.le h2 2

/-- `N = I₀ (2 + r) / (b (1 - u²))`. -/
theorem jnorm_ratioR (hb : 0 < b) (hu : |u| < 1) : b * (1 - u ^ 2) * jnorm b u = mom b u (fun _ => 1) * (2 + ratioR b u) := by
  have h := jnorm_relation hb hu
  have h0 := mom_one_pos hb hu
  rw [mul_assoc, h, ratioR]
  field_simp

/-- `dr/du = u (b² - (r² + 2 r) / (1 - u²))`. -/
theorem hasDerivAt_ratioR (hb : 0 < b) (hu : |u| < 1) :
    HasDerivAt (ratioR b) (u * (b ^ 2 - (ratioR b u ^ 2 + 2 * ratioR b u) / (1 - u ^ 2))) u := by
  have h0 := mom_one_pos hb hu
  have hs := one_sub_sq_pos hu
  have hN : jnorm b u = mom b u (fun _ => 1) * (2 + ratioR b u) / (b * (1 - u ^ 2)) := by
    rw [eq_div_iff (by positivity), ← jnorm_ratioR hb hu]
    ring
  refine (((hasDerivAt_inv_drift hb hu).const_mul b).div (hasDerivAt_one_drift hb hu) h0.ne').congr_deriv ?_
  rw [hN]
  have hr : b * mom b u (fun P => (relMass P)⁻¹) = ratioR b u * mom b u fun _ => 1 := by
    unfold ratioR
    field_simp
  rw [hr]
  field_simp
  ring

theorem heatFrac_ratioR (hb : 0 < b) (hu : |u| < 1) : heatFrac b u = (1 - u ^ 2) / (2 + ratioR b u) := by
  have hN := jnorm_pos hb hu
  have hr := (ratioR_facts hb hu).1
  rw [heatFrac_eq hb, div_eq_div_iff hN.ne' (by positivity)]
  have h := jnorm_ratioR hb hu
  field_simp
  linear_combination -h

/-- `χ` is the mean of `T/(T + M)`. -/
theorem heatFrac_eq_chiF (hb : 0 < b) (hu : |u| < 1) : heatFrac b u = chiF b u (beamRatio b u) := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  rw [heatFrac_ratioR hb hu, chiF, zeta_mul_beamRatio hu, driftGamma_sq hu]
  field_simp

theorem heatFrac_pos (hb : 0 < b) (hu : |u| < 1) : 0 < heatFrac b u := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  rw [heatFrac_ratioR hb hu]
  positivity

/-- `K₁ K₃ / K₂²` at the drift `u`. -/
noncomputable def turanRatio (b u : ℝ) : ℝ := b ^ 2 * (1 - u ^ 2) / (2 + ratioR b u) ^ 2 + 4 / (2 + ratioR b u)

theorem turanRatio_eq (hu : |u| < 1) : turanRatio b u = turanF b u (beamRatio b u) := by
  rw [turanRatio, turanF, zeta_mul_beamRatio hu, div_pow, driftZeta_sq hu]

theorem turanRatio_pos (hb : 0 < b) (hu : |u| < 1) : 0 < turanRatio b u := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  unfold turanRatio
  positivity

theorem abs_lt_one_of_mem (hx : u ∈ Ico (0 : ℝ) 1) : |u| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2

/-- The heat fraction does not increase with the drift. -/
theorem heatFrac_anti (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : heatFrac b v ≤ heatFrac b u := by
  have hder : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt (fun x => (1 - x ^ 2) / (2 + ratioR b x))
      ((-(2 * x) * (2 + ratioR b x) - (1 - x ^ 2) * (x * (b ^ 2 - (ratioR b x ^ 2 + 2 * ratioR b x) / (1 - x ^ 2)))) / (2 + ratioR b x) ^ 2) x := by
    intro x hx
    have hx1 := abs_lt_one_of_mem hx
    have hr := (ratioR_facts hb hx1).1
    refine (((hasDerivAt_pow 2 x).const_sub 1).div ((hasDerivAt_ratioR hb hx1).const_add 2) (by positivity)).congr_deriv ?_
    norm_num
  have hanti : AntitoneOn (fun x => (1 - x ^ 2) / (2 + ratioR b x)) (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have hx1 := abs_lt_one_of_mem hx'
    have hs := one_sub_sq_pos hx1
    obtain ⟨h1, h2, h3, h4⟩ := ratioR_facts hb hx1
    rw [(hder x hx').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h5 : (1 - x ^ 2) * (x * (b ^ 2 - (ratioR b x ^ 2 + 2 * ratioR b x) / (1 - x ^ 2)))
        = x * (b ^ 2 * (1 - x ^ 2) - (ratioR b x ^ 2 + 2 * ratioR b x)) := by
      field_simp
    rw [h5]
    have h6 := mul_nonneg hx'.1 (by linarith : 0 ≤ 4 + b ^ 2 * (1 - x ^ 2) - ratioR b x ^ 2)
    nlinarith
  have hu1 : u ∈ Ico (0 : ℝ) 1 := ⟨hu, huv.trans_lt hv⟩
  have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
  rw [heatFrac_ratioR hb (abs_lt_one_of_mem hu1), heatFrac_ratioR hb (abs_lt_one_of_mem hv1)]
  exact hanti hu1 hv1 huv

/-- The algebra of the monotonicity of `K₁ K₃ / K₂²`; `z = ζ²`. -/
theorem turan_algebra {r z : ℝ} (hr : 0 < r) (h1 : z ≤ r ^ 2 + r) (h2 : r ^ 2 + r ≤ z + 2) :
    0 ≤ (2 * z + 4 * (2 + r)) * (r ^ 2 + 2 * r - z) - 2 * z * (2 + r) := by
  obtain ⟨a, ha⟩ : ∃ a, a = r ^ 2 + r - z := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a ≤ 2 := by linarith
  have hz : z = r ^ 2 + r - a := by linarith
  have h3 : (2 * z + 4 * (2 + r)) * (r ^ 2 + 2 * r - z) - 2 * z * (2 + r)
      = 2 * (2 * r + 3 * (r * a) + a * r ^ 2 + a * (6 - a)) := by
    rw [hz]
    ring
  rw [h3]
  have h4 := mul_nonneg ha0 (by linarith : 0 ≤ 6 - a)
  have h5 := mul_nonneg hr.le ha0
  have h6 := mul_nonneg ha0 (sq_nonneg r)
  linarith

/-- The ratio `K₁ K₃ / K₂²` does not decrease with the drift. -/
theorem turanRatio_mono (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : turanRatio b u ≤ turanRatio b v := by
  set R' : ℝ → ℝ := fun x => x * (b ^ 2 - (ratioR b x ^ 2 + 2 * ratioR b x) / (1 - x ^ 2)) with hR'
  have hder : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt (turanRatio b)
      ((-(2 * b ^ 2 * x) * (2 + ratioR b x) - (2 * (b ^ 2 * (1 - x ^ 2)) + 4 * (2 + ratioR b x)) * R' x) / (2 + ratioR b x) ^ 3) x := by
    intro x hx
    have hx1 := abs_lt_one_of_mem hx
    have hr := (ratioR_facts hb hx1).1
    have hs : 0 < 2 + ratioR b x := by positivity
    have d1 : HasDerivAt (fun x => 2 + ratioR b x) (R' x) x := (hasDerivAt_ratioR hb hx1).const_add 2
    have d2 : HasDerivAt (fun x : ℝ => b ^ 2 * (1 - x ^ 2)) (-(2 * b ^ 2 * x)) x := by
      refine (((hasDerivAt_pow 2 x).const_sub 1).const_mul (b ^ 2)).congr_deriv ?_
      push_cast
      ring
    refine ((d2.div (d1.pow 2) (pow_pos hs 2).ne').add ((hasDerivAt_const x (4 : ℝ)).div d1 hs.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hmono : MonotoneOn (turanRatio b) (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have hx1 := abs_lt_one_of_mem hx'
    have hs := one_sub_sq_pos hx1
    obtain ⟨h1, h2, h3, h4⟩ := ratioR_facts hb hx1
    rw [(hder x hx').deriv]
    refine div_nonneg ?_ (by positivity)
    refine nonneg_of_mul_nonneg_right (a := 1 - x ^ 2) ?_ hs
    have h5 : (1 - x ^ 2) * R' x = -(x * (ratioR b x ^ 2 + 2 * ratioR b x - b ^ 2 * (1 - x ^ 2))) := by
      simp only [hR']
      field_simp
      ring
    have h6 := mul_nonneg hx'.1 (turan_algebra h1 h3 h4)
    refine le_of_le_of_eq h6 ?_
    linear_combination (2 * (b ^ 2 * (1 - x ^ 2)) + 4 * (2 + ratioR b x)) * h5
  exact hmono ⟨hu, huv.trans_lt hv⟩ ⟨hu.trans huv, hv⟩ huv

/-! ### The numbers `m` and `p` -/

theorem mF_eq (hb : 0 < b) (hu : |u| < 1) : mF b u (beamRatio b u) = heatFrac b u / (1 + heatFrac b u) := by
  rw [mF, ← heatFrac_eq_chiF hb hu]

theorem pF_eq (hb : 0 < b) (hu : |u| < 1) : pF b u (beamRatio b u) = (1 + heatFrac b u) / turanRatio b u := by
  rw [pF, ← heatFrac_eq_chiF hb hu, turanRatio_eq hu]

theorem mF_nonneg (hb : 0 < b) (hu : |u| < 1) : 0 ≤ mF b u (beamRatio b u) := by
  rw [mF_eq hb hu]
  have := heatFrac_pos hb hu
  positivity

theorem mF_anti (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : mF b v (beamRatio b v) ≤ mF b u (beamRatio b u) := by
  have hu1 : |u| < 1 := abs_lt_one_of_mem ⟨hu, huv.trans_lt hv⟩
  have hv1 : |v| < 1 := abs_lt_one_of_mem ⟨hu.trans huv, hv⟩
  have h1 := heatFrac_anti hb hu huv hv
  have h2 := heatFrac_pos hb hu1
  have h3 := heatFrac_pos hb hv1
  rw [mF_eq hb hu1, mF_eq hb hv1, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem pF_nonneg (hb : 0 < b) (hu : |u| < 1) : 0 ≤ pF b u (beamRatio b u) := by
  rw [pF_eq hb hu]
  have := heatFrac_pos hb hu
  have := turanRatio_pos hb hu
  positivity

theorem pF_anti (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) : pF b v (beamRatio b v) ≤ pF b u (beamRatio b u) := by
  have hu1 : |u| < 1 := abs_lt_one_of_mem ⟨hu, huv.trans_lt hv⟩
  have hv1 : |v| < 1 := abs_lt_one_of_mem ⟨hu.trans huv, hv⟩
  have h2 := heatFrac_pos hb hu1
  rw [pF_eq hb hu1, pF_eq hb hv1]
  exact div_le_div₀ (by positivity) (by linarith [heatFrac_anti hb hu huv hv]) (turanRatio_pos hb hu1) (turanRatio_mono hb hu huv hv)

/-- The momentum of a beam: `I₀ ∫ (T + M) P e = u N² K₁ K₃ / K₂²`. -/
theorem flux_turan (hb : 0 < b) (hu : |u| < 1) :
    mom b u (fun _ => 1) * (1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P)) = u * jnorm b u ^ 2 * turanRatio b u := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  have h0 := mom_one_pos hb hu
  have h1 := mom_flux hb hu
  have hN : jnorm b u = mom b u (fun _ => 1) * (2 + ratioR b u) / (b * (1 - u ^ 2)) := by
    rw [eq_div_iff (by positivity), ← jnorm_ratioR hb hu]
    ring
  have h2 : 1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P) = u * (4 / b * jnorm b u + mom b u (fun _ => 1)) / (1 - u ^ 2) := by
    rw [eq_div_iff hs.ne', ← h1]
    ring
  rw [h2, hN, turanRatio]
  field_simp
  ring

/-- `m p N₁ = T u N` with `N₁ = ∫ (T + M) P e`. -/
theorem mF_mul_pF (hb : 0 < b) (hu : |u| < 1) :
    mF b u (beamRatio b u) * pF b u (beamRatio b u) * (1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P)) = 1 / b * u * jnorm b u := by
  have hh := heatFrac_pos hb hu
  have ht := turanRatio_pos hb hu
  have hN := jnorm_pos hb hu
  have h0 := mom_one_pos hb hu
  have h1 := flux_turan hb hu
  have h2 : mF b u (beamRatio b u) * pF b u (beamRatio b u) = heatFrac b u / turanRatio b u := by
    rw [mF_eq hb hu, pF_eq hb hu]
    field_simp
  rw [h2, heatFrac_eq hb]
  set S := 1 / b * mom b u (fun P => P) + mom b u (fun P => P * relMass P)
  field_simp
  linear_combination h1

end WeibelThreshold
