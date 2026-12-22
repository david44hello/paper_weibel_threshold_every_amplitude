-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBessel5.lean - drifting relativistic beams: relative entropy of two beams, and the drift with a given mean velocity after heating
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymBessel4

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u v : ℝ}

/-! ### Taylor's formula with a bound of the second derivative -/

theorem taylor_upper {f f' f'' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x) {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) {C : ℝ} (hC : ∀ x ∈ uIcc u v, f'' x ≤ C) :
    f v - f u - (v - u) * f' u ≤ C / 2 * (v - u) ^ 2 := by
  have hsub : uIcc u v ⊆ s := hs.ordConnected.uIcc_subset hu hv
  have hconv : Convex ℝ (uIcc u v) := convex_uIcc u v
  have dh : ∀ x ∈ uIcc u v, HasDerivAt (fun x => C * (x - u) - (f' x - f' u)) (C - f'' x) x := fun x hx => by
    refine ((((hasDerivAt_id x).sub_const u).const_mul C).sub ((hf' x (hsub hx)).sub_const (f' u))).congr_deriv ?_
    ring
  have dg : ∀ x ∈ uIcc u v, HasDerivAt (fun x => C / 2 * (x - u) ^ 2 - (f x - f u - (x - u) * f' u)) (C * (x - u) - (f' x - f' u)) x := fun x hx => by
    have h1 := ((((hasDerivAt_id x).sub_const u).pow 2).const_mul (C / 2))
    have h2 := ((hf x (hsub hx)).sub_const (f u)).sub (((hasDerivAt_id x).sub_const u).mul_const (f' u))
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have hmono : MonotoneOn (fun x => C * (x - u) - (f' x - f' u)) (uIcc u v) :=
    monotoneOn_of_deriv_nonneg hconv (fun x hx => (dh x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dh x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(dh x (interior_subset hx)).deriv]
        exact sub_nonneg.2 (hC x (interior_subset hx))
  have hum : u ∈ uIcc u v := left_mem_uIcc
  have hvm : v ∈ uIcc u v := right_mem_uIcc
  have hgc : ContinuousOn (fun x => C / 2 * (x - u) ^ 2 - (f x - f u - (x - u) * f' u)) (uIcc u v) :=
    fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have hgd : DifferentiableOn ℝ (fun x => C / 2 * (x - u) ^ 2 - (f x - f u - (x - u) * f' u)) (interior (uIcc u v)) :=
    fun x hx => (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hfin : (fun x => C / 2 * (x - u) ^ 2 - (f x - f u - (x - u) * f' u)) u ≤ (fun x => C / 2 * (x - u) ^ 2 - (f x - f u - (x - u) * f' u)) v := by
    rcases le_total u v with huv | huv
    · refine monotoneOn_of_deriv_nonneg hconv hgc hgd (fun x hx => ?_) hum hvm huv
      have hx' := interior_subset hx
      rw [(dg x hx').deriv]
      have hux : u ≤ x := by rw [uIcc_of_le huv] at hx'; exact hx'.1
      have := hmono hum hx' hux
      simpa using this
    · refine antitoneOn_of_deriv_nonpos hconv hgc hgd (fun x hx => ?_) hvm hum huv
      have hx' := interior_subset hx
      rw [(dg x hx').deriv]
      have hux : x ≤ u := by rw [uIcc_of_ge huv] at hx'; exact hx'.2
      have := hmono hx' hum hux
      simpa using this
  simp only [sub_self] at hfin
  linarith

/-! ### The logarithm of the normalization -/

theorem hasDerivAt_jnorm (hb : 0 < b) (hu : |u| < 1) : HasDerivAt (jnorm b) (b * fluxMom b u) u :=
  hasDerivAt_mom_drift hb hu (continuous_massA b) (C := 1 / b + 1) fun P =>
    (abs_of_pos (massA_pos hb P)).le.trans (massA_le hb P)

/-- `(ln N)' = 4 u γ² + b² u / (2 + r)`. -/
noncomputable def logSlope (b x : ℝ) : ℝ := 4 * x / (1 - x ^ 2) + b ^ 2 * x / (2 + ratioR b x)

theorem fluxMom_div (hb : 0 < b) (hu : |u| < 1) : b * fluxMom b u / jnorm b u = logSlope b u := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  have h0 := mom_one_pos hb hu
  have h1 := mom_flux hb hu
  rw [← fluxMom_eq hb hu] at h1
  have hN : jnorm b u = mom b u (fun _ => 1) * (2 + ratioR b u) / (b * (1 - u ^ 2)) := by
    rw [eq_div_iff (by positivity), ← jnorm_ratioR hb hu]
    ring
  have h2 : fluxMom b u = u * (4 / b * jnorm b u + mom b u (fun _ => 1)) / (1 - u ^ 2) := by
    rw [eq_div_iff hs.ne', ← h1]
    ring
  rw [h2, hN, logSlope]
  field_simp

theorem hasDerivAt_log_jnorm (hb : 0 < b) (hu : |u| < 1) : HasDerivAt (fun x => Real.log (jnorm b x)) (logSlope b u) u := by
  rw [← fluxMom_div hb hu]
  exact (hasDerivAt_jnorm hb hu).log (jnorm_pos hb hu).ne'

/-- `(ln N)''`. -/
noncomputable def logCurv (b x : ℝ) : ℝ :=
  4 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 + b ^ 2 / (2 + ratioR b x)
    + b ^ 2 * x ^ 2 * (ratioR b x ^ 2 + 2 * ratioR b x - b ^ 2 * (1 - x ^ 2)) / ((1 - x ^ 2) * (2 + ratioR b x) ^ 2)

theorem hasDerivAt_logSlope (hb : 0 < b) (hu : |u| < 1) : HasDerivAt (logSlope b) (logCurv b u) u := by
  have hs := one_sub_sq_pos hu
  have hr := (ratioR_facts hb hu).1
  have hr2 : 0 < 2 + ratioR b u := by positivity
  have d1 : HasDerivAt (fun x : ℝ => 4 * x) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
  have d2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
    refine ((hasDerivAt_pow 2 u).const_sub 1).congr_deriv ?_
    norm_num
  have d3 : HasDerivAt (fun x : ℝ => b ^ 2 * x) (b ^ 2) u := by simpa using (hasDerivAt_id u).const_mul (b ^ 2)
  have d4 := (hasDerivAt_ratioR hb hu).const_add 2
  refine ((d1.div d2 hs.ne').add (d3.div d4 hr2.ne')).congr_deriv ?_
  unfold logCurv
  field_simp
  ring

/-- `(ln N)'' ≤ Λ`. -/
theorem logCurv_le (hb : 0 < b) (hu : |u| < 1) : logCurv b u ≤ lambdaF b u := by
  have hs2 := one_sub_sq_pos hu
  obtain ⟨hr, h2, h3, h4⟩ := ratioR_facts hb hu
  have hs : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hs2
  have hssq := Real.sq_sqrt hs2.le
  unfold logCurv lambdaF driftGamma
  set s := √(1 - u ^ 2)
  set r := ratioR b u
  rw [← hssq] at h2 h3 h4 ⊢
  have hr2 : 0 < 2 + r := by positivity
  have hbs : b * s ≤ 2 + r := by
    refine abs_le_of_sq_le_sq' ?_ hr2.le |>.2
    nlinarith
  have e1 : b ^ 2 / (2 + r) ≤ b / s := by
    rw [div_le_div_iff₀ hr2 hs]
    nlinarith
  have e2 : b ^ 2 * u ^ 2 * (r ^ 2 + 2 * r - b ^ 2 * s ^ 2) / (s ^ 2 * (2 + r) ^ 2) ≤ b * u ^ 2 / s ^ 3 := by
    calc _ ≤ b ^ 2 * u ^ 2 * (2 + r) / (s ^ 2 * (2 + r) ^ 2) := by
          have : r ^ 2 + 2 * r - b ^ 2 * s ^ 2 ≤ 2 + r := by linarith
          gcongr
      _ = b ^ 2 / (2 + r) * (u ^ 2 / s ^ 2) := by field_simp
      _ ≤ b / s * (u ^ 2 / s ^ 2) := by gcongr
      _ = _ := by field_simp
  have e3 : b / s + b * u ^ 2 / s ^ 3 = b * (1 / s) ^ 3 := by
    have h5 : s ^ 2 + u ^ 2 = 1 := by rw [hssq]; ring
    field_simp
    linear_combination h5
  have e4 : 4 * (1 + u ^ 2) / (s ^ 2) ^ 2 = (1 / s) ^ 4 * (4 + 4 * u ^ 2) := by
    field_simp
  rw [e4]
  linarith

theorem lambdaF_mono (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : lambdaF b x ≤ lambdaF b y := by
  have hy1 : |y| < 1 := abs_lt_one_of_mem ⟨hx.trans hxy, hy⟩
  have hx1 : |x| < 1 := abs_lt_one_of_mem ⟨hx, hxy.trans_lt hy⟩
  have h1 : driftGamma x ≤ driftGamma y := by
    unfold driftGamma
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (one_sub_sq_pos hy1)) (Real.sqrt_le_sqrt (by nlinarith))
  have h2 := driftGamma_pos hx1
  unfold lambdaF
  gcongr

theorem integral_beam_mom (hb : 0 < b) (u : ℝ) :
    ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P = fluxMom b u / jnorm b u := by
  unfold fluxMom mom
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only
  rw [beamDensity_Rel hb, massA]
  ring

/-- **Relative entropy of two beams.** -/
theorem beam_entropy_aux (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Real.log (jnorm b v) - Real.log (jnorm b u) - b * (v - u) * ∫ P, beamDensity (volume : Measure (Mom 2)) energyRel b u P * P
      ≤ 1 / 2 * lambdaF b (max u v) * (v - u) ^ 2 := by
  have hu' : |u| < 1 := abs_lt_one_of_mem ⟨hu.le, hu1⟩
  have h := taylor_upper (f := fun x => Real.log (jnorm b x)) (f' := logSlope b) (f'' := logCurv b) (convex_Ico (0 : ℝ) 1)
    (fun x hx => hasDerivAt_log_jnorm hb (abs_lt_one_of_mem hx)) (fun x hx => hasDerivAt_logSlope hb (abs_lt_one_of_mem hx))
    (u := u) (v := v) ⟨hu.le, hu1⟩ ⟨hv.le, hv1⟩ (C := lambdaF b (max u v)) (fun x hx => by
      have hx0 : 0 ≤ x := (le_min hu.le hv.le).trans hx.1
      have hx1 : x ≤ max u v := hx.2
      have hm : max u v < 1 := max_lt hu1 hv1
      exact (logCurv_le hb (abs_lt_one_of_mem ⟨hx0, hx1.trans_lt hm⟩)).trans (lambdaF_mono hb hx0 hx1 hm))
  rw [integral_beam_mom hb, show b * (v - u) * (fluxMom b u / jnorm b u) = (v - u) * (b * fluxMom b u / jnorm b u) by ring, fluxMom_div hb hu']
  linarith

/-! ### Every speed is reached -/

theorem continuousAt_slowDrift (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (hu : |u| < 1) : ContinuousAt (slowDrift b (1 + t)) u := by
  have ht1 : -1 < t := by linarith
  have h1 : slowDrift b (1 + t) = fun x => mom b x (fun P => P * (massA b P * heatQ b t P)) / jnorm b x := by
    ext x
    exact slowDrift_eq_slowMom hb x t
  rw [h1]
  refine ContinuousAt.div ?_ (hasDerivAt_jnorm hb hu).continuousAt (jnorm_pos hb hu).ne'
  refine (hasDerivAt_mom_drift hb hu (f := fun P => P * (massA b P * heatQ b t P)) (C := 1 / b + 1)
    (continuous_id.mul ((continuous_massA b).mul (continuous_heatQ hb ht1))) fun P => ?_).continuousAt
  have h2 := massA_le hb P
  have h3 := heatQ_pos hb ht1 P
  have h4 := relMass_mul_heatQ_le hb ht1 P
  have h5 := abs_le_relMass P
  have h6 := massA_pos hb P
  have h7 := relMass_pos P
  have h8 : 0 < 1 / b + 1 := by positivity
  calc |P * (massA b P * heatQ b t P)| = |P| * (massA b P * heatQ b t P) := by rw [abs_mul, abs_of_pos (mul_pos h6 h3)]
    _ ≤ relMass P * ((1 / b + 1) * relMass P * heatQ b t P) := by gcongr
    _ = (1 / b + 1) * relMass P * (relMass P * heatQ b t P) := by ring
    _ ≤ (1 / b + 1) * relMass P * 1 := by gcongr
    _ = _ := mul_one _

/-- `m ≤ 1 - v`. -/
theorem mF_le (hb : 0 < b) (hv0 : 0 ≤ v) (hv1 : v < 1) : mF b v (beamRatio b v) ≤ 1 - v := by
  have hv : |v| < 1 := abs_lt_one_of_mem ⟨hv0, hv1⟩
  have hr := (ratioR_facts hb hv).1
  have hx := heatFrac_pos hb hv
  have h1 : mF b v (beamRatio b v) ≤ heatFrac b v := by
    rw [mF_eq hb hv]
    exact div_le_self hx.le (by linarith)
  have h2 : heatFrac b v ≤ 1 - v := by
    rw [heatFrac_ratioR hb hv, div_le_iff₀ (by positivity)]
    nlinarith
  exact h1.trans h2

/-- Every speed `w ∈ (0,1)` is the mean velocity after heating of a beam with some drift. -/
theorem slowDrift_surjective_aux (hb : 0 < b) {θ : ℝ} (hθ : 1 ≤ θ) {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ slowDrift b θ v = w := by
  obtain ⟨t, rfl⟩ : ∃ t, θ = 1 + t := ⟨θ - 1, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hd : 0 < 1 + w * t := by positivity
  set v₁ := w * (1 + t) / (1 + w * t) with hv₁
  have h0 : 0 < v₁ := by positivity
  have h1 : v₁ < 1 := by
    rw [hv₁, div_lt_one hd]
    linarith
  have hreach : w ≤ slowDrift b (1 + t) v₁ := by
    have h2 := slowDrift_lower hb h0.le h1 ht
    have h3 := mF_le hb h0.le h1
    have h4 := (slowDrift_le hb (abs_lt_one_of_mem ⟨h0.le, h1⟩) h0.le ht).1
    have h5 : v₁ ≤ slowDrift b (1 + t) v₁ * (1 + t * (1 - v₁)) := h2.trans (by gcongr)
    have h6 : v₁ = w * (1 + t * (1 - v₁)) := by
      rw [hv₁]
      field_simp
      ring
    have h7 : 0 < 1 + t * (1 - v₁) := by
      have := mul_nonneg ht (sub_nonneg.2 h1.le)
      linarith
    refine le_of_mul_le_mul_right ?_ h7
    rwa [← h6]
  have hzero : slowDrift b (1 + t) 0 = 0 := by
    have := slowDrift_neg (u := 0) hb (1 + t)
    rw [neg_zero] at this
    linarith
  have hcont : ContinuousOn (slowDrift b (1 + t)) (Icc 0 v₁) := fun x hx =>
    (continuousAt_slowDrift hb ht (abs_lt_one_of_mem ⟨hx.1, hx.2.trans_lt h1⟩)).continuousWithinAt
  obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc h0.le hcont ⟨by rw [hzero]; exact hw.le, hreach⟩
  refine ⟨v, hv.1.lt_of_ne ?_, hv.2.trans_lt h1, hvw⟩
  rintro rfl
  rw [hzero] at hvw
  exact hw.ne hvw

end WeibelThreshold
