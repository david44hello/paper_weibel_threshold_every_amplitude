-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
ColdBeams.lean - the exact one-dimensional threshold for nonrelativistic beams that are colder along z than across
-/
-- version 1.3, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Variance
public import WeibelThreshold.Instances

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Real Topology NNReal

namespace WeibelThreshold

/-! ### From a bound for the gain to the threshold -/

/-- The free-energy inequality in time: `b Em(t) ≤ b B + b G[A(t)]`. -/
theorem field_le_budget_add_gain {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}
    (hε : EnergyLaw μ ε b) (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × W → ℝ} (hsol : IsEvolution μ ε g L lam I Em A A' ρ) {t : ℝ} (ht : t ∈ I) :
    b * Em t ≤ b * budget μ ε b g L (Em 0) (A 0) (ρ 0)
      + ∫ P, (Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P)) ∂g := by
  have := boxMeasure_isProbability hL
  have hAc : Continuous (A t) := continuous_iff_continuousAt.2 fun x => (hsol.deriv t ht x).continuousAt
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic t ht) hAc
  have hs0 := hsol.state 0 hsol.zero_mem
  obtain ⟨M0, hM0⟩ := periodic_bounded hL (hsol.periodic 0 hsol.zero_mem)
    (continuous_iff_continuousAt.2 fun x => (hsol.deriv 0 hsol.zero_mem x).continuousAt)
  obtain ⟨hPi, hZi⟩ := integrable_abs_and_log hε hb hL hM0 hs0
  have hDm : Measurable fun P => Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P) :=
    (measurable_meanPartitionFn hε hL hAc.measurable).log.sub hε.measurable_partitionFn.log
  have hDi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P)) g := by
    refine (((hPi.add (integrable_const (M + 1))).const_mul (b * M))).mono' hDm.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_log_meanPartitionFn_sub_le hε hb hL hAc.measurable hM P).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  have hQi : Integrable (fun P => Real.log (meanPartitionFn μ ε b L (A t) P)) g := (hDi.add hZi).congr (Eventually.of_forall fun P => sub_add_cancel _ _)
  have hfree := free_energy_nonneg hε hb hL hAc.measurable hM (hsol.state t ht) hQi
  rw [integral_sub hQi hZi]
  have hen := mul_le_mul_of_nonneg_left (hsol.energy t ht) hb.le
  have hent := hsol.entropy t ht
  set K0 := kineticEnergy μ ε g L (A 0) (ρ 0) with hK0
  set S0 := entropyIntegral μ g L (ρ 0) with hS0
  set Z0 := ∫ P, Real.log (partitionFn μ ε b P) ∂g with hZ0
  have : b * budget μ ε b g L (Em 0) (A 0) (ρ 0) = b * (Em 0 + K0) + S0 + Z0 := by
    rw [budget, ← hK0, ← hS0, ← hZ0]
    field_simp
    ring
  rw [this]
  linarith

/-- If the gain is at most `(L/2π)²/2 b² U ⟨A'²⟩` and `(k λ)² > b U`, the field energy is at most `B / (1 - b U / (k λ)²)`. -/
theorem threshold_of_gain {W : Type*} [MeasurableSpace W] {μ : Measure W} [SFinite μ] [NeZero μ] {ε : W → ℝ → ℝ} {b : ℝ}
    (hε : EnergyLaw μ ε b) (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × W → ℝ} (hsol : IsEvolution μ ε g L lam I Em A A' ρ)
    {U : ℝ} (hU0 : 0 ≤ U) (hthr : b * U < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I)
    (hgain : ∫ P, (Real.log (meanPartitionFn μ ε b L (A t) P) - Real.log (partitionFn μ ε b P)) ∂g
      ≤ (L / (2 * π)) ^ 2 / 2 * b ^ 2 * U * mean L (fun x => A' t x ^ 2)) :
    Em t ≤ budget μ ε b g L (Em 0) (A 0) (ρ 0) / (1 - b * U / (2 * π / L * lam) ^ 2) := by
  have h0 := field_le_budget_add_gain hε hb hL hsol ht
  have hfield := hsol.field t ht
  set D := mean L (fun x => A' t x ^ 2)
  set q : ℝ := (2 * π / L * lam) ^ 2 with hq
  have hq0 : 0 < q := lt_of_le_of_lt (mul_nonneg hb.le hU0) hthr
  have hlam : lam ≠ 0 := by
    rintro rfl
    simp [hq] at hq0
  have hpi := Real.pi_pos
  have hrel : (L / (2 * π)) ^ 2 / 2 * b ^ 2 * U * D = b * (b * U / q) * (lam ^ 2 / 2 * D) := by
    rw [hq]
    field_simp
  have hr0 : 0 ≤ b * U / q := by positivity
  have hr1 : 0 < 1 - b * U / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hthr
  have hstep : (L / (2 * π)) ^ 2 / 2 * b ^ 2 * U * D ≤ b * (b * U / q * Em t) := by
    rw [hrel, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfield hr0) hb.le
  rw [le_div_iff₀ hr1]
  refine le_of_mul_le_mul_left ?_ hb
  linarith

/-! ### The function `Ψ(v) = ln ⟨exp (b (v A - A²/2))⟩` -/

section Psi

variable {b L M : ℝ} {A : ℝ → ℝ}

/-- `⟨exp (b (v A - A²/2)) φ⟩`. -/
noncomputable def tiltMean (b L : ℝ) (A φ : ℝ → ℝ) (v : ℝ) : ℝ := mean L (fun x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * φ x)

theorem hasDerivAt_tiltMean (hb : 0 < b) (hL : 0 < L) (hA : Continuous A) (hM : ∀ x, |A x| ≤ M) {φ : ℝ → ℝ} (hφ : Continuous φ) (v : ℝ) :
    HasDerivAt (tiltMean b L A φ) (b * tiltMean b L A (fun x => A x * φ x) v) v := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := L) (x₀ := v) (s := Metric.ball v 1)
    (F := fun v x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * φ x) (F' := fun v x => b * (Real.exp (b * (v * A x - A x ^ 2 / 2)) * (A x * φ x)))
    (bound := fun x => b * (Real.exp (b * ((|v| + 1) * M)) * (M * |φ x|))) (Metric.ball_mem_nhds v one_pos)
    (Eventually.of_forall fun v => (by fun_prop : Continuous fun x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * φ x).aestronglyMeasurable)
    ((by fun_prop : Continuous fun x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * φ x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => b * (Real.exp (b * (v * A x - A x ^ 2 / 2)) * (A x * φ x))).aestronglyMeasurable)
    (Eventually.of_forall fun x _ w hw => by
      have hw1 : |w| ≤ |v| + 1 := by
        have h1 : |w - v| < 1 := by simpa [Real.dist_eq] using hw
        have h2 := abs_add_le (w - v) v
        rw [sub_add_cancel] at h2
        linarith
      have h3 : w * A x ≤ (|v| + 1) * M := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hw1 (hM x) (abs_nonneg _) (by positivity))
      have h4 : Real.exp (b * (w * A x - A x ^ 2 / 2)) ≤ Real.exp (b * ((|v| + 1) * M)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A x)]) hb.le)
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.norm_eq_abs]
      have := hM x
      gcongr)
    ((by fun_prop : Continuous fun x => b * (Real.exp (b * ((|v| + 1) * M)) * (M * |φ x|))).intervalIntegrable _ _)
    (Eventually.of_forall fun x _ w _ => by
      have h1 : HasDerivAt (fun w : ℝ => b * (w * A x - A x ^ 2 / 2)) (b * A x) w := by
        have := (((hasDerivAt_id w).mul_const (A x)).sub_const (A x ^ 2 / 2)).const_mul b
        simpa using this
      refine (h1.exp.mul_const (φ x)).congr_deriv ?_
      ring)
  have h2 := h.2.const_mul L⁻¹
  refine h2.congr_deriv ?_
  unfold tiltMean mean
  rw [intervalIntegral.integral_const_mul]
  ring

theorem tiltMean_pos (hL : 0 < L) (hA : Continuous A) (v : ℝ) : 0 < tiltMean b L A (fun _ => 1) v :=
  mean_pos hL (by fun_prop) fun x => by positivity

/-- The derivative of `Ψ(v) - κ v²/2` does not increase, if `κ ≥ b² (L/2π)² ⟨A'²⟩`. -/
theorem antitone_deriv_psi (hb : 0 < b) (hL : 0 < L) {A' : ℝ → ℝ} (hper : Function.Periodic A L) (hA : ∀ x, HasDerivAt A (A' x) x) (hA' : Continuous A')
    (hM : ∀ x, |A x| ≤ M) :
    Antitone fun v => b * tiltMean b L A (fun x => A x * 1) v / tiltMean b L A (fun _ => 1) v
      - b ^ 2 * ((L / (2 * π)) ^ 2 * mean L (fun x => A' x ^ 2)) * v := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  set κ := b ^ 2 * ((L / (2 * π)) ^ 2 * mean L (fun x => A' x ^ 2)) with hκ
  refine antitone_of_hasDerivAt_nonpos (f' := fun v => (b * (b * tiltMean b L A (fun x => A x * (A x * 1)) v) * tiltMean b L A (fun _ => 1) v
      - b * tiltMean b L A (fun x => A x * 1) v * (b * tiltMean b L A (fun x => A x * 1) v)) / tiltMean b L A (fun _ => 1) v ^ 2 - κ) (fun v => ?_) fun v => ?_
  · have h1 := (hasDerivAt_tiltMean hb hL hAc hM (φ := fun x => A x * 1) (by fun_prop) v).const_mul b
    have h0 := hasDerivAt_tiltMean hb hL hAc hM (φ := fun _ => 1) continuous_const v
    exact (h1.div h0 (tiltMean_pos hL hAc v).ne').sub (by simpa using (hasDerivAt_id v).const_mul κ)
  · have hpos := tiltMean_pos (b := b) hL hAc v
    have hV : ConvexOn ℝ Set.univ fun y : ℝ => b * (y ^ 2 / 2 - v * y) := by
      refine ConvexOn.smul hb.le (f := fun y : ℝ => y ^ 2 / 2 - v * y) ?_
      have h1 : ConvexOn ℝ Set.univ fun y : ℝ => y ^ 2 := (Even.convexOn_pow (by norm_num : Even 2))
      have h2 : ConvexOn ℝ Set.univ fun y : ℝ => y ^ 2 / 2 := by
        refine (h1.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)).congr fun y _ => ?_
        simp only [smul_eq_mul]
        ring
      refine h2.sub ?_
      exact ⟨convex_univ, fun x _ y _ a c _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
    have h := variance_le hL hper hA hA' hV
    have e0 : mean L (fun x => Real.exp (-(b * (A x ^ 2 / 2 - v * A x)))) = tiltMean b L A (fun _ => 1) v := by
      unfold tiltMean
      congr 1
      ext x
      rw [mul_one]
      congr 1
      ring
    have e1 : mean L (fun x => Real.exp (-(b * (A x ^ 2 / 2 - v * A x))) * A x) = tiltMean b L A (fun x => A x * 1) v := by
      unfold tiltMean
      congr 1
      ext x
      simp only [mul_one]
      congr 2
      ring
    have e2 : mean L (fun x => Real.exp (-(b * (A x ^ 2 / 2 - v * A x))) * A x ^ 2) = tiltMean b L A (fun x => A x * (A x * 1)) v := by
      unfold tiltMean
      congr 1
      ext x
      simp only [mul_one]
      rw [← sq]
      congr 2
      ring
    rw [e0, e1, e2] at h
    simp only [Pi.zero_apply]
    rw [sub_nonpos, div_le_iff₀ (by positivity), hκ]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg b)]

end Psi

/-- Outside `(-V₁, V₁)` a function whose derivative minus `κ v` does not increase lies below a chord plus `κ/2 (u² - V₁²)`. -/
theorem chord_bound {F F' : ℝ → ℝ} {κ V₁ : ℝ} (hF : ∀ v, HasDerivAt F (F' v) v) (hanti : Antitone fun v => F' v - κ * v) (hV₁ : 0 ≤ V₁) :
    ∃ s, ∀ u, V₁ ≤ |u| → F u ≤ (F V₁ + F (-V₁)) / 2 + s * u + κ / 2 * (u ^ 2 - V₁ ^ 2) := by
  set H : ℝ → ℝ := fun v => F v - κ / 2 * v ^ 2 with hH
  have hHd : ∀ v, HasDerivAt H (F' v - κ * v) v := fun v => by
    refine ((hF v).sub ((hasDerivAt_pow 2 v).const_mul (κ / 2))).congr_deriv ?_
    push_cast
    ring
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun v => (hHd v).continuousAt
  have hdiff : Differentiable ℝ H := fun v => (hHd v).differentiableAt
  have hderiv : deriv H = fun v => F' v - κ * v := funext fun v => (hHd v).deriv
  have hconc : ConcaveOn ℝ Set.univ H := Antitone.concaveOn_univ_of_deriv hdiff (by rw [hderiv]; exact hanti)
  rcases hV₁.eq_or_lt with h0 | h0
  · refine ⟨F' 0, fun u _ => ?_⟩
    have h1 : H u ≤ H 0 + F' 0 * u := by
      rcases le_total 0 u with hu | hu
      · have h2 := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le (f := H) (C := F' 0) hHc.continuousOn hdiff.differentiableOn
          (fun x hx => by
            have h3 := hanti (Set.mem_Ici.1 (interior_subset hx))
            simp only [mul_zero, sub_zero] at h3
            rw [hderiv]
            exact h3) 0 Set.self_mem_Ici u hu hu
        linarith
      · have h2 := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := H) (C := F' 0) hHc.continuousOn hdiff.differentiableOn
          (fun x hx => by
            have h3 := hanti (Set.mem_Iic.1 (interior_subset hx))
            simp only [mul_zero, sub_zero] at h3
            rw [hderiv]
            exact h3) u hu 0 Set.self_mem_Iic hu
        linarith
    simp only [hH] at h1
    rw [← h0]
    norm_num at h1 ⊢
    linarith
  · refine ⟨(H V₁ - H (-V₁)) / (2 * V₁), fun u hu => ?_⟩
    have h1 : H u ≤ (H V₁ + H (-V₁)) / 2 + (H V₁ - H (-V₁)) / (2 * V₁) * u := by
      rcases le_abs.1 hu with h | h
      · have hden : 0 < u + V₁ := by linarith
        have h2 := hconc.2 (Set.mem_univ u) (Set.mem_univ (-V₁)) (show 0 ≤ 2 * V₁ / (u + V₁) by positivity)
          (show 0 ≤ (u - V₁) / (u + V₁) from div_nonneg (by linarith) hden.le) (by field_simp; ring)
        simp only [smul_eq_mul] at h2
        rw [show 2 * V₁ / (u + V₁) * u + (u - V₁) / (u + V₁) * -V₁ = V₁ by field_simp; ring] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hden.le
        have h4 : (u + V₁) * (2 * V₁ / (u + V₁) * H u + (u - V₁) / (u + V₁) * H (-V₁)) = 2 * V₁ * H u + (u - V₁) * H (-V₁) := by field_simp
        rw [h4] at h3
        have h5 : (H V₁ + H (-V₁)) / 2 + (H V₁ - H (-V₁)) / (2 * V₁) * u = ((u + V₁) * H V₁ - (u - V₁) * H (-V₁)) / (2 * V₁) := by
          field_simp
          ring
        rw [h5, le_div_iff₀ (by positivity)]
        linarith
      · have hden : 0 < -u + V₁ := by linarith
        have h2 := hconc.2 (Set.mem_univ u) (Set.mem_univ V₁) (show 0 ≤ 2 * V₁ / (-u + V₁) by positivity)
          (show 0 ≤ (-u - V₁) / (-u + V₁) from div_nonneg (by linarith) hden.le) (by field_simp; ring)
        simp only [smul_eq_mul] at h2
        rw [show 2 * V₁ / (-u + V₁) * u + (-u - V₁) / (-u + V₁) * V₁ = -V₁ by field_simp; ring] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hden.le
        have h4 : (-u + V₁) * (2 * V₁ / (-u + V₁) * H u + (-u - V₁) / (-u + V₁) * H V₁) = 2 * V₁ * H u + (-u - V₁) * H V₁ := by field_simp
        rw [h4] at h3
        have h5 : (H V₁ + H (-V₁)) / 2 + (H V₁ - H (-V₁)) / (2 * V₁) * u = ((-u + V₁) * H (-V₁) - (-u - V₁) * H V₁) / (2 * V₁) := by
          field_simp
          ring
        rw [h5, le_div_iff₀ (by positivity)]
        linarith
    simp only [hH, neg_sq] at h1
    have h6 : (F V₁ - κ / 2 * V₁ ^ 2 + (F (-V₁) - κ / 2 * V₁ ^ 2)) / 2 = (F V₁ + F (-V₁)) / 2 - κ / 2 * V₁ ^ 2 := by ring
    simp only [hH, neg_sq]
    linarith

/-! ### Beams with internal temperature `T_par` along `z` -/

section Gain

variable {b L M : ℝ} {A : ℝ → ℝ} {Tpar : ℝ≥0}

/-- Average over the thermal motion: `∫ ⟨exp (b ((v + ξ) A - A²/2))⟩ dξ = ⟨exp (b v A + b² Tpar A²/2 - b A²/2)⟩`. -/
theorem integral_tiltMean (hL : 0 < L) (hA : Continuous A) (hM : ∀ x, |A x| ≤ M) (v : ℝ) :
    Integrable (fun ξ => tiltMean b L A (fun _ => 1) (v + ξ)) (gaussianReal 0 Tpar) ∧
      ∫ ξ, tiltMean b L A (fun _ => 1) (v + ξ) ∂gaussianReal 0 Tpar
        = mean L (fun x => Real.exp (b * v * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)) := by
  have := boxMeasure_isProbability hL
  set F : ℝ × ℝ → ℝ := fun z => Real.exp (b * ((v + z.1) * A z.2 - A z.2 ^ 2 / 2)) with hF
  have hFc : Continuous F := by fun_prop
  have hsplit : ∀ ξ x, F (ξ, x) = Real.exp (b * v * A x - b * A x ^ 2 / 2) * Real.exp (b * A x * ξ) := fun ξ x => by
    simp only [hF]
    rw [← Real.exp_add]
    congr 1
    ring
  have hval : ∀ x, ∫ ξ, F (ξ, x) ∂gaussianReal 0 Tpar = Real.exp (b * v * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2) := by
    intro x
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := Tpar)) (b * A x)
    simp only [mgf, id, zero_mul, zero_add] at h
    simp_rw [hsplit]
    rw [integral_const_mul, h, ← Real.exp_add]
    congr 1
    ring
  have hcv : Continuous fun x => Real.exp (b * v * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2) := by fun_prop
  have hFi : Integrable F ((gaussianReal 0 Tpar).prod (boxMeasure L)) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simp_rw [hsplit]
      exact (integrable_exp_mul_gaussianReal _).const_mul _
    · have hF0 : ∀ z, 0 ≤ F z := fun z => (Real.exp_pos _).le
      simp_rw [Real.norm_of_nonneg (hF0 _), hval]
      have hbd : ∀ x, |b * v * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2| ≤ |b * v| * M + (Tpar : ℝ) * (|b| * M) ^ 2 / 2 + |b| * M ^ 2 / 2 := by
        intro x
        have h1 := hM x
        have h0 := abs_nonneg (A x)
        have h2 : |b * v * A x| ≤ |b * v| * M := by rw [abs_mul]; gcongr
        have h3 : |(Tpar : ℝ) * (b * A x) ^ 2 / 2| ≤ (Tpar : ℝ) * (|b| * M) ^ 2 / 2 := by
          rw [abs_of_nonneg (by positivity), ← sq_abs (b * A x), abs_mul]
          gcongr
        have h4 : |b * A x ^ 2 / 2| ≤ |b| * M ^ 2 / 2 := by
          rw [abs_div, abs_mul, abs_two, abs_pow]
          gcongr
        calc _ ≤ |b * v * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2| + |b * A x ^ 2 / 2| := abs_sub _ _
          _ ≤ |b * v * A x| + |(Tpar : ℝ) * (b * A x) ^ 2 / 2| + |b * A x ^ 2 / 2| := by gcongr; exact abs_add_le _ _
          _ ≤ _ := by gcongr
      refine Integrable.of_bound (C := Real.exp (|b * v| * M + (Tpar : ℝ) * (|b| * M) ^ 2 / 2 + |b| * M ^ 2 / 2)) hcv.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hbd x))
  have hfib : ∀ ξ, ∫ x, F (ξ, x) ∂boxMeasure L = tiltMean b L A (fun _ => 1) (v + ξ) := fun ξ => by
    rw [integral_boxMeasure hL]
    unfold tiltMean
    simp only [hF, mul_one]
  refine ⟨by simpa only [hfib] using hFi.integral_prod_left, ?_⟩
  simp_rw [← hfib]
  rw [← integral_prod _ hFi, integral_prod_symm _ hFi, ← integral_boxMeasure hL]
  exact integral_congr_ae (Eventually.of_forall hval)

theorem abs_log_tiltMean_le (hb : 0 < b) (hL : 0 < L) (hA : Continuous A) (hM : ∀ x, |A x| ≤ M) (v : ℝ) :
    |Real.log (tiltMean b L A (fun _ => 1) v)| ≤ b * (|v| * M + M ^ 2 / 2) := by
  have hpos := tiltMean_pos (b := b) hL hA v
  have hx : ∀ x, |b * (v * A x - A x ^ 2 / 2)| ≤ b * (|v| * M + M ^ 2 / 2) := by
    intro x
    have h1 := hM x
    have h0 := abs_nonneg (A x)
    rw [abs_mul, abs_of_pos hb]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    calc _ ≤ |v * A x| + |A x ^ 2 / 2| := abs_sub _ _
      _ = |v| * |A x| + |A x| ^ 2 / 2 := by rw [abs_mul, abs_div, abs_two, abs_pow]
      _ ≤ _ := by gcongr
  set K := b * (|v| * M + M ^ 2 / 2)
  have h1 : tiltMean b L A (fun _ => 1) v ≤ Real.exp K := by
    have h := mean_mono hL (f := fun x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * 1) (g := fun _ => Real.exp K) (by fun_prop) continuous_const fun x => by
      rw [mul_one]
      exact Real.exp_le_exp.2 (abs_le.1 (hx x)).2
    rwa [mean_const hL] at h
  have h2 : Real.exp (-K) ≤ tiltMean b L A (fun _ => 1) v := by
    have h := mean_mono hL (f := fun _ => Real.exp (-K)) (g := fun x => Real.exp (b * (v * A x - A x ^ 2 / 2)) * 1) continuous_const (by fun_prop) fun x => by
      rw [mul_one]
      exact Real.exp_le_exp.2 (abs_le.1 (hx x)).1
    rwa [mean_const hL] at h
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos h1
    rwa [Real.log_exp] at this

/-- The gain for beams colder along `z`: `E Ψ(P) ≤ b²/2 (⟨u²⟩ + Tpar - 1/b) (L/2π)² ⟨A'²⟩`, if every beam has `u² ≥ 1/b - Tpar ≥ 0`. -/
theorem cold_gain (hb : 0 < b) (hL : 0 < L) {A' : ℝ → ℝ} (hper : Function.Periodic A L) (hA : ∀ x, HasDerivAt A (A' x) x) (hA' : Continuous A')
    (hT : (Tpar : ℝ) ≤ 1 / b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hslow : ∀ᵐ u ∂ν, 1 / b - Tpar ≤ u ^ 2) :
    ∫ P, Real.log (tiltMean b L A (fun _ => 1) P) ∂coldMomentum Tpar ν
      ≤ (L / (2 * π)) ^ 2 / 2 * b ^ 2 * (∫ u, u ^ 2 ∂ν + Tpar - 1 / b) * mean L (fun x => A' x ^ 2) := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  obtain ⟨M, hM⟩ := periodic_bounded hL hper hAc
  set γ := gaussianReal 0 Tpar with hγ
  set V₁ := √(1 / b - Tpar) with hV₁
  have hV₁s : V₁ ^ 2 = 1 / b - Tpar := Real.sq_sqrt (by linarith)
  have hV₁0 : 0 ≤ V₁ := Real.sqrt_nonneg _
  set κ := b ^ 2 * ((L / (2 * π)) ^ 2 * mean L (fun x => A' x ^ 2)) with hκ
  set Ψ : ℝ → ℝ := fun v => Real.log (tiltMean b L A (fun _ => 1) v) with hΨ
  have hΨd : ∀ v, HasDerivAt Ψ (b * tiltMean b L A (fun x => A x * 1) v / tiltMean b L A (fun _ => 1) v) v := fun v =>
    (hasDerivAt_tiltMean hb hL hAc hM continuous_const v).log (tiltMean_pos hL hAc v).ne'
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun v => (hΨd v).continuousAt
  have hanti := antitone_deriv_psi hb hL hper hA hA' hM
  have hν1 : Integrable (fun u : ℝ => u) ν := by
    refine ((integrable_const (1 : ℝ)).add hν2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, id]
    nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]
  have hγ1 : Integrable (fun ξ : ℝ => ξ) γ := (memLp_id_gaussianReal 1).integrable le_rfl
  have hbound : ∀ v, |Ψ v| ≤ b * (|v| * M + M ^ 2 / 2) := abs_log_tiltMean_le hb hL hAc hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hji : Integrable (fun z : ℝ × ℝ => Ψ (z.1 + z.2)) (ν.prod γ) := by
    have h1 : Integrable (fun z : ℝ × ℝ => |z.1|) (ν.prod γ) := (hν1.abs).comp_fst γ
    have h2 : Integrable (fun z : ℝ × ℝ => |z.2|) (ν.prod γ) := (hγ1.abs).comp_snd ν
    refine (((h1.add h2).const_mul (b * M)).add (integrable_const (b * (M ^ 2 / 2)))).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (hbound _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (abs_add_le z.1 z.2) (mul_nonneg hb.le hM0)
    simp only [Pi.add_apply]
    linarith
  -- one value of the thermal velocity
  have hxi : ∀ ξ, ∫ u, Ψ (u + ξ) ∂ν ≤ (Ψ (V₁ + ξ) + Ψ (-V₁ + ξ)) / 2 + κ / 2 * (∫ u, u ^ 2 ∂ν - V₁ ^ 2) := by
    intro ξ
    obtain ⟨s, hs⟩ := chord_bound (F := fun u => Ψ (u + ξ)) (F' := fun u => b * tiltMean b L A (fun x => A x * 1) (u + ξ) / tiltMean b L A (fun _ => 1) (u + ξ))
      (κ := κ) (fun u => (hΨd (u + ξ)).comp_add_const u ξ) (fun u v huv => by
        have h := hanti (show u + ξ ≤ v + ξ by linarith)
        simp only at h ⊢
        nlinarith) hV₁0
    have hi : Integrable (fun u => Ψ (u + ξ)) ν := by
      refine ((hν1.abs.const_mul (b * M)).add (integrable_const (b * (|ξ| * M + M ^ 2 / 2)))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      refine (hbound _).trans ?_
      have h3 := mul_le_mul_of_nonneg_left (abs_add_le u ξ) (mul_nonneg hb.le hM0)
      simp only [Pi.add_apply]
      linarith
    have hae : ∀ᵐ u ∂ν, Ψ (u + ξ) ≤ ((Ψ (V₁ + ξ) + Ψ (-V₁ + ξ)) / 2 - κ / 2 * V₁ ^ 2) + (s * u + κ / 2 * u ^ 2) := by
      filter_upwards [hslow] with u hu
      have h1 := hs u (abs_le_of_sq_le_sq (by rw [hV₁s, sq_abs]; exact hu) (abs_nonneg u) |> le_of_abs_le)
      linarith
    have hr : Integrable (fun u => s * u + κ / 2 * u ^ 2) ν := (hν1.const_mul s).add (hν2.const_mul (κ / 2))
    have h2 := integral_mono_ae hi ((integrable_const _).add hr) hae
    simp only [Pi.add_apply] at h2
    rw [integral_add (integrable_const _) hr, integral_add (hν1.const_mul s) (hν2.const_mul _), integral_const_mul, integral_const_mul, hν0,
      integral_const, probReal_univ, one_smul] at h2
    linarith
  -- the two reference beams
  obtain ⟨ip, ep⟩ := integral_tiltMean (b := b) (Tpar := Tpar) hL hAc hM V₁
  obtain ⟨im, em⟩ := integral_tiltMean (b := b) (Tpar := Tpar) hL hAc hM (-V₁)
  have hle1 : (mean L (fun x => Real.exp (b * V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2))
      + mean L (fun x => Real.exp (b * -V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2))) / 2 ≤ 1 := by
    have h := mean_mono hL (f := fun x => Real.exp (b * V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)
      + Real.exp (b * -V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)) (g := fun _ => 2) (by fun_prop) continuous_const fun x => by
        have h1 := Real.cosh_le_exp_half_sq (b * V₁ * A x)
        rw [Real.cosh_eq] at h1
        have h2 : Real.exp (b * V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)
            = Real.exp (b * V₁ * A x) * Real.exp ((Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h3 : Real.exp (b * -V₁ * A x + (Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)
            = Real.exp (-(b * V₁ * A x)) * Real.exp ((Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h4 : Real.exp ((b * V₁ * A x) ^ 2 / 2) * Real.exp ((Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2) = 1 := by
          rw [← Real.exp_add, Real.exp_eq_one_iff]
          have h5 : (b * V₁ * A x) ^ 2 = b ^ 2 * A x ^ 2 * (1 / b - Tpar) := by rw [← hV₁s]; ring
          rw [h5]
          field_simp
          ring
        rw [h2, h3]
        nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((Tpar : ℝ) * (b * A x) ^ 2 / 2 - b * A x ^ 2 / 2)).le]
    rw [mean_add (by fun_prop) (by fun_prop), mean_const hL] at h
    linarith
  have hlog : ∀ v, Ψ v ≤ tiltMean b L A (fun _ => 1) v - 1 := fun v => Real.log_le_sub_one_of_pos (tiltMean_pos hL hAc v)
  have hmap : ∫ P, Ψ P ∂coldMomentum Tpar ν = ∫ ξ, (∫ u, Ψ (u + ξ) ∂ν) ∂γ := by
    rw [coldMomentum, integral_map (by fun_prop) hΨc.aestronglyMeasurable, integral_prod_symm _ hji]
  have hfin : ∫ ξ, (∫ u, Ψ (u + ξ) ∂ν) ∂γ ≤ κ / 2 * (∫ u, u ^ 2 ∂ν - V₁ ^ 2) := by
    have hri : Integrable (fun ξ => (tiltMean b L A (fun _ => 1) (V₁ + ξ) + tiltMean b L A (fun _ => 1) (-V₁ + ξ)) / 2) γ := (ip.add im).div_const 2
    have h := integral_mono hji.integral_prod_right (hri.add (integrable_const (-1 + κ / 2 * (∫ u, u ^ 2 ∂ν - V₁ ^ 2)))) fun ξ => by
      have h1 := hxi ξ
      have h2 := hlog (V₁ + ξ)
      have h3 := hlog (-V₁ + ξ)
      simp only [Pi.add_apply]
      linarith
    simp only [Pi.add_apply] at h
    rw [integral_add hri (integrable_const _), integral_div, integral_add ip im, ep, em, integral_const, probReal_univ, one_smul] at h
    linarith
  rw [hmap]
  refine hfin.trans (le_of_eq ?_)
  rw [hV₁s, hκ]
  ring

end Gain

/-- For nonrelativistic electrons `ln (⟨Z(P - A)⟩ / Z(P)) = Ψ(P)`. -/
theorem log_meanPartition_NR (d : ℕ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) {A : ℝ → ℝ} (hA : Continuous A) (P : ℝ) :
    Real.log (meanPartitionFn (volume : Measure (Mom d)) energyNR b L A P) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)
      = Real.log (tiltMean b L A (fun _ => 1) P) := by
  have hZ := (energyLaw_NR d hb).partitionFn_pos P
  have h1 : meanPartitionFn (volume : Measure (Mom d)) energyNR b L A P
      = partitionFn (volume : Measure (Mom d)) energyNR b P * tiltMean b L A (fun _ => 1) P := by
    unfold meanPartitionFn tiltMean
    rw [integral_boxMeasure hL, ← mean_const_mul]
    congr 1
    ext x
    rw [partitionFn_NR d b (P - A x), partitionFn_NR d b P, mul_one, mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h1, Real.log_mul hZ.ne' (tiltMean_pos hL hA P).ne', add_sub_cancel_left]

/-- **Exact threshold for beams colder along `z`, one dimension, nonrelativistic.** The electrons have temperature `T = 1/b` in the components `w` and
internal temperature `Tpar ≤ T` along `z` (units `m = 1`). The drift velocities `u` are distributed by `ν`, with zero mean and `u² ≥ T - Tpar` for almost
every beam. If `(k λ)² > b (⟨u²⟩ + Tpar) - 1`, the linear threshold, then at every amplitude and every time of the solution
`Em(t) ≤ B / (1 - (b (⟨u²⟩ + Tpar) - 1) / (k λ)²)`. -/
theorem weibel_threshold_cold (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) {Tpar : ℝ≥0} (hT : (Tpar : ℝ) ≤ 1 / b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) (hslow : ∀ᵐ u ∂ν, 1 / b - Tpar ≤ u ^ 2)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ}
    (hsol : IsEvolution volume energyNR (coldMomentum Tpar ν) L lam I Em A A' ρ)
    (hthr : b * (∫ u, u ^ 2 ∂ν + Tpar) - 1 < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget volume energyNR b (coldMomentum Tpar ν) L (Em 0) (A 0) (ρ 0)
      / (1 - (b * (∫ u, u ^ 2 ∂ν + Tpar) - 1) / (2 * π / L * lam) ^ 2) := by
  have hε := energyLaw_NR d hb
  have hgp : IsProbabilityMeasure (coldMomentum Tpar ν) := by
    unfold coldMomentum
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hU0 : 0 ≤ ∫ u, u ^ 2 ∂ν + Tpar - 1 / b := by
    have h := integral_mono_ae (integrable_const (1 / b - (Tpar : ℝ))) hν2 hslow
    rw [integral_const, probReal_univ, one_smul] at h
    linarith
  have hUb : b * (∫ u, u ^ 2 ∂ν + Tpar - 1 / b) = b * (∫ u, u ^ 2 ∂ν + Tpar) - 1 := by field_simp
  have hAc : Continuous (A t) := continuous_iff_continuousAt.2 fun x => (hsol.deriv t ht x).continuousAt
  have hΨ : ∀ P, Real.log (meanPartitionFn (volume : Measure (Mom d)) energyNR b L (A t) P) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)
      = Real.log (tiltMean b L (A t) (fun _ => 1) P) := log_meanPartition_NR d hb hL hAc
  have h := threshold_of_gain hε hb hL hsol hU0 (by rw [hUb]; exact hthr) ht (by
    simp_rw [hΨ]
    exact cold_gain hb hL (hsol.periodic t ht) (hsol.deriv t ht) (hsol.deriv_cont t ht) hT hν2 hν0 hslow)
  rwa [hUb] at h

/-- **Fields of negative budget persist.** One dimension, nonrelativistic, any distribution `g` of the canonical momentum with zero mean and finite second
moment. If the start has budget `B < 0`, then `b ⟨P²⟩ > (k λ)²`, and at every time of the solution the magnetic energy is at least
`|B| / (b ⟨P²⟩ / (k λ)² - 1)`. -/
theorem field_persists (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) (hlam : lam ≠ 0) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ} (hsol : IsEvolution volume energyNR g L lam I Em A A' ρ)
    (hB : budget volume energyNR b g L (Em 0) (A 0) (ρ 0) < 0) {t : ℝ} (ht : t ∈ I) :
    0 < b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1 ∧
      -budget volume energyNR b g L (Em 0) (A 0) (ρ 0) / (b * (∫ P, P ^ 2 ∂g) / (2 * π / L * lam) ^ 2 - 1)
        ≤ lam ^ 2 / 2 * mean L (fun x => A' t x ^ 2) := by
  have hε := energyLaw_NR d hb
  have hAc : Continuous (A t) := continuous_iff_continuousAt.2 fun x => (hsol.deriv t ht x).continuousAt
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic t ht) hAc
  have h0 := field_le_budget_add_gain hε hb hL hsol ht
  have hΨ : ∀ P, Real.log (meanPartitionFn (volume : Measure (Mom d)) energyNR b L (A t) P) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)
      = Real.log (tiltMean b L (A t) (fun _ => 1) P) := log_meanPartition_NR d hb hL hAc
  simp_rw [hΨ] at h0
  have hfield := hsol.field t ht
  set B := budget volume energyNR b g L (Em 0) (A 0) (ρ 0)
  set D := mean L (fun x => A' t x ^ 2)
  set κ := b ^ 2 * ((L / (2 * π)) ^ 2 * D) with hκ
  have hΨd : ∀ v, HasDerivAt (fun v => Real.log (tiltMean b L (A t) (fun _ => 1) v))
      (b * tiltMean b L (A t) (fun x => A t x * 1) v / tiltMean b L (A t) (fun _ => 1) v) v := fun v =>
    (hasDerivAt_tiltMean hb hL hAc hM continuous_const v).log (tiltMean_pos hL hAc v).ne'
  obtain ⟨s, hs⟩ := chord_bound hΨd (antitone_deriv_psi hb hL (hsol.periodic t ht) (hsol.deriv t ht) (hsol.deriv_cont t ht) hM) le_rfl
  have hzero : Real.log (tiltMean b L (A t) (fun _ => 1) 0) ≤ 0 := by
    refine Real.log_nonpos (tiltMean_pos hL hAc 0).le ?_
    have h := mean_mono hL (f := fun x => Real.exp (b * (0 * A t x - A t x ^ 2 / 2)) * 1) (g := fun _ => 1) (by fun_prop) continuous_const fun x => by
      rw [mul_one, Real.exp_le_one_iff]
      nlinarith [mul_nonneg hb.le (sq_nonneg (A t x))]
    rwa [mean_const hL] at h
  have hg1 : Integrable (fun P : ℝ => P) g := by
    refine ((integrable_const (1 : ℝ)).add hg2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, id]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hΨc : Continuous fun v => Real.log (tiltMean b L (A t) (fun _ => 1) v) := continuous_iff_continuousAt.2 fun v => (hΨd v).continuousAt
  have hi : Integrable (fun P => Real.log (tiltMean b L (A t) (fun _ => 1) P)) g := by
    refine ((hg1.abs.const_mul (b * M)).add (integrable_const (b * (M ^ 2 / 2)))).mono' hΨc.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_log_tiltMean_le hb hL hAc hM P).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have hr : Integrable (fun P => s * P + κ / 2 * P ^ 2) g := (hg1.const_mul s).add (hg2.const_mul _)
  have hgain : ∫ P, Real.log (tiltMean b L (A t) (fun _ => 1) P) ∂g ≤ κ / 2 * ∫ P, P ^ 2 ∂g := by
    have h := integral_mono hi hr fun P => by
      have h1 := hs P (abs_nonneg P)
      simp only [neg_zero] at h1
      simp only
      linarith
    rw [integral_add (hg1.const_mul s) (hg2.const_mul _), integral_const_mul, integral_const_mul, hg0] at h
    linarith
  set m2 := ∫ P, P ^ 2 ∂g
  set q : ℝ := (2 * π / L * lam) ^ 2 with hq
  have hpi := Real.pi_pos
  have hrel : κ / 2 * m2 = b * (b * m2 / q * (lam ^ 2 / 2 * D)) := by
    rw [hκ, hq]
    field_simp
  rw [hrel] at hgain
  have hD0 : 0 ≤ lam ^ 2 / 2 * D := mul_nonneg (by positivity) (mean_nonneg hL fun x => sq_nonneg _)
  have h1 : -B ≤ (b * m2 / q - 1) * (lam ^ 2 / 2 * D) := by
    have h2 : b * Em t ≤ b * (B + b * m2 / q * (lam ^ 2 / 2 * D)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hb
    linarith
  have hpos : 0 < b * m2 / q - 1 := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hD0
    linarith
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos]
  linarith

end WeibelThreshold
