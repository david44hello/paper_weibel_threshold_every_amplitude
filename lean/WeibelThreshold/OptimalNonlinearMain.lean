-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearMain.lean - the nonlinear estimate: from a linear solution to starts that almost reach the bound
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearAtZero
public import WeibelThreshold.OptimalNonlinearNear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}

/-! ### The end of the time interval -/

/-- The field energy is at least the energy of the wave `cos κx` in the potential. -/
theorem wave_energy_le [IsProbabilityMeasure g] (hL : 0 < L) (hκ : κ = 2 * π / L) {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    (κ * lam) ^ 2 * (∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L) ^ 2 ≤ Φ.energy I L lam t := by
  have cAx : Continuous (dx Φ.A t) := hsol.smooth_By.cont ht
  have h1 := parts_sin hL hκ (OneDim.hasDerivAt_dx hsol.smooth_A ht) cAx (hsol.periodic_A t ht)
  have h2 := Φ.magnetic_le hL hsol ht
  rw [← integral_boxMeasure hL] at h2
  set α := ∫ x, Φ.A t x * Real.cos (κ * x) ∂boxMeasure L
  have i1 : Integrable (fun x => dx Φ.A t x ^ 2) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i2 : Integrable (fun x => 4 * (κ * α) * (dx Φ.A t x * Real.sin (κ * x))) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i3 : Integrable (fun x => 4 * (κ * α) ^ 2 * Real.sin (κ * x) ^ 2) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have i4 : Integrable (fun x => 4 * (κ * α) * (dx Φ.A t x * Real.sin (κ * x)) + 4 * (κ * α) ^ 2 * Real.sin (κ * x) ^ 2) (boxMeasure L) := i2.add i3
  have h3 : 0 ≤ ∫ x, (dx Φ.A t x + 2 * (κ * α) * Real.sin (κ * x)) ^ 2 ∂boxMeasure L := integral_nonneg fun x => sq_nonneg _
  have h4 : ∀ x, (dx Φ.A t x + 2 * (κ * α) * Real.sin (κ * x)) ^ 2 = dx Φ.A t x ^ 2 + (4 * (κ * α) * (dx Φ.A t x * Real.sin (κ * x)) + 4 * (κ * α) ^ 2 * Real.sin (κ * x) ^ 2) := fun x => by ring
  simp only [h4] at h3
  rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul, h1, integral_sin_sq_box hL hκ] at h3
  have h5 : 2 * (κ * α) ^ 2 ≤ ∫ x, dx Φ.A t x ^ 2 ∂boxMeasure L := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ lam ^ 2 / 2)
  calc _ = lam ^ 2 / 2 * (2 * (κ * α) ^ 2) := by ring
    _ ≤ _ := h6.trans h2

/-- At the end the pairing is the coefficient of `cos κx` in the potential. -/
theorem pairN_end (V : LinearBack ε b g lam κ t₁) (R : ℝ) (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) :
    pairN V S L R I Φ ρ t₁ = ((κ * lam) ^ 2 - S) * ∫ x, Φ.A t₁ x * Real.cos (κ * x) ∂boxMeasure L := by
  have h1 : ∀ z, pairU V R Φ ρ t₁ z = 0 := fun z => by simp [pairU, zf, V.end_Y, V.end_e]
  have h2 : ∀ x, (lam ^ 2 * V.ad t₁ * dt I Φ.A t₁ x + ((κ * lam) ^ 2 - S) * V.a t₁ * Φ.A t₁ x) * Real.cos (κ * x) = ((κ * lam) ^ 2 - S) * (Φ.A t₁ x * Real.cos (κ * x)) := fun x => by
    rw [V.end_ad, V.end_a]; ring
  rw [pairN, fieldF]
  simp only [h1, h2]
  rw [integral_const_mul]
  simp

/-! ### The solution at time zero -/

theorem budget_start [IsProbabilityMeasure g] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {s : Start1 n} (hsol : IsSolution1 ε g L lam I Φ ρ) (hs : s.Continues g I Φ ρ) :
    budget volume ε b g L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) = s.budget ε b g L lam := by
  have hA : Φ.A 0 = fun _ => 0 := funext hs.start_A
  have h0 := hsol.zero_mem
  have h1 : Φ.energy I L lam 0 = s.fieldEnergy L lam := by
    unfold Fields1.energy Start1.fieldEnergy
    congr 2
    funext x
    rw [hs.start_ez, hs.start_ex, dx, hA]
    simp [hs.no_Et _ 0 h0, hs.no_Bt _ 0 h0]
  have hae : ρ 0 =ᵐ[phaseMeasure volume g L] s.ρ₀ := by
    have : SFinite (boxMeasure L) := by unfold boxMeasure; infer_instance
    have h2 : ∀ᵐ z ∂phaseMeasure (volume : Measure (Mom (n + 1))) g L, ∀ x w, ρ 0 (z.1, x, w) = s.ρ₀ (z.1, x, w) := Measure.quasiMeasurePreserving_fst.ae hs.start_ρ
    filter_upwards [h2] with z hz using hz z.2.1 z.2.2
  have h3 : kineticEnergy volume ε g L (fun _ => 0) (ρ 0) = kineticEnergy volume ε g L (fun _ => 0) s.ρ₀ := integral_congr_ae (hae.mono fun z hz => by simp only [hz])
  have h4 : entropyIntegral volume g L (ρ 0) = entropyIntegral volume g L s.ρ₀ := integral_congr_ae (hae.mono fun z hz => by simp only [hz])
  rw [Start1.budget, budget, budget, h1, hA, h3, h4]

/-! ### The choice of cutoff and amplitude -/

section Choice

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (ht₁ : 0 < t₁)

/-- A continuous function of the amplitude that is below `ϵ` at zero stays below `ϵ` for small amplitudes. -/
theorem exists_small_arg {f : ℝ → ℝ} (hf : Continuous f) {ϵ : ℝ} (h0 : f 0 < ϵ) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 ≤ c → c ≤ c₀ → f c ≤ ϵ := by
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨d / 2, half_pos hd, fun c hc hcd => (H ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hc]
  linarith

include hS hL hκ hlam ht₁ in
/-- **Starts of small amplitude along the linear solution.** The budget is `c²/2` times the quadratic form, and at the time `t₁` every solution has the
coefficient `c` times the quadratic form, divided by `(κλ)² - S`, in front of `cos κx`. -/
theorem exists_starts {γ : ℝ} (hγ : 0 < γ) (hctl : Controlled ε b g L lam γ) {ϵ : ℝ} (hϵ : 0 < ϵ) (hq : 0 < formZero V L) (hϵq : ϵ ≤ formZero V L / 2) :
    ∃ R : ℝ, 0 < R ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → |(seed V L R c).budget ε b g L lam - c ^ 2 / 2 * formZero V L| ≤ ϵ * c ^ 2 ∧
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε g L lam I Φ ρ → (seed V L R c).Continues g I Φ ρ →
        |((κ * lam) ^ 2 - S) * ∫ x, Φ.A t₁ x * Real.cos (κ * x) ∂boxMeasure L - c * formZero V L| ≤ ϵ * c := by
  have := hS.prob
  have hb := hS.b_pos
  obtain ⟨M, hM, hnear⟩ := exists_near hS hL hlam ht₁ hγ hctl hq
  obtain ⟨R₀, hR₀, hchange⟩ := exists_small_change hS V hL hκ hlam ht₁ (ϵ := ϵ / (2 * M)) (by positivity)
  -- the cutoff radius
  have hB0 : Tendsto (fun R => errB V L (tail ε b g R) 0 0) atTop (𝓝 0) := by
    have h1 : Continuous fun τ => errB V L τ 0 0 := by unfold errB errE; fun_prop
    have h2 := (h1.tendsto 0).comp (tendsto_tail hS.weight)
    have h3 : errB V L 0 0 0 = 0 := by simp [errB, errE]
    rw [h3] at h2
    exact h2
  have hN0 : Tendsto (fun R => errN V (tail ε b g R) 0 0) atTop (𝓝 0) := by
    have h1 : Continuous fun τ => errN V τ 0 0 := by unfold errN; fun_prop
    have h2 := (h1.tendsto 0).comp (tendsto_tail hS.weight)
    have h3 : errN V 0 0 0 = 0 := by simp [errN]
    rw [h3] at h2
    exact h2
  obtain ⟨R, hRB, hRN, hRR⟩ := ((hB0.eventually (gt_mem_nhds hϵ)).and ((hN0.eventually (gt_mem_nhds (half_pos hϵ))).and (eventually_ge_atTop R₀))).exists
  have hR : 0 < R := hR₀.trans_le hRR
  obtain ⟨m₀, hm₀, -, hchange⟩ := hchange R hRR
  obtain ⟨K, hK0, hK⟩ := exists_dir_bound V hR ht₁.le
  -- the amplitude
  have hB1 : errB V L (tail ε b g R) K 0 < ϵ := by
    have : errB V L (tail ε b g R) K 0 = errB V L (tail ε b g R) 0 0 := by simp [errB, errE]
    rwa [this]
  have hN1 : errN V (tail ε b g R) K 0 < ϵ / 2 := by
    have : errN V (tail ε b g R) K 0 = errN V (tail ε b g R) 0 0 := by simp [errN]
    rwa [this]
  obtain ⟨c₁, hc₁, H₁⟩ := exists_small_arg (f := errB V L (tail ε b g R) K) (by unfold errB errE; fun_prop) hB1
  obtain ⟨c₂, hc₂, H₂⟩ := exists_small_arg (f := errN V (tail ε b g R) K) (by unfold errN; fun_prop) hN1
  refine ⟨R, hR, min (min c₁ c₂) (min (1 / (8 * K)) (m₀ / M)), by positivity, fun c hc hcc => ?_⟩
  have hcc1 : c ≤ c₁ := hcc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcc2 : c ≤ c₂ := hcc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcK : c * K ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right (hcc.trans ((min_le_right _ _).trans (min_le_left _ _))) hK0.le
    calc _ ≤ 1 / (8 * K) * K := h1
      _ = _ := by field_simp
  have hcM : M * c ≤ m₀ := by
    have h1 := mul_le_mul_of_nonneg_left (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hM.le
    calc _ ≤ M * (m₀ / M) := h1
      _ = _ := by field_simp
  have hbud := (seed_budget hS V hL hκ hlam ht₁.le hR hK hc.le hcK).trans (mul_le_mul_of_nonneg_left (H₁ c hc.le hcc1) (sq_nonneg c))
  rw [mul_comm (c ^ 2)] at hbud
  refine ⟨hbud, fun I Φ ρ hmem hsol hs => ?_⟩
  -- the solution stays close to the uniform state
  have hN : Near ε b g L lam I Φ ρ t₁ (M * c) := by
    refine hnear c hc I Φ ρ hsol hmem hs.no_Et hs.no_Bt hs.start_A ?_ ?_
    · rw [budget_start hsol hs]
      have h1 := (abs_le.1 hbud).2
      nlinarith [mul_le_mul_of_nonneg_right hϵq (sq_nonneg c)]
    · filter_upwards [hs.start_ρ] with P hP y
      have h1 := (pert_dir hS V hL hκ hR hK hc.le).density_le (P, y)
      have h2 : ρ 0 (P, y) = perturbedDensity ε b L (fun z => c * dirY V R z) (P, y) := hP y.1 y.2
      rw [h2]
      refine h1.trans ?_
      have h3 := hS.ref_le (P, y)
      have h4 : Real.exp (2 * (c * K)) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
      calc _ ≤ Real.exp 2 * (1 / partitionFn volume ε b P) := mul_le_mul h4 h3 (hS.ref_pos _).le (Real.exp_pos _).le
        _ = _ := by ring
  have h1 := hchange (M * c) (by positivity) hcM I Φ ρ hN
  have h2 := (seed_pairing (I := I) hS V hL hκ ht₁.le hR hK hc.le (by linarith) hs.start_A hs.start_ez hs.start_ρ).trans (mul_le_mul_of_nonneg_left (H₂ c hc.le hcc2) hc.le)
  rw [pairN_end] at h1
  have h3 : ϵ / (2 * M) * (M * c) = ϵ / 2 * c := by field_simp
  rw [h3] at h1
  have h4 := abs_add_le (((κ * lam) ^ 2 - S) * ∫ x, Φ.A t₁ x * Real.cos (κ * x) ∂boxMeasure L - pairN V S L R I Φ ρ 0) (pairN V S L R I Φ ρ 0 - c * formZero V L)
  rw [sub_add_sub_cancel] at h4
  linarith

end Choice

/-! ### The ratio -/

/-- The arithmetic of the last step: `q` is the quadratic form, `D = (κλ)² - S`, `B` the budget, `α` the coefficient of the wave. -/
theorem ratio_le {q D B α c ϵ δ a X : ℝ} (hD : 0 < D) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : a ^ 2 ≤ δ / 2) (hq : q + D * a ^ 2 / 2 = D / 2) (hX : 0 < X)
    (hϵ : ϵ = q ^ 2 * δ / (2 * (2 * q + D))) (hB : B ≤ c ^ 2 / 2 * q + ϵ * c ^ 2) (hα : |D * α - c * q| ≤ ϵ * c) : (1 - δ) * (B * X / D) ≤ X * α ^ 2 := by
  have hq0 : 0 < q := by nlinarith
  have hs : 0 < 2 * q + D := by positivity
  have hϵ0 : 0 < ϵ := by rw [hϵ]; positivity
  have h1 : ϵ * (2 * q + D) = q ^ 2 * δ / 2 := by rw [hϵ]; field_simp
  have hϵq : ϵ ≤ q := by nlinarith [mul_pos hϵ0 hD, mul_le_mul_of_nonneg_left hδ1 (sq_nonneg q)]
  -- a lower bound for the coefficient
  have h2 : c * (q - ϵ) ≤ D * α := by linarith [(abs_le.1 hα).1]
  have h3 : (c * (q - ϵ)) ^ 2 ≤ (D * α) ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (by linarith)) h2 2
  -- the comparison without the factor `c²`
  have h4 : (1 - δ) * ((q / 2 + ϵ) * D) ≤ (q - ϵ) ^ 2 := by
    have h5 : D * (1 - δ / 2) ≤ 2 * q := by nlinarith [mul_le_mul_of_nonneg_left ha hD.le]
    have h6 : (1 - δ) * D ≤ 2 * q * (1 - δ / 2) := by nlinarith [mul_nonneg hD.le (sq_nonneg δ), mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 1 - δ / 2)]
    have h7 : (1 - δ) * (q / 2 * D) ≤ q ^ 2 * (1 - δ / 2) := by nlinarith [mul_le_mul_of_nonneg_left h6 hq0.le]
    have h8 : (1 - δ) * (ϵ * D) ≤ ϵ * D := mul_le_of_le_one_left (by positivity) (by linarith)
    nlinarith [sq_nonneg ϵ]
  have h9 : (1 - δ) * (B * D) ≤ D ^ 2 * α ^ 2 := by
    have h10 : (1 - δ) * (B * D) ≤ (1 - δ) * ((c ^ 2 / 2 * q + ϵ * c ^ 2) * D) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hD.le) (by linarith)
    have h11 := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    nlinarith
  have h12 : (1 - δ) * (B * X / D) = X * ((1 - δ) * (B * D)) / D ^ 2 := by field_simp
  rw [h12, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h9 hX.le]

/-- **The nonlinear estimate from a linear solution.** -/
theorem optimal_of_linear (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (ht₁ : 0 < t₁) (hthr : S < (κ * lam) ^ 2)
    (hctl : Controlled ε b g L lam (1 - S / (κ * lam) ^ 2)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : V.a 0 ^ 2 ≤ δ / 2) :
    ∃ R : ℝ, 0 < R ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ → 0 < (seed V L R c).budget ε b g L lam ∧ (seed V L R c).budget ε b g L lam ≤ formZero V L * c ^ 2 ∧
      ∀ (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), t₁ ∈ I → IsSolution1 ε g L lam I Φ ρ → (seed V L R c).Continues g I Φ ρ →
        (1 - δ) * ((seed V L R c).budget ε b g L lam / (1 - S / (κ * lam) ^ 2)) ≤ Φ.energy I L lam t₁ := by
  have := hS.prob
  have hκ0 := (box_wave hL hκ).1
  have hX : 0 < (κ * lam) ^ 2 := by positivity
  have hD : 0 < (κ * lam) ^ 2 - S := by linarith
  have hγ : 0 < 1 - S / (κ * lam) ^ 2 := by rw [sub_pos, div_lt_one hX]; exact hthr
  have hform : formZero V L + ((κ * lam) ^ 2 - S) * V.a 0 ^ 2 / 2 = ((κ * lam) ^ 2 - S) / 2 := by
    have := form_conserved hS V hL hκ hlam ht₁.le
    rw [formZero]
    linarith
  have hq0 : 0 < formZero V L := by nlinarith
  set q := formZero V L with hq
  set ϵ := q ^ 2 * δ / (2 * (2 * q + ((κ * lam) ^ 2 - S))) with hϵ
  have hϵ0 : 0 < ϵ := by positivity
  have hϵq : ϵ ≤ q / 4 := by
    rw [hϵ, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hδ1 (sq_nonneg q), mul_pos hq0 hD]
  obtain ⟨R, hR, c₀, hc₀, H⟩ := exists_starts hS V hL hκ hlam ht₁ hγ hctl hϵ0 hq0 (by linarith)
  refine ⟨R, hR, c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨h1, h2⟩ := H c hc hcc
  rw [← hq] at h1
  have hc2 : 0 < c ^ 2 := by positivity
  have h3 := abs_le.1 h1
  have h4 := mul_le_mul_of_nonneg_right hϵq hc2.le
  refine ⟨by nlinarith [mul_pos hq0 hc2], by nlinarith [mul_pos hq0 hc2], fun I Φ ρ hmem hsol hs => ?_⟩
  have h5 := h2 I Φ ρ hmem hsol hs
  rw [← hq] at h5
  have h8 : (seed V L R c).budget ε b g L lam ≤ c ^ 2 / 2 * q + ϵ * c ^ 2 := by linarith [h3.2]
  have h6 := ratio_le hD hc hδ hδ1 ha hform hX hϵ h8 h5
  have h7 : (seed V L R c).budget ε b g L lam / (1 - S / (κ * lam) ^ 2) = (seed V L R c).budget ε b g L lam * (κ * lam) ^ 2 / ((κ * lam) ^ 2 - S) := by field_simp
  rw [h7]
  exact h6.trans (wave_energy_le hL hκ hsol hmem)

end WeibelThreshold.OptNL
