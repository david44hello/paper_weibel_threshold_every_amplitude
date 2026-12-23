-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
FieldEnergy2.lean - balance of the field energy, two space dimensions
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.C1Fields

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ}

/-! ### Space derivatives -/

theorem C1On.hasDerivAt_slab1 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    HasDerivAt (fun r => f t (r, x.2)) (slabDeriv I f (t, x) (0, (1, 0))) x.1 :=
  hf.hasDerivAt_curve ht (c := fun r : ℝ => (r, x.2)) ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))

theorem C1On.hasDerivAt_slab2 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    HasDerivAt (fun r => f t (x.1, r)) (slabDeriv I f (t, x) (0, (0, 1))) x.2 :=
  hf.hasDerivAt_curve ht (c := fun r : ℝ => (x.1, r)) ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))

theorem C1On.d1_eq {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) : d1 f t x = slabDeriv I f (t, x) (0, (1, 0)) :=
  (hf.hasDerivAt_slab1 ht x).deriv

theorem C1On.d2_eq {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) : d2 f t x = slabDeriv I f (t, x) (0, (0, 1)) :=
  (hf.hasDerivAt_slab2 ht x).deriv

theorem C1On.hasDerivAt_field_d1 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    HasDerivAt (fun r => f t (r, x.2)) (d1 f t x) x.1 := (hf.hasDerivAt_slab1 ht x).differentiableAt.hasDerivAt

theorem C1On.hasDerivAt_field_d2 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    HasDerivAt (fun r => f t (x.1, r)) (d2 f t x) x.2 := (hf.hasDerivAt_slab2 ht x).differentiableAt.hasDerivAt

theorem C1On.continuous_d1 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    Continuous (d1 f t) := by
  rw [show d1 f t = fun x => slabDeriv I f (t, x) (0, (1, 0)) from funext fun x => hf.d1_eq ht x]
  exact hf.continuous_slabDeriv ho hn ht _

theorem C1On.continuous_d2 {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    Continuous (d2 f t) := by
  rw [show d2 f t = fun x => slabDeriv I f (t, x) (0, (0, 1)) from funext fun x => hf.d2_eq ht x]
  exact hf.continuous_slabDeriv ho hn ht _

/-- The potential is twice continuously differentiable. -/
theorem potential2_contDiffOn {A : ℝ → ℝ × ℝ → ℝ} (ho : I.OrdConnected) (hn : I.Nontrivial) (hA : C1On I A) (hz : C1On I (dt I A))
    (h1 : C1On I (d1 A)) (h2 : C1On I (d2 A)) : ContDiffOn ℝ 2 (Function.uncurry A) (I ×ˢ univ) := by
  refine contDiffOn_two_of_slabDeriv ho hn hA fun v => ?_
  have h3 : ContDiffOn ℝ 1 (fun z => v.1 * Function.uncurry (dt I A) z + v.2.1 * Function.uncurry (d1 A) z + v.2.2 * Function.uncurry (d2 A) z)
      (I ×ˢ univ) := ((contDiffOn_const.mul hz).add (contDiffOn_const.mul h1)).add (contDiffOn_const.mul h2)
  refine h3.congr fun z hz' => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ × ℝ)) + v.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + v.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Function.uncurry, smul_eq_mul]
  rw [hA.dt_eq_slab (interval_uniqueDiffOn ho hn) hz'.1, hA.d1_eq hz'.1, hA.d2_eq hz'.1]

/-- Faraday's law for `(B₁, B₂) = (-∂₂A, ∂₁A)` and `E_z = ∂ₜA`: the mixed derivatives of the potential agree. -/
theorem dt_d1_eq {A : ℝ → ℝ × ℝ → ℝ} (ho : I.OrdConnected) (hn : I.Nontrivial) (hA : C1On I A) (hz : C1On I (dt I A))
    (h1 : C1On I (d1 A)) (h2 : C1On I (d2 A)) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) : dt I (d1 A) t x = d1 (dt I A) t x := by
  have hu := interval_uniqueDiffOn ho hn
  rw [h1.dt_eq_slab hu ht, hz.d1_eq ht]
  exact slabDeriv_mixed ho hn (potential2_contDiffOn ho hn hA hz h1 h2) (fun s hs y => hA.d1_eq hs y) (fun s hs y => hA.dt_eq_slab hu hs y) ht x

theorem dt_d2_eq {A : ℝ → ℝ × ℝ → ℝ} (ho : I.OrdConnected) (hn : I.Nontrivial) (hA : C1On I A) (hz : C1On I (dt I A))
    (h1 : C1On I (d1 A)) (h2 : C1On I (d2 A)) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) : dt I (d2 A) t x = d2 (dt I A) t x := by
  have hu := interval_uniqueDiffOn ho hn
  rw [h2.dt_eq_slab hu ht, hz.d2_eq ht]
  exact slabDeriv_mixed ho hn (potential2_contDiffOn ho hn hA hz h1 h2) (fun s hs y => hA.d2_eq hs y) (fun s hs y => hA.dt_eq_slab hu hs y) ht x

/-! ### Periods -/

theorem Periodic2.field_d1 {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (h : Periodic2 L₁ L₂ (f t)) : Periodic2 L₁ L₂ (d1 f t) := by
  refine ⟨fun x₁ x₂ => ?_, fun x₁ x₂ => ?_⟩
  · have h1 : (fun r => f t (r + L₁, x₂)) = fun r => f t (r, x₂) := funext fun r => h.1 r x₂
    change deriv (fun r => f t (r, x₂)) (x₁ + L₁) = deriv (fun r => f t (r, x₂)) x₁
    rw [← deriv_comp_add_const, h1]
  · change deriv (fun r => f t (r, x₂ + L₂)) x₁ = deriv (fun r => f t (r, x₂)) x₁
    rw [show (fun r => f t (r, x₂ + L₂)) = fun r => f t (r, x₂) from funext fun r => h.2 r x₂]

theorem Periodic2.field_d2 {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (h : Periodic2 L₁ L₂ (f t)) : Periodic2 L₁ L₂ (d2 f t) := by
  refine ⟨fun x₁ x₂ => ?_, fun x₁ x₂ => ?_⟩
  · change deriv (fun r => f t (x₁ + L₁, r)) x₂ = deriv (fun r => f t (x₁, r)) x₂
    rw [show (fun r => f t (x₁ + L₁, r)) = fun r => f t (x₁, r) from funext fun r => h.1 x₁ r]
  · have h1 : (fun r => f t (x₁, r + L₂)) = fun r => f t (x₁, r) := funext fun r => h.2 x₁ r
    change deriv (fun r => f t (x₁, r)) (x₂ + L₂) = deriv (fun r => f t (x₁, r)) x₂
    rw [← deriv_comp_add_const, h1]

theorem Periodic2.field_dt {f : ℝ → ℝ × ℝ → ℝ} (h : ∀ t ∈ I, Periodic2 L₁ L₂ (f t)) {t : ℝ} (ht : t ∈ I) : Periodic2 L₁ L₂ (dt I f t) :=
  ⟨fun x₁ x₂ => derivWithin_congr (fun s hs => (h s hs).1 x₁ x₂) ((h t ht).1 x₁ x₂),
    fun x₁ x₂ => derivWithin_congr (fun s hs => (h s hs).2 x₁ x₂) ((h t ht).2 x₁ x₂)⟩

/-! ### Integrals of space derivatives over the rectangle -/

theorem integrable_rect_of_continuous (h₁ : 0 < L₁) (h₂ : 0 < L₂) {q : ℝ × ℝ → ℝ} (hq : Continuous q) : Integrable q (rectMeasure L₁ L₂) := by
  have := rectMeasure_isProbability h₁ h₂
  exact integrable_of_compact_carrier (isCompact_Icc.prod isCompact_Icc) (rectMeasure_restrict_Icc h₁ h₂) hq

theorem C1On.integral_d1 (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ho : I.OrdConnected) (hn : I.Nontrivial) {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ}
    (ht : t ∈ I) (hper : ∀ x₁ x₂, f t (x₁ + L₁, x₂) = f t (x₁, x₂)) : ∫ x, d1 f t x ∂rectMeasure L₁ L₂ = 0 := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have hc := hf.continuous_d1 ho hn ht
  have hi := integrable_rect_of_continuous h₁ h₂ hc
  unfold rectMeasure at hi ⊢
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₂ => ?_)
  exact integral_box_deriv_eq_zero h₁ (g := fun r => f t (r, x₂)) (fun x₁ => hf.hasDerivAt_field_d1 ht (x₁, x₂)) (by fun_prop)
    (by simpa using hper 0 x₂)

theorem C1On.integral_d2 (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ho : I.OrdConnected) (hn : I.Nontrivial) {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ}
    (ht : t ∈ I) (hper : ∀ x₁ x₂, f t (x₁, x₂ + L₂) = f t (x₁, x₂)) : ∫ x, d2 f t x ∂rectMeasure L₁ L₂ = 0 := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have hc := hf.continuous_d2 ho hn ht
  have hi := integrable_rect_of_continuous h₁ h₂ hc
  unfold rectMeasure at hi ⊢
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x₁ => ?_)
  exact integral_box_deriv_eq_zero h₂ (g := fun r => f t (x₁, r)) (fun x₂ => hf.hasDerivAt_field_d2 ht (x₁, x₂)) (by fun_prop)
    (by simpa using hper x₁ 0)

/-! ### Energy density and Poynting flux -/

/-- Twice the energy density of the fields, without the factor `λ²`. -/
noncomputable def Fields2.density (Φ : Fields2) (I : Set ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  dt I Φ.A t x ^ 2 + (d1 Φ.A t x ^ 2 + d2 Φ.A t x ^ 2) + (Φ.E1 t x ^ 2 + Φ.E2 t x ^ 2) + Φ.Bz t x ^ 2

/-- The energy flux along `-x₁`, without the factor `λ²`. -/
noncomputable def Fields2.flux1 (Φ : Fields2) (I : Set ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ := dt I Φ.A t x * d1 Φ.A t x - Φ.E2 t x * Φ.Bz t x

/-- The energy flux along `-x₂`, without the factor `λ²`. -/
noncomputable def Fields2.flux2 (Φ : Fields2) (I : Set ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ := dt I Φ.A t x * d2 Φ.A t x + Φ.E1 t x * Φ.Bz t x

theorem IsSolution2.smooth_density (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) : C1On I (Φ.density I) :=
  ((hsol.smooth_Ez.sq.add (hsol.smooth_A1.sq.add hsol.smooth_A2.sq)).add (hsol.smooth_E1.sq.add hsol.smooth_E2.sq)).add hsol.smooth_Bz.sq

theorem IsSolution2.smooth_flux1 (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) : C1On I (Φ.flux1 I) :=
  (hsol.smooth_Ez.mul hsol.smooth_A1).sub (hsol.smooth_E2.mul hsol.smooth_Bz)

theorem IsSolution2.smooth_flux2 (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) : C1On I (Φ.flux2 I) :=
  (hsol.smooth_Ez.mul hsol.smooth_A2).add (hsol.smooth_E1.mul hsol.smooth_Bz)

theorem IsSolution2.dt_density (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    dt I (Φ.density I) t x = 2 * dt I Φ.A t x * dt I (dt I Φ.A) t x
      + (2 * d1 Φ.A t x * dt I (d1 Φ.A) t x + 2 * d2 Φ.A t x * dt I (d2 Φ.A) t x)
      + (2 * Φ.E1 t x * dt I Φ.E1 t x + 2 * Φ.E2 t x * dt I Φ.E2 t x) + 2 * Φ.Bz t x * dt I Φ.Bz t x := by
  have hu := interval_uniqueDiffOn hsol.interval hsol.nontrivial
  refine HasDerivWithinAt.derivWithin ?_ (hu t ht)
  exact (((hasDerivWithinAt_sq (hsol.smooth_Ez.hasDerivWithinAt_dt hu ht x)).add
    ((hasDerivWithinAt_sq (hsol.smooth_A1.hasDerivWithinAt_dt hu ht x)).add (hasDerivWithinAt_sq (hsol.smooth_A2.hasDerivWithinAt_dt hu ht x)))).add
    ((hasDerivWithinAt_sq (hsol.smooth_E1.hasDerivWithinAt_dt hu ht x)).add (hasDerivWithinAt_sq (hsol.smooth_E2.hasDerivWithinAt_dt hu ht x)))).add
    (hasDerivWithinAt_sq (hsol.smooth_Bz.hasDerivWithinAt_dt hu ht x))

theorem IsSolution2.d1_flux1 (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    d1 (Φ.flux1 I) t x = d1 (dt I Φ.A) t x * d1 Φ.A t x + dt I Φ.A t x * d1 (d1 Φ.A) t x
      - (d1 Φ.E2 t x * Φ.Bz t x + Φ.E2 t x * d1 Φ.Bz t x) :=
  HasDerivAt.deriv (((hsol.smooth_Ez.hasDerivAt_field_d1 ht x).mul (hsol.smooth_A1.hasDerivAt_field_d1 ht x)).sub
    ((hsol.smooth_E2.hasDerivAt_field_d1 ht x).mul (hsol.smooth_Bz.hasDerivAt_field_d1 ht x)))

theorem IsSolution2.d2_flux2 (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    d2 (Φ.flux2 I) t x = d2 (dt I Φ.A) t x * d2 Φ.A t x + dt I Φ.A t x * d2 (d2 Φ.A) t x
      + (d2 Φ.E1 t x * Φ.Bz t x + Φ.E1 t x * d2 Φ.Bz t x) :=
  HasDerivAt.deriv (((hsol.smooth_Ez.hasDerivAt_field_d2 ht x).mul (hsol.smooth_A2.hasDerivAt_field_d2 ht x)).add
    ((hsol.smooth_E1.hasDerivAt_field_d2 ht x).mul (hsol.smooth_Bz.hasDerivAt_field_d2 ht x)))

/-- **Poynting's theorem** at one point: the work of the field on the electrons, from Maxwell's equations. -/
theorem IsSolution2.poynting (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ × ℝ) :
    dt I Φ.A t x * moment g (Φ.A t) (ρ t) (velZ ε) x + Φ.E1 t x * moment g (Φ.A t) (ρ t) (velW ε 0) x
        + Φ.E2 t x * moment g (Φ.A t) (ρ t) (velW ε 1) x
      = lam ^ 2 / 2 * dt I (Φ.density I) t x - lam ^ 2 * d1 (Φ.flux1 I) t x - lam ^ 2 * d2 (Φ.flux2 I) t x := by
  have hB1 := dt_d1_eq hsol.interval hsol.nontrivial hsol.smooth_A hsol.smooth_Ez hsol.smooth_A1 hsol.smooth_A2 ht x
  have hB2 := dt_d2_eq hsol.interval hsol.nontrivial hsol.smooth_A hsol.smooth_Ez hsol.smooth_A1 hsol.smooth_A2 ht x
  rw [hsol.dt_density ht x, hsol.d1_flux1 ht x, hsol.d2_flux2 ht x, ← hsol.ampere_z t ht x, ← hsol.ampere_1 t ht x, ← hsol.ampere_2 t ht x,
    hsol.faraday t ht x, hB1, hB2]
  ring

theorem IsSolution2.integral_flux1 (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∫ x, d1 (Φ.flux1 I) t x ∂rectMeasure L₁ L₂ = 0 := by
  refine hsol.smooth_flux1.integral_d1 h₁ h₂ hsol.interval hsol.nontrivial ht fun x₁ x₂ => ?_
  simp only [Fields2.flux1, (Periodic2.field_dt hsol.periodic_A ht).1, (hsol.periodic_A t ht).field_d1.1, (hsol.periodic_E2 t ht).1, (hsol.periodic_Bz t ht).1]

theorem IsSolution2.integral_flux2 (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∫ x, d2 (Φ.flux2 I) t x ∂rectMeasure L₁ L₂ = 0 := by
  refine hsol.smooth_flux2.integral_d2 h₁ h₂ hsol.interval hsol.nontrivial ht fun x₁ x₂ => ?_
  simp only [Fields2.flux2, (Periodic2.field_dt hsol.periodic_A ht).2, (hsol.periodic_A t ht).field_d2.2, (hsol.periodic_E1 t ht).2, (hsol.periodic_Bz t ht).2]

/-- The rate of change of the field energy at one time. -/
theorem IsSolution2.energy_rate (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∫ x, (dt I Φ.A t x * moment g (Φ.A t) (ρ t) (velZ ε) x + Φ.E1 t x * moment g (Φ.A t) (ρ t) (velW ε 0) x
        + Φ.E2 t x * moment g (Φ.A t) (ρ t) (velW ε 1) x) ∂rectMeasure L₁ L₂
      = lam ^ 2 / 2 * ∫ x, dt I (Φ.density I) t x ∂rectMeasure L₁ L₂ := by
  have hi0 := (integrable_rect_of_continuous h₁ h₂ (hsol.smooth_density.continuous_dt hsol.interval hsol.nontrivial ht)).const_mul (lam ^ 2 / 2)
  have hi1 := (integrable_rect_of_continuous h₁ h₂ (hsol.smooth_flux1.continuous_d1 hsol.interval hsol.nontrivial ht)).const_mul (lam ^ 2)
  have hi2 := (integrable_rect_of_continuous h₁ h₂ (hsol.smooth_flux2.continuous_d2 hsol.interval hsol.nontrivial ht)).const_mul (lam ^ 2)
  have hi01 : Integrable (fun x => lam ^ 2 / 2 * dt I (Φ.density I) t x - lam ^ 2 * d1 (Φ.flux1 I) t x) (rectMeasure L₁ L₂) := hi0.sub hi1
  simp_rw [hsol.poynting ht]
  rw [integral_sub hi01 hi2, integral_sub hi0 hi1, integral_const_mul, integral_const_mul, integral_const_mul,
    hsol.integral_flux1 h₁ h₂ ht, hsol.integral_flux2 h₁ h₂ ht]
  ring

/-- **Balance of the field energy.** From Maxwell's equations and the periods alone: the field energy changes by the mean of `E · ∫ v f`. -/
theorem field2_balance (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t - Φ.energy I L₁ L₂ lam 0
      = ∫ s in (0 : ℝ)..t, ∫ x, (dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.E1 s x * moment g (Φ.A s) (ρ s) (velW ε 0) x
        + Φ.E2 s x * moment g (Φ.A s) (ρ s) (velW ε 1) x) ∂rectMeasure L₁ L₂ := by
  have := rectMeasure_isProbability h₁ h₂
  have he : ∀ s, Φ.energy I L₁ L₂ lam s = lam ^ 2 / 2 * ∫ x, Φ.density I s x ∂rectMeasure L₁ L₂ := fun _ => rfl
  rw [he, he, ← mul_sub, integral_sub_eq_integral_dt (isCompact_Icc.prod isCompact_Icc) (rectMeasure_restrict_Icc h₁ h₂) hsol.interval
    hsol.nontrivial hsol.smooth_density hsol.zero_mem ht, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s hs => (hsol.energy_rate h₁ h₂ (hsol.interval.uIcc_subset hsol.zero_mem ht hs)).symm

end WeibelThreshold
