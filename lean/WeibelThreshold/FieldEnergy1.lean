-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
FieldEnergy1.lean - balance of the field energy, one space dimension
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.C1Fields

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ}

/-! ### Space derivatives -/

theorem C1On.hasDerivAt_dx {f : ℝ → ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ) : HasDerivAt (f t) (dx f t x) x :=
  (hf.hasDerivAt_curve ht (hasDerivAt_id x)).differentiableAt.hasDerivAt

theorem C1On.dx_eq {f : ℝ → ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ) : dx f t x = slabDeriv I f (t, x) (0, 1) :=
  (hf.hasDerivAt_curve ht (hasDerivAt_id x)).deriv

theorem field_periodic_dx {f : ℝ → ℝ} (h : Function.Periodic f L) : Function.Periodic (deriv f) L := by
  intro x
  rw [← deriv_comp_add_const, h.funext]

theorem field_periodic_dt {f : ℝ → ℝ → ℝ} (h : ∀ t ∈ I, Function.Periodic (f t) L) {t : ℝ} (ht : t ∈ I) : Function.Periodic (dt I f t) L :=
  fun x => derivWithin_congr (fun s hs => h s hs x) (h t ht x)

/-- Faraday's law for `B_y = ∂ₓA` and `E_z = ∂ₜA`: the mixed derivatives of the potential agree. -/
theorem dt_dx_eq {A : ℝ → ℝ → ℝ} (ho : I.OrdConnected) (hn : I.Nontrivial) (hA : C1On I A) (hz : C1On I (dt I A)) (hy : C1On I (dx A)) {t : ℝ}
    (ht : t ∈ I) (x : ℝ) : dt I (dx A) t x = dx (dt I A) t x := by
  have hu := interval_uniqueDiffOn ho hn
  have h2 : ContDiffOn ℝ 2 (Function.uncurry A) (I ×ˢ univ) := by
    refine contDiffOn_two_of_slabDeriv ho hn hA fun v => ?_
    have h3 : ContDiffOn ℝ 1 (fun z => v.1 * Function.uncurry (dt I A) z + v.2 * Function.uncurry (dx A) z) (I ×ˢ univ) :=
      (contDiffOn_const.mul hz).add (contDiffOn_const.mul hy)
    refine h3.congr fun z hz' => ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp only [Function.uncurry, smul_eq_mul]
    rw [hA.dt_eq_slab hu hz'.1, hA.dx_eq hz'.1]
  rw [hy.dt_eq_slab hu ht, hz.dx_eq ht]
  exact slabDeriv_mixed ho hn h2 (fun s hs y => hA.dx_eq hs y) (fun s hs y => hA.dt_eq_slab hu hs y) ht x

/-! ### Energy density and Poynting flux -/

/-- Twice the energy density of the fields, without the factor `λ²`. -/
noncomputable def Fields1.density (Φ : Fields1 n) (I : Set ℝ) (t x : ℝ) : ℝ :=
  dt I Φ.A t x ^ 2 + dx Φ.A t x ^ 2 + Φ.Ex t x ^ 2 + ∑ i, (Φ.Et i t x ^ 2 + Φ.Bt i t x ^ 2)

/-- The energy flux along `-x`, without the factor `λ²`. -/
noncomputable def Fields1.flux (Φ : Fields1 n) (I : Set ℝ) (t x : ℝ) : ℝ :=
  dt I Φ.A t x * dx Φ.A t x - ∑ i, Φ.Et i t x * Φ.Bt i t x

theorem IsSolution1.smooth_density (hsol : IsSolution1 ε g L lam I Φ ρ) : C1On I (Φ.density I) :=
  ((hsol.smooth_Ez.sq.add hsol.smooth_By.sq).add hsol.smooth_Ex.sq).add
    (C1On.sum fun i _ => (hsol.smooth_Et i).sq.add (hsol.smooth_Bt i).sq)

theorem IsSolution1.smooth_flux (hsol : IsSolution1 ε g L lam I Φ ρ) : C1On I (Φ.flux I) :=
  (hsol.smooth_Ez.mul hsol.smooth_By).sub (C1On.sum fun i _ => (hsol.smooth_Et i).mul (hsol.smooth_Bt i))

theorem IsSolution1.dt_density (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt I (Φ.density I) t x = 2 * dt I Φ.A t x * dt I (dt I Φ.A) t x + 2 * dx Φ.A t x * dt I (dx Φ.A) t x + 2 * Φ.Ex t x * dt I Φ.Ex t x
      + ∑ i, (2 * Φ.Et i t x * dt I (Φ.Et i) t x + 2 * Φ.Bt i t x * dt I (Φ.Bt i) t x) := by
  have hu := interval_uniqueDiffOn hsol.interval hsol.nontrivial
  refine HasDerivWithinAt.derivWithin ?_ (hu t ht)
  exact (((hasDerivWithinAt_sq (hsol.smooth_Ez.hasDerivWithinAt_dt hu ht x)).add (hasDerivWithinAt_sq (hsol.smooth_By.hasDerivWithinAt_dt hu ht x))).add
    (hasDerivWithinAt_sq (hsol.smooth_Ex.hasDerivWithinAt_dt hu ht x))).add
    (HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_sq ((hsol.smooth_Et i).hasDerivWithinAt_dt hu ht x)).add
      (hasDerivWithinAt_sq ((hsol.smooth_Bt i).hasDerivWithinAt_dt hu ht x)))

theorem IsSolution1.dx_flux (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dx (Φ.flux I) t x = dx (dt I Φ.A) t x * dx Φ.A t x + dt I Φ.A t x * dx (dx Φ.A) t x
      - ∑ i, (dx (Φ.Et i) t x * Φ.Bt i t x + Φ.Et i t x * dx (Φ.Bt i) t x) :=
  HasDerivAt.deriv (((hsol.smooth_Ez.hasDerivAt_dx ht x).mul (hsol.smooth_By.hasDerivAt_dx ht x)).sub
    (HasDerivAt.fun_sum fun i _ => ((hsol.smooth_Et i).hasDerivAt_dx ht x).mul ((hsol.smooth_Bt i).hasDerivAt_dx ht x)))

/-- **Poynting's theorem** at one point: the work of the field on the electrons, from Maxwell's equations. -/
theorem IsSolution1.poynting (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt I Φ.A t x * moment g (Φ.A t) (ρ t) (velZ ε) x + Φ.Ex t x * moment g (Φ.A t) (ρ t) (velW ε 0) x
        + ∑ i, Φ.Et i t x * moment g (Φ.A t) (ρ t) (velW ε (Fin.succ i)) x
      = lam ^ 2 / 2 * dt I (Φ.density I) t x - lam ^ 2 * dx (Φ.flux I) t x := by
  have hB := dt_dx_eq hsol.interval hsol.nontrivial hsol.smooth_A hsol.smooth_Ez hsol.smooth_By ht x
  have hsum : ∑ i, Φ.Et i t x * moment g (Φ.A t) (ρ t) (velW ε (Fin.succ i)) x
      = lam ^ 2 / 2 * ∑ i, (2 * Φ.Et i t x * dt I (Φ.Et i) t x + 2 * Φ.Bt i t x * dt I (Φ.Bt i) t x)
        + lam ^ 2 * ∑ i, (dx (Φ.Et i) t x * Φ.Bt i t x + Φ.Et i t x * dx (Φ.Bt i) t x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsol.ampere_t i t ht x, hsol.faraday i t ht x]
    ring
  rw [hsum, hsol.dt_density ht x, hsol.dx_flux ht x, ← hsol.ampere_z t ht x, ← hsol.ampere_x t ht x, hB]
  ring

theorem IsSolution1.periodic_flux (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) : Function.Periodic (Φ.flux I t) L := by
  intro x
  have h1 : dt I Φ.A t (x + L) = dt I Φ.A t x := field_periodic_dt hsol.periodic_A ht x
  have h2 : dx Φ.A t (x + L) = dx Φ.A t x := field_periodic_dx (hsol.periodic_A t ht) x
  have h3 : ∀ i, Φ.Et i t (x + L) = Φ.Et i t x := fun i => hsol.periodic_Et i t ht x
  have h4 : ∀ i, Φ.Bt i t (x + L) = Φ.Bt i t x := fun i => hsol.periodic_Bt i t ht x
  simp only [Fields1.flux, h1, h2, h3, h4]

theorem IsSolution1.integral_dx_flux (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∫ x, dx (Φ.flux I) t x ∂boxMeasure L = 0 := by
  have hc : Continuous (dx (Φ.flux I) t) := by
    rw [show dx (Φ.flux I) t = fun x => slabDeriv I (Φ.flux I) (t, x) (0, 1) from funext fun x => hsol.smooth_flux.dx_eq ht x]
    exact hsol.smooth_flux.continuous_slabDeriv hsol.interval hsol.nontrivial ht _
  refine integral_box_deriv_eq_zero hL (fun x => hsol.smooth_flux.hasDerivAt_dx ht x) hc ?_
  simpa using hsol.periodic_flux ht 0

/-- The rate of change of the field energy at one time. -/
theorem IsSolution1.energy_rate (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∫ x, (dt I Φ.A t x * moment g (Φ.A t) (ρ t) (velZ ε) x + Φ.Ex t x * moment g (Φ.A t) (ρ t) (velW ε 0) x
        + ∑ i, Φ.Et i t x * moment g (Φ.A t) (ρ t) (velW ε (Fin.succ i)) x) ∂boxMeasure L
      = lam ^ 2 / 2 * ∫ x, dt I (Φ.density I) t x ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have hc1 := hsol.smooth_density.continuous_dt hsol.interval hsol.nontrivial ht
  have hc2 : Continuous (dx (Φ.flux I) t) := by
    rw [show dx (Φ.flux I) t = fun x => slabDeriv I (Φ.flux I) (t, x) (0, 1) from funext fun x => hsol.smooth_flux.dx_eq ht x]
    exact hsol.smooth_flux.continuous_slabDeriv hsol.interval hsol.nontrivial ht _
  have hi : ∀ {q : ℝ → ℝ}, Continuous q → Integrable q (boxMeasure L) := fun hq =>
    integrable_of_compact_carrier isCompact_Icc (boxMeasure_restrict_Icc L) hq
  simp_rw [hsol.poynting ht]
  rw [integral_sub ((hi hc1).const_mul _) ((hi hc2).const_mul _), integral_const_mul, integral_const_mul, hsol.integral_dx_flux hL ht]
  ring

/-- **Balance of the field energy.** From Maxwell's equations and the periods alone: the field energy changes by the mean of `E · ∫ v f`. -/
theorem field1_balance (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t - Φ.energy I L lam 0
      = ∫ s in (0 : ℝ)..t, ∫ x, (dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.Ex s x * moment g (Φ.A s) (ρ s) (velW ε 0) x
        + ∑ i, Φ.Et i s x * moment g (Φ.A s) (ρ s) (velW ε (Fin.succ i)) x) ∂boxMeasure L := by
  have := boxMeasure_isProbability hL
  have he : ∀ s, Φ.energy I L lam s = lam ^ 2 / 2 * ∫ x, Φ.density I s x ∂boxMeasure L := fun s => by
    rw [integral_boxMeasure hL]
    rfl
  rw [he, he, ← mul_sub, integral_sub_eq_integral_dt isCompact_Icc (boxMeasure_restrict_Icc L) hsol.interval hsol.nontrivial hsol.smooth_density
    hsol.zero_mem ht, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s hs => (hsol.energy_rate hL (hsol.interval.uIcc_subset hsol.zero_mem ht hs)).symm

end WeibelThreshold
