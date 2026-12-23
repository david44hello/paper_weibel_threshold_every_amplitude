-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearAtZero.lean - the nonlinear estimate: budget and pairing at time zero, to leading order in the amplitude
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearBudget
public import WeibelThreshold.OptimalNonlinearChange

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ}

/-- The start of amplitude `c` along the linear solution. -/
noncomputable def seed (V : LinearBack ε b g lam κ t₁) (L R c : ℝ) : Start1 n := startOf ε b g L lam (fun z => c * dirY V R z) (fun x => c * dirE V x)

/-- The relative error of the electrostatic field of the start. -/
noncomputable def errE (V : LinearBack ε b g lam κ t₁) (L τ K c : ℝ) : ℝ := L / lam ^ 2 * (con V * τ + 4 * c * K ^ 2)

/-- The relative error of the budget. -/
noncomputable def errB (V : LinearBack ε b g lam κ t₁) (L τ K c : ℝ) : ℝ :=
  lam ^ 2 / 2 * (errE V L τ K c * (2 * |V.e 0| + errE V L τ K c)) + 1 / b * (con V ^ 2 * τ + 19 * c * K ^ 3)

/-- The relative error of the pairing at time zero. -/
noncomputable def errN (V : LinearBack ε b g lam κ t₁) (τ K c : ℝ) : ℝ :=
  1 / b * (2 * (con V ^ 2 + con V * (b / κ * |V.e 0|)) * τ + 4 * c * K ^ 2 * (K + b / κ * |V.e 0|))

section

variable (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hL : 0 < L) (hκ : κ = 2 * π / L) (hlam : 0 < lam) (ht₁ : 0 ≤ t₁) {R : ℝ} (hR : 0 < R)
  {K c : ℝ} (hK : ∀ z, |dirY V R z| ≤ K) (hc : 0 ≤ c)

include hS hL hκ hR hK hc in
theorem isState_seed : IsState volume ε g L (fun _ => 0) (seed V L R c).ρ₀ := by
  have := hS.prob
  obtain ⟨ψ, hψ⟩ : ∃ ψ, EnergyGrowth ε g 0 ψ := by
    refine exists_energyGrowth ?_ 0
    rcases hS.energy with h1 | h1
    · exact Or.inl ⟨h1, hS.integrable_sq⟩
    · exact Or.inr ⟨h1, hS.integrable_abs⟩
  exact (pert_dir hS V hL hκ hR hK hc).isState hψ

include hS hL hκ hlam hR ht₁ hK hc in
/-- **The budget of the start** is `c²/2` times the quadratic form of the linear solution, up to a small relative error. -/
theorem seed_budget (hcK : c * K ≤ 1 / 8) : |(seed V L R c).budget ε b g L lam - c ^ 2 / 2 * formZero V L| ≤ c ^ 2 * errB V L (tail ε b g R) K c := by
  have := hS.prob
  have := boxMeasure_isProbability hL
  have hb := hS.b_pos
  have hst := isState_seed hS V hL hκ hR hK hc
  have h1 : (seed V L R c).budget ε b g L lam = (seed V L R c).fieldEnergy L lam + relativeEntropy volume ε b g L (seed V L R c).ρ₀ / b := budget_eq hS.law hb hL (fun _ => rfl) hst _
  have h2 := start_entropy hS V hL hκ ht₁ hR hK hc hcK
  -- the field energy
  set D := errE V L (tail ε b g R) K c with hD
  have hex : ∀ x ∈ Icc 0 L, |(seed V L R c).ex x - c * (V.e 0 * Real.sin (κ * x))| ≤ c * D := fun x hx =>
    (start_ex hS V hL hκ hlam ht₁ hR hK hc (by linarith) hx).trans_eq (by rw [hD, errE]; ring)
  have hD0 : 0 ≤ c * D := (abs_nonneg _).trans (hex 0 ⟨le_rfl, hL.le⟩)
  have cex : Continuous (seed V L R c).ex := by
    have cn := ((pert_dir hS V hL hκ hR hK hc).smooth_charge (g := g)).continuous
    have h3 : ∀ x, HasDerivAt (fun x => 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) r))
        (1 / lam ^ 2 * (1 - moment g (fun _ => 0) (perturbedDensity ε b L fun z => c * dirY V R z) (fun _ _ => 1) x)) x := fun x =>
      (intervalIntegral.integral_hasDerivAt_right ((continuous_const.sub cn).intervalIntegrable _ _) ((continuous_const.sub cn).stronglyMeasurableAtFilter _ _)
        (continuous_const.sub cn).continuousAt).const_mul _
    exact continuous_iff_continuousAt.2 fun x => (h3 x).continuousAt
  have i1 : Integrable (fun x => (c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2) (boxMeasure L) := integrable_boxMeasure (by unfold dirE; fun_prop)
  have i2 : Integrable (fun x => c ^ 2 * V.ad 0 ^ 2 * Real.cos (κ * x) ^ 2 + c ^ 2 * V.e 0 ^ 2 * Real.sin (κ * x) ^ 2) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
  have e2 : ∫ x, (c ^ 2 * V.ad 0 ^ 2 * Real.cos (κ * x) ^ 2 + c ^ 2 * V.e 0 ^ 2 * Real.sin (κ * x) ^ 2) ∂boxMeasure L = c ^ 2 * (V.ad 0 ^ 2 + V.e 0 ^ 2) / 2 := by
    have j1 : Integrable (fun x => c ^ 2 * V.ad 0 ^ 2 * Real.cos (κ * x) ^ 2) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
    have j2 : Integrable (fun x => c ^ 2 * V.e 0 ^ 2 * Real.sin (κ * x) ^ 2) (boxMeasure L) := integrable_boxMeasure (by fun_prop)
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_cos_sq_box hL hκ, integral_sin_sq_box hL hκ]
    ring
  have h3 : (seed V L R c).fieldEnergy L lam = lam ^ 2 / 2 * ∫ x, ((c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2) ∂boxMeasure L := by
    rw [Start1.fieldEnergy, integral_boxMeasure hL]
    rfl
  have h4 : |∫ x, ((c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2) ∂boxMeasure L - c ^ 2 * (V.ad 0 ^ 2 + V.e 0 ^ 2) / 2| ≤ c * D * (2 * (c * |V.e 0|) + c * D) := by
    rw [← e2, ← integral_sub i1 i2]
    have h5 : ∀ᵐ x ∂boxMeasure L, ‖(c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2 - (c ^ 2 * V.ad 0 ^ 2 * Real.cos (κ * x) ^ 2 + c ^ 2 * V.e 0 ^ 2 * Real.sin (κ * x) ^ 2)‖
        ≤ c * D * (2 * (c * |V.e 0|) + c * D) := by
      have h6 : ∀ᵐ x ∂boxMeasure L, x ∈ Icc 0 L := by
        rw [← boxMeasure_restrict_Icc L]
        exact ae_restrict_mem measurableSet_Icc
      filter_upwards [h6] with x hx
      have h7 := hex x hx
      have h8 : |c * (V.e 0 * Real.sin (κ * x))| ≤ c * |V.e 0| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hc
      have h9 : (c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2 - (c ^ 2 * V.ad 0 ^ 2 * Real.cos (κ * x) ^ 2 + c ^ 2 * V.e 0 ^ 2 * Real.sin (κ * x) ^ 2)
          = ((seed V L R c).ex x - c * (V.e 0 * Real.sin (κ * x))) * (((seed V L R c).ex x - c * (V.e 0 * Real.sin (κ * x))) + 2 * (c * (V.e 0 * Real.sin (κ * x)))) := by
        unfold dirE
        ring
      rw [h9, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul h7 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hD0
      rw [abs_mul 2, abs_two]
      linarith
    simpa using norm_integral_le_of_norm_le_const h5
  rw [h1, h3]
  have h10 : lam ^ 2 / 2 * ∫ x, ((c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2) ∂boxMeasure L + relativeEntropy volume ε b g L (seed V L R c).ρ₀ / b - c ^ 2 / 2 * formZero V L
      = lam ^ 2 / 2 * (∫ x, ((c * dirE V x) ^ 2 + (seed V L R c).ex x ^ 2) ∂boxMeasure L - c ^ 2 * (V.ad 0 ^ 2 + V.e 0 ^ 2) / 2)
        + 1 / b * (relativeEntropy volume ε b g L (seed V L R c).ρ₀ - c ^ 2 / 2 * sqY V L 0) := by
    rw [formZero]
    ring
  rw [h10]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam ^ 2 / 2), abs_of_pos (by positivity : 0 < 1 / b)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  rw [errB]
  ring

include hS hL hκ hR ht₁ hK hc in
/-- **The pairing at the start** is `c` times the quadratic form of the linear solution, up to a small relative error. -/
theorem seed_pairing (hcK : c * K ≤ 1 / 2) {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} (hA : ∀ x, Φ.A 0 x = 0) (hE : ∀ x, dt I Φ.A 0 x = c * dirE V x)
    (hρ : ∀ᵐ P ∂g, ∀ x w, ρ 0 (P, x, w) = (seed V L R c).ρ₀ (P, x, w)) : |pairN V S L R I Φ ρ 0 - c * formZero V L| ≤ c * errN V (tail ε b g R) K c := by
  have := hS.prob
  have := hS.facts.prob
  have := boxMeasure_isProbability hL
  have hb := hS.b_pos
  have hκ0 := (box_wave hL hκ).1
  have ht0 := left_mem_Icc.2 ht₁
  have hcon := con_nonneg V
  have hd := dens_start hS V hL hκ hR hK hc
  obtain ⟨i2, e2⟩ := density_mass hL (hS.dens_ref (g := g) hL).meas (hS.dens_ref (g := g) hL).nonneg (hS.dens_ref hL).mass
  set E0 := b / κ * |V.e 0| with hE0
  have hE00 : 0 ≤ E0 := by positivity
  -- the field part
  have h1 : fieldF V S L I Φ 0 = c * (lam ^ 2 * V.ad 0 ^ 2 / 2) := by
    have h2 : ∀ x, (lam ^ 2 * V.ad 0 * dt I Φ.A 0 x + ((κ * lam) ^ 2 - S) * V.a 0 * Φ.A 0 x) * Real.cos (κ * x) = lam ^ 2 * V.ad 0 ^ 2 * c * Real.cos (κ * x) ^ 2 := fun x => by
      rw [hA, hE, dirE]
      ring
    rw [fieldF]
    simp only [h2]
    rw [integral_const_mul, integral_cos_sq_box hL hκ]
    ring
  -- the kinetic part
  have cF : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y 0 z.1 z.2 * zf V 0 z.1 z.2 :=
    (V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => ((0 : ℝ), z.1, z.2))).mul ((cont_zf V).comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => ((0 : ℝ), z.1, z.2)))
  have hwave : ∀ x : ℝ, |b / κ * V.e 0 * Real.cos (κ * x)| ≤ E0 := fun x => by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < b / κ)]
    exact mul_le_of_le_one_right hE00 (Real.abs_cos_le_one _)
  have hF : ∀ x q, |V.Y 0 x q * zf V 0 x q| ≤ (con V ^ 2 + con V * E0) * wt q := fun x q => by
    have h3 : V.Y 0 x q * zf V 0 x q = V.Y 0 x q ^ 2 - V.Y 0 x q * (b / κ * V.e 0 * Real.cos (κ * x)) := by unfold zf; ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (V.Y 0 x q)]
    have h4 := mul_le_mul (Y_wt V ht0 x q) (hwave x) (abs_nonneg _) (mul_nonneg hcon (zero_le_one.trans (one_le_wt q)))
    have h5 := Y_sq_wt V ht0 x q
    linarith
  obtain ⟨i3, e3⟩ := cut_sq_le hS hL hR cF hF
  have h6 : ∫ z, V.Y 0 z.1 z.2 * zf V 0 z.1 z.2 ∂(boxMeasure L).prod (uniformState ε b g) = sqY V L 0 + b * lam ^ 2 * V.e 0 ^ 2 / 2 := by
    have j1 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => V.Y 0 z.1 z.2 ^ 2) ((boxMeasure L).prod (uniformState ε b g)) :=
      hS.dom2 hL ((V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => ((0 : ℝ), z.1, z.2))).pow 2) (Y_sq_wt V ht0)
    have j2 : Integrable (fun z : ℝ × (ℝ × Mom (n + 1)) => Real.cos (κ * z.1) * V.Y 0 z.1 z.2) ((boxMeasure L).prod (uniformState ε b g)) :=
      hS.dom2 hL ((by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => Real.cos (κ * z.1)).mul (V.cont_Y.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × Mom (n + 1)) => ((0 : ℝ), z.1, z.2))))
        (C := con V) fun x q => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Y_wt V ht0 x q)
    have h7 : ∀ z : ℝ × (ℝ × Mom (n + 1)), V.Y 0 z.1 z.2 * zf V 0 z.1 z.2 = V.Y 0 z.1 z.2 ^ 2 - b / κ * V.e 0 * (Real.cos (κ * z.1) * V.Y 0 z.1 z.2) := fun z => by unfold zf; ring
    simp only [h7]
    rw [integral_sub j1 (j2.const_mul _), integral_const_mul, integral_prod _ j2]
    have h8 : ∀ x, ∫ q, Real.cos (κ * x) * V.Y 0 x q ∂uniformState ε b g = -(lam ^ 2 * κ * V.e 0) * Real.cos (κ * x) ^ 2 := fun x => by
      rw [integral_const_mul, charge_eq hS V ht0 x]
      ring
    simp only [h8]
    rw [integral_const_mul, integral_cos_sq_box hL hκ, sqY]
    field_simp
    ring
  rw [h6] at e3
  -- the density to first order
  set p := perturbedDensity ε b L fun z => c * dirY V R z with hp
  have hcz : Continuous fun z : ℝ × ℝ × Mom (n + 1) => cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2) :=
    ((continuous_cut R).comp (by fun_prop)).mul ((cont_zf V).comp (by fun_prop : Continuous fun z : ℝ × ℝ × Mom (n + 1) => ((0 : ℝ), z.2.1, (z.1, z.2.2))))
  have hczb : ∀ z : ℝ × ℝ × Mom (n + 1), |cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)| ≤ K + E0 := fun z => by
    have h9 : cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2) = dirY V R z - cut R (z.1, z.2.2) * (b / κ * V.e 0 * Real.cos (κ * z.2.1)) := by unfold zf dirY; ring
    rw [h9]
    refine (abs_sub _ _).trans (add_le_add (hK z) ?_)
    rw [abs_mul, abs_of_nonneg (cut_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _)).trans (hwave _)
  have hpU : pairU V R Φ ρ 0 =ᵐ[phaseMeasure volume g L] fun z => (p z - ref ε b z) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)) := by
    have h10 : ∀ᵐ z ∂phaseMeasure (volume : Measure (Mom (n + 1))) g L, ∀ x w, ρ 0 (z.1, x, w) = (seed V L R c).ρ₀ (z.1, x, w) := Measure.quasiMeasurePreserving_fst.ae hρ
    filter_upwards [h10] with z hz
    have h11 : ρ 0 z = p z := hz z.2.1 z.2.2
    simp only [pairU, shifted, hA, h11, mul_zero, add_zero, mul_one, ref]
  have i4 : Integrable (fun z => (p z - ref ε b z) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2))) (phaseMeasure volume g L) :=
    ((hd.integrable hS hL).sub i2).mul_bdd (c := K + E0) hcz.aestronglyMeasurable (Eventually.of_forall hczb)
  have h12 : |∫ z, (p z - ref ε b z) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)) ∂phaseMeasure volume g L
      - c * ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) ^ 2 * (V.Y 0 z.2.1 (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2))) ∂phaseMeasure volume g L| ≤ 4 * (c * K) ^ 2 * (K + E0) := by
    rw [← integral_const_mul, ← integral_sub i4 (i3.const_mul c)]
    refine (abs_integral_le_integral_abs.trans (integral_mono (i4.sub (i3.const_mul c)).abs (i2.const_mul (4 * (c * K) ^ 2 * (K + E0))) fun z => ?_)).trans_eq (by rw [integral_const_mul, e2, mul_one])
    have h13 := density_expand hS V hL hκ hR hK ht₁ hc hcK z
    have h14 : (p z - ref ε b z) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)) - c * (ref ε b z * (cut R (z.1, z.2.2) ^ 2 * (V.Y 0 z.2.1 (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2))))
        = (p z - ref ε b z * (1 + c * dirY V R z)) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)) := by unfold dirY; ring
    simp only [Pi.sub_apply]
    rw [h14, abs_mul]
    refine (mul_le_mul h13 (hczb z) (abs_nonneg _) (mul_nonneg (by positivity) (hS.ref_pos z).le)).trans_eq (by ring)
  rw [pairN, h1, integral_congr_ae hpU]
  simp only at e3
  generalize ∫ z, (p z - ref ε b z) * (cut R (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2)) ∂phaseMeasure volume g L = T at *
  generalize ∫ z : ℝ × ℝ × Mom (n + 1), ref ε b z * (cut R (z.1, z.2.2) ^ 2 * (V.Y 0 z.2.1 (z.1, z.2.2) * zf V 0 z.2.1 (z.1, z.2.2))) ∂phaseMeasure volume g L = J at *
  have h15 : c * (lam ^ 2 * V.ad 0 ^ 2 / 2) + 1 / b * T - c * formZero V L = 1 / b * ((T - c * J) + c * (J - (sqY V L 0 + b * lam ^ 2 * V.e 0 ^ 2 / 2))) := by
    rw [formZero]
    field_simp
    ring
  rw [h15, abs_mul, abs_of_pos (by positivity : 0 < 1 / b)]
  have h16 : |c * (J - (sqY V L 0 + b * lam ^ 2 * V.e 0 ^ 2 / 2))| ≤ c * (2 * (con V ^ 2 + con V * E0) * tail ε b g R) := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left e3 hc
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h12 h16)) (by positivity)).trans_eq ?_
  rw [errN]
  ring

end

end WeibelThreshold.OptNL
