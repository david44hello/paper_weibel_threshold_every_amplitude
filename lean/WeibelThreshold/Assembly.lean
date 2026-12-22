-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Assembly.lean - from the energy balance at each canonical momentum to the balance of the whole plasma
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.FreeEnergy

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

section Order

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {m : Measure X} {κ : Measure W} {g : Measure ℝ} [SFinite m] [SFinite κ] [SFinite g]

/-- The change of the order `(x, (P, w)) ↦ (P, (x, w))`. -/
def reorder (X W : Type*) [MeasurableSpace X] [MeasurableSpace W] : X × (ℝ × W) ≃ᵐ ℝ × (X × W) :=
  MeasurableEquiv.prodAssoc.symm.trans ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl W)).trans MeasurableEquiv.prodAssoc)

theorem reorder_apply (x : X) (P : ℝ) (w : W) : reorder X W (x, (P, w)) = (P, (x, w)) := rfl

theorem measurePreserving_reorder : MeasurePreserving (reorder X W) (m.prod (g.prod κ)) (g.prod (m.prod κ)) :=
  ((measurePreserving_prodAssoc g m κ).comp ((Measure.measurePreserving_swap (μ := m) (ν := g)).prod (MeasurePreserving.id κ))).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc m g κ))

/-- An integral over phase space as the mean over the positions of the integral over `(P, w)`. -/
theorem integral_reorder {F : ℝ × (X × W) → ℝ} (hF : Integrable F (g.prod (m.prod κ))) :
    ∫ z, F z ∂g.prod (m.prod κ) = ∫ x, ∫ q : ℝ × W, F (q.1, (x, q.2)) ∂g.prod κ ∂m := by
  have hT := measurePreserving_reorder (m := m) (κ := κ) (g := g)
  have h := integral_prod (fun z => F (reorder X W z)) ((hT.integrable_comp_emb (reorder X W).measurableEmbedding).2 hF)
  rw [← hT.integral_comp']
  exact h

end Order

section Balance

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {m : Measure X} {κ : Measure W} {g : Measure ℝ}
  [SFinite m] [SFinite κ] [IsProbabilityMeasure g] {ρ e pw : ℝ → ℝ × (X × W) → ℝ} {t K C : ℝ}

/-- A density with mass one at almost every `P` is integrable. -/
theorem integrable_of_mass {r : ℝ × (X × W) → ℝ} (hm : Measurable r) (h0 : ∀ z, 0 ≤ r z) (h1 : ∀ᵐ P ∂g, ∫ y, r (P, y) ∂m.prod κ = 1) :
    Integrable r (g.prod (m.prod κ)) := by
  have h := (fiber_integrable_iff hm h0 h1 (φ := fun _ => 1) measurable_const).2 (integrable_const _)
  simpa using h

/-- The energy `∫ (1 + e) ρ` of the whole plasma on the time interval, from the bound at each `P`. -/
theorem total_energy_bound (hρ : ∀ s ∈ uIcc 0 t, Measurable (ρ s)) (h0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ ρ s z)
    (h1 : ∀ s ∈ uIcc 0 t, ∀ᵐ P ∂g, ∫ y, ρ s (P, y) ∂m.prod κ = 1) (hem : ∀ s ∈ uIcc 0 t, Measurable (e s)) (he0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ e s z)
    (hfin : Integrable (fun z => e 0 z * ρ 0 z) (g.prod (m.prod κ)))
    (hgrow : ∀ᵐ P ∂g, Integrable (fun y => e 0 (P, y) * ρ 0 (P, y)) (m.prod κ) → ∀ s ∈ uIcc 0 t,
      Integrable (fun y => e s (P, y) * ρ s (P, y)) (m.prod κ) ∧
        ∫ y, (1 + e s (P, y)) * ρ s (P, y) ∂m.prod κ ≤ C * ∫ y, (1 + e 0 (P, y)) * ρ 0 (P, y) ∂m.prod κ)
    {s : ℝ} (hs : s ∈ uIcc 0 t) :
    Integrable (fun z => e s z * ρ s z) (g.prod (m.prod κ)) ∧ Integrable (fun z => (1 + e s z) * ρ s z) (g.prod (m.prod κ)) ∧
      ∫ z, (1 + e s z) * ρ s z ∂g.prod (m.prod κ) ≤ C * ∫ z, (1 + e 0 z) * ρ 0 z ∂g.prod (m.prod κ) := by
  have h00 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hρ0i := integrable_of_mass (hρ 0 h00) (h0 0 h00) (h1 0 h00)
  have hρi := integrable_of_mass (hρ s hs) (h0 s hs) (h1 s hs)
  have hG : Integrable (fun z => (1 + e 0 z) * ρ 0 z) (g.prod (m.prod κ)) := (hρ0i.add hfin).congr (Eventually.of_forall fun z => by
    simp only [Pi.add_apply]
    ring)
  have hmeas : Measurable fun z => (1 + e s z) * ρ s z := ((hem s hs).const_add 1).mul (hρ s hs)
  have hpos : ∀ z, 0 ≤ (1 + e s z) * ρ s z := fun z => mul_nonneg (by linarith [he0 s hs z]) (h0 s hs z)
  have hfib : ∀ᵐ P ∂g, Integrable (fun y => (1 + e s (P, y)) * ρ s (P, y)) (m.prod κ) ∧
      ∫ y, (1 + e s (P, y)) * ρ s (P, y) ∂m.prod κ ≤ C * ∫ y, (1 + e 0 (P, y)) * ρ 0 (P, y) ∂m.prod κ := by
    filter_upwards [hgrow, hfin.prod_right_ae, hρi.prod_right_ae] with P h2 h3 h4
    obtain ⟨h5, h6⟩ := h2 h3 s hs
    exact ⟨(h4.add h5).congr (Eventually.of_forall fun y => by
      simp only [Pi.add_apply]
      ring), h6⟩
  have hbd : Integrable (fun P => C * ∫ y, (1 + e 0 (P, y)) * ρ 0 (P, y) ∂m.prod κ) g := hG.integral_prod_left.const_mul C
  have hint : Integrable (fun z => (1 + e s z) * ρ s z) (g.prod (m.prod κ)) := by
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨hfib.mono fun _ h => h.1, hbd.mono' hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [hfib] with P h
    have h7 : ∀ y, ‖(1 + e s (P, y)) * ρ s (P, y)‖ = (1 + e s (P, y)) * ρ s (P, y) := fun y => Real.norm_of_nonneg (hpos (P, y))
    simp_rw [h7]
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hpos (P, y))]
    exact h.2
  refine ⟨?_, hint, ?_⟩
  · refine hint.mono' ((hem s hs).mul (hρ s hs)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (he0 s hs z) (h0 s hs z))]
    nlinarith [h0 s hs z]
  · rw [integral_prod _ hint, integral_prod _ hG, ← integral_const_mul]
    exact integral_mono_ae hint.integral_prod_left hbd (hfib.mono fun _ h => h.2)

/-- **Balance for the whole plasma.** The kinetic energy changes by minus the time integral of the mean of `J`, if the power of the field on all
electrons at the point `x` is `-J`. -/
theorem total_balance (hρm : Measurable (Function.uncurry ρ)) (h0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ ρ s z)
    (h1 : ∀ s ∈ uIcc 0 t, ∀ᵐ P ∂g, ∫ y, ρ s (P, y) ∂m.prod κ = 1) (hem : ∀ s ∈ uIcc 0 t, Measurable (e s)) (he0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ e s z)
    (hfin : Integrable (fun z => e 0 z * ρ 0 z) (g.prod (m.prod κ)))
    (hgrow : ∀ᵐ P ∂g, Integrable (fun y => e 0 (P, y) * ρ 0 (P, y)) (m.prod κ) → ∀ s ∈ uIcc 0 t,
      Integrable (fun y => e s (P, y) * ρ s (P, y)) (m.prod κ) ∧
        ∫ y, (1 + e s (P, y)) * ρ s (P, y) ∂m.prod κ ≤ C * ∫ y, (1 + e 0 (P, y)) * ρ 0 (P, y) ∂m.prod κ)
    (hpm : AEStronglyMeasurable (Function.uncurry pw) ((volume.restrict (uIoc 0 t)).prod (g.prod (m.prod κ))))
    (hK : ∀ s ∈ uIcc 0 t, ∀ z, |pw s z| ≤ K * (1 + e s z))
    (hbal : ∀ᵐ P ∂g, Integrable (fun y => e 0 (P, y) * ρ 0 (P, y)) (m.prod κ) →
      ∫ y, e t (P, y) * ρ t (P, y) ∂m.prod κ - ∫ y, e 0 (P, y) * ρ 0 (P, y) ∂m.prod κ
        = ∫ s in (0 : ℝ)..t, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ)
    {J : ℝ → X → ℝ} (hJ : ∀ s ∈ uIcc 0 t, ∀ x, ∫ q : ℝ × W, pw s (q.1, (x, q.2)) * ρ s (q.1, (x, q.2)) ∂g.prod κ = -J s x) :
    ∫ P, ∫ y, e t (P, y) * ρ t (P, y) ∂m.prod κ ∂g - ∫ P, ∫ y, e 0 (P, y) * ρ 0 (P, y) ∂m.prod κ ∂g
      = -∫ s in (0 : ℝ)..t, ∫ x, J s x ∂m := by
  have hρ : ∀ s, Measurable (ρ s) := fun s => hρm.comp (measurable_const.prodMk measurable_id)
  have hS : ∀ s ∈ uIoc 0 t, s ∈ uIcc 0 t := fun s hs => uIoc_subset_uIcc hs
  have hen := fun s (hs : s ∈ uIcc 0 t) => total_energy_bound (fun s _ => hρ s) h0 h1 hem he0 hfin hgrow hs
  -- the power is integrable over time and phase space
  have hFm : AEStronglyMeasurable (fun q : ℝ × (ℝ × (X × W)) => pw q.1 q.2 * ρ q.1 q.2) ((volume.restrict (uIoc 0 t)).prod (g.prod (m.prod κ))) :=
    hpm.mul hρm.aestronglyMeasurable
  have hbound : ∀ s ∈ uIcc 0 t, ∀ z, ‖pw s z * ρ s z‖ ≤ K * ((1 + e s z) * ρ s z) := fun s hs z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h0 s hs z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK s hs z) (h0 s hs z)
  have hfinite : IsFiniteMeasure (volume.restrict (uIoc 0 t) : Measure ℝ) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hmem : ∀ᵐ s ∂(volume.restrict (uIoc 0 t) : Measure ℝ), s ∈ uIoc 0 t := ae_restrict_mem measurableSet_uIoc
  have hslice : ∀ᵐ s ∂(volume.restrict (uIoc 0 t) : Measure ℝ), Integrable (fun z => pw s z * ρ s z) (g.prod (m.prod κ)) := by
    filter_upwards [hFm.prodMk_left, hmem] with s h2 h3
    exact ((hen s (hS s h3)).2.1.const_mul K).mono' h2 (Eventually.of_forall (hbound s (hS s h3)))
  have hFi : Integrable (fun q : ℝ × (ℝ × (X × W)) => pw q.1 q.2 * ρ q.1 q.2) ((volume.restrict (uIoc 0 t)).prod (g.prod (m.prod κ))) := by
    rw [integrable_prod_iff hFm]
    refine ⟨hslice, ?_⟩
    refine Integrable.mono' (g := fun _ => |K| * (|C| * ∫ z, (1 + e 0 z) * ρ 0 z ∂g.prod (m.prod κ))) (integrable_const _)
      hFm.norm.integral_prod_right' ?_
    filter_upwards [hslice, hmem] with s h2 h3
    have h4 := hen s (hS s h3)
    have hG0 : 0 ≤ ∫ z, (1 + e 0 z) * ρ 0 z ∂g.prod (m.prod κ) :=
      integral_nonneg fun z => mul_nonneg (by linarith [he0 0 left_mem_uIcc z]) (h0 0 left_mem_uIcc z)
    have hGs : 0 ≤ ∫ z, (1 + e s z) * ρ s z ∂g.prod (m.prod κ) :=
      integral_nonneg fun z => mul_nonneg (by linarith [he0 s (hS s h3) z]) (h0 s (hS s h3) z)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ z, ‖pw s z * ρ s z‖ ∂g.prod (m.prod κ) ≤ ∫ z, K * ((1 + e s z) * ρ s z) ∂g.prod (m.prod κ) :=
          integral_mono h2.norm (h4.2.1.const_mul K) (hbound s (hS s h3))
      _ = K * ∫ z, (1 + e s z) * ρ s z ∂g.prod (m.prod κ) := integral_const_mul _ _
      _ ≤ |K| * ∫ z, (1 + e s z) * ρ s z ∂g.prod (m.prod κ) := mul_le_mul_of_nonneg_right (le_abs_self K) hGs
      _ ≤ |K| * (|C| * ∫ z, (1 + e 0 z) * ρ 0 z ∂g.prod (m.prod κ)) :=
          mul_le_mul_of_nonneg_left (h4.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hG0)) (abs_nonneg K)
  -- the balance summed over `P`
  have ht : t ∈ uIcc 0 t := right_mem_uIcc
  have hsum : ∫ P, ∫ y, e t (P, y) * ρ t (P, y) ∂m.prod κ ∂g - ∫ P, ∫ y, e 0 (P, y) * ρ 0 (P, y) ∂m.prod κ ∂g
      = ∫ P, (∫ s in (0 : ℝ)..t, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ) ∂g := by
    rw [← integral_sub (hen t ht).1.integral_prod_left hfin.integral_prod_left]
    have h5 : (fun P => ∫ y, e t (P, y) * ρ t (P, y) ∂m.prod κ - ∫ y, e 0 (P, y) * ρ 0 (P, y) ∂m.prod κ)
        =ᵐ[g] fun P => ∫ s in (0 : ℝ)..t, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ := by
      filter_upwards [hbal, hfin.prod_right_ae] with P h2 h3 using h2 h3
    exact integral_congr_ae h5
  have hswap : ∫ P, (∫ s in uIoc 0 t, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ) ∂g
      = ∫ s in uIoc 0 t, ∫ P, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ ∂g := by
    have h2 : Integrable (fun q : (ℝ × ℝ) × (X × W) => pw q.1.1 (q.1.2, q.2) * ρ q.1.1 (q.1.2, q.2))
        (((volume.restrict (uIoc 0 t)).prod g).prod (m.prod κ)) :=
      ((measurePreserving_prodAssoc (volume.restrict (uIoc 0 t)) g (m.prod κ)).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hFi
    have h5 : Integrable (Function.uncurry fun (s P : ℝ) => ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ) ((volume.restrict (uIoc 0 t)).prod g) :=
      h2.integral_prod_left
    exact (integral_integral_swap h5).symm
  have hinner : ∫ s in uIoc 0 t, ∫ P, ∫ y, pw s (P, y) * ρ s (P, y) ∂m.prod κ ∂g = -∫ s in uIoc 0 t, ∫ x, J s x ∂m := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hslice, hmem] with s h2 h3
    rw [← integral_prod _ h2, integral_reorder h2, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => hJ s (hS s h3) x)
  rw [hsum]
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [integral_smul, hswap, hinner, smul_neg]

end Balance

end WeibelThreshold
