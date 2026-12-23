-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Conservation.lean - energy law and entropy law for classical solutions of the Vlasov-Maxwell equations
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Particles1
public import WeibelThreshold.Particles2
public import WeibelThreshold.FieldEnergy1
public import WeibelThreshold.FieldEnergy2
public import WeibelThreshold.Assembly

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-! ### Joint measurability of the power -/

theorem C1On.continuous_slice {I : Set ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X → ℝ} (hf : C1On I f) {s : ℝ} (hs : s ∈ I) :
    Continuous (f s) := by
  rw [← continuousOn_univ]
  exact hf.continuousOn.comp (f := fun x : X => (s, x)) (by fun_prop) fun x _ => ⟨hs, mem_univ _⟩

/-- A field, seen as a function of time and phase space. -/
theorem continuousOn_field {I S : Set ℝ} (hS : S ⊆ I) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X → ℝ} (hf : C1On I f) (d : ℕ) :
    ContinuousOn (fun q : ℝ × (ℝ × (X × Mom d)) => f q.1 q.2.2.1) (S ×ˢ univ) :=
  hf.continuousOn.comp (f := fun q : ℝ × (ℝ × (X × Mom d)) => (q.1, q.2.2.1)) (by fun_prop) fun _ hq => ⟨hS hq.1, mem_univ _⟩

/-- A continuous function of `(w, p)` at `p = P - A(s,x)`. -/
theorem continuousOn_velocity {I S : Set ℝ} (hS : S ⊆ I) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : ℝ → X → ℝ} (hA : C1On I A) {d : ℕ}
    {φ : Mom d → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ)) :
    ContinuousOn (fun q : ℝ × (ℝ × (X × Mom d)) => φ q.2.2.2 (q.2.1 - A q.1 q.2.2.1)) (S ×ˢ univ) := by
  have h : ContinuousOn (fun q : ℝ × (ℝ × (X × Mom d)) => (q.2.2.2, q.2.1 - A q.1 q.2.2.1)) (S ×ˢ univ) :=
    ContinuousOn.prodMk (by fun_prop) (ContinuousOn.sub (by fun_prop) (continuousOn_field hS hA d))
  exact hφ.comp_continuousOn h

theorem Kinetic.continuous_velZ {d : ℕ} {ε h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) : Continuous (Function.uncurry (velZ ε)) := by
  have h1 : Function.uncurry (velZ ε) = fun z : Mom d × ℝ => z.2 * Function.uncurry h z := funext fun z => hK.velZ_eq z.1 z.2
  rw [h1]
  exact continuous_snd.mul hK.cont_h

theorem Kinetic.continuous_velW {d : ℕ} {ε h k : Mom d → ℝ → ℝ} (hK : Kinetic ε h k) (i : Fin d) : Continuous (Function.uncurry (velW ε i)) := by
  have h1 : Function.uncurry (velW ε i) = fun z : Mom d × ℝ => z.1 i * Function.uncurry h z := funext fun z => hK.velW_eq i z.1 z.2
  rw [h1]
  exact Continuous.mul (by fun_prop) hK.cont_h

/-- Continuity on a time interval gives measurability for the product of the restricted time measure and any measure. -/
theorem aestronglyMeasurable_of_continuousOn {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {κ : Measure Y} [SFinite κ] {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ × Y → ℝ} (hf : ContinuousOn f (S ×ˢ univ)) :
    AEStronglyMeasurable f ((volume.restrict S).prod κ) := by
  have h : (volume.restrict S).prod κ = (volume.prod κ).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h]
  exact hf.aestronglyMeasurable (hS.prod MeasurableSet.univ)

/-! ### Conservation laws (Section 2) -/

section Laws

variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ}

/-- **Energy law, one dimension.** Field energy plus kinetic energy is constant, for both kinetic energies. -/
theorem energy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × ℝ × Mom (n + 1) => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (phaseMeasure volume g L) ∧
      Φ.energy I L lam t + kineticEnergy volume ε g L (Φ.A t) (ρ t) = Φ.energy I L lam 0 + kineticEnergy volume ε g L (Φ.A 0) (ρ 0) := by
  have hprob := boxMeasure_isProbability hL
  obtain ⟨h, k, hkin⟩ := exists_kinetic hε
  have hsub : uIcc 0 t ⊆ I := hsol.interval.uIcc_subset hsol.zero_mem ht
  have hsub' : uIoc 0 t ⊆ I := uIoc_subset_uIcc.trans hsub
  have hρ : ∀ s, Measurable (ρ s) := fun s => hsol.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨K, _, hK⟩ := power1_bound hε hL hsol ht
  obtain ⟨C, _, hC⟩ := particle1_growth hε hL hsol ht
  set e : ℝ → ℝ × ((ℝ) × Mom (n + 1)) → ℝ := fun s z => ε z.2.2 (z.1 - Φ.A s z.2.1) with he
  set pw : ℝ → ℝ × ((ℝ) × Mom (n + 1)) → ℝ := fun s z => power1 ε Φ I s z.1 z.2 with hpw
  have h0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ ρ s z := fun s hs => hsol.nonneg s (hsub hs)
  have h1 : ∀ s ∈ uIcc 0 t, ∀ᵐ P ∂g, ∫ y, ρ s (P, y) ∂(boxMeasure L).prod volume = 1 := fun s hs => hsol.mass.mono fun P h => h s (hsub hs)
  have hem : ∀ s ∈ uIcc 0 t, Measurable (e s) := fun s hs => by
    have hA : Continuous (Φ.A s) := hsol.smooth_A.continuous_slice (hsub hs)
    exact (hkin.cont_ε.comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.sub (hA.comp (continuous_fst.comp continuous_snd))))).measurable
  have he0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ e s z := fun s _ z => hkin.ε_nonneg _ _
  have hpm : AEStronglyMeasurable (Function.uncurry pw) ((volume.restrict (uIoc 0 t)).prod (g.prod ((boxMeasure L).prod volume))) := by
    refine aestronglyMeasurable_of_continuousOn measurableSet_uIoc ?_
    have hS := hsub'
    have hz := (continuousOn_velocity hS hsol.smooth_A hkin.continuous_velZ).mul (continuousOn_field hS hsol.smooth_Ez (n + 1))
    have hx := (continuousOn_velocity hS hsol.smooth_A (hkin.continuous_velW 0)).mul (continuousOn_field hS hsol.smooth_Ex (n + 1))
    have ht := continuousOn_finset_sum Finset.univ fun (i : Fin n) _ =>
      (continuousOn_velocity hS hsol.smooth_A (hkin.continuous_velW (Fin.succ i))).mul (continuousOn_field hS (hsol.smooth_Et i) (n + 1))
    exact ((hz.add hx).add ht).neg
  have hJ : ∀ s ∈ uIcc 0 t, ∀ x, ∫ q : ℝ × Mom (n + 1), pw s (q.1, (x, q.2)) * ρ s (q.1, (x, q.2)) ∂g.prod volume
      = -(dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.Ex s x * moment g (Φ.A s) (ρ s) (velW ε 0) x + ∑ i, Φ.Et i s x * moment g (Φ.A s) (ρ s) (velW ε (Fin.succ i)) x) := by
    intro s hs x
    obtain ⟨hz, hw⟩ := hsol.current_finite s (hsub hs) x
    have hsum := integral_finset_sum (μ := g.prod (volume : Measure (Mom (n + 1)))) Finset.univ fun (i : Fin n) _ => (hw (Fin.succ i)).const_mul (Φ.Et i s x)
    have hsumi := integrable_finset_sum (μ := g.prod (volume : Measure (Mom (n + 1)))) Finset.univ fun (i : Fin n) _ => (hw (Fin.succ i)).const_mul (Φ.Et i s x)
    unfold moment
    simp_rw [← integral_const_mul]
    have hi : Integrable (fun q : ℝ × Mom (n + 1) => dt I Φ.A s x * (velZ ε q.2 (q.1 - Φ.A s x) * ρ s (q.1, x, q.2))
        + Φ.Ex s x * (velW ε 0 q.2 (q.1 - Φ.A s x) * ρ s (q.1, x, q.2))) (g.prod volume) := (hz.const_mul _).add ((hw 0).const_mul _)
    rw [← hsum, ← integral_add (hz.const_mul _) ((hw 0).const_mul _), ← integral_add hi hsumi, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hpw, power1, Pi.add_apply]
    rw [neg_mul, add_mul, add_mul, Finset.sum_mul]
    congr 1
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hbal := total_balance (m := boxMeasure L) (κ := (volume : Measure (Mom (n + 1)))) hsol.measurable h0 h1 hem he0 hsol.finite_energy hC hpm (fun s hs z => hK s hs z.1 z.2)
    ((particle1_balance hε hL hsol).mono fun P h hi => h hi t ht) (J := fun s x => dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.Ex s x * moment g (Φ.A s) (ρ s) (velW ε 0) x + ∑ i, Φ.Et i s x * moment g (Φ.A s) (ρ s) (velW ε (Fin.succ i)) x) hJ
  have hen := (total_energy_bound (fun s _ => hρ s) h0 h1 hem he0 hsol.finite_energy hC right_mem_uIcc).1
  have hfield := field1_balance hL hsol ht
  refine ⟨hen, ?_⟩
  have h2 : ∀ s, kineticEnergy volume ε g L (Φ.A s) (ρ s) = ∫ z, e s z * ρ s z ∂g.prod ((boxMeasure L).prod volume) := fun s => rfl
  rw [h2, h2, integral_prod _ hen, integral_prod _ hsol.finite_energy]
  linarith

/-- **Entropy law, one dimension.** At almost every canonical momentum `P` the entropy integral `S_P` converges at all times and is constant. -/
theorem entropy_law_1 {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (phaseMeasure volume g L)) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((boxMeasure L).prod volume) ∧
        entropyAt volume (boxMeasure L) (ρ t) P = entropyAt volume (boxMeasure L) (ρ 0) P := by
  have hprob := boxMeasure_isProbability hL
  have hm : ∀ t, Measurable (ρ t) := fun t => hsol.measurable.comp (measurable_const.prodMk measurable_id)
  have hkey : ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((boxMeasure L).prod volume) ∧
      entropyAt volume (boxMeasure L) (ρ t) P = entropyAt volume (boxMeasure L) (ρ 0) P ∧
      ∫ y, |ρ t (P, y) * Real.log (ρ t (P, y))| ∂(boxMeasure L).prod volume ≤ 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(boxMeasure L).prod volume := by
    filter_upwards [particle1_entropy hε hL hsol, hsol.finite_entropy.prod_right_ae] with P h1 h2 using h1 h2
  refine ⟨fun t ht => ?_, hkey.mono fun P h t ht => ⟨(h t ht).1, (h t ht).2.1⟩⟩
  have hmt : Measurable fun z => ρ t z * Real.log (ρ t z) := (hm t).mul (hm t).log
  refine (integrable_prod_iff hmt.aestronglyMeasurable).2 ⟨hkey.mono fun P h => (h t ht).1, ?_⟩
  have h0 : Integrable (fun P => 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(boxMeasure L).prod volume) g :=
    (integrable_const 1).add hsol.finite_entropy.abs.integral_prod_left
  refine h0.mono' hmt.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hkey.mono fun P h => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (h t ht).2.2

/-- **Energy law, two dimensions.** -/
theorem energy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : ℝ × (ℝ × ℝ) × Mom 2 => ε z.2.2 (z.1 - Φ.A t z.2.1) * ρ t z) (g.prod ((rectMeasure L₁ L₂).prod volume)) ∧
      Φ.energy I L₁ L₂ lam t + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P ∂g
        = Φ.energy I L₁ L₂ lam 0 + ∫ P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A 0) (ρ 0) P ∂g := by
  have hprob := rectMeasure_isProbability h₁ h₂
  obtain ⟨h, k, hkin⟩ := exists_kinetic hε
  have hsub : uIcc 0 t ⊆ I := hsol.interval.uIcc_subset hsol.zero_mem ht
  have hsub' : uIoc 0 t ⊆ I := uIoc_subset_uIcc.trans hsub
  have hρ : ∀ s, Measurable (ρ s) := fun s => hsol.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨K, _, hK⟩ := power2_bound hε h₁ h₂ hsol ht
  obtain ⟨C, _, hC⟩ := particle2_growth hε h₁ h₂ hsol ht
  set e : ℝ → ℝ × ((ℝ × ℝ) × Mom 2) → ℝ := fun s z => ε z.2.2 (z.1 - Φ.A s z.2.1) with he
  set pw : ℝ → ℝ × ((ℝ × ℝ) × Mom 2) → ℝ := fun s z => power2 ε Φ I s z.1 z.2 with hpw
  have h0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ ρ s z := fun s hs => hsol.nonneg s (hsub hs)
  have h1 : ∀ s ∈ uIcc 0 t, ∀ᵐ P ∂g, ∫ y, ρ s (P, y) ∂(rectMeasure L₁ L₂).prod volume = 1 := fun s hs => hsol.mass.mono fun P h => h s (hsub hs)
  have hem : ∀ s ∈ uIcc 0 t, Measurable (e s) := fun s hs => by
    have hA : Continuous (Φ.A s) := hsol.smooth_A.continuous_slice (hsub hs)
    exact (hkin.cont_ε.comp ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.sub (hA.comp (continuous_fst.comp continuous_snd))))).measurable
  have he0 : ∀ s ∈ uIcc 0 t, ∀ z, 0 ≤ e s z := fun s _ z => hkin.ε_nonneg _ _
  have hsf : SFinite ((rectMeasure L₁ L₂).prod (volume : Measure (Mom 2))) := inferInstance
  have hpm : AEStronglyMeasurable (Function.uncurry pw) ((volume.restrict (uIoc 0 t)).prod (g.prod ((rectMeasure L₁ L₂).prod volume))) := by
    refine aestronglyMeasurable_of_continuousOn measurableSet_uIoc ?_
    have hS := hsub'
    have hz := (continuousOn_velocity hS hsol.smooth_A hkin.continuous_velZ).mul (continuousOn_field hS hsol.smooth_Ez 2)
    have h1 := (continuousOn_velocity hS hsol.smooth_A (hkin.continuous_velW 0)).mul (continuousOn_field hS hsol.smooth_E1 2)
    have h2 := (continuousOn_velocity hS hsol.smooth_A (hkin.continuous_velW 1)).mul (continuousOn_field hS hsol.smooth_E2 2)
    exact ((hz.add h1).add h2).neg
  have hJ : ∀ s ∈ uIcc 0 t, ∀ x, ∫ q : ℝ × Mom 2, pw s (q.1, (x, q.2)) * ρ s (q.1, (x, q.2)) ∂g.prod volume
      = -(dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.E1 s x * moment g (Φ.A s) (ρ s) (velW ε 0) x + Φ.E2 s x * moment g (Φ.A s) (ρ s) (velW ε 1) x) := by
    intro s hs x
    obtain ⟨hz, hw⟩ := hsol.current_finite s (hsub hs) x
    unfold moment
    simp_rw [← integral_const_mul]
    have hi : Integrable (fun q : ℝ × Mom 2 => dt I Φ.A s x * (velZ ε q.2 (q.1 - Φ.A s x) * ρ s (q.1, x, q.2))
        + Φ.E1 s x * (velW ε 0 q.2 (q.1 - Φ.A s x) * ρ s (q.1, x, q.2))) (g.prod volume) := (hz.const_mul _).add ((hw 0).const_mul _)
    rw [← integral_add (hz.const_mul _) ((hw 0).const_mul _), ← integral_add hi ((hw 1).const_mul _), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hpw, power2, Pi.add_apply]
    ring
  have hbal := total_balance (m := rectMeasure L₁ L₂) (κ := (volume : Measure (Mom 2))) hsol.measurable h0 h1 hem he0 hsol.finite_energy hC hpm (fun s hs z => hK s hs z.1 z.2)
    ((particle2_balance hε h₁ h₂ hsol).mono fun P h hi => h hi t ht) (J := fun s x => dt I Φ.A s x * moment g (Φ.A s) (ρ s) (velZ ε) x + Φ.E1 s x * moment g (Φ.A s) (ρ s) (velW ε 0) x + Φ.E2 s x * moment g (Φ.A s) (ρ s) (velW ε 1) x) hJ
  have hen := (total_energy_bound (fun s _ => hρ s) h0 h1 hem he0 hsol.finite_energy hC right_mem_uIcc).1
  have hfield := field2_balance h₁ h₂ hsol ht
  refine ⟨hen, ?_⟩
  have h2 : ∀ s P, kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A s) (ρ s) P = ∫ y, e s (P, y) * ρ s (P, y) ∂(rectMeasure L₁ L₂).prod volume := fun s P => rfl
  simp_rw [h2]
  linarith

/-- **Entropy law, two dimensions.** -/
theorem entropy_law_2 {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) :
    (∀ t ∈ I, Integrable (fun z => ρ t z * Real.log (ρ t z)) (g.prod ((rectMeasure L₁ L₂).prod volume))) ∧
      ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((rectMeasure L₁ L₂).prod volume) ∧
        entropyAt volume (rectMeasure L₁ L₂) (ρ t) P = entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P := by
  have hprob := rectMeasure_isProbability h₁ h₂
  have hm : ∀ t, Measurable (ρ t) := fun t => hsol.measurable.comp (measurable_const.prodMk measurable_id)
  have hkey : ∀ᵐ P ∂g, ∀ t ∈ I, Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((rectMeasure L₁ L₂).prod volume) ∧
      entropyAt volume (rectMeasure L₁ L₂) (ρ t) P = entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P ∧
      ∫ y, |ρ t (P, y) * Real.log (ρ t (P, y))| ∂(rectMeasure L₁ L₂).prod volume ≤ 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(rectMeasure L₁ L₂).prod volume := by
    filter_upwards [particle2_entropy hε h₁ h₂ hsol, hsol.finite_entropy.prod_right_ae] with P h1 h2 using h1 h2
  refine ⟨fun t ht => ?_, hkey.mono fun P h t ht => ⟨(h t ht).1, (h t ht).2.1⟩⟩
  have hmt : Measurable fun z => ρ t z * Real.log (ρ t z) := (hm t).mul (hm t).log
  refine (integrable_prod_iff hmt.aestronglyMeasurable).2 ⟨hkey.mono fun P h => (h t ht).1, ?_⟩
  have h0 : Integrable (fun P => 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(rectMeasure L₁ L₂).prod volume) g :=
    (integrable_const 1).add hsol.finite_entropy.abs.integral_prod_left
  refine h0.mono' hmt.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hkey.mono fun P h => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (h t ht).2.2

end Laws

end WeibelThreshold
