-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
C1Fields.lean - calculus of fields that are continuously differentiable in time and space on a time interval
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.VlasovMaxwell
public import WeibelThreshold.Transport

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℝ} {f : ℝ → X → ℝ}

/-! ### The time interval -/

theorem interval_uniqueDiffOn (ho : I.OrdConnected) (hn : I.Nontrivial) : UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex ho.convex (ho.convex.nontrivial_iff_nonempty_interior.1 hn)

theorem slab_uniqueDiffOn (ho : I.OrdConnected) (hn : I.Nontrivial) : UniqueDiffOn ℝ (I ×ˢ (univ : Set X)) :=
  (interval_uniqueDiffOn ho hn).prod uniqueDiffOn_univ

theorem slab_subset_closure (ho : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) (x : X) :
    (t, x) ∈ closure (interior (I ×ˢ (univ : Set X))) := by
  have hc : Convex ℝ I := ho.convex
  have hcl : closure (interior I) = closure I :=
    hc.closure_interior_eq_closure_of_nonempty_interior (hc.nontrivial_iff_nonempty_interior.1 hn)
  rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ, hcl]
  exact ⟨subset_closure ht, mem_univ _⟩

/-! ### The derivative in time and space, and the partial derivatives -/

/-- The derivative of a field in time and space, one-sided in time at an end of `I`. -/
noncomputable def slabDeriv (I : Set ℝ) (f : ℝ → X → ℝ) (z : ℝ × X) : ℝ × X →L[ℝ] ℝ := fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) z

theorem C1On.hasSlabDeriv (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivWithinAt (Function.uncurry f) (slabDeriv I f (t, x)) (I ×ˢ univ) (t, x) :=
  (ContDiffOn.differentiableOn hf one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt

theorem C1On.hasDerivWithinAt_time (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasDerivWithinAt (fun s => f s x) (slabDeriv I f (t, x) (1, 0)) I t := by
  have hc : HasDerivWithinAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : X)) I t := (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
  exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry f) (f := fun s : ℝ => (s, x)) t (hf.hasSlabDeriv ht x) hc
    fun s hs => ⟨hs, mem_univ _⟩

/-- Derivative along a curve in space. -/
theorem C1On.hasDerivAt_curve (hf : C1On I f) {t : ℝ} (ht : t ∈ I) {c : ℝ → X} {c' : X} {r : ℝ} (hc : HasDerivAt c c' r) :
    HasDerivAt (fun q => f t (c q)) (slabDeriv I f (t, c r) (0, c')) r := by
  rw [← hasDerivWithinAt_univ] at hc ⊢
  have hc2 : HasDerivWithinAt (fun q : ℝ => (t, c q)) ((0 : ℝ), c') univ r := (hasDerivWithinAt_const r univ t).prodMk hc
  exact HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry f) (f := fun q : ℝ => (t, c q)) r (hf.hasSlabDeriv ht (c r)) hc2
    fun s _ => ⟨ht, mem_univ _⟩

theorem C1On.dt_eq_slab (hf : C1On I f) (hu : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : X) : dt I f t x = slabDeriv I f (t, x) (1, 0) :=
  (hf.hasDerivWithinAt_time ht x).derivWithin (hu t ht)

/-- The derivative of a field in time, as a statement about `dt`. -/
theorem C1On.hasDerivWithinAt_dt (hf : C1On I f) (hu : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasDerivWithinAt (fun s => f s x) (dt I f t x) I t := by
  rw [hf.dt_eq_slab hu ht x]
  exact hf.hasDerivWithinAt_time ht x

theorem C1On.continuousOn_slabDeriv (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) (v : ℝ × X) :
    ContinuousOn (fun z => slabDeriv I f z v) (I ×ˢ univ) :=
  (ContDiffOn.continuousOn_fderivWithin hf (slab_uniqueDiffOn ho hn) le_rfl).clm_apply continuousOn_const

theorem C1On.continuousOn_dt_slab (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) :
    ContinuousOn (Function.uncurry (dt I f)) (I ×ˢ univ) :=
  (hf.continuousOn_slabDeriv ho hn (1, 0)).congr fun z hz => hf.dt_eq_slab (interval_uniqueDiffOn ho hn) hz.1 z.2

/-- A function that is jointly continuous on `I ×ˢ univ` is continuous in space at each time. -/
theorem slab_continuous_at_time (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) : Continuous (f t) :=
  hf.comp_continuous (f := fun x => (t, x)) (by fun_prop) fun x => ⟨ht, mem_univ x⟩

theorem C1On.continuous_dt (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) : Continuous (dt I f t) :=
  slab_continuous_at_time (hf.continuousOn_dt_slab ho hn) ht

theorem C1On.continuous_slabDeriv (hf : C1On I f) (ho : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) (v : ℝ × X) :
    Continuous fun x => slabDeriv I f (t, x) v :=
  (hf.continuousOn_slabDeriv ho hn v).comp_continuous (f := fun x => (t, x)) (by fun_prop) fun x => ⟨ht, mem_univ x⟩

/-! ### Symmetry of the mixed second derivatives

The potential is not assumed to be twice differentiable. This follows, because all its first partial derivatives are `C¹`. -/

/-- A function whose derivative is `C¹` in every direction is `C²`. -/
theorem contDiffOn_two_of_slabDeriv [FiniteDimensional ℝ X] (ho : I.OrdConnected) (hn : I.Nontrivial) (hf : C1On I f)
    (hd : ∀ v, ContDiffOn ℝ 1 (fun z => slabDeriv I f z v) (I ×ˢ univ)) : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ) := by
  have h : ContDiffOn ℝ (1 + 1) (Function.uncurry f) (I ×ˢ univ) := by
    rw [contDiffOn_succ_iff_fderivWithin (slab_uniqueDiffOn ho hn)]
    exact ⟨ContDiffOn.differentiableOn hf one_ne_zero, by simp, contDiffOn_clm_apply.2 hd⟩
  simpa [one_add_one_eq_two] using h

/-- Mixed second derivatives agree: `u` and `v` are the derivatives of `f` in the directions `a` and `b`. -/
theorem slabDeriv_mixed (ho : I.OrdConnected) (hn : I.Nontrivial) (h2 : ContDiffOn ℝ 2 (Function.uncurry f) (I ×ˢ univ))
    {u v : ℝ → X → ℝ} {a b : ℝ × X} (hu : ∀ t ∈ I, ∀ x, u t x = slabDeriv I f (t, x) a) (hv : ∀ t ∈ I, ∀ x, v t x = slabDeriv I f (t, x) b)
    {t : ℝ} (ht : t ∈ I) (x : X) : slabDeriv I u (t, x) b = slabDeriv I v (t, x) a := by
  have hS := slab_uniqueDiffOn (X := X) ho hn
  have hz : (t, x) ∈ I ×ˢ (univ : Set X) := ⟨ht, mem_univ x⟩
  have hD : DifferentiableWithinAt ℝ (fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ)) (I ×ˢ univ) (t, x) := by
    have h : ContDiffOn ℝ (1 + 1) (Function.uncurry f) (I ×ˢ univ) := by simpa [one_add_one_eq_two] using h2
    exact ((contDiffOn_succ_iff_fderivWithin hS).1 h).2.2.differentiableOn one_ne_zero _ hz
  have key : ∀ (w : ℝ → X → ℝ) (c d : ℝ × X), (∀ s ∈ I, ∀ y, w s y = slabDeriv I f (s, y) c) →
      slabDeriv I w (t, x) d = fderivWithin ℝ (fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ)) (I ×ˢ univ) (t, x) d c := by
    intro w c d hw
    have h1 : slabDeriv I w (t, x) = fderivWithin ℝ (fun z => fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) z c) (I ×ˢ univ) (t, x) :=
      fderivWithin_congr' (fun z hz' => hw z.1 hz'.1 z.2) hz
    rw [h1, fderivWithin_clm_apply (hS _ hz) hD (differentiableWithinAt_const c)]
    simp
  rw [key u a b hu, key v b a hv]
  exact (ContDiffWithinAt.isSymmSndFDerivWithinAt (h2 _ hz) (by simp) hS (slab_subset_closure ho hn ht x) hz).eq b a

/-! ### The time integral of the rate of change -/

theorem integrable_slab {K : Set X} (hK : IsCompact K) [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ.restrict K = μ) (ho : I.OrdConnected) {F : ℝ → X → ℝ} (hF : ContinuousOn (Function.uncurry F) (I ×ˢ univ)) {a t : ℝ} (ha : a ∈ I)
    (ht : t ∈ I) : Integrable (Function.uncurry F) ((volume.restrict (uIoc a t)).prod μ) := by
  have h1 : IntegrableOn (Function.uncurry F) (uIcc a t ×ˢ K) (volume.prod μ) :=
    (hF.mono (prod_mono (ho.uIcc_subset ha ht) (subset_univ K))).integrableOn_compact (isCompact_uIcc.prod hK)
  have h2 : IntegrableOn (Function.uncurry F) (uIoc a t ×ˢ K) (volume.prod μ) := h1.mono_set (prod_mono uIoc_subset_uIcc subset_rfl)
  rwa [IntegrableOn, ← Measure.prod_restrict, hμ] at h2

/-- Fundamental theorem of calculus in time, integrated over space. -/
theorem integral_sub_eq_integral_dt {K : Set X} (hK : IsCompact K) [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : μ.restrict K = μ) (ho : I.OrdConnected) (hn : I.Nontrivial) (hf : C1On I f) {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I) :
    ∫ x, f t x ∂μ - ∫ x, f a x ∂μ = ∫ s in a..t, ∫ x, dt I f s x ∂μ := by
  have hc : ContinuousOn (Function.uncurry f) (I ×ˢ univ) := ContDiffOn.continuousOn hf
  have hi : ∀ s ∈ I, Integrable (f s) μ := by
    intro s hs
    have h := ((slab_continuous_at_time hc hs).continuousOn (s := K)).integrableOn_compact hK (μ := μ)
    rwa [IntegrableOn, hμ] at h
  have hsub := ho.uIcc_subset ha ht
  rw [intervalIntegral_integral_swap (integrable_slab hK hμ ho (hf.continuousOn_dt_slab ho hn) ha ht), ← integral_sub (hi t ht) (hi a ha)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hdc : ContinuousOn (fun s => dt I f s x) (uIcc a t) :=
    (hf.continuousOn_dt_slab ho hn).comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun s hs => ⟨hsub hs, mem_univ x⟩
  have hfc : ContinuousOn (fun s => f s x) (uIcc a t) :=
    hc.comp (f := fun s : ℝ => (s, x)) (by fun_prop) fun s hs => ⟨hsub hs, mem_univ x⟩
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right hfc (fun s hs => ?_) hdc.intervalIntegrable).symm
  have hsI : I ∈ nhds s := Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) hsub
  exact ((hf.hasDerivWithinAt_dt (interval_uniqueDiffOn ho hn) (hsub ⟨hs.1.le, hs.2.le⟩) x).hasDerivAt hsI).hasDerivWithinAt

/-! ### Products and boxes -/

theorem C1On.mul {h : ℝ → X → ℝ} (hf : C1On I f) (hh : C1On I h) : C1On I fun t x => f t x * h t x := ContDiffOn.mul hf hh

theorem C1On.add {h : ℝ → X → ℝ} (hf : C1On I f) (hh : C1On I h) : C1On I fun t x => f t x + h t x := ContDiffOn.add hf hh

theorem C1On.sub {h : ℝ → X → ℝ} (hf : C1On I f) (hh : C1On I h) : C1On I fun t x => f t x - h t x := ContDiffOn.sub hf hh

theorem C1On.sq (hf : C1On I f) : C1On I fun t x => f t x ^ 2 := ContDiffOn.pow hf 2

theorem C1On.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → X → ℝ} (hF : ∀ i ∈ s, C1On I (F i)) : C1On I fun t x => ∑ i ∈ s, F i t x :=
  ContDiffOn.sum hF

theorem hasDerivWithinAt_sq {S : Set ℝ} {q : ℝ → ℝ} {q' t : ℝ} (h : HasDerivWithinAt q q' S t) :
    HasDerivWithinAt (fun s => q s ^ 2) (2 * q t * q') S t := by
  simpa using h.fun_pow 2

theorem boxMeasure_restrict_Icc (L : ℝ) : (boxMeasure L).restrict (Icc 0 L) = boxMeasure L := by
  rw [boxMeasure, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Icc, inter_eq_right.2 Ioc_subset_Icc_self]

theorem rectMeasure_restrict_Icc {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    (rectMeasure L₁ L₂).restrict (Icc 0 L₁ ×ˢ Icc 0 L₂) = rectMeasure L₁ L₂ := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  rw [rectMeasure, ← Measure.prod_restrict, boxMeasure_restrict_Icc, boxMeasure_restrict_Icc]

/-- A continuous function is integrable for a finite measure on a compact set. -/
theorem integrable_of_compact_carrier {K : Set X} (hK : IsCompact K) [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : μ.restrict K = μ) {q : X → ℝ} (hq : Continuous q) : Integrable q μ := by
  have h := (hq.continuousOn (s := K)).integrableOn_compact hK (μ := μ)
  rwa [IntegrableOn, hμ] at h

end WeibelThreshold
