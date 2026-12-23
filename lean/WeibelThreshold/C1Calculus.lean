-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
C1Calculus.lean - derivatives of functions that are continuously differentiable in time and space on a time interval, bounds of periodic fields
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.VlasovMaxwell

@[expose] public section

open Set
open scoped Real Topology

namespace WeibelThreshold

/-- An interval of positive length has unique derivatives, also at its ends. -/
theorem uniqueDiffOn_interval {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  refine uniqueDiffOn_convex hI.convex ⟨(a + b) / 2, interior_mono (hI.out ha hb) ?_⟩
  rw [interior_Icc]
  constructor <;> linarith

namespace C1On

variable {I : Set ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X → ℝ}

theorem continuousOn (hf : C1On I f) : ContinuousOn (Function.uncurry f) (I ×ˢ univ) := ContDiffOn.continuousOn hf

theorem hasFDerivWithinAt (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivWithinAt (Function.uncurry f) (fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) (t, x)) (I ×ˢ univ) (t, x) :=
  (ContDiffOn.differentiableOn hf one_ne_zero (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt

theorem hasDerivWithinAt (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasDerivWithinAt (fun s => f s x) (fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) (t, x) (1, 0)) I t :=
  (hf.hasFDerivWithinAt ht x).comp_hasDerivWithinAt t (f := fun s : ℝ => (s, x))
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt fun _ hs => ⟨hs, mem_univ _⟩

theorem dt_eq (hf : C1On I f) (hU : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (x : X) :
    dt I f t x = fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) (t, x) (1, 0) :=
  (hf.hasDerivWithinAt ht x).derivWithin (hU t ht)

/-- At an inner time `dt` is the ordinary time derivative. -/
theorem hasDerivAt_dt (hf : C1On I f) {t : ℝ} (ht : I ∈ 𝓝 t) (x : X) : HasDerivAt (fun s => f s x) (dt I f t x) t := by
  have h := (hf.hasDerivWithinAt (mem_of_mem_nhds ht) x).hasDerivAt ht
  have h2 : dt I f t x = deriv (fun s => f s x) t := derivWithin_of_mem_nhds ht
  rw [h2]
  exact h.differentiableAt.hasDerivAt

theorem hasFDerivAt_inr (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivAt (f t) ((fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
  have h1 : HasFDerivWithinAt (fun y : X => (t, y)) (ContinuousLinearMap.inr ℝ ℝ X) univ x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  exact hasFDerivWithinAt_univ.1 ((hf.hasFDerivWithinAt ht x).comp x h1 fun _ _ => ⟨ht, mem_univ _⟩)

theorem hasFDerivAt (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) : HasFDerivAt (f t) (fderiv ℝ (f t) x) x :=
  (hf.hasFDerivAt_inr ht x).differentiableAt.hasFDerivAt

/-- The time derivative is jointly continuous. -/
theorem continuousOn_dt (hf : C1On I f) (hU : UniqueDiffOn ℝ I) : ContinuousOn (Function.uncurry (dt I f)) (I ×ˢ univ) := by
  have h := ContDiffOn.continuousOn_fderivWithin hf (hU.prod uniqueDiffOn_univ) le_rfl
  exact (h.clm_apply continuousOn_const).congr fun z hz => hf.dt_eq hU hz.1 z.2

/-- The space derivative in a fixed direction is jointly continuous. -/
theorem continuousOn_fderiv (hf : C1On I f) (hU : UniqueDiffOn ℝ I) (v : X) :
    ContinuousOn (Function.uncurry fun t x => fderiv ℝ (f t) x v) (I ×ˢ univ) := by
  have h := ContDiffOn.continuousOn_fderivWithin hf (hU.prod uniqueDiffOn_univ) le_rfl
  refine (h.clm_apply (continuousOn_const (c := ((0 : ℝ), v)))).congr fun z hz => ?_
  change fderiv ℝ (f z.1) z.2 v = _
  rw [(hf.hasFDerivAt_inr hz.1 z.2).fderiv]
  rfl

/-- Derivative along a curve in space at a fixed time. -/
theorem hasDerivAt_comp (hf : C1On I f) {t : ℝ} (ht : t ∈ I) {c : ℝ → X} {v : X} {r : ℝ} (hc : HasDerivAt c v r) :
    HasDerivAt (fun s => f t (c s)) (fderiv ℝ (f t) (c r) v) r :=
  (hf.hasFDerivAt ht (c r)).comp_hasDerivAt r hc

end C1On

/-- The derivative along `x₁` of a continuously differentiable plane field. -/
theorem C1On.hasDerivAt_d1 {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x₁ x₂ : ℝ) :
    HasDerivAt (fun r => f t (r, x₂)) (d1 f t (x₁, x₂)) x₁ :=
  (hf.hasDerivAt_comp ht ((hasDerivAt_id x₁).prodMk (hasDerivAt_const x₁ x₂))).differentiableAt.hasDerivAt

/-- The derivative along `x₂` of a continuously differentiable plane field. -/
theorem C1On.hasDerivAt_d2 {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t : ℝ} (ht : t ∈ I) (x₁ x₂ : ℝ) :
    HasDerivAt (fun r => f t (x₁, r)) (d2 f t (x₁, x₂)) x₂ :=
  (hf.hasDerivAt_comp ht ((hasDerivAt_const x₂ x₁).prodMk (hasDerivAt_id x₂))).differentiableAt.hasDerivAt

/-! ### Periodic plane fields -/

theorem Periodic2.dt {L₁ L₂ : ℝ} {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : ∀ t ∈ I, Periodic2 L₁ L₂ (f t)) {t : ℝ} (ht : t ∈ I) :
    Periodic2 L₁ L₂ (dt I f t) :=
  ⟨fun x₁ x₂ => derivWithin_congr (fun s hs => (hf s hs).1 x₁ x₂) ((hf t ht).1 x₁ x₂),
    fun x₁ x₂ => derivWithin_congr (fun s hs => (hf s hs).2 x₁ x₂) ((hf t ht).2 x₁ x₂)⟩

theorem Periodic2.d1 {L₁ L₂ t : ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : Periodic2 L₁ L₂ (f t)) : Periodic2 L₁ L₂ (d1 f t) := by
  refine ⟨fun x₁ x₂ => ?_, fun x₁ x₂ => ?_⟩
  · have h := deriv_comp_add_const (fun r => f t (r, x₂)) L₁ x₁
    simp only [hf.1] at h
    exact h.symm
  · simp only [WeibelThreshold.d1, hf.2]

theorem Periodic2.d2 {L₁ L₂ t : ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : Periodic2 L₁ L₂ (f t)) : Periodic2 L₁ L₂ (d2 f t) := by
  refine ⟨fun x₁ x₂ => ?_, fun x₁ x₂ => ?_⟩
  · simp only [WeibelThreshold.d2, hf.1]
  · have h := deriv_comp_add_const (fun r => f t (x₁, r)) L₂ x₂
    simp only [hf.2] at h
    exact h.symm

/-- A continuous periodic plane field is bounded on a compact time interval. -/
theorem exists_bound_periodic2 {L₁ L₂ a b : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) (hp : ∀ t ∈ Icc a b, Periodic2 L₁ L₂ (f t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ M := by
  have hc : IsCompact (Icc a b ×ˢ (Icc 0 L₁ ×ˢ Icc 0 L₂)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hf.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  obtain ⟨y₁, hy₁, e₁⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun r => f t (r, x.2)) (fun r => (hp t ht).1 r x.2) h₁ x.1
  obtain ⟨y₂, hy₂, e₂⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun r => f t (y₁, r)) (fun r => (hp t ht).2 y₁ r) h₂ x.2
  have hx : f t x = f t (y₁, y₂) := e₁.trans e₂
  rw [hx]
  exact (hM (t, y₁, y₂) ⟨ht, Ico_subset_Icc_self hy₁, Ico_subset_Icc_self hy₂⟩).trans (le_max_left _ _)

end WeibelThreshold
