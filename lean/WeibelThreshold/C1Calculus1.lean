-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
C1Calculus1.lean - continuously differentiable functions of time and space on a time interval: partial derivatives, periods, bounds
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.VlasovMaxwell

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace WeibelThreshold.OneDim

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℝ} {f : ℝ → X → ℝ}

/-! ### The derivative on the slab `I × X` -/

theorem uniqueDiffOn_time (hI : I.OrdConnected) (hn : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
  refine uniqueDiffOn_convex hI.convex ⟨(a + b) / 2, ?_⟩
  exact interior_maximal (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo ⟨by linarith, by linarith⟩

theorem uniqueDiffOn_slab (hI : I.OrdConnected) (hn : I.Nontrivial) : UniqueDiffOn ℝ (I ×ˢ (univ : Set X)) :=
  (uniqueDiffOn_time hI hn).prod uniqueDiffOn_univ

/-- The derivative of `(t, x) ↦ f t x` on `I × X`. -/
noncomputable def slabD (I : Set ℝ) (f : ℝ → X → ℝ) (z : ℝ × X) : ℝ × X →L[ℝ] ℝ :=
  fderivWithin ℝ (Function.uncurry f) (I ×ˢ univ) z

theorem hasFDerivWithinAt_slab (h : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivWithinAt (Function.uncurry f) (slabD I f (t, x)) (I ×ˢ univ) (t, x) :=
  (ContDiffOn.differentiableOn h one_ne_zero (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt

theorem continuousOn_slabD (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) : ContinuousOn (slabD I f) (I ×ˢ univ) :=
  ContDiffOn.continuousOn_fderivWithin h (uniqueDiffOn_slab hI hn) le_rfl

theorem continuousOn_slabD_apply (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) (v : ℝ × X) :
    ContinuousOn (fun z => slabD I f z v) (I ×ˢ univ) :=
  (continuousOn_slabD h hI hn).clm_apply continuousOn_const

/-! ### Time derivative -/

theorem hasDerivWithinAt_slabD (h : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasDerivWithinAt (fun s => f s x) (slabD I f (t, x) (1, 0)) I t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : X)) I t := (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
  have h2 : MapsTo (fun s : ℝ => (s, x)) I (I ×ˢ univ) := fun s hs => ⟨hs, mem_univ _⟩
  exact (hasFDerivWithinAt_slab h ht x).comp_hasDerivWithinAt t h1 h2

theorem dt_eq_slabD (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) (x : X) :
    dt I f t x = slabD I f (t, x) (1, 0) :=
  (hasDerivWithinAt_slabD h ht x).derivWithin (uniqueDiffOn_time hI hn t ht)

theorem continuousOn_dt (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) : ContinuousOn (Function.uncurry (dt I f)) (I ×ˢ univ) :=
  (continuousOn_slabD_apply h hI hn (1, 0)).congr fun z hz => dt_eq_slabD h hI hn hz.1 z.2

theorem hasDerivAt_dt (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) {a b : ℝ} (hab : Icc a b ⊆ I) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    HasDerivAt (fun s => f s x) (dt I f t x) t := by
  have htI : t ∈ I := hab (Ioo_subset_Icc_self ht)
  rw [dt_eq_slabD h hI hn htI]
  exact (hasDerivWithinAt_slabD h htI x).hasDerivAt (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hab)

/-! ### Space derivatives -/

theorem hasFDerivAt_space (h : C1On I f) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasFDerivAt (f t) ((slabD I f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
  have h1 : HasFDerivAt (fun y : X => (t, y)) (ContinuousLinearMap.inr ℝ ℝ X) x := hasFDerivAt_prodMk_right t x
  have h2 : MapsTo (fun y : X => (t, y)) univ (I ×ˢ univ) := fun y _ => ⟨ht, mem_univ _⟩
  exact hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_slab h ht x).comp x h1.hasFDerivWithinAt h2)

theorem continuous_at_time (h : C1On I f) {t : ℝ} (ht : t ∈ I) : Continuous (f t) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_space h ht x).continuousAt

theorem continuousOn_uncurry (h : C1On I f) : ContinuousOn (Function.uncurry f) (I ×ˢ univ) := ContDiffOn.continuousOn h

theorem hasDerivAt_dx {f : ℝ → ℝ → ℝ} (h : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ) : HasDerivAt (f t) (dx f t x) x :=
  (hasFDerivAt_space h ht x).differentiableAt.hasDerivAt

theorem dx_eq_slabD {f : ℝ → ℝ → ℝ} (h : C1On I f) {t : ℝ} (ht : t ∈ I) (x : ℝ) : dx f t x = slabD I f (t, x) (0, 1) := by
  have h1 := (hasFDerivAt_space h ht x).hasDerivAt.deriv
  simpa [dx] using h1

theorem continuousOn_dx {f : ℝ → ℝ → ℝ} (h : C1On I f) (hI : I.OrdConnected) (hn : I.Nontrivial) :
    ContinuousOn (Function.uncurry (dx f)) (I ×ˢ univ) :=
  (continuousOn_slabD_apply h hI hn (0, 1)).congr fun z hz => dx_eq_slabD h hz.1 z.2

/-! ### Functions of position and momentum -/

variable {d : ℕ} {u : ℝ → ℝ × Mom d → ℝ}

theorem hasDerivAt_pos (h : C1On I u) {t : ℝ} (ht : t ∈ I) (x : ℝ) (w : Mom d) :
    HasDerivAt (fun r => u t (r, w)) (slabD I u (t, (x, w)) (0, (1, 0))) x := by
  have h1 : HasDerivAt (fun r : ℝ => (r, w)) ((1 : ℝ), (0 : Mom d)) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x w)
  exact (hasFDerivAt_space h ht (x, w)).comp_hasDerivAt x h1

theorem hasLineDerivAt_mom (h : C1On I u) {t : ℝ} (ht : t ∈ I) (x : ℝ) (w v : Mom d) :
    HasLineDerivAt ℝ (fun w' => u t (x, w')) (slabD I u (t, (x, w)) (0, (0, v))) w v := by
  have h1 : HasFDerivAt (fun w' : Mom d => (x, w')) (ContinuousLinearMap.inr ℝ ℝ (Mom d)) w := hasFDerivAt_prodMk_right x w
  exact ((hasFDerivAt_space h ht (x, w)).comp w h1).hasLineDerivAt v

theorem hasDerivAt_pos' (h : C1On I u) {t : ℝ} (ht : t ∈ I) (x : ℝ) (w : Mom d) :
    HasDerivAt (fun r => u t (r, w)) (deriv (fun r => u t (r, w)) x) x :=
  (hasDerivAt_pos h ht x w).differentiableAt.hasDerivAt

theorem hasLineDerivAt_dw (h : C1On I u) {t : ℝ} (ht : t ∈ I) (i : Fin d) (x : ℝ) (w : Mom d) :
    HasLineDerivAt ℝ (fun w' => u t (x, w')) (dw i (fun w' => u t (x, w')) w) w (EuclideanSpace.single i 1) :=
  (hasLineDerivAt_mom h ht x w _).lineDifferentiableAt.hasLineDerivAt

theorem continuousOn_pos (h : C1On I u) (hI : I.OrdConnected) (hn : I.Nontrivial) :
    ContinuousOn (fun z : ℝ × ℝ × Mom d => deriv (fun r => u z.1 (r, z.2.2)) z.2.1) (I ×ˢ univ) :=
  (continuousOn_slabD_apply h hI hn (0, (1, 0))).congr fun z hz => (hasDerivAt_pos h hz.1 z.2.1 z.2.2).deriv

theorem continuousOn_dw (h : C1On I u) (hI : I.OrdConnected) (hn : I.Nontrivial) (i : Fin d) :
    ContinuousOn (fun z : ℝ × ℝ × Mom d => dw i (fun w' => u z.1 (z.2.1, w')) z.2.2) (I ×ˢ univ) :=
  (continuousOn_slabD_apply h hI hn (0, (0, EuclideanSpace.single i 1))).congr fun z hz =>
    (hasLineDerivAt_mom h hz.1 z.2.1 z.2.2 _).lineDeriv

/-! ### Periods and bounds -/

theorem periodic_dt {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : ∀ t ∈ I, Function.Periodic (f t) L) : ∀ t ∈ I, Function.Periodic (dt I f t) L := fun t ht x =>
  derivWithin_congr (fun s hs => hf s hs x) (hf t ht x)

theorem periodic_dx {f : ℝ → ℝ → ℝ} {L : ℝ} (hf : ∀ t ∈ I, Function.Periodic (f t) L) : ∀ t ∈ I, Function.Periodic (dx f t) L := fun t ht x => by
  have h1 : (fun y => f t (y + L)) = f t := funext (hf t ht)
  have h2 := deriv_comp_add_const (f t) L x
  rw [h1] at h2
  exact h2.symm

/-- A continuous function with a period in space is bounded on a compact time interval. -/
theorem exists_bound {f : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hc : ContinuousOn (Function.uncurry f) (I ×ˢ univ))
    (hf : ∀ t ∈ I, Function.Periodic (f t) L) {a b : ℝ} (hab : Icc a b ⊆ I) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := L))).exists_bound_of_continuousOn (hc.mono (prod_mono hab (subset_univ _)))
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := (hf t (hab ht)).exists_mem_Ico₀ hL x
  rw [hxy]
  exact (hM (t, y) ⟨ht, Ico_subset_Icc_self hy⟩).trans (le_max_left _ _)

end WeibelThreshold.OneDim
