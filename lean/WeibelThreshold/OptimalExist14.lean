-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist14.lean - symmetries of the fields and of the density
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist13

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Reflections of the momentum -/

/-- The reflection of the component `j` as a linear isometry. -/
noncomputable def flipL (j : Fin (n + 1)) : Mom (n + 1) ≃ₗᵢ[ℝ] Mom (n + 1) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipL_apply (j : Fin (n + 1)) (w : Mom (n + 1)) : flipL j w = flipW j w := by
  ext i
  by_cases h : i = j
  · subst h
    simp [flipL, flipW]
  · simp [flipL, flipW, h]

/-- The integral over `(P, w)` does not change under a reflection. -/
theorem integral_flip_j {g : Measure ℝ} [SFinite g] (j : Fin (n + 1)) {f : ℝ × Mom (n + 1) → ℝ} (hf : Continuous f) :
    ∫ q, f (q.1, flipW j q.2) ∂g.prod volume = ∫ q, f q ∂g.prod volume := by
  have h1 : MeasurePreserving (fun q : ℝ × Mom (n + 1) => (q.1, flipL j q.2)) (g.prod volume) (g.prod volume) :=
    (MeasurePreserving.id g).prod (flipL j).measurePreserving
  conv_rhs => rw [← h1.map_eq]
  rw [integral_map h1.measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [flipL_apply]

theorem flipW_flipW (j : Fin (n + 1)) (w : Mom (n + 1)) : flipW j (flipW j w) = w := by
  ext i
  by_cases h : i = j
  · subst h
    simp [flipW]
  · simp [flipW, h]

theorem flipW_e0_zero (a : ℝ) : flipW 0 (a • e0 n) = -a • e0 n := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [flipW, e0]
  · simp [flipW, e0, Fin.succ_ne_zero]

theorem flipW_e0_succ (i : Fin n) (a : ℝ) : flipW i.succ (a • e0 n) = a • e0 n := by
  ext j
  by_cases h : j = i.succ
  · subst h
    simp [flipW, e0, Fin.succ_ne_zero]
  · simp [flipW, h]

/-- Parity of the velocities. -/
structure VelS (v vz : Mom (n + 1) → ℝ → ℝ) : Prop where
  odd_v : ∀ w p, v (flipW 0 w) p = -v w p
  even_vz : ∀ w p, vz (flipW 0 w) p = vz w p
  even_v : ∀ (i : Fin n) w p, v (flipW i.succ w) p = v w p
  even_vz' : ∀ (i : Fin n) w p, vz (flipW i.succ w) p = vz w p

/-! ### The reflected fields -/

/-- The values of the fields under the reflection `x → -x`. -/
def rv (f : FV) : FV := ![f 0, f 2, f 1, -f 3]

/-- The reflected fields. -/
def reF (F : ℝ → ℝ → FV) : ℝ → ℝ → FV := fun t x => rv (F t (-x))

theorem norm_rv_le (f : FV) : ‖rv f‖ ≤ ‖f‖ := by
  refine pi4_le (abs_apply_le f 0) (abs_apply_le f 2) (abs_apply_le f 1) ?_
  change |-f 3| ≤ _
  rw [abs_neg]
  exact abs_apply_le f 3

theorem rv_sub (f f' : FV) : rv f - rv f' = rv (f - f') := by
  ext i
  fin_cases i <;> simp [rv]
  ring

theorem rv_smul (a : ℝ) (f : FV) : a • rv f = rv (a • f) := by
  ext i
  fin_cases i <;> simp [rv]

theorem continuous_rv : Continuous rv := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [continuous_apply 0, continuous_apply 2, continuous_apply 1, (continuous_apply 3).neg]

theorem Cls.reflect {κ₀ μ K₂ T : ℝ} {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) : Cls κ₀ μ K₂ T (reF F) where
  cont := continuous_rv.comp (hF.cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, -q.2)))
  stop t x := by unfold reF; rw [hF.stop t (-x)]
  le t x := (norm_rv_le _).trans (hF.le t (-x))
  lip t x h := by
    unfold reF
    rw [rv_sub, show -(x + h) = -x + -h by ring]
    exact (norm_rv_le _).trans ((hF.lip t (-x) (-h)).trans (by rw [abs_neg]))
  qq t x h k := by
    unfold reF
    have h1 := hF.qq t (-x) (-h) (-k)
    rw [abs_neg, abs_neg] at h1
    rw [rv_sub, rv_sub, rv_smul, rv_smul, rv_sub, show -(x + h) = -x + -h by ring, show -(x + k) = -x + -k by ring]
    refine (norm_rv_le _).trans (le_trans (le_of_eq ?_) h1)
    rw [neg_smul, neg_smul, ← norm_neg]
    congr 1
    abel

theorem Cls.shift {κ₀ μ K₂ T : ℝ} {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (L : ℝ) : Cls κ₀ μ K₂ T (shF L F) where
  cont := hF.cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.2 + L))
  stop t x := by unfold shF; rw [hF.stop t (x + L)]
  le t x := hF.le t (x + L)
  lip t x h := by
    unfold shF
    rw [show x + h + L = x + L + h by ring]
    exact hF.lip t (x + L) h
  qq t x h k := by
    unfold shF
    rw [show x + h + L = x + L + h by ring, show x + k + L = x + L + k by ring]
    exact hF.qq t (x + L) h k

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) (hs : VelS v vz) {F : ℝ → ℝ → FV} (hF : Adm κ F)
  {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ)
include hc hs hF

/-- The density is even in the transverse momenta. -/
theorem Cfg.dens_transverse (i : Fin n) (heven : ∀ P x w, ρ P (x, flipW i.succ w) = ρ P (x, w)) (P t x : ℝ) (w : Mom (n + 1)) :
    dens v vz F ρ P t (x, flipW i.succ w) = dens v vz F ρ P t (x, w) := by
  let R : PS n →L[ℝ] PS n := (ContinuousLinearMap.id ℝ ℝ).prodMap (flipL i.succ).toContinuousLinearEquiv.toContinuousLinearMap
  have hRa : ∀ z : PS n, R z = (z.1, flipL i.succ z.2) := fun z => rfl
  have h1 := traj_conj (hc.good hF P) (hc.good hF P) R 0 (fun s z => by
    rw [add_zero, hRa, hRa]
    simp only [pField, rhs, flipW_e0_succ, flipL_apply, gam, hs.even_v, hs.even_vz']) t 0 (x, w)
  simp only [add_zero, hRa, flipL_apply] at h1
  unfold dens bk
  rw [h1, heven]

/-- The density under the reflection `(x, w₀) → (-x, -w₀)`. -/
theorem Cfg.dens_reflect (hF' : Adm κ (reF F)) (heven : ∀ P x w, ρ P (-x, flipW 0 w) = ρ P (x, w)) (P t x : ℝ) (w : Mom (n + 1)) :
    dens v vz (reF F) ρ P t (-x, flipW 0 w) = dens v vz F ρ P t (x, w) := by
  let R : PS n →L[ℝ] PS n := (-ContinuousLinearMap.id ℝ ℝ).prodMap (flipL 0).toContinuousLinearEquiv.toContinuousLinearMap
  have hRa : ∀ z : PS n, R z = (-z.1, flipL 0 z.2) := fun z => rfl
  have h1 := traj_conj (hc.good hF P) (hc.good hF' P) R 0 (fun s z => by
    rw [add_zero, hRa, hRa]
    have e1 : reF F s (-z.1) = rv (F s z.1) := by simp [reF]
    have e2 : gam vz P (rv (F s z.1)) (flipW 0 z.2) = -gam vz P (F s z.1) z.2 := by
      simp only [gam, rv, hs.even_vz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    simp only [pField, rhs, flipW_e0_zero, flipL_apply, e1, e2, hs.odd_v]
    simp [rv]) t 0 (x, w)
  simp only [add_zero, hRa, flipL_apply] at h1
  unfold dens bk
  rw [h1, heven]

include hρ

/-- Moments under the reflection. The sign `ς` is the parity of `φ`. -/
theorem Cfg.mom_reflect [SFinite g] (hF' : Adm κ (reF F)) (heven : ∀ P x w, ρ P (-x, flipW 0 w) = ρ P (x, w)) {φ : Mom (n + 1) → ℝ → ℝ} (hφ : Obs C φ) {ς : ℝ}
    (hφs : ∀ w p, φ (flipW 0 w) p = ς * φ w p) (t x : ℝ) : mom v vz g (reF F) ρ φ t (-x) = ς * mom v vz g F ρ φ t x := by
  have h0 := integral_flip_j (g := g) 0 (f := fun q => psi v vz (reF F) ρ φ t (-x) q)
    ((hc.continuous_psi hF' hρ hφ).comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, -x, q)))
  unfold mom
  rw [← h0, ← integral_const_mul]
  congr 1
  funext ⟨P, w⟩
  have h1 := hc.dens_reflect hs hF hF' heven P t x w
  unfold dens at h1
  simp only [psi, h1, hφs]
  have e1 : reF F t (-x) 0 = F t x 0 := by simp [reF, rv]
  rw [e1]
  ring

theorem Cfg.src_reflect [SFinite g] (hF' : Adm κ (reF F)) (heven : ∀ P x w, ρ P (-x, flipW 0 w) = ρ P (x, w)) (c₀ t x : ℝ) :
    src v vz g c₀ (reF F) ρ t (-x) = rv (src v vz g c₀ F ρ t x) := by
  have h1 := hc.mom_reflect hs hF hρ hF' heven hc.vel.obs_vz (ς := 1) (fun w p => by rw [hs.even_vz, one_mul]) t x
  have h2 := hc.mom_reflect hs hF hρ hF' heven hc.vel.obs_v (ς := -1) (fun w p => by rw [hs.odd_v]; ring) t x
  unfold src
  rw [h1, h2]
  ext i
  fin_cases i <;> simp [rv, reF, add_comm]

end

section
variable {C T θ β κ₀ μ K₂ η K₀ c₀ : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} [SFinite g]
  (hc : Cfg C T θ (κ₀ * Real.exp (μ * T)) β G v vz g) (ht : Tun C T θ β G g n c₀ κ₀ μ K₂ η K₀)
  {ρ : ℝ → PS n → ℝ} {f₀ : ℝ → Mom (n + 1) → ℝ} {ez ex : ℝ → ℝ} (hn : Near η β G v vz g ρ f₀) {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F)
  (hfix : fmap v vz g c₀ T ez ex ρ F = F)
include hc ht hn hF hfix

omit [SFinite g] in
/-- The fields are periodic. -/
theorem Tun.periodic {L : ℝ} (h1 : ∀ x, ez (x + L) = ez x) (h2 : ∀ x, ex (x + L) = ex x) (h3 : shR L ρ = ρ) : shF L F = F := by
  refine ht.unique hc hn (hF.shift L) hF ?_ hfix
  funext t x
  change _ = F t (x + L)
  conv_rhs => rw [← hfix]
  funext j
  have h4 : ∀ s y, src v vz g c₀ (shF L F) ρ s y = src v vz g c₀ F ρ s (y + L) := fun s y => by
    have := hc.src_shift (c₀ := c₀) (ht.adm hc hF) (ρ := ρ) L s y
    rwa [h3] at this
  have h5 : ini ez ex (cl T t) (x + L) j = ini ez ex (cl T t) x j := by
    fin_cases j
    · rfl
    · have := h1 (x + cl T t)
      rw [show x + cl T t + L = x + L + cl T t by ring] at this
      exact this
    · have := h1 (x - cl T t)
      rw [show x - cl T t + L = x + L - cl T t by ring] at this
      exact this
    · exact h2 x
  simp only [fmap, h4, h5]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show x + sig j * (cl T t - s) + L = x + L + sig j * (cl T t - s) by ring]

/-- The potential is even and the longitudinal field is odd. -/
theorem Tun.reflect (hs : VelS v vz) (h1 : ∀ x, ez (-x) = ez x) (h2 : ∀ x, ex (-x) = -ex x) (h3 : ∀ P x w, ρ P (-x, flipW 0 w) = ρ P (x, w)) : reF F = F := by
  refine ht.unique hc hn hF.reflect hF ?_ hfix
  have hA := ht.adm hc hF
  have hA' := ht.adm hc hF.reflect
  have h4 : ∀ s y, src v vz g c₀ (reF F) ρ s y = rv (src v vz g c₀ F ρ s (-y)) := fun s y => by
    have := hc.src_reflect hs hA hn.dat hA' h3 c₀ s (-y)
    rwa [neg_neg] at this
  funext t x
  change _ = rv (F t (-x))
  conv_rhs => rw [← hfix]
  funext j
  fin_cases j
  · change 0 + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ (reF F) ρ (cl T s) (x + 0 * (cl T t - s)) 0
      = 0 + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ F ρ (cl T s) (-x + 0 * (cl T t - s)) 0
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h4, zero_mul, add_zero]
    rfl
  · have h5 := h1 (x + cl T t)
    rw [show -(x + cl T t) = -x - cl T t by ring] at h5
    change ez (x + cl T t) + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ (reF F) ρ (cl T s) (x + 1 * (cl T t - s)) 1
      = ez (-x - cl T t) + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ F ρ (cl T s) (-x + -1 * (cl T t - s)) 2
    rw [h5]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h4]
    rw [show -(x + 1 * (cl T t - s)) = -x + -1 * (cl T t - s) by ring]
    rfl
  · have h5 := h1 (x - cl T t)
    rw [show -(x - cl T t) = -x + cl T t by ring] at h5
    change ez (x - cl T t) + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ (reF F) ρ (cl T s) (x + -1 * (cl T t - s)) 2
      = ez (-x + cl T t) + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ F ρ (cl T s) (-x + 1 * (cl T t - s)) 1
    rw [h5]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h4]
    rw [show -(x + -1 * (cl T t - s)) = -x + 1 * (cl T t - s) by ring]
    rfl
  · change ex x + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ (reF F) ρ (cl T s) (x + 0 * (cl T t - s)) 3
      = -(ex (-x) + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ F ρ (cl T s) (-x + 0 * (cl T t - s)) 3)
    rw [h2, neg_add, neg_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h4, zero_mul, add_zero]
    rfl

end

end WeibelThreshold.OptExist
