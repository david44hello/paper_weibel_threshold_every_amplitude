-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist13.lean - conservation of mass at fixed canonical momentum
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist12

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The weight at a fixed canonical momentum is integrable over the box and the momenta. -/
theorem integrable_wt_slice {β θ : ℝ} {G : ℝ → ℝ} (hβ : 0 < β) {L : ℝ} (hL : 0 < L) {P : ℝ} (hG : 0 ≤ G P) :
    Integrable (fun z : PS n => wt β θ G (P, z.2)) ((boxMeasure L).prod volume) := by
  have := boxMeasure_isProbability hL
  have h1 : Integrable (fun w : Mom (n + 1) => wt β θ G (P, w)) := by
    have hc : Continuous fun w : Mom (n + 1) => G P * Real.exp (θ * (2 + |P|)) ^ 6 * ((1 + ‖w‖) * Real.exp (-β * ‖w‖)) := by fun_prop
    refine (((integrable_exp_neg_norm (volume : Measure (Mom (n + 1))) (half_pos hβ)).const_mul (1 + 2 / β)).const_mul (G P * Real.exp (θ * (2 + |P|)) ^ 6)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    have h2 : ‖w‖ ≤ 2 / β * Real.exp (β / 2 * ‖w‖) := by
      have h3 := Real.add_one_le_exp (β / 2 * ‖w‖)
      calc ‖w‖ = 2 / β * (β / 2 * ‖w‖) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have h4 : 1 ≤ Real.exp (β / 2 * ‖w‖) := Real.one_le_exp (by positivity)
    have h5 : (1 + ‖w‖) * Real.exp (-β * ‖w‖) ≤ (1 + 2 / β) * Real.exp (-(β / 2) * ‖w‖) := by
      calc (1 + ‖w‖) * Real.exp (-β * ‖w‖) ≤ ((1 + 2 / β) * Real.exp (β / 2 * ‖w‖)) * Real.exp (-β * ‖w‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            linarith
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    unfold wt
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  exact h1.comp_snd (boxMeasure L)

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz vp : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) (hd : VelD C v vz vp) {F : ℝ → ℝ → FV} (hF : Adm κ F)
  {k : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ)
include hc hF hρ

theorem Cfg.dens_le_wt {s : ℝ} (hs : s ∈ Icc 0 T) (P : ℝ) (z : PS n) : ‖dens v vz F ρ P s z‖ ≤ C / θ * wt β θ G (P, z.2) := by
  have h1 := hc.vel.psi_le hc.par hF hc.vel.obs_one.le hc.β0 hc.β1 hρ hs.1 hs.2 z.1 (P, z.2)
  have h2 : psi v vz F ρ (fun _ _ => 1) s z.1 (P, z.2) = dens v vz F ρ P s z := one_mul _
  rwa [h2] at h1

theorem Cfg.continuous_dens_slice (P s : ℝ) : Continuous fun z : PS n => dens v vz F ρ P s z := by
  have h1 := hc.continuous_dens hF hρ
  have h2 : Continuous fun z : PS n => ((P, s, z) : ℝ × ℝ × PS n) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact h1.comp h2

/-- The mass in the box is continuous in time. -/
theorem Cfg.continuousOn_mass (hβ : 0 < β) {L : ℝ} (hL : 0 < L) (P : ℝ) :
    ContinuousOn (fun s => ∫ z : PS n, dens v vz F ρ P s z ∂(boxMeasure L).prod volume) (Icc 0 T) := by
  have h1 : ∀ s ∈ Icc 0 T, ∀ᵐ z : PS n ∂(boxMeasure L).prod volume, ‖dens v vz F ρ P s z‖ ≤ C / θ * wt β θ G (P, z.2) := fun s hs =>
    Eventually.of_forall fun z => hc.dens_le_wt hF hρ hs P z
  have h2 : Integrable (fun z : PS n => C / θ * wt β θ G (P, z.2)) ((boxMeasure L).prod volume) := (integrable_wt_slice hβ hL (hρ.G_nonneg P)).const_mul _
  have h3 : ∀ z : PS n, Continuous fun s => dens v vz F ρ P s z := fun z =>
    (hc.continuous_dens hF hρ).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const) : Continuous fun s : ℝ => ((P, s, z) : ℝ × ℝ × PS n))
  exact continuousOn_of_dominated (F := fun s z => dens v vz F ρ P s z) (fun s _ => (hc.continuous_dens_slice hF hρ P s).aestronglyMeasurable) h1 h2
    (Eventually.of_forall fun z => (h3 z).continuousOn)

include hk hQ

theorem Cfg.continuous_ddens (P s : ℝ) (u : PS n) : Continuous fun z : PS n => ddens v vz F ρ P s z u := by
  have h2 := (hc.contDiff_dens hF hk hQ hρ P).continuous_fderiv (by norm_num)
  have h3 : ∀ z : PS n, ddens v vz F ρ P s z u = fderiv ℝ (Function.uncurry (dens v vz F ρ P)) (s, z) (0, u) := fun z => by
    have h4 : HasFDerivAt (Function.uncurry (dens v vz F ρ P)) (fderiv ℝ (Function.uncurry (dens v vz F ρ P)) (s, z)) (s, z) :=
      ((hc.contDiff_dens hF hk hQ hρ P).differentiable (by norm_num) _).hasFDerivAt
    have h5 : HasFDerivAt (fun z : PS n => (s, z)) (ContinuousLinearMap.inr ℝ ℝ (PS n)) z := hasFDerivAt_prodMk_right s z
    have h6 := (hc.hasFDerivAt_dens hF hk hQ hρ P s z).unique (h4.comp z h5)
    rw [h6]
    simp
  simp only [h3]
  exact (h2.comp (by fun_prop : Continuous fun z : PS n => (s, z))).clm_apply continuous_const

include hd

/-- The time derivative of the mass, under the integral. -/
theorem Cfg.hasDerivAt_mass (hβ : 0 < β) {L : ℝ} (hL : 0 < L) (P : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    Integrable (fun z : PS n => termT v vz F ρ P s z) ((boxMeasure L).prod volume) ∧
    HasDerivAt (fun s => ∫ z : PS n, dens v vz F ρ P s z ∂(boxMeasure L).prod volume) (∫ z : PS n, termT v vz F ρ P s z ∂(boxMeasure L).prod volume) s := by
  have := boxMeasure_isProbability hL
  have hw := integrable_wt_slice (n := n) (θ := θ) hβ hL (hρ.G_nonneg P)
  have hci := hc.continuous_dens_slice hF hρ P
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (boxMeasure L).prod (volume : Measure (Mom (n + 1)))) (F := fun s z => dens v vz F ρ P s z)
    (F' := fun s z => termT v vz F ρ P s z) (bound := fun z => 2 * C * Real.exp (C * T) / θ * wt β θ G (P, z.2)) (Ioo_mem_nhds hs.1 hs.2)
    (Eventually.of_forall fun s => (hci s).aestronglyMeasurable)
    ((hw.const_mul (C / θ)).mono' (hci s).aestronglyMeasurable (Eventually.of_forall (hc.dens_le_wt hF hρ (Ioo_subset_Icc_self hs) P)))
    (aesm_of_deriv (f := fun s z => dens v vz F ρ P s z) ((hc.continuous_dens hF hρ).comp (by fun_prop : Continuous fun p : ℝ × PS n => (P, p.1, p.2)))
      (fun z => hc.hasDerivAt_dens hF hk hQ hρ P s z))
    (Eventually.of_forall fun z s hs => hc.termT_le hd hF hk hQ hρ (Ioo_subset_Icc_self hs) P z) (hw.const_mul _)
    (Eventually.of_forall fun z s _ => hc.hasDerivAt_dens hF hk hQ hρ P s z)

theorem Cfg.continuous_termX (P s : ℝ) : Continuous fun z : PS n => termX v vz vp F ρ P s z := by
  have hF0 : ∀ i, Continuous fun z : PS n => F s z.1 i := fun i => (continuous_apply i).comp (hF.cont.comp (by fun_prop : Continuous fun z : PS n => (s, z.1)))
  have c1 : Continuous fun z : PS n => vp z.2 (P - F s z.1 0) := hd.cont.comp (continuous_snd.prodMk (continuous_const.sub (hF0 0)))
  have c2 : Continuous fun z : PS n => v z.2 (P - F s z.1 0) := hc.vel.tame_v.continuous.comp (continuous_snd.prodMk (continuous_const.sub (hF0 0)))
  exact ((c1.mul (((hF0 1).sub (hF0 2)).div_const 2)).neg.mul (hc.continuous_dens_slice hF hρ P s)).add (c2.mul (hc.continuous_ddens hF hk hQ hρ P s (1, 0)))

/-- The flux in the position has no contribution, by periodicity. -/
theorem Cfg.integral_termX {L : ℝ} (hL : 0 < L) {s : ℝ} (hA : ∀ x, HasDerivAt (fun y => F s y 0) ((F s x 1 - F s x 2) / 2) x)
    (hper : shF L F = F) (hperρ : shR L ρ = ρ) (P : ℝ) (hi : Integrable (fun z : PS n => termX v vz vp F ρ P s z) ((boxMeasure L).prod volume)) :
    ∫ z : PS n, termX v vz vp F ρ P s z ∂(boxMeasure L).prod volume = 0 := by
  have := boxMeasure_isProbability hL
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  have h5 : v w (P - F s L 0) * dens v vz F ρ P s (L, w) = v w (P - F s 0 0) * dens v vz F ρ P s (0, w) := by
    have e1 : F s L = F s 0 := by
      have := congrFun (congrFun hper s) 0
      simpa [shF] using this
    have e2 : dens v vz F ρ P s (L, w) = dens v vz F ρ P s (0, w) := by
      have h6 := hc.bk_shift hF L P s (0, w)
      rw [hper] at h6
      have h7 := congrFun (congrFun hperρ P) (bk v vz F P s (0, w))
      simp only [shR, h6] at h7
      have h8 : ((0, w) : PS n) + (L, 0) = (L, w) := by simp
      rwa [h8] at h7
    rw [e1, e2]
  exact integral_box_deriv_eq_zero hL (g := fun x => v w (P - F s x 0) * dens v vz F ρ P s (x, w)) (g' := fun x => termX v vz vp F ρ P s (x, w))
    (fun x => hc.hasDerivAt_flux_x hd hF hk hQ hρ P s x w (hA x))
    ((hc.continuous_termX hd hF hk hQ hρ P s).comp (by fun_prop : Continuous fun x : ℝ => ((x, w) : PS n))) h5

/-- The mass does not change in time. -/
theorem Cfg.mass_deriv_zero (hβ : 0 < β) {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : s ∈ Ioo 0 T) (hA : ∀ x, HasDerivAt (fun y => F s y 0) ((F s x 1 - F s x 2) / 2) x)
    (hper : shF L F = F) (hperρ : shR L ρ = ρ) (P : ℝ) : HasDerivAt (fun s => ∫ z : PS n, dens v vz F ρ P s z ∂(boxMeasure L).prod volume) 0 s := by
  have := boxMeasure_isProbability hL
  have hs' := Ioo_subset_Icc_self hs
  have hw := integrable_wt_slice (n := n) (θ := θ) hβ hL (hρ.G_nonneg P)
  obtain ⟨i1, h1⟩ := hc.hasDerivAt_mass hd hF hk hQ hρ hβ hL P hs
  have i2 : Integrable (fun z : PS n => termX v vz vp F ρ P s z) ((boxMeasure L).prod volume) :=
    (hw.const_mul (2 * C * Real.exp (C * T) / θ)).mono' (hc.continuous_termX hd hF hk hQ hρ P s).aestronglyMeasurable
      (Eventually.of_forall fun z => hc.termX_le hd hF hk hQ hρ hs' P z)
  have i3 : Integrable (fun z : PS n => termW v vz vp F ρ P s z) ((boxMeasure L).prod volume) :=
    (i1.add i2).neg.congr (Eventually.of_forall fun z => (hc.termW_eq hF hk hQ hρ P s z).symm)
  have i4 : Integrable (fun z : PS n => gam vz P (F s z.1) z.2 * dens v vz F ρ P s z) ((boxMeasure L).prod volume) :=
    (hw.const_mul (2 * C / θ)).mono' ((((hc.continuous_gam hF s).comp (by fun_prop : Continuous fun z : PS n => (P, z))).mul
      (hc.continuous_dens_slice hF hρ P s)).aestronglyMeasurable) (Eventually.of_forall fun z => hc.gam_dens_le hF hρ hs' P z)
  have j3 : ∫ z : PS n, termW v vz vp F ρ P s z ∂(boxMeasure L).prod volume = 0 := by
    rw [integral_prod _ i3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [i3.prod_right_ae, i4.prod_right_ae] with x h1 h2
    exact integral_line_zero (fun w => hc.hasLineDerivAt_flux_w hd hF hk hQ hρ P s x w) h2 h1
  have j2 := hc.integral_termX hd hF hk hQ hρ hL hA hper hperρ P i2
  have h4 : ∀ z : PS n, termT v vz F ρ P s z = -(termX v vz vp F ρ P s z + termW v vz vp F ρ P s z) := fun z => by
    rw [hc.termW_eq hF hk hQ hρ]; ring
  have j1 : ∫ z : PS n, termT v vz F ρ P s z ∂(boxMeasure L).prod volume = 0 := by
    rw [integral_congr_ae (Eventually.of_forall h4), integral_neg, integral_add i2 i3, j2, j3, add_zero, neg_zero]
  rwa [j1] at h1

/-- **The mass in the box is conserved at every canonical momentum.** -/
theorem Cfg.mass_eq (hβ : 0 < β) {L : ℝ} (hL : 0 < L) (hA : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => F t y 0) ((F t x 1 - F t x 2) / 2) x)
    (hper : shF L F = F) (hperρ : shR L ρ = ρ) (P : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z : PS n, dens v vz F ρ P t z ∂(boxMeasure L).prod volume = ∫ z : PS n, dens v vz F ρ P 0 z ∂(boxMeasure L).prod volume := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
  · obtain ⟨s, hs, hs2⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h ((hc.continuousOn_mass hF hρ hβ hL P).mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hc.mass_deriv_zero hd hF hk hQ hρ hβ hL ⟨hs.1, hs.2.trans_le ht.2⟩ (hA s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩) hper hperρ P)
    have h9 : t - 0 ≠ 0 := by simpa using h.ne'
    rw [eq_div_iff h9, zero_mul] at hs2
    linarith

end

end WeibelThreshold.OptExist
