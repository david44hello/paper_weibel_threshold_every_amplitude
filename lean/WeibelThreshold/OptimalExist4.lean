-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist4.lean - the density along the characteristics: pointwise estimates at fixed momenta
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist3

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The point at time `0` of the characteristic through `z` at time `t`. -/
noncomputable def bk (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (P t : ℝ) (z : PS n) : PS n := traj (pField v vz F P) t z 0

/-- Initial densities with exponential decay in the momentum, together with their derivatives in `(x, w)`. -/
structure Dat (β : ℝ) (G : ℝ → ℝ) (ρ : ℝ → PS n → ℝ) : Prop where
  cont : Continuous (Function.uncurry ρ)
  smooth : ∀ P, ContDiff ℝ 2 (ρ P)
  le0 : ∀ P z, |ρ P z| ≤ G P * Real.exp (-β * ‖z.2‖)
  le1 : ∀ P z, ‖fderiv ℝ (ρ P) z‖ ≤ G P * Real.exp (-β * ‖z.2‖)
  le2 : ∀ P z, ‖fderiv ℝ (fderiv ℝ (ρ P)) z‖ ≤ G P * Real.exp (-β * ‖z.2‖)

section Tube
variable {β : ℝ} {G : ℝ → ℝ} {ρ : ℝ → PS n → ℝ} (h : Dat β G ρ) (hβ : 0 ≤ β)
include h

theorem Dat.G_nonneg (P : ℝ) : 0 ≤ G P := by
  have h1 := (abs_nonneg _).trans (h.le0 P 0)
  exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)

include hβ

/-- The bound of the density in a tube around the momentum `w`. -/
theorem Dat.tube_le (P : ℝ) {w : Mom (n + 1)} {R : ℝ} {z : PS n} (hz : ‖z.2 - w‖ ≤ R) :
    G P * Real.exp (-β * ‖z.2‖) ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (β * R) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.G_nonneg P)
  have h1 : ‖w‖ ≤ ‖z.2‖ + R := by
    have := norm_le_norm_add_norm_sub' w z.2
    rw [norm_sub_rev] at this
    linarith
  nlinarith

theorem Dat.tube_segment {w : Mom (n + 1)} {R : ℝ} {z z' : PS n} (hz : ‖z.2 - w‖ ≤ R) (hz' : ‖z'.2 - w‖ ≤ R) : ∀ y ∈ segment ℝ z z', ‖y.2 - w‖ ≤ R := by
  intro y hy
  have h1 : Convex ℝ {y : PS n | ‖y.2 - w‖ ≤ R} := by
    have h2 : {y : PS n | ‖y.2 - w‖ ≤ R} = (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))) ⁻¹' Metric.closedBall w R := by
      ext y; simp [dist_eq_norm]
    rw [h2]
    exact (convex_closedBall w R).linear_preimage (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))).toLinearMap
  exact h1.segment_subset hz hz' hy

theorem Dat.tube_sub_le (P : ℝ) {w : Mom (n + 1)} {R : ℝ} {z z' : PS n} (hz : ‖z.2 - w‖ ≤ R) (hz' : ‖z'.2 - w‖ ≤ R) :
    |ρ P z' - ρ P z| ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (β * R) * ‖z' - z‖ :=
  (convex_segment z z').norm_image_sub_le_of_norm_fderiv_le (fun y _ => (h.smooth P).differentiable (by norm_num) y)
    (fun y hy => (h.le1 P y).trans (h.tube_le hβ P (h.tube_segment hβ hz hz' y hy))) (left_mem_segment _ _ _) (right_mem_segment _ _ _)

theorem Dat.tube_quad (P : ℝ) {w : Mom (n + 1)} {R : ℝ} {z z' : PS n} (hz : ‖z.2 - w‖ ≤ R) (hz' : ‖z'.2 - w‖ ≤ R) :
    |ρ P z' - ρ P z - fderiv ℝ (ρ P) z (z' - z)| ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (β * R) * ‖z' - z‖ ^ 2 := by
  have h0 : 0 ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (β * R) := mul_nonneg (mul_nonneg (h.G_nonneg P) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hd : Differentiable ℝ (fderiv ℝ (ρ P)) := ((h.smooth P).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : ∀ y ∈ segment ℝ z z', ‖fderiv ℝ (ρ P) y - fderiv ℝ (ρ P) z‖ ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (β * R) * ‖z' - z‖ := fun y hy => by
    refine ((convex_segment z z').norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y)
      (fun y hy => (h.le2 P y).trans (h.tube_le hβ P (h.tube_segment hβ hz hz' y hy))) (left_mem_segment _ _ _) hy).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) h0
  refine ((convex_segment z z').norm_image_sub_le_of_norm_fderiv_le' (fun y _ => (h.smooth P).differentiable (by norm_num) y) h1 (left_mem_segment _ _ _)
    (right_mem_segment _ _ _)).trans (le_of_eq (by ring))

end Tube

/-- The parameters of the construction: `κ` is small, so that the growth factors are at most `exp (θ (2 + |P|))`. -/
structure Par (C T θ κ : ℝ) : Prop where
  T_nonneg : 0 ≤ T
  θ_pos : 0 < θ
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1
  small : 4 * C * T * κ ≤ θ

/-- The weight in the estimates. -/
noncomputable def wt (β θ : ℝ) (G : ℝ → ℝ) (q : ℝ × Mom (n + 1)) : ℝ := G q.1 * Real.exp (θ * (2 + |q.1|)) ^ 6 * ((1 + ‖q.2‖) * Real.exp (-β * ‖q.2‖))

/-- The integrand of the moments. -/
noncomputable def psi (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (φ : Mom (n + 1) → ℝ → ℝ) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ :=
  φ q.2 (q.1 - F t x 0) * ρ q.1 (bk v vz F q.1 t (x, q.2))

section
variable {C T θ κ : ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} (hv : Vel C v vz) (hp : Par C T θ κ) {F : ℝ → ℝ → FV} (hF : Adm κ F)
include hv hp

theorem Vel.exp_lipK_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) (P : ℝ) : Real.exp ((lipK C κ P).toNNReal * t) ≤ Real.exp (C * T) * Real.exp (θ * (2 + |P|)) := by
  have hC := zero_le_one.trans hv.one_le
  have h1 := hp.κ_nonneg
  rw [Real.coe_toNNReal _ (hv.lipK_nonneg h1 P), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : 4 * C * t * κ ≤ θ := le_trans (by gcongr) hp.small
  unfold lipK
  have h3 : 4 * C * t * κ * (2 + |P|) ≤ θ * (2 + |P|) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left ht hC]

include hF

theorem Vel.good (P : ℝ) : GoodField (pField v vz F P) (lipK C κ P).toNNReal (C * (1 + ‖(0 : Mom (n + 1))‖) + 2 * C * (2 + |P|) * κ) := hv.goodField hp.κ_le hF P

/-- The momentum changes little along a characteristic. -/
theorem Vel.bk_snd_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) (P : ℝ) (z : PS n) : ‖(bk v vz F P t z).2 - z.2‖ ≤ θ * (2 + |P|) := by
  have hC := zero_le_one.trans hv.one_le
  have hκ := hp.κ_nonneg
  have hg := hv.good hp hF P
  have h1 : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt (fun s => (traj (pField v vz F P) t z s).2) ((pField v vz F P s (traj (pField v vz F P) t z s)).2) univ s := fun s _ =>
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Mom (n + 1))).comp_hasDerivAt s (hg.hasDerivAt_traj t z s)).hasDerivWithinAt
  have h2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * C * (2 + |P|) * κ) h1 (fun s _ => by
    change ‖gam vz P (F s _) _ • e0 n‖ ≤ _
    rw [norm_smul, norm_e0, mul_one]
    exact hv.gam_le hp.κ_le (hF.le _ _) _) (mem_univ t) (mem_univ 0)
  simp only [hg.traj_self] at h2
  refine h2.trans ?_
  rw [zero_sub, norm_neg, Real.norm_of_nonneg ht0]
  have h3 : 4 * C * t * κ ≤ θ := le_trans (by gcongr) hp.small
  have h4 : 0 ≤ C * t * κ := by positivity
  have h5 : 2 * C * t * κ * (2 + |P|) ≤ θ * (2 + |P|) := by gcongr; linarith
  linarith

theorem Vel.continuous_bk : Continuous fun q : ℝ × ℝ × PS n => bk v vz F q.1 q.2.1 q.2.2 :=
  continuous_traj_param (fun P => hv.good hp hF P) (zero_le_one.trans hv.one_le) (fun P P' s z => hv.rhs_sub_P_le ((hF.le _ _).trans hp.κ_le) z.2) 0

omit hF in
/-- Two solutions for nearby fields. -/
theorem Vel.bk_sub_le {F₁ F₂ : ℝ → ℝ → FV} (h1 : Adm κ F₁) (h2 : Adm κ F₂) {d μ t : ℝ} (hd : 0 ≤ d) (hμ : 1 ≤ μ) (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖F₁ s x - F₂ s x‖ ≤ d * Real.exp (μ * s)) (P : ℝ) (z : PS n) :
    ‖bk v vz F₁ P t z - bk v vz F₂ P t z‖ ≤ Real.exp (C * T) * Real.exp (θ * (2 + |P|)) * (4 * C * (2 + |P|) * (d * Real.exp (μ * t))) := by
  have hC := zero_le_one.trans hv.one_le
  have hμ0 : 0 < μ := by linarith
  have hg1 := hv.good hp h1 P
  have hg2 := hv.good hp h2 P
  have hI : ∀ s, HasDerivAt (fun s => 4 * C * (2 + |P|) * (d * (Real.exp (μ * s) / μ))) (4 * C * (2 + |P|) * (d * Real.exp (μ * s))) s := fun s => by
    have h3 : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * s) * μ) s := by simpa using ((hasDerivAt_id s).const_mul μ).exp
    exact (((h3.div_const μ).const_mul d).const_mul _).congr_deriv (by field_simp)
  have h3 := hg1.stab_back hI (fun s => by positivity) (hg1.hasDerivAt_traj t z) (hg2.hasDerivAt_traj t z) ht0 (fun s hs' => by
    refine (hv.rhs_sub_le ((h1.le _ _).trans hp.κ_le) ((h2.le _ _).trans hp.κ_le) _ _).trans ?_
    rw [sub_self, norm_zero, mul_zero, zero_add]
    gcongr
    exact hs s hs' _)
  rw [hg1.traj_self, hg2.traj_self, sub_self, norm_zero, zero_add] at h3
  refine h3.trans (mul_le_mul (hv.exp_lipK_le hp ht0 ht P) ?_ ?_ (by positivity))
  · rw [← mul_sub, ← mul_sub]
    gcongr
    rw [← sub_div, div_le_iff₀ hμ0]
    have h4 := Real.exp_pos (μ * t)
    have h5 := Real.exp_pos (μ * 0)
    nlinarith
  · rw [← mul_sub, ← mul_sub]
    have h4 : Real.exp (μ * 0) ≤ Real.exp (μ * t) := Real.exp_le_exp.2 (by gcongr)
    have h5 : 0 ≤ Real.exp (μ * t) / μ - Real.exp (μ * 0) / μ := by rw [← sub_div]; exact div_nonneg (by linarith) hμ0.le
    positivity

omit hF hv in
theorem Par.r_le (P : ℝ) : 2 + |P| ≤ Real.exp (θ * (2 + |P|)) / θ := by
  rw [le_div_iff₀ hp.θ_pos]
  linarith [Real.add_one_le_exp (θ * (2 + |P|))]

omit hp hF in
theorem Vel.phi_le {φ : Mom (n + 1) → ℝ → ℝ} (hφ : ∀ w p, |φ w p| ≤ C * (1 + |p| + ‖w‖)) {f : FV} (hf : ‖f‖ ≤ 1) (P : ℝ) (w : Mom (n + 1)) :
    |φ w (P - f 0)| ≤ C * ((2 + |P|) * (1 + ‖w‖)) := by
  have hC := zero_le_one.trans hv.one_le
  have h1 := abs_apply_le f 0
  have h2 := abs_sub P (f 0)
  refine (hφ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  nlinarith [abs_nonneg P, norm_nonneg w, mul_nonneg (abs_nonneg P) (norm_nonneg w)]

variable {β : ℝ} {G : ℝ → ℝ} {ρ : ℝ → PS n → ℝ}

/-- The density along the characteristics keeps its decay. -/
theorem Vel.tube {t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : Dat β G ρ) (ht0 : 0 ≤ t) (ht : t ≤ T) (P x : ℝ) (w : Mom (n + 1)) :
    ‖(bk v vz F P t (x, w)).2 - w‖ ≤ θ * (2 + |P|) ∧
    G P * Real.exp (-β * ‖w‖) * Real.exp (β * (θ * (2 + |P|))) ≤ G P * Real.exp (-β * ‖w‖) * Real.exp (θ * (2 + |P|)) := by
  have hθ := hp.θ_pos
  refine ⟨hv.bk_snd_sub_le hp hF ht0 ht P (x, w), ?_⟩
  have h1 := hρ.G_nonneg P
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact mul_le_of_le_one_left (by positivity) hβ1

/-- The integrand of a moment is bounded by the weight. -/
theorem Vel.psi_le {φ : Mom (n + 1) → ℝ → ℝ} (hφ : ∀ w p, |φ w p| ≤ C * (1 + |p| + ‖w‖)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : Dat β G ρ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T) (x : ℝ) (q : ℝ × Mom (n + 1)) : |psi v vz F ρ φ t x q| ≤ C / θ * wt β θ G q := by
  obtain ⟨P, w⟩ := q
  have hC := zero_le_one.trans hv.one_le
  have hθ := hp.θ_pos
  have hG := hρ.G_nonneg P
  obtain ⟨h1, h2⟩ := hv.tube hp hF hβ0 hβ1 hρ ht0 ht P x w
  have h3 := (hρ.le0 P (bk v vz F P t (x, w))).trans ((hρ.tube_le hβ0 P h1).trans h2)
  have h4 := hv.phi_le hφ ((hF.le t x).trans hp.κ_le) P w
  have h5 := hp.r_le P
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by positivity)
  have hE0 := Real.exp_pos (θ * (2 + |P|))
  unfold psi wt
  dsimp only
  set X := Real.exp (θ * (2 + |P|))
  rw [abs_mul]
  calc _ ≤ C * ((2 + |P|) * (1 + ‖w‖)) * (G P * Real.exp (-β * ‖w‖) * X) := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
    _ ≤ C * (X / θ * (1 + ‖w‖)) * (G P * Real.exp (-β * ‖w‖) * X) := by gcongr
    _ = C / θ * (G P * X ^ 2 * ((1 + ‖w‖) * Real.exp (-β * ‖w‖))) := by ring
    _ ≤ C / θ * (G P * X ^ 6 * ((1 + ‖w‖) * Real.exp (-β * ‖w‖))) := by
        have := pow_le_pow_right₀ hE (show 2 ≤ 6 by norm_num)
        gcongr

/-- The constant of the stability estimate. -/
noncomputable def cS (C T θ : ℝ) : ℝ := C + 4 * C ^ 2 * Real.exp (C * T) / θ ^ 2 + C / θ

omit hF in
/-- Stability of the integrand in the fields and in the initial density. -/
theorem Vel.psi_sub_le {φ : Mom (n + 1) → ℝ → ℝ} (hφ : ∀ w p, |φ w p| ≤ C * (1 + |p| + ‖w‖)) (hφt : Tame C φ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : Dat β G ρ)
    {ρ₂ : ℝ → PS n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hρ₂ : ∀ P z, |ρ P z - ρ₂ P z| ≤ δ * (G P * Real.exp (-β * ‖z.2‖)))
    {F₁ F₂ : ℝ → ℝ → FV} (h1 : Adm κ F₁) (h2 : Adm κ F₂) {d μ t : ℝ} (hd : 0 ≤ d) (hμ : 1 ≤ μ) (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖F₁ s x - F₂ s x‖ ≤ d * Real.exp (μ * s)) (x : ℝ) (q : ℝ × Mom (n + 1)) :
    |psi v vz F₁ ρ φ t x q - psi v vz F₂ ρ₂ φ t x q| ≤ cS C T θ * (δ + d * Real.exp (μ * t)) * wt β θ G q := by
  obtain ⟨P, w⟩ := q
  have hC := zero_le_one.trans hv.one_le
  have hθ := hp.θ_pos
  have hG := hρ.G_nonneg P
  obtain ⟨a1, a2⟩ := hv.tube hp h1 hβ0 hβ1 hρ ht0 ht P x w
  obtain ⟨b1, -⟩ := hv.tube hp h2 hβ0 hβ1 hρ ht0 ht P x w
  have hZ := hv.bk_sub_le hp h1 h2 hd hμ ht0 ht hs P (x, w)
  have h3 := (hρ.le0 P (bk v vz F₁ P t (x, w))).trans ((hρ.tube_le hβ0 P a1).trans a2)
  have h4 := hv.phi_le hφ ((h2.le t x).trans hp.κ_le) P w
  have h5 := hp.r_le P
  have h6 := hρ.tube_sub_le hβ0 P b1 a1
  have h7 := (hρ₂ P (bk v vz F₂ P t (x, w))).trans (mul_le_mul_of_nonneg_left ((hρ.tube_le hβ0 P b1).trans a2) hδ)
  have h8 : |φ w (P - F₁ t x 0) - φ w (P - F₂ t x 0)| ≤ C * (d * Real.exp (μ * t)) := by
    have h9 := hφt.lip w (P - F₁ t x 0) w (P - F₂ t x 0)
    rw [sub_self, norm_zero, zero_add, show P - F₁ t x 0 - (P - F₂ t x 0) = -(F₁ t x 0 - F₂ t x 0) by ring, abs_neg] at h9
    exact h9.trans (mul_le_mul_of_nonneg_left ((abs_apply_le (F₁ t x - F₂ t x) 0).trans (hs t ⟨ht0, le_rfl⟩ x)) hC)
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by positivity)
  have hdt : 0 ≤ d * Real.exp (μ * t) := by positivity
  unfold psi wt cS
  dsimp only
  set X := Real.exp (θ * (2 + |P|)) with hX
  set D := d * Real.exp (μ * t)
  set M := Real.exp (C * T)
  set Z₁ := bk v vz F₁ P t (x, w)
  set Z₂ := bk v vz F₂ P t (x, w)
  set W := 1 + ‖w‖ with hW
  have hW1 : 1 ≤ W := by simp [hW]
  have hW0 : 0 ≤ W := by linarith
  have hM : 0 < M := Real.exp_pos _
  set H := G P * Real.exp (-β * ‖w‖) with hH
  have hH0 : 0 ≤ H := mul_nonneg hG (Real.exp_pos _).le
  have hX0 : 0 < X := Real.exp_pos _
  have h6' : |ρ P Z₁ - ρ P Z₂| ≤ H * X * (M * X * (4 * C * (2 + |P|) * D)) :=
    h6.trans (mul_le_mul a2 hZ (norm_nonneg _) (by positivity))
  have p2 : X ≤ X ^ 6 := le_self_pow₀ hE (by norm_num)
  have p3 : X ^ 2 ≤ X ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  have p4 : X ^ 4 ≤ X ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  calc _ = |(φ w (P - F₁ t x 0) - φ w (P - F₂ t x 0)) * ρ P Z₁ + φ w (P - F₂ t x 0) * (ρ P Z₁ - ρ P Z₂) + φ w (P - F₂ t x 0) * (ρ P Z₂ - ρ₂ P Z₂)| := by
        congr 1; ring
    _ ≤ C * D * (H * X) + C * ((2 + |P|) * W) * (H * X * (M * X * (4 * C * (2 + |P|) * D))) + C * ((2 + |P|) * W) * (δ * (H * X)) := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ ≤ C * D * (H * X) + C * ((X / θ) * W) * (H * X * (M * X * (4 * C * (X / θ) * D))) + C * ((X / θ) * W) * (δ * (H * X)) := by gcongr
    _ = C * D * (H * X) * 1 + 4 * C ^ 2 * M / θ ^ 2 * D * (H * X ^ 4 * W) + C / θ * δ * (H * X ^ 2 * W) := by field_simp
    _ ≤ C * D * (H * X ^ 6) * W + 4 * C ^ 2 * M / θ ^ 2 * D * (H * X ^ 6 * W) + C / θ * δ * (H * X ^ 6 * W) := by gcongr
    _ = (C * D + 4 * C ^ 2 * M / θ ^ 2 * D + C / θ * δ) * (H * X ^ 6 * W) := by ring
    _ ≤ (C + 4 * C ^ 2 * M / θ ^ 2 + C / θ) * (δ + D) * (H * X ^ 6 * W) := by
        gcongr
        have q1 : 0 ≤ 4 * C ^ 2 * M / θ ^ 2 * δ := by positivity
        have q2 : 0 ≤ C / θ * D := by positivity
        have q3 : 0 ≤ C * δ := by positivity
        nlinarith
    _ = _ := by rw [hH]; ring

end

end WeibelThreshold.OptExist
