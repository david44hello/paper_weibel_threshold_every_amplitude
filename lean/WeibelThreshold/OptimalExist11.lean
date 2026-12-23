-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist11.lean - the density along the characteristics is continuously differentiable and solves the Vlasov equation
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist10

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The density: constant along the characteristics. -/
noncomputable def dens (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (P t : ℝ) (z : PS n) : ℝ := ρ P (bk v vz F P t z)

/-- Its derivative in position and momentum. -/
noncomputable def ddens (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (P t : ℝ) (z : PS n) : PS n →L[ℝ] ℝ :=
  (fderiv ℝ (ρ P) (bk v vz F P t z)).comp (dbk v vz F P t z)

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) {F : ℝ → ℝ → FV} (hF : Adm κ F)
  {k : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ)
include hc hF hk hQ hρ

theorem Cfg.contDiff_dens (P : ℝ) : ContDiff ℝ 1 (Function.uncurry (dens v vz F ρ P)) :=
  ((hρ.smooth P).of_le (by norm_num)).comp ((hc.vel.smoothField hc.par hF hk hQ P).contDiff_flow 0)

theorem Cfg.hasFDerivAt_dens (P t : ℝ) (z : PS n) : HasFDerivAt (dens v vz F ρ P t) (ddens v vz F ρ P t z) z :=
  ((hρ.smooth P).differentiable (by norm_num) _).hasFDerivAt.comp z ((hc.vel.smoothField hc.par hF hk hQ P).hasFDerivAt_traj t 0 z)

/-- The Vlasov equation. -/
theorem Cfg.hasDerivAt_dens (P t : ℝ) (z : PS n) : HasDerivAt (fun s => dens v vz F ρ P s z) (-(ddens v vz F ρ P t z (pField v vz F P t z))) t := by
  have h1 := (hc.vel.smoothField hc.par hF hk hQ P).hasDerivAt_traj_time t 0 z
  have h2 : HasFDerivAt (ρ P) (fderiv ℝ (ρ P) (bk v vz F P t z)) (bk v vz F P t z) := ((hρ.smooth P).differentiable (by norm_num) _).hasFDerivAt
  exact (h2.comp_hasDerivAt (f := fun s => bk v vz F P s z) t h1).congr_deriv (by simp [ddens, dbk])

omit hk hQ in
theorem Cfg.dens_le {t : ℝ} (ht : t ∈ Icc 0 T) (P : ℝ) (z : PS n) : |dens v vz F ρ P t z| ≤ G P * Real.exp (-β * ‖z.2‖) * Real.exp (θ * (2 + |P|)) := by
  obtain ⟨h1, h2⟩ := hc.vel.tube hc.par hF hc.β0 hc.β1 hρ ht.1 ht.2 P z.1 z.2
  exact (hρ.le0 P _).trans ((hρ.tube_le hc.β0 P h1).trans h2)

theorem Cfg.ddens_le {t : ℝ} (ht : t ∈ Icc 0 T) (P : ℝ) (z : PS n) :
    ‖ddens v vz F ρ P t z‖ ≤ G P * Real.exp (-β * ‖z.2‖) * Real.exp (θ * (2 + |P|)) * (Real.exp (C * T) * Real.exp (θ * (2 + |P|))) := by
  obtain ⟨h1, h2⟩ := hc.vel.tube hc.par hF hc.β0 hc.β1 hρ ht.1 ht.2 P z.1 z.2
  have h3 := (hρ.le1 P (bk v vz F P t z)).trans ((hρ.tube_le hc.β0 P h1).trans h2)
  have h4 : ‖dbk v vz F P t z‖ ≤ Real.exp (C * T) * Real.exp (θ * (2 + |P|)) := by
    refine ((hc.vel.smoothField hc.par hF hk hQ P).hasFDerivAt_traj t 0 z).le_of_lip' (by positivity) (Eventually.of_forall fun z' => ?_)
    have h5 := (hc.good hF P).norm_traj_sub_le t 0 z' z
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (hc.vel.exp_lipK_le hc.par ht.1 ht.2 P) (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3))

omit hk hQ hρ in
theorem Cfg.pField_le (P t : ℝ) (z : PS n) : ‖pField v vz F P t z‖ ≤ 2 * C * ((2 + |P|) * (1 + ‖z.2‖)) := by
  have hC := zero_le_one.trans hc.vel.one_le
  have hκ := hc.par.κ_nonneg
  have hP := abs_nonneg P
  have hw := norm_nonneg z.2
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (hc.vel.v_le z.2 (P - F t z.1 0)).trans ?_
    nlinarith [mul_nonneg hC hw, mul_nonneg hC hP, mul_nonneg (mul_nonneg hC hP) hw]
  · change ‖gam vz P (F t z.1) z.2 • e0 n‖ ≤ _
    rw [norm_smul, norm_e0, mul_one]
    refine (hc.vel.gam_le hc.par.κ_le (hF.le _ _) _).trans ?_
    calc 2 * C * (2 + |P|) * κ ≤ 2 * C * (2 + |P|) * 1 := by gcongr; exact hc.par.κ_le
      _ ≤ 2 * C * (2 + |P|) * (1 + ‖z.2‖) := by gcongr; linarith
      _ = _ := by ring

omit hF hk hQ in
/-- Products of the bounds above are bounded by the weight. -/
theorem Cfg.weight_le {a : ℝ} (ha : 0 ≤ a) (P : ℝ) (w : Mom (n + 1)) :
    G P * Real.exp (-β * ‖w‖) * Real.exp (θ * (2 + |P|)) * (a * Real.exp (θ * (2 + |P|))) * ((2 + |P|) * (1 + ‖w‖)) ≤ a / θ * wt β θ G (P, w) := by
  have hθ := hc.par.θ_pos
  have hG := hρ.G_nonneg P
  have h5 := hc.par.r_le P
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by positivity)
  unfold wt
  dsimp only
  set X := Real.exp (θ * (2 + |P|))
  have h3 : X ^ 3 ≤ X ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  calc _ ≤ G P * Real.exp (-β * ‖w‖) * X * (a * X) * ((X / θ) * (1 + ‖w‖)) := by gcongr
    _ = a / θ * (G P * X ^ 3 * ((1 + ‖w‖) * Real.exp (-β * ‖w‖))) := by ring
    _ ≤ _ := by gcongr

end

/-- The partial derivatives of the velocities that enter the divergence: `∂v/∂p = ∂vz/∂w₀`. -/
structure VelD (C : ℝ) (v vz vp : Mom (n + 1) → ℝ → ℝ) : Prop where
  deriv_v : ∀ w p, HasDerivAt (v w) (vp w p) p
  deriv_vz : ∀ w p, HasLineDerivAt ℝ (fun w' => vz w' p) (vp w p) w (e0 n)
  le : ∀ w p, |vp w p| ≤ C
  cont : Continuous (Function.uncurry vp)

/-- The integral of a derivative along `w 0` vanishes. -/
theorem integral_line_zero {f f' : Mom (n + 1) → ℝ} (h : ∀ w, HasLineDerivAt ℝ f (f' w) w (e0 n)) (hi : Integrable f) (hi' : Integrable f') : ∫ w, f' w = 0 := by
  have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure (Mom (n + 1)))) (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := f) (g' := f') (v := e0 n) (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hi') (by simpa using hi)
    (fun w _ => by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)) (fun w _ => h w)
  simpa using h1

/-- The derivative of a jointly continuous function in one variable is measurable in the others. -/
theorem aesm_of_deriv {Q : Type*} [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [LocallyCompactSpace Q] {m : Measure Q}
    {f : ℝ → Q → ℝ} {f' : Q → ℝ} {t : ℝ} (hf : Continuous (Function.uncurry f)) (h : ∀ q, HasDerivAt (fun s => f s q) (f' q) t) : AEStronglyMeasurable f' m := by
  have h1 : Measurable fun p : Q × ℝ => deriv ((fun q s => f s q) p.1) p.2 := measurable_deriv_with_param (f := fun (q : Q) (s : ℝ) => f s q) (hf.comp continuous_swap)
  have h2 : f' = fun q => deriv (fun s => f s q) t := funext fun q => (h q).deriv.symm
  rw [h2]
  exact (h1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz vp : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) (hd : VelD C v vz vp) {F : ℝ → ℝ → FV} (hF : Adm κ F)
  {k : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ)
include hc hd hF hk hQ hρ

/-- The derivative in the position of `v ρ`. -/
theorem Cfg.hasDerivAt_flux_x (P t x : ℝ) (w : Mom (n + 1)) {Ax : ℝ} (hA : HasDerivAt (fun y => F t y 0) Ax x) :
    HasDerivAt (fun y => v w (P - F t y 0) * dens v vz F ρ P t (y, w))
      (-(vp w (P - F t x 0) * Ax) * dens v vz F ρ P t (x, w) + v w (P - F t x 0) * ddens v vz F ρ P t (x, w) (1, 0)) x := by
  have h1 : HasDerivAt (fun y => v w (P - F t y 0)) (vp w (P - F t x 0) * -Ax) x := (hd.deriv_v w _).comp x (hA.const_sub P)
  have h2 : HasDerivAt (fun y => dens v vz F ρ P t (y, w)) (ddens v vz F ρ P t (x, w) (1, 0)) x :=
    (hc.hasFDerivAt_dens hF hk hQ hρ P t (x, w)).comp_hasDerivAt (f := fun y => ((y, w) : PS n)) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x w))
  exact (h1.mul h2).congr_deriv (by ring)

/-- The derivative in the momentum of `Γ ρ`. -/
theorem Cfg.hasLineDerivAt_flux_w (P t x : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => gam vz P (F t x) w' * dens v vz F ρ P t (x, w'))
      (vp w (P - F t x 0) * ((F t x 1 - F t x 2) / 2) * dens v vz F ρ P t (x, w) + gam vz P (F t x) w * ddens v vz F ρ P t (x, w) (0, e0 n)) w (e0 n) := by
  have h1 : HasDerivAt (fun s : ℝ => gam vz P (F t x) (w + s • e0 n)) (vp w (P - F t x 0) * ((F t x 1 - F t x 2) / 2)) 0 :=
    ((hd.deriv_vz w (P - F t x 0)).mul_const ((F t x 1 - F t x 2) / 2)).sub_const (F t x 3)
  have h3 : HasDerivAt (fun s : ℝ => w + s • e0 n) (e0 n) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e0 n)).const_add w
  have h4 := (hasDerivAt_const (0 : ℝ) x).prodMk h3
  have h5 : HasFDerivAt (dens v vz F ρ P t) (ddens v vz F ρ P t (x, w)) (x, w + (0 : ℝ) • e0 n) := by
    rw [zero_smul, add_zero]
    exact hc.hasFDerivAt_dens hF hk hQ hρ P t (x, w)
  have h2 : HasDerivAt (fun s : ℝ => dens v vz F ρ P t (x, w + s • e0 n)) (ddens v vz F ρ P t (x, w) (0, e0 n)) 0 :=
    h5.comp_hasDerivAt (f := fun s : ℝ => ((x, w + s • e0 n) : PS n)) 0 h4
  have h6 := h1.mul h2
  simp only [zero_smul, add_zero] at h6
  exact h6

omit hd in
/-- The equation of continuity in phase space: `∂ₜρ + ∂ₓ(vρ) + ∂(Γρ)/∂w₀ = 0`. -/
theorem Cfg.continuity (P t x : ℝ) (w : Mom (n + 1)) :
    -(ddens v vz F ρ P t (x, w) (pField v vz F P t (x, w)))
      + (-(vp w (P - F t x 0) * ((F t x 1 - F t x 2) / 2)) * dens v vz F ρ P t (x, w) + v w (P - F t x 0) * ddens v vz F ρ P t (x, w) (1, 0))
      + (vp w (P - F t x 0) * ((F t x 1 - F t x 2) / 2) * dens v vz F ρ P t (x, w) + gam vz P (F t x) w * ddens v vz F ρ P t (x, w) (0, e0 n)) = 0 := by
  have h1 : pField v vz F P t (x, w) = v w (P - F t x 0) • ((1, 0) : PS n) + gam vz P (F t x) w • ((0, e0 n) : PS n) := by
    ext <;> simp [pField, rhs]
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Bounds of the three terms. -/
theorem Cfg.terms_le {t : ℝ} (ht : t ∈ Icc 0 T) (P x : ℝ) (w : Mom (n + 1)) :
    |-(ddens v vz F ρ P t (x, w) (pField v vz F P t (x, w)))| ≤ 2 * C * Real.exp (C * T) / θ * wt β θ G (P, w) ∧
    |-(vp w (P - F t x 0) * ((F t x 1 - F t x 2) / 2)) * dens v vz F ρ P t (x, w) + v w (P - F t x 0) * ddens v vz F ρ P t (x, w) (1, 0)|
      ≤ 2 * C * Real.exp (C * T) / θ * wt β θ G (P, w) := by
  have hC := zero_le_one.trans hc.vel.one_le
  have hG := hρ.G_nonneg P
  have h1 := hc.ddens_le hF hk hQ hρ ht P (x, w)
  have h2 := hc.dens_le hF hρ ht P (x, w)
  have h3 := hc.pField_le hF P t (x, w)
  have h4 := hc.weight_le hρ (a := 2 * C * Real.exp (C * T)) (by positivity) P w
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by have := hc.par.θ_pos; positivity)
  have hM : 1 ≤ Real.exp (C * T) := Real.one_le_exp (mul_nonneg hC hc.par.T_nonneg)
  dsimp only at h1 h2 h3
  set X := Real.exp (θ * (2 + |P|))
  set M := Real.exp (C * T)
  set H := G P * Real.exp (-β * ‖w‖) with hH
  have hH0 : 0 ≤ H := mul_nonneg hG (Real.exp_pos _).le
  set R := (2 + |P|) * (1 + ‖w‖) with hR
  have hR1 : 1 ≤ R := by nlinarith [abs_nonneg P, norm_nonneg w, mul_nonneg (abs_nonneg P) (norm_nonneg w)]
  have hR0 : 0 ≤ R := by linarith
  constructor
  · rw [abs_neg]
    refine (((ddens v vz F ρ P t (x, w)).le_opNorm _).trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))).trans (le_trans (le_of_eq (by ring)) h4)
  · have e1 : |v w (P - F t x 0)| ≤ C * R := hc.vel.phi_le hc.vel.obs_v.le ((hF.le t x).trans hc.par.κ_le) P w
    have e2 : |ddens v vz F ρ P t (x, w) (1, 0)| ≤ H * X * (M * X) := by
      have := (ddens v vz F ρ P t (x, w)).le_opNorm (1, 0)
      have e3 : ‖((1, 0) : PS n)‖ = 1 := by simp [Prod.norm_def]
      rw [e3, mul_one] at this
      exact this.trans h1
    have e4 : |(F t x 1 - F t x 2) / 2| ≤ 1 := by
      rw [sub_eq_add_neg]
      have h5 := (hF.le t x).trans hc.par.κ_le
      exact abs_half_le ((abs_apply_le (F t x) 1).trans h5) (by rw [abs_neg]; exact (abs_apply_le (F t x) 2).trans h5)
    refine le_trans ?_ h4
    calc _ ≤ C * 1 * (H * X) + C * R * (H * X * (M * X)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_mul, abs_mul]
          gcongr
          exact hd.le _ _
      _ ≤ C * (M * X * R) * (H * X) + C * R * (H * X * (M * X)) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hE) hR1
      _ = _ := by ring

end

end WeibelThreshold.OptExist
