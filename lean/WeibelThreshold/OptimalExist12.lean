-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist12.lean - conservation of charge
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist11
public import WeibelThreshold.Transport

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The three terms of the equation of continuity: `∂ₜρ`, `∂ₓ(vρ)` and `∂(Γρ)/∂w₀`. -/
noncomputable def termT (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (P t : ℝ) (z : PS n) : ℝ :=
  -(ddens v vz F ρ P t z (pField v vz F P t z))

/-- The three terms of the equation of continuity: `∂ₜρ`, `∂ₓ(vρ)` and `∂(Γρ)/∂w₀`. -/
noncomputable def termX (v vz vp : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (P t : ℝ) (z : PS n) : ℝ :=
  -(vp z.2 (P - F t z.1 0) * ((F t z.1 1 - F t z.1 2) / 2)) * dens v vz F ρ P t z + v z.2 (P - F t z.1 0) * ddens v vz F ρ P t z (1, 0)

/-- The three terms of the equation of continuity: `∂ₜρ`, `∂ₓ(vρ)` and `∂(Γρ)/∂w₀`. -/
noncomputable def termW (v vz vp : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (P t : ℝ) (z : PS n) : ℝ :=
  vp z.2 (P - F t z.1 0) * ((F t z.1 1 - F t z.1 2) / 2) * dens v vz F ρ P t z + gam vz P (F t z.1) z.2 * ddens v vz F ρ P t z (0, e0 n)

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz vp : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) (hd : VelD C v vz vp) {F : ℝ → ℝ → FV} (hF : Adm κ F)
  {k : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ)
include hc hF hρ

theorem Cfg.continuous_dens : Continuous fun q : ℝ × ℝ × PS n => dens v vz F ρ q.1 q.2.1 q.2.2 :=
  hρ.cont.comp (continuous_fst.prodMk (hc.vel.continuous_bk hc.par hF))

omit hρ in
theorem Cfg.continuous_gam (t : ℝ) : Continuous fun q : ℝ × PS n => gam vz q.1 (F t q.2.1) q.2.2 := by
  have h0 : ∀ i, Continuous fun q : ℝ × PS n => F t q.2.1 i := fun i => (continuous_apply i).comp (hF.cont.comp (by fun_prop : Continuous fun q : ℝ × PS n => (t, q.2.1)))
  have h1 : Continuous fun q : ℝ × PS n => vz q.2.2 (q.1 - F t q.2.1 0) := hc.vel.tame_vz.continuous.comp ((by fun_prop : Continuous fun q : ℝ × PS n => q.2.2).prodMk (continuous_fst.sub (h0 0)))
  exact (h1.mul (((h0 1).sub (h0 2)).div_const 2)).sub (h0 3)

omit hρ in
theorem Cfg.continuous_v (t : ℝ) : Continuous fun q : ℝ × PS n => v q.2.2 (q.1 - F t q.2.1 0) := by
  have h0 : Continuous fun q : ℝ × PS n => F t q.2.1 0 := (continuous_apply 0).comp (hF.cont.comp (by fun_prop : Continuous fun q : ℝ × PS n => (t, q.2.1)))
  exact hc.vel.tame_v.continuous.comp ((by fun_prop : Continuous fun q : ℝ × PS n => q.2.2).prodMk (continuous_fst.sub h0))

/-- `Γ ρ` is bounded by the weight. -/
theorem Cfg.gam_dens_le {t : ℝ} (ht : t ∈ Icc 0 T) (P : ℝ) (z : PS n) : |gam vz P (F t z.1) z.2 * dens v vz F ρ P t z| ≤ 2 * C / θ * wt β θ G (P, z.2) := by
  have hC := zero_le_one.trans hc.vel.one_le
  have hG := hρ.G_nonneg P
  have h2 := hc.dens_le hF hρ ht P z
  have h3 : |gam vz P (F t z.1) z.2| ≤ 2 * C * ((2 + |P|) * (1 + ‖z.2‖)) := by
    have h5 := (norm_snd_le (pField v vz F P t z)).trans (hc.pField_le hF P t z)
    change ‖gam vz P (F t z.1) z.2 • e0 n‖ ≤ _ at h5
    rwa [norm_smul, norm_e0, mul_one] at h5
  have h4 := hc.weight_le hρ (a := 2 * C) (by positivity) P z.2
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by have := hc.par.θ_pos; positivity)
  refine le_trans ?_ h4
  rw [abs_mul]
  calc _ ≤ 2 * C * ((2 + |P|) * (1 + ‖z.2‖)) * (G P * Real.exp (-β * ‖z.2‖) * Real.exp (θ * (2 + |P|))) := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    _ = G P * Real.exp (-β * ‖z.2‖) * Real.exp (θ * (2 + |P|)) * (2 * C * 1) * ((2 + |P|) * (1 + ‖z.2‖)) := by ring
    _ ≤ _ := by gcongr

include hd hk hQ

theorem Cfg.termT_le {t : ℝ} (ht : t ∈ Icc 0 T) (P : ℝ) (z : PS n) : |termT v vz F ρ P t z| ≤ 2 * C * Real.exp (C * T) / θ * wt β θ G (P, z.2) :=
  (hc.terms_le hd hF hk hQ hρ ht P z.1 z.2).1

theorem Cfg.termX_le {t : ℝ} (ht : t ∈ Icc 0 T) (P : ℝ) (z : PS n) : |termX v vz vp F ρ P t z| ≤ 2 * C * Real.exp (C * T) / θ * wt β θ G (P, z.2) :=
  (hc.terms_le hd hF hk hQ hρ ht P z.1 z.2).2

omit hd in
theorem Cfg.termW_eq (P t : ℝ) (z : PS n) : termW v vz vp F ρ P t z = -(termT v vz F ρ P t z + termX v vz vp F ρ P t z) := by
  have := hc.continuity (vp := vp) hF hk hQ hρ P t z.1 z.2
  unfold termT termX termW
  linarith

/-! ### Charge -/

/-- The derivative of the charge density in time. -/
theorem Cfg.hasDerivAt_charge {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    Integrable (fun q : ℝ × Mom (n + 1) => termT v vz F ρ q.1 t (x, q.2)) (g.prod volume) ∧
    HasDerivAt (fun s => mom v vz g F ρ (fun _ _ => 1) s x) (∫ q : ℝ × Mom (n + 1), termT v vz F ρ q.1 t (x, q.2) ∂g.prod volume) t := by
  have hcp := hc.continuous_psi hF hρ hc.vel.obs_one
  have hder : ∀ (s : ℝ) (q : ℝ × Mom (n + 1)), HasDerivAt (fun s => psi v vz F ρ (fun _ _ => 1) s x q) (termT v vz F ρ q.1 s (x, q.2)) s := fun s q =>
    (hc.hasDerivAt_dens hF hk hQ hρ q.1 s (x, q.2)).congr_of_eventuallyEq (Eventually.of_forall fun s => one_mul _)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s q => psi v vz F ρ (fun _ _ => 1) s x q) (F' := fun s q => termT v vz F ρ q.1 s (x, q.2))
    (bound := fun q => 2 * C * Real.exp (C * T) / θ * wt β θ G q) (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => (hcp.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (s, x, q))).aestronglyMeasurable)
    (hc.integrable_psi hF hρ hc.vel.obs_one (Ioo_subset_Icc_self ht) x)
    (aesm_of_deriv (f := fun s q => psi v vz F ρ (fun _ _ => 1) s x q) (hcp.comp (by fun_prop : Continuous fun p : ℝ × (ℝ × Mom (n + 1)) => (p.1, x, p.2))) (hder t))
    (Eventually.of_forall fun q s hs => hc.termT_le hd hF hk hQ hρ (Ioo_subset_Icc_self hs) q.1 (x, q.2)) (hc.int.const_mul _) (Eventually.of_forall fun q s _ => hder s q)

/-- The derivative of the current density in space. -/
theorem Cfg.hasDerivAt_current {t : ℝ} (ht : t ∈ Icc 0 T) (hA : ∀ x, HasDerivAt (fun y => F t y 0) ((F t x 1 - F t x 2) / 2) x) (x : ℝ) :
    Integrable (fun q : ℝ × Mom (n + 1) => termX v vz vp F ρ q.1 t (x, q.2)) (g.prod volume) ∧
    HasDerivAt (fun y => mom v vz g F ρ v t y) (∫ q : ℝ × Mom (n + 1), termX v vz vp F ρ q.1 t (x, q.2) ∂g.prod volume) x := by
  have hcp := hc.continuous_psi hF hρ hc.vel.obs_v
  have hder : ∀ (y : ℝ) (q : ℝ × Mom (n + 1)), HasDerivAt (fun y => psi v vz F ρ v t y q) (termX v vz vp F ρ q.1 t (y, q.2)) y := fun y q =>
    hc.hasDerivAt_flux_x hd hF hk hQ hρ q.1 t y q.2 (hA y)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y q => psi v vz F ρ v t y q) (F' := fun y q => termX v vz vp F ρ q.1 t (y, q.2))
    (bound := fun q => 2 * C * Real.exp (C * T) / θ * wt β θ G q) (univ_mem)
    (Eventually.of_forall fun y => (hcp.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, y, q))).aestronglyMeasurable)
    (hc.integrable_psi hF hρ hc.vel.obs_v ht x)
    (aesm_of_deriv (f := fun y q => psi v vz F ρ v t y q) (hcp.comp (by fun_prop : Continuous fun p : ℝ × (ℝ × Mom (n + 1)) => (t, p.1, p.2))) (hder x))
    (Eventually.of_forall fun q y _ => hc.termX_le hd hF hk hQ hρ ht q.1 (y, q.2)) (hc.int.const_mul _) (Eventually.of_forall fun q y _ => hder y q)

/-- **Conservation of charge:** `∂ₜN + ∂ₓJ = 0`. -/
theorem Cfg.charge_current [SFinite g] {t : ℝ} (ht : t ∈ Ioo 0 T) (hA : ∀ x, HasDerivAt (fun y => F t y 0) ((F t x 1 - F t x 2) / 2) x) (x : ℝ) :
    ∫ q : ℝ × Mom (n + 1), termT v vz F ρ q.1 t (x, q.2) ∂g.prod volume + ∫ q : ℝ × Mom (n + 1), termX v vz vp F ρ q.1 t (x, q.2) ∂g.prod volume = 0 := by
  have ht' := Ioo_subset_Icc_self ht
  have i1 := (hc.hasDerivAt_charge hd hF hk hQ hρ ht x).1
  have i2 := (hc.hasDerivAt_current hd hF hk hQ hρ ht' hA x).1
  have i3 : Integrable (fun q : ℝ × Mom (n + 1) => termW v vz vp F ρ q.1 t (x, q.2)) (g.prod volume) :=
    (i1.add i2).neg.congr (Eventually.of_forall fun q => (hc.termW_eq hF hk hQ hρ q.1 t (x, q.2)).symm)
  have i4 : Integrable (fun q : ℝ × Mom (n + 1) => gam vz q.1 (F t x) q.2 * dens v vz F ρ q.1 t (x, q.2)) (g.prod volume) := by
    refine (hc.int.const_mul (2 * C / θ)).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun q => hc.gam_dens_le hF hρ ht' q.1 (x, q.2))
    exact ((hc.continuous_gam hF t).comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (q.1, (x, q.2)))).mul
      ((hc.continuous_dens hF hρ).comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (q.1, t, (x, q.2))))
  have h3 : ∫ q : ℝ × Mom (n + 1), termW v vz vp F ρ q.1 t (x, q.2) ∂g.prod volume = 0 := by
    rw [integral_prod _ i3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [i3.prod_right_ae, i4.prod_right_ae] with P h1 h2
    exact integral_line_zero (fun w => hc.hasLineDerivAt_flux_w hd hF hk hQ hρ P t x w) h2 h1
  rw [← integral_add i1 i2]
  have h4 : ∀ q : ℝ × Mom (n + 1), termT v vz F ρ q.1 t (x, q.2) + termX v vz vp F ρ q.1 t (x, q.2) = -termW v vz vp F ρ q.1 t (x, q.2) := fun q => by
    rw [hc.termW_eq hF hk hQ hρ]; ring
  simp only [h4, integral_neg, h3, neg_zero]

end

end WeibelThreshold.OptExist
