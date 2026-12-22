-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist15.lean - the fixed point is a classical solution of the Vlasov-Maxwell equations
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist14

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Derivatives on the time interval -/

section Interval
variable {T : ℝ} (hT : 0 < T) {f V : ℝ → ℝ → ℝ} (he : ∀ t ∈ Icc 0 T, ∀ x, f t x = V t x)
include he

theorem c1On_of_eq (hV : ContDiff ℝ 1 (Function.uncurry V)) : C1On (Icc 0 T) f :=
  hV.contDiffOn.congr fun q hq => he q.1 hq.1 q.2

theorem dx_of_eq {t : ℝ} (ht : t ∈ Icc 0 T) {x V' : ℝ} (hV : HasDerivAt (V t) V' x) : dx f t x = V' := by
  have h1 : f t = V t := funext fun y => he t ht y
  rw [dx, h1, hV.deriv]

include hT in
theorem dt_of_eq {t : ℝ} (ht : t ∈ Icc 0 T) {x V' : ℝ} (hV : HasDerivAt (fun s => V s x) V' t) : dt (Icc 0 T) f t x = V' :=
  (hV.hasDerivWithinAt.congr (fun s hs => he s hs x) (he t ht x)).derivWithin (uniqueDiffOn_Icc hT t ht)

end Interval

/-- The transverse velocities. -/
structure VelT (C : ℝ) (ε : Mom (n + 1) → ℝ → ℝ) : Prop where
  obs : ∀ i : Fin n, Obs C (velW ε i.succ)
  odd : ∀ (i : Fin n) w p, velW ε i.succ (flipW i.succ w) p = -velW ε i.succ w p

section
variable {ε : Mom (n + 1) → ℝ → ℝ} {vp : Mom (n + 1) → ℝ → ℝ} {C T θ β κ₀ μ K₂ η K₀ L lam : ℝ} {G : ℝ → ℝ} {g : Measure ℝ} [SFinite g]
  {ρ : ℝ → PS n → ℝ} {F V Vx : ℝ → ℝ → FV}

/-- What is known about the fixed point. -/
structure Sol (ε vp : Mom (n + 1) → ℝ → ℝ) (C T θ β κ₀ μ K₂ η K₀ lam : ℝ) (G : ℝ → ℝ) (g : Measure ℝ) (ρ : ℝ → PS n → ℝ) (F V Vx : ℝ → ℝ → FV) : Prop where
  cfg : Cfg C T θ (κ₀ * Real.exp (μ * T)) β G (velW ε 0) (velZ ε) g
  tun : Tun C T θ β G g n (1 / lam ^ 2) κ₀ μ K₂ η K₀
  velD : VelD C (velW ε 0) (velZ ε) vp
  velT : VelT C ε
  dat : Dat β G ρ
  T_pos : 0 < T
  lam_pos : 0 < lam
  cls : Cls κ₀ μ K₂ T F
  reg : Reg T F (src (velW ε 0) (velZ ε) g (1 / lam ^ 2) F ρ) V Vx

variable (h : Sol ε vp C T θ β κ₀ μ K₂ η K₀ lam G g ρ F V Vx)
include h

theorem Sol.adm : Adm (κ₀ * Real.exp (μ * T)) F := h.tun.adm h.cfg h.cls

theorem Sol.k_nonneg : 0 ≤ K₂ * Real.exp (μ * T) := mul_nonneg (h.tun.K2_nonneg h.T_pos.le) (Real.exp_pos _).le

theorem Sol.qd (s : ℝ) : QD (F s) (K₂ * Real.exp (μ * T)) := h.cls.qd h.T_pos.le (by linarith [h.tun.μ1]) (h.tun.K2_nonneg h.T_pos.le) s

theorem Sol.hasDerivAt_A {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : HasDerivAt (fun y => F t y 0) ((F t x 1 - F t x 2) / 2) x := by
  have h1 := h.reg.dx t x 0
  rw [h.reg.dA t ht x] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => (congrFun (h.reg.eq t ht y) 0).symm)

theorem Sol.eqV (j : Fin 4) : ∀ t ∈ Icc 0 T, ∀ x, F t x j = V t x j := fun t ht x => by rw [h.reg.eq t ht x]

theorem Sol.dt_A {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : dt (Icc 0 T) (fun t x => F t x 0) t x = (F t x 1 + F t x 2) / 2 := by
  rw [dt_of_eq h.T_pos (V := fun t x => V t x 0) (h.eqV 0) ht (h.reg.dt t x 0), cl_eq ht]
  simp [sig, src]

theorem Sol.dx_A {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : dx (fun t x => F t x 0) t x = (F t x 1 - F t x 2) / 2 := (h.hasDerivAt_A ht x).deriv

theorem Sol.eq_dt : ∀ t ∈ Icc 0 T, ∀ x, dt (Icc 0 T) (fun t x => F t x 0) t x = (V t x 1 + V t x 2) / 2 := fun t ht x => by
  rw [h.dt_A ht, h.eqV 1 t ht, h.eqV 2 t ht]

theorem Sol.eq_dx : ∀ t ∈ Icc 0 T, ∀ x, dx (fun t x => F t x 0) t x = (V t x 1 - V t x 2) / 2 := fun t ht x => by
  rw [h.dx_A ht, h.eqV 1 t ht, h.eqV 2 t ht]

/-- The wave equation. -/
theorem Sol.wave {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    dt (Icc 0 T) (dt (Icc 0 T) fun t x => F t x 0) t x - dx (dx fun t x => F t x 0) t x = 1 / lam ^ 2 * mom (velW ε 0) (velZ ε) g F ρ (velZ ε) t x := by
  have h1 := ((h.reg.dt t x 1).add (h.reg.dt t x 2)).div_const 2
  have h2 := ((h.reg.dx t x 1).sub (h.reg.dx t x 2)).div_const 2
  rw [dt_of_eq h.T_pos (V := fun t x => (V t x 1 + V t x 2) / 2) h.eq_dt ht h1, dx_of_eq (V := fun t x => (V t x 1 - V t x 2) / 2) h.eq_dx ht h2, cl_eq ht]
  simp only [sig, src, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  ring

theorem Sol.dt_E {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    dt (Icc 0 T) (fun t x => F t x 3) t x = 1 / lam ^ 2 * mom (velW ε 0) (velZ ε) g F ρ (velW ε 0) t x := by
  rw [dt_of_eq h.T_pos (V := fun t x => V t x 3) (h.eqV 3) ht (h.reg.dt t x 3), cl_eq ht]
  simp [sig, src]

theorem Sol.dx_E {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : dx (fun t x => F t x 3) t x = Vx t x 3 :=
  dx_of_eq (V := fun t x => V t x 3) (h.eqV 3) ht (h.reg.dx t x 3)

/-- Gauss's law holds at all times, if it holds at the start. -/
theorem Sol.gauss (h0 : ∀ x, lam ^ 2 * Vx 0 x 3 = 1 - mom (velW ε 0) (velZ ε) g F ρ (fun _ _ => 1) 0 x) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    lam ^ 2 * dx (fun t x => F t x 3) t x = 1 - mom (velW ε 0) (velZ ε) g F ρ (fun _ _ => 1) t x := by
  rw [h.dx_E ht]
  have hl : lam ^ 2 ≠ 0 := (pow_pos h.lam_pos 2).ne'
  obtain ⟨Jx, -, hJ1, hJ2⟩ := h.reg.dE
  let W : ℝ → ℝ := fun s => lam ^ 2 * Vx s x 3 + mom (velW ε 0) (velZ ε) g F ρ (fun _ _ => 1) s x
  have hW : ∀ s ∈ Ioo 0 T, HasDerivAt W 0 s := fun s hs => by
    have hs' := Ioo_subset_Icc_self hs
    have hA := h.hasDerivAt_A hs'
    have e1 := (h.cfg.hasDerivAt_charge h.velD h.adm h.k_nonneg h.qd h.dat hs x).2
    have e2 := (h.cfg.hasDerivAt_current h.velD h.adm h.k_nonneg h.qd h.dat hs' hA x).2
    have e3 := h.cfg.charge_current h.velD h.adm h.k_nonneg h.qd h.dat hs hA x
    have e4 := hJ1 s x
    rw [cl_eq hs'] at e4
    have e5 : Jx s x = 1 / lam ^ 2 * _ := e4.unique (e2.const_mul (1 / lam ^ 2))
    refine (((hJ2 s x).const_mul (lam ^ 2)).add e1).congr_deriv ?_
    rw [e5, ← mul_assoc, mul_one_div_cancel hl, one_mul, add_comm]
    exact e3
  have hWc : ContinuousOn W (Icc 0 T) := by
    have c1 : Continuous fun s => Vx s x 3 := (h.reg.contx 3).comp (by fun_prop : Continuous fun s : ℝ => (s, x))
    have c2 : Continuous fun s => mom (velW ε 0) (velZ ε) g F ρ (fun _ _ => 1) (cl T s) x :=
      h.cfg.continuous_mom h.adm h.dat h.cfg.vel.obs_one (continuous_cl T) continuous_const fun s => cl_mem h.T_pos.le s
    have c3 : Continuous fun s => lam ^ 2 * Vx s x 3 + mom (velW ε 0) (velZ ε) g F ρ (fun _ _ => 1) (cl T s) x := (continuous_const.mul c1).add c2
    exact c3.continuousOn.congr fun s hs => by simp only [W, cl_eq hs]
  have hW0 : W t = W 0 := by
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1]
    · obtain ⟨s, hs, hs2⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) h1 (hWc.mono (Icc_subset_Icc_right ht.2)) (fun s hs => hW s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have h9 : t - 0 ≠ 0 := by simpa using h1.ne'
      rw [eq_div_iff h9, zero_mul] at hs2
      linarith
  have h2 := h0 x
  simp only [W] at hW0
  linarith

/-- The current across `x` and `z` vanishes. -/
theorem Sol.no_transverse_current (i : Fin n) (hc : Continuous (Function.uncurry (velW ε i.succ))) (hs : VelS (velW ε 0) (velZ ε))
    (heven : ∀ P x w, ρ P (x, flipW i.succ w) = ρ P (x, w)) (t x : ℝ) : mom (velW ε 0) (velZ ε) g F ρ (velW ε i.succ) t x = 0 := by
  have h0 := integral_flip_j (g := g) i.succ (f := fun q => psi (velW ε 0) (velZ ε) F ρ (velW ε i.succ) t x q)
    ((h.cfg.continuous_psi h.adm h.dat (h.velT.obs i)).comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, x, q)))
  have h1 : ∀ q : ℝ × Mom (n + 1), psi (velW ε 0) (velZ ε) F ρ (velW ε i.succ) t x (q.1, flipW i.succ q.2) = -psi (velW ε 0) (velZ ε) F ρ (velW ε i.succ) t x q := fun q => by
    have h2 := h.cfg.dens_transverse hs h.adm i heven q.1 t x q.2
    unfold dens at h2
    simp only [psi, h2, h.velT.odd, neg_mul]
  simp only [h1, integral_neg] at h0
  unfold mom
  linarith

/-- The Vlasov equation in coordinates. -/
theorem Sol.vlasov {t : ℝ} (ht : t ∈ Icc 0 T) (P x : ℝ) (w : Mom (n + 1)) :
    dt (Icc 0 T) (fun s (y : PS n) => dens (velW ε 0) (velZ ε) F ρ P s y) t (x, w)
      + velW ε 0 w (P - F t x 0) * deriv (fun y => dens (velW ε 0) (velZ ε) F ρ P t (y, w)) x
      + ∑ j, (⟨fun t x => F t x 0, fun t x => F t x 3, fun _ _ _ => 0, fun _ _ _ => 0⟩ : Fields1 n).force ε t P x w j
        * dw j (fun w' => dens (velW ε 0) (velZ ε) F ρ P t (x, w')) w = 0 := by
  have hD := h.cfg.hasFDerivAt_dens h.adm h.k_nonneg h.qd h.dat P t (x, w)
  have h1 : dt (Icc 0 T) (fun s (y : PS n) => dens (velW ε 0) (velZ ε) F ρ P s y) t (x, w)
      = -(ddens (velW ε 0) (velZ ε) F ρ P t (x, w) (pField (velW ε 0) (velZ ε) F P t (x, w))) :=
    (h.cfg.hasDerivAt_dens h.adm h.k_nonneg h.qd h.dat P t (x, w)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc h.T_pos t ht)
  have h2 : deriv (fun y => dens (velW ε 0) (velZ ε) F ρ P t (y, w)) x = ddens (velW ε 0) (velZ ε) F ρ P t (x, w) (1, 0) :=
    (hD.comp_hasDerivAt (f := fun y => ((y, w) : PS n)) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x w))).deriv
  have h3 : dw 0 (fun w' => dens (velW ε 0) (velZ ε) F ρ P t (x, w')) w = ddens (velW ε 0) (velZ ε) F ρ P t (x, w) (0, e0 n) := by
    have h4 : HasFDerivAt (fun w' : Mom (n + 1) => ((x, w') : PS n)) (ContinuousLinearMap.inr ℝ ℝ (Mom (n + 1))) w := hasFDerivAt_prodMk_right x w
    have h5 := (hD.comp w h4).hasLineDerivAt (EuclideanSpace.single 0 1)
    rw [dw]
    exact h5.lineDeriv
  have h6 : pField (velW ε 0) (velZ ε) F P t (x, w) = velW ε 0 w (P - F t x 0) • ((1, 0) : PS n) + gam (velZ ε) P (F t x) w • ((0, e0 n) : PS n) := by
    ext <;> simp [pField, rhs]
  have h7 : (⟨fun t x => F t x 0, fun t x => F t x 3, fun _ _ _ => 0, fun _ _ _ => 0⟩ : Fields1 n).force ε t P x w 0 = gam (velZ ε) P (F t x) w := by
    simp only [Fields1.force, Fin.cons_zero, h.dx_A ht, gam]
    simp
  rw [Fin.sum_univ_succ, h7, h1, h2, h3, h6, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Finset.sum_eq_zero fun i _ => by simp [Fields1.force]]
  ring

end

end WeibelThreshold.OptExist
