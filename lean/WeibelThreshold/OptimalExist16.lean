-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist16.lean - all conditions of a classical solution, for admissible starts close to a uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist15

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

theorem dt_zero {I : Set ℝ} (t x : ℝ) : dt I (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) t x = 0 := by simp [dt]

theorem dx_zero (t x : ℝ) : dx (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) t x = 0 := by simp [dx]

/-- **Existence for admissible starts close to a uniform state.** The constants have to be chosen as in `Cfg` and `Tun`. -/
theorem exists_solution {ε : Mom (n + 1) → ℝ → ℝ} {vp : Mom (n + 1) → ℝ → ℝ} {C T θ β κ₀ μ K₂ η K₀ L lam : ℝ} {G : ℝ → ℝ} {g : Measure ℝ} [SFinite g]
    {s : Start1 n} (hs : s.Admissible ε g L lam) (hT : 0 < T) (hL : 0 < L) (hlam : 0 < lam) (hβ : 0 < β)
    (hc : Cfg C T θ (κ₀ * Real.exp (μ * T)) β G (velW ε 0) (velZ ε) g) (ht : Tun C T θ β G g n (1 / lam ^ 2) κ₀ μ K₂ η K₀)
    (hd : VelD C (velW ε 0) (velZ ε) vp) (hvs : VelS (velW ε 0) (velZ ε)) (hvt : VelT C ε) (hvc : ∀ i : Fin n, Continuous (Function.uncurry (velW ε i.succ)))
    {f₀ : ℝ → Mom (n + 1) → ℝ} (hn : Near η β G (velW ε 0) (velZ ε) g (fun P (z : PS n) => s.ρ₀ (P, z)) f₀) (hz : Ini η K₀ s.ez) (hx : Ini η K₀ s.ex) :
    ∃ (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), IsSolution1 ε g L lam (Icc 0 T) Φ ρ ∧ s.Continues g (Icc 0 T) Φ ρ := by
  obtain ⟨F, hF, hfix⟩ := ht.exists_fields hc hn hz hx
  obtain ⟨V, Vx, hreg⟩ := ht.regular hc hn.dat hz hx hF hfix
  set ρ₀ : ℝ → PS n → ℝ := fun P z => s.ρ₀ (P, z) with hρ₀
  have h : Sol ε vp C T θ β κ₀ μ K₂ η K₀ lam G g ρ₀ F V Vx := ⟨hc, ht, hd, hvt, hn.dat, hT, hlam, hF, hreg⟩
  have hA := h.adm
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hU := uniqueDiffOn_Icc hT
  -- symmetries of the start
  have hρper : shR L ρ₀ = ρ₀ := by
    funext P z
    have h1 : z + ((L, 0) : PS n) = (z.1 + L, z.2) := by ext <;> simp
    simp only [shR, h1, hρ₀]
    exact hs.periodic_ρ P z.1 z.2
  have hper : shF L F = F := ht.periodic hc hn hF hfix hs.periodic_ez hs.periodic_ex hρper
  have hre : reF F = F := ht.reflect hc hn hF hfix hvs hs.even_ez hs.odd_ex hs.even_ρ
  have hperF : ∀ t x, F t (x + L) = F t x := fun t x => congrFun (congrFun hper t) x
  have hreF : ∀ t x, F t (-x) = rv (F t x) := fun t x => by
    have h1 := congrFun (congrFun hre t) (-x)
    rw [← h1, reF, neg_neg]
  -- the fields at the start
  have hF0 : ∀ x, F 0 x = ini s.ez s.ex 0 x := fun x => by
    conv_lhs => rw [← hfix]
    funext j
    simp [fmap, cl_eq h0I]
  -- the density
  have hdens0 : ∀ P (z : PS n), dens (velW ε 0) (velZ ε) F ρ₀ P 0 z = s.ρ₀ (P, z) := fun P z => by
    simp only [dens, bk, (hc.good hA P).traj_self, hρ₀]
  have hdper : ∀ P t x w, dens (velW ε 0) (velZ ε) F ρ₀ P t (x + L, w) = dens (velW ε 0) (velZ ε) F ρ₀ P t (x, w) := fun P t x w => by
    have h6 := hc.bk_shift hA L P t (x, w)
    rw [hper] at h6
    have h7 := congrFun (congrFun hρper P) (bk (velW ε 0) (velZ ε) F P t (x, w))
    simp only [shR, h6] at h7
    have h8 : ((x, w) : PS n) + (L, 0) = (x + L, w) := by simp
    rwa [h8] at h7
  have hdtr : ∀ (i : Fin n) P t x w, dens (velW ε 0) (velZ ε) F ρ₀ P t (x, flipW i.succ w) = dens (velW ε 0) (velZ ε) F ρ₀ P t (x, w) := fun i P t x w =>
    hc.dens_transverse hvs hA i (fun P x w => hs.even_ρ_transverse i P x w) P t x w
  have hdre : ∀ P t x w, dens (velW ε 0) (velZ ε) F ρ₀ P t (-x, flipW 0 w) = dens (velW ε 0) (velZ ε) F ρ₀ P t (x, w) := fun P t x w => by
    have h1 := hc.dens_reflect hvs hA (ρ := ρ₀) (by rw [hre]; exact hA) hs.even_ρ P t x w
    rwa [hre] at h1
  -- Gauss's law at the start
  have hgauss0 : ∀ x, lam ^ 2 * Vx 0 x 3 = 1 - mom (velW ε 0) (velZ ε) g F ρ₀ (fun _ _ => 1) 0 x := fun x => by
    have h1 : Vx 0 x 3 = deriv s.ex x := by
      have h2 : HasDerivAt s.ex (Vx 0 x 3) x := (hreg.dx 0 x 3).congr_of_eventuallyEq (Eventually.of_forall fun y => by
        have h3 := congrFun (hreg.eq 0 h0I y) 3
        rw [hF0] at h3
        exact h3.symm)
      exact h2.deriv.symm
    have h2 : mom (velW ε 0) (velZ ε) g F ρ₀ (fun _ _ => 1) 0 x = moment g (fun _ => 0) s.ρ₀ (fun _ _ => 1) x := by
      unfold mom moment
      congr 1
      funext ⟨P, w⟩
      have := hdens0 P (x, w)
      unfold dens at this
      simp only [psi, this]
    rw [h1, h2]
    exact hs.gauss x
  let Φ : Fields1 n := ⟨fun t x => F t x 0, fun t x => F t x 3, fun _ _ _ => 0, fun _ _ _ => 0⟩
  let ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ := fun t z => dens (velW ε 0) (velZ ε) F ρ₀ z.1 t z.2
  have hl : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
  have hint : ∀ φ, Obs C φ → ∀ t ∈ Icc 0 T, ∀ x, MomentFinite g (Φ.A t) (ρ t) φ x := fun φ hφ t ht' x => hc.integrable_psi hA hn.dat hφ ht' x
  have hzero : C1On (Icc 0 T) (fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) := contDiffOn_const
  refine ⟨Φ, ρ, ?_, ?_⟩
  · exact
      { zero_mem := h0I
        interval := ordConnected_Icc
        nontrivial := ⟨0, h0I, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
        smooth_A := c1On_of_eq (h.eqV 0) (hreg.c1 0)
        smooth_Ez := c1On_of_eq h.eq_dt (((hreg.c1 1).add (hreg.c1 2)).div_const 2)
        smooth_By := c1On_of_eq h.eq_dx (((hreg.c1 1).sub (hreg.c1 2)).div_const 2)
        smooth_Ex := c1On_of_eq (h.eqV 3) (hreg.c1 3)
        smooth_Et := fun _ => hzero
        smooth_Bt := fun _ => hzero
        periodic_A := fun t _ x => congrFun (hperF t x) 0
        periodic_Ex := fun t _ x => congrFun (hperF t x) 3
        periodic_Et := fun _ _ _ _ => rfl
        periodic_Bt := fun _ _ _ _ => rfl
        periodic_ρ := Eventually.of_forall fun P t _ x w => hdper P t x w
        measurable := by
          have h1 : Continuous (Function.uncurry ρ) :=
            (hc.continuous_dens hA hn.dat).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × Mom (n + 1) => (q.2.1, q.1, q.2.2))
          exact h1.measurable
        nonneg := fun t _ z => hs.state.nonneg _
        smooth_ρ := Eventually.of_forall fun P => (hc.contDiff_dens hA h.k_nonneg h.qd hn.dat P).contDiffOn
        mass := by
          filter_upwards [hs.state.mass] with P hP t ht'
          have h1 := hc.mass_eq hd hA h.k_nonneg h.qd hn.dat hβ hL (fun t ht' x => h.hasDerivAt_A ht' x) hper hρper P ht'
          refine h1.trans ?_
          simp only [hdens0]
          exact hP
        charge_finite := hint _ hc.vel.obs_one
        current_finite := fun t ht' x => ⟨hint _ hc.vel.obs_vz t ht' x, fun j => by
          refine Fin.cases ?_ (fun i => ?_) j
          · exact hint _ hc.vel.obs_v t ht' x
          · exact hint _ (hvt.obs i) t ht' x⟩
        vlasov := Eventually.of_forall fun P t ht' x w => h.vlasov ht' P x w
        faraday := fun i t _ x => by
          change dt _ (fun _ _ => (0 : ℝ)) t x = -dx (fun _ _ => (0 : ℝ)) t x
          rw [dt_zero, dx_zero, neg_zero]
        ampere_z := fun t ht' x => by
          have h1 := h.wave ht' x
          change lam ^ 2 * (dt (Icc 0 T) (dt (Icc 0 T) fun t x => F t x 0) t x - dx (dx fun t x => F t x 0) t x) = _
          rw [h1, ← mul_assoc, mul_one_div_cancel hl, one_mul]
          rfl
        ampere_x := fun t ht' x => by
          have h1 := h.dt_E ht' x
          change lam ^ 2 * dt (Icc 0 T) (fun t x => F t x 3) t x = _
          rw [h1, ← mul_assoc, mul_one_div_cancel hl, one_mul]
          rfl
        ampere_t := fun i t _ x => by
          have h1 := h.no_transverse_current i (hvc i) hvs (fun P x w => hs.even_ρ_transverse i P x w) t x
          change lam ^ 2 * (dt _ (fun _ _ => (0 : ℝ)) t x + dx (fun _ _ => (0 : ℝ)) t x) = _
          rw [dt_zero, dx_zero, add_zero, mul_zero]
          exact h1.symm
        gauss := fun t ht' x => h.gauss hgauss0 ht' x
        finite_energy := by
          refine hs.state.finite_energy.congr (Eventually.of_forall fun z => ?_)
          have h1 : F 0 z.2.1 0 = 0 := by rw [hF0]; rfl
          change _ = ε z.2.2 (z.1 - F 0 z.2.1 0) * dens (velW ε 0) (velZ ε) F ρ₀ z.1 0 z.2
          rw [h1, hdens0]
        finite_entropy := by
          refine hs.state.finite_entropy.congr (Eventually.of_forall fun z => ?_)
          change _ = dens (velW ε 0) (velZ ε) F ρ₀ z.1 0 z.2 * Real.log (dens (velW ε 0) (velZ ε) F ρ₀ z.1 0 z.2)
          rw [hdens0] }
  · exact
      { start_ρ := Eventually.of_forall fun P x w => hdens0 P (x, w)
        start_A := fun x => by change F 0 x 0 = 0; rw [hF0]; rfl
        start_ez := fun x => by
          change dt (Icc 0 T) (fun t x => F t x 0) 0 x = s.ez x
          rw [h.dt_A h0I, hF0]
          simp [ini]
        start_ex := fun x => by change F 0 x 3 = s.ex x; rw [hF0]; rfl
        even_ρ := Eventually.of_forall fun P t _ x w => hdre P t x w
        even_ρ_transverse := fun i => Eventually.of_forall fun P t _ x w => hdtr i P t x w
        even_A := fun t _ x => by change F t (-x) 0 = F t x 0; rw [hreF]; rfl
        odd_Ex := fun t _ x => by change F t (-x) 3 = -F t x 3; rw [hreF]; rfl
        no_Et := fun _ _ _ _ => rfl
        no_Bt := fun _ _ _ _ => rfl }

end WeibelThreshold.OptExist
