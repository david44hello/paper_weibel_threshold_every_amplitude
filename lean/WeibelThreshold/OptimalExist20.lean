-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist20.lean - the starts satisfy the assumptions of the construction: initial fields and moments of the uniform state
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist16
public import WeibelThreshold.OptimalExist19

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Initial fields -/

theorem Ini.mono {η η' K₀ K₀' : ℝ} {e : ℝ → ℝ} (h : Ini η K₀ e) (h1 : η ≤ η') (h2 : K₀ ≤ K₀') : Ini η' K₀' e :=
  ⟨h.cont, fun x => (h.le x).trans h1, fun x k => (h.lip x k).trans (by gcongr), h.qq.mono h2⟩

/-- A function with a bounded and Lipschitz continuous derivative. -/
theorem ini_of_deriv {f f' : ℝ → ℝ} {m η : ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ m) (hl : ∀ x k, |f' (x + k) - f' x| ≤ m * |k|)
    (hf : ∀ x, |f x| ≤ η) (hm : m ≤ η) : Ini η m f where
  cont := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  le := hf
  lip x k := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := m) (fun x _ => (h x).hasDerivWithinAt) (fun x _ => hb x)
      (mem_univ x) (mem_univ (x + k))
    rw [add_sub_cancel_left] at h1
    exact h1.trans (by rw [Real.norm_eq_abs]; gcongr)
  qq := by
    refine QD.qq fun x => ⟨f' x, fun k => ?_⟩
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hb x)
    have h1 := (convex_uIcc x (x + k)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => f y - y * f' x) (f' := fun y => f' y - 1 * f' x) (C := m * |k|)
      (fun y _ => ((h y).sub ((hasDerivAt_id y).mul_const (f' x))).hasDerivWithinAt) (fun y hy => by
        have h2 := hl x (y - x)
        rw [add_sub_cancel] at h2
        rw [one_mul]
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ hm0)
        have h3 := abs_sub_left_of_mem_uIcc hy
        rwa [add_sub_cancel_left] at h3) left_mem_uIcc right_mem_uIcc
    have h4 : f (x + k) - (x + k) * f' x - (f x - x * f' x) = f (x + k) - f x - k • f' x := by rw [smul_eq_mul]; ring
    rw [h4, add_sub_cancel_left, Real.norm_eq_abs k, mul_assoc, ← sq, sq_abs] at h1
    exact h1

theorem periodic_bound {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f L) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨x', hx', hxx⟩ := hper.exists_mem_Ico₀ hL x
  rw [hxx]
  exact (hB x' ⟨hx'.1, hx'.2.le⟩).trans (le_max_left _ _)

theorem periodic_deriv {L : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f L) : Function.Periodic (deriv f) L := fun x => by
  have h1 : (fun y => f (y + L)) = f := funext hper
  rw [← deriv_comp_add_const f L x, h1]

/-- The initial field `E_z` with a small amplitude. -/
theorem ini_smooth {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, |a| ≤ 1 → Ini (|a| * B) B fun x => a * f x := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  obtain ⟨B0, h00, h0⟩ := periodic_bound hL hf.continuous hper
  obtain ⟨B1, h10, h1⟩ := periodic_bound hL hf1.continuous (periodic_deriv hper)
  obtain ⟨B2, h20, h2⟩ := periodic_bound hL hf2.continuous (periodic_deriv (periodic_deriv hper))
  have hB : 0 ≤ B0 + B1 + B2 := by positivity
  refine ⟨B0 + B1 + B2, hB, fun a ha => ?_⟩
  refine Ini.mono (ini_of_deriv (f' := fun x => a * deriv f x) (m := |a| * (B0 + B1 + B2)) (fun x => ?_) (fun x => ?_) (fun x k => ?_) (fun x => ?_) le_rfl) le_rfl
    (mul_le_of_le_one_left hB ha)
  · exact ((hf.differentiable (by simp) x).hasDerivAt).const_mul a
  · rw [abs_mul]; gcongr; linarith [h1 x]
  · have h3 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv f) (f' := deriv (deriv f)) (C := B2)
      (fun x _ => ((hf1.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt) (fun x _ => h2 x) (mem_univ x) (mem_univ (x + k))
    rw [add_sub_cancel_left] at h3
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg a)
    rw [Real.norm_eq_abs]
    gcongr
    linarith
  · rw [abs_mul]; gcongr; linarith [h0 x]

/-- The field from Gauss's law. -/
theorem ini_primitive {L m : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ m) (hl : ∀ x k, |f (x + k) - f x| ≤ m * |k|)
    (hper : Function.Periodic (fun x => ∫ r in (0 : ℝ)..x, f r) L) : Ini (m * (L + 1)) m fun x => ∫ r in (0 : ℝ)..x, f r := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hb 0)
  refine ini_of_deriv (f' := f) (fun x => ?_) hb hl (fun x => ?_) (by nlinarith)
  · exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  · obtain ⟨x', hx', hxx⟩ := hper.exists_mem_Ico₀ hL x
    have h1 : (∫ r in (0 : ℝ)..x, f r) = ∫ r in (0 : ℝ)..x', f r := hxx
    rw [h1]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x') (C := m) (f := f) fun r _ => hb r
    rw [sub_zero, abs_of_nonneg hx'.1] at h2
    refine h2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hx'.2]) hm

/-! ### Integrals over the canonical momentum -/

/-- The weight is integrable, if the canonical momentum has an exponential moment. -/
theorem integrable_wt {g : Measure ℝ} [SFinite g] {a : ℝ} (hg : Integrable (fun P : ℝ => Real.exp (a * |P|)) g) {β KG : ℝ} (hβ : 0 < β) :
    Integrable (wt (n := n) β (a / 12) fun P => KG * Real.exp (a / 2 * |P|)) (g.prod volume) := by
  have h1 : Integrable fun w : Mom (n + 1) => (1 + ‖w‖) * Real.exp (-β * ‖w‖) := by
    refine ((integrable_exp_neg_norm (volume : Measure (Mom (n + 1))) (half_pos hβ)).const_mul ((1 + 4 / β) ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (poly_exp_le hβ (norm_nonneg w))
    gcongr
    exact le_self_pow₀ (by linarith [norm_nonneg w]) (by norm_num)
  refine ((hg.const_mul (KG * Real.exp a)).mul_prod h1).congr (Eventually.of_forall fun q => ?_)
  unfold wt
  have h2 : Real.exp (a / 12 * (2 + |q.1|)) ^ 6 = Real.exp a * Real.exp (a / 2 * |q.1|) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h3 : Real.exp (a * |q.1|) = Real.exp (a / 2 * |q.1|) * Real.exp (a / 2 * |q.1|) := by rw [← Real.exp_add]; congr 1; ring
  simp only [h2, h3]
  ring

/-- The mean of the canonical momentum of nonrelativistic beams is the mean drift. -/
theorem mean_momentum_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hu : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 := by
  have hE := energyLaw_NR d hb
  have := beamMomentum_isProbability hE (Eventually.of_forall (beamFinite_NR d hb) : ∀ᵐ u ∂ν, _)
  have h1 : Integrable (fun P : ℝ => P) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) := by
    refine ((integrable_sq_beamMomentum_NR d hb hu).add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  refine (integral_beamMomentum (φ := fun P => P) hE measurable_id h1).2.trans ?_
  have hb2 : 0 < b / 2 := half_pos hb
  have hgi := integrable_exp_neg_mul_sq hb2
  have hg1 : Integrable fun y : ℝ => y * Real.exp (-(b / 2) * y ^ 2) := integrable_mul_exp_neg_mul_sq hb2
  have hodd : ∫ y : ℝ, y * Real.exp (-(b / 2) * y ^ 2) = 0 := by
    have h2 := integral_neg_eq_self (fun y : ℝ => y * Real.exp (-(b / 2) * y ^ 2)) volume
    have h3 : (fun y : ℝ => -y * Real.exp (-(b / 2) * (-y) ^ 2)) = fun y => -(y * Real.exp (-(b / 2) * y ^ 2)) := funext fun y => by rw [neg_sq]; ring
    rw [h3, integral_neg] at h2
    linarith
  have h4 : ∀ u : ℝ, ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P = u * (√(b / (2 * π)) * √(π / (b / 2))) := fun u => by
    have h5 : ∀ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P
        = (fun y => √(b / (2 * π)) * (y * Real.exp (-(b / 2) * y ^ 2)) + √(b / (2 * π)) * u * Real.exp (-(b / 2) * y ^ 2)) (P - u) := fun P => by
      rw [beamDensity_NR d hb]
      simp only
      ring
    simp only [h5]
    rw [integral_sub_right_eq_self (fun y => √(b / (2 * π)) * (y * Real.exp (-(b / 2) * y ^ 2)) + √(b / (2 * π)) * u * Real.exp (-(b / 2) * y ^ 2)) u,
      integral_add (hg1.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul, hodd, integral_gaussian]
    ring
  simp only [h4]
  rw [integral_mul_const, hν0, zero_mul]

section
variable {ε : Mom (n + 1) → ℝ → ℝ} {b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem beams_prob (hb : 0 < b) (hε : ε = energyNR ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) :
    IsProbabilityMeasure (beamMomentum (volume : Measure (Mom (n + 1))) ε b ν) := by
  rcases hε with rfl | ⟨rfl, δ₀, hδ₀, hu⟩
  · exact beamMomentum_isProbability (energyLaw_NR _ hb) (Eventually.of_forall (beamFinite_NR _ hb))
  · exact beamMomentum_isProbability (energyLaw_Rel _ hb) (hu.mono fun u hu => beamFinite_Rel _ hb (by linarith))

/-- The uniform state carries no current along `z`. -/
theorem no_current_z (hb : 0 < b) (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    ∫ q : ℝ × Mom (n + 1), velZ ε q.2 q.1 * gibbsAt volume ε b q.1 q.2 ∂(beamMomentum (volume : Measure (Mom (n + 1))) ε b ν).prod volume = 0 := by
  have hgp := beams_prob (n := n) hb (hε.imp_left And.left)
  have hE : EnergyLaw volume ε b := by
    rcases hε with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [energyLaw_NR _ hb, energyLaw_Rel _ hb]
  obtain ⟨S, hU⟩ : ∃ S, UniformFacts n ε b (beamMomentum (volume : Measure (Mom (n + 1))) ε b ν) S := by
    rcases hε with ⟨rfl, hu⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
    · exact ⟨_, uniformFacts_NR n hb (integrable_sq_beamMomentum_NR _ hb hu) (mean_momentum_NR _ hb hu hν0)⟩
    · exact ⟨_, uniformFacts_Rel n hb (hu.mono fun u hu => by linarith) hν0⟩
  have h1 := integral_withDensity_eq_integral_toReal_smul (μ := (beamMomentum (volume : Measure (Mom (n + 1))) ε b ν).prod (volume : Measure (Mom (n + 1))))
    (measurable_uniformDensity hE).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun q => velZ ε q.2 q.1)
  simp only [ENNReal.toReal_ofReal (uniformDensity_nonneg hE _), smul_eq_mul] at h1
  have h2 := h1.symm.trans hU.mean_z
  refine (integral_congr_ae (Eventually.of_forall fun q => ?_)).trans h2
  exact mul_comm _ _

/-- The uniform state carries no current along `x`. -/
theorem no_current_x {g : Measure ℝ} [SFinite g] (hε : ε = energyNR ∨ ε = energyRel) (hc : Continuous fun q : ℝ × Mom (n + 1) => gibbsAt volume ε b q.1 q.2) :
    ∫ q : ℝ × Mom (n + 1), velW ε 0 q.2 q.1 * gibbsAt volume ε b q.1 q.2 ∂g.prod volume = 0 := by
  have hv : Continuous fun q : ℝ × Mom (n + 1) => velW ε 0 q.2 q.1 := ((tame_vel hε).1 0).continuous.comp continuous_swap
  have h1 := integral_flip_j (g := g) 0 (f := fun q => velW ε 0 q.2 q.1 * gibbsAt volume ε b q.1 q.2) (hv.mul hc)
  have h2 : ∀ q : ℝ × Mom (n + 1), velW ε 0 (flipW 0 q.2) q.1 * gibbsAt volume ε b q.1 (flipW 0 q.2) = -(velW ε 0 q.2 q.1 * gibbsAt volume ε b q.1 q.2) := fun q => by
    rw [velW_flip hε]
    simp [gibbsAt, OptStart.energy_flipW hε]
  simp only [h2, integral_neg] at h1
  linarith

end

end WeibelThreshold.OptExist
