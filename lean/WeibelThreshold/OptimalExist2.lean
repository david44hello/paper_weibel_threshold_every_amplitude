-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist2.lean - ordinary differential equations: the backward flow is continuously differentiable
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist1

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector field with a continuous derivative `Df` in space and a quadratic remainder with the constant `k`. -/
structure SmoothField (f : ℝ → E → E) (Df : ℝ → E → E →L[ℝ] E) (K : ℝ≥0) (M : ℝ) (k : ℝ) : Prop extends GoodField f K M where
  cont_D : Continuous (Function.uncurry Df)
  norm_D : ∀ s z, ‖Df s z‖ ≤ K
  quad : ∀ s z ζ, ‖f s (z + ζ) - f s z - Df s z ζ‖ ≤ k * ‖ζ‖ ^ 2
  nonneg : 0 ≤ k

/-- If a jointly continuous function has a quadratic remainder that is locally uniform, then its derivative is jointly continuous. -/
theorem continuous_of_quad {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : X → E → F} {D : X → E → E →L[ℝ] F} {B : X → ℝ} (hf : Continuous (Function.uncurry f)) (hB : Continuous B)
    (h : ∀ p z ζ, ‖f p (z + ζ) - f p z - D p z ζ‖ ≤ B p * ‖ζ‖ ^ 2) : Continuous (Function.uncurry D) := by
  refine continuous_clm_apply.2 fun ζ => continuous_iff_continuousAt.2 fun ⟨p₀, z₀⟩ => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro e he
  have hc : 0 < (|B p₀| + 1) * ‖ζ‖ ^ 2 + 1 := by positivity
  set r : ℝ := e / 4 / ((|B p₀| + 1) * ‖ζ‖ ^ 2 + 1) with hr
  have hr0 : 0 < r := by positivity
  have hrle : r * ((|B p₀| + 1) * ‖ζ‖ ^ 2) ≤ e / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith
  -- the difference quotient
  let G : X × E → F := fun q => r⁻¹ • (f q.1 (q.2 + r • ζ) - f q.1 q.2)
  have hG : Continuous G := by
    have h1 : Continuous fun q : X × E => f q.1 (q.2 + r • ζ) := hf.comp (by fun_prop : Continuous fun q : X × E => (q.1, q.2 + r • ζ))
    exact (h1.sub hf).const_smul _
  have hq : ∀ q : X × E, B q.1 ≤ |B p₀| + 1 → ‖G q - D q.1 q.2 ζ‖ ≤ e / 4 := fun q hqB => by
    have h1 := h q.1 q.2 (r • ζ)
    rw [map_smul, norm_smul, Real.norm_of_nonneg hr0.le] at h1
    have h2 : G q - D q.1 q.2 ζ = r⁻¹ • (f q.1 (q.2 + r • ζ) - f q.1 q.2 - r • D q.1 q.2 ζ) := by
      simp only [G]
      rw [smul_sub r⁻¹ (f q.1 (q.2 + r • ζ) - f q.1 q.2), smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    rw [h2, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    calc _ ≤ B q.1 * (r * ‖ζ‖) ^ 2 := h1
      _ ≤ (|B p₀| + 1) * (r * ‖ζ‖) ^ 2 := by gcongr
      _ = r * (r * ((|B p₀| + 1) * ‖ζ‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have h1 : ∀ᶠ q : X × E in 𝓝 (p₀, z₀), B q.1 < |B p₀| + 1 :=
    (hB.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by simpa using (le_abs_self (B p₀)).trans_lt (lt_add_one _))
  have h2 : ∀ᶠ q : X × E in 𝓝 (p₀, z₀), dist (G q) (G (p₀, z₀)) < e / 4 := Metric.tendsto_nhds.1 hG.continuousAt _ (by positivity)
  filter_upwards [h1, h2] with q hq1 hq2
  have h3 := hq q hq1.le
  have h4 := hq (p₀, z₀) (by simpa using (le_abs_self (B p₀)).trans (by linarith))
  rw [dist_eq_norm] at hq2 ⊢
  calc ‖D q.1 q.2 ζ - D p₀ z₀ ζ‖ = ‖-(G q - D q.1 q.2 ζ) + (G q - G (p₀, z₀)) + (G (p₀, z₀) - D p₀ z₀ ζ)‖ := by congr 1; abel
    _ ≤ ‖G q - D q.1 q.2 ζ‖ + ‖G q - G (p₀, z₀)‖ + ‖G (p₀, z₀) - D p₀ z₀ ζ‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
        rw [norm_neg]
    _ < e := by linarith

/-- A quadratic remainder gives the derivative. -/
theorem hasFDerivAt_of_quad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E →L[ℝ] F} {B : ℝ} {z : E}
    (h : ∀ ζ, ‖f (z + ζ) - f z - D ζ‖ ≤ B * ‖ζ‖ ^ 2) : HasFDerivAt f D z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun ζ : E => ‖ζ‖ ^ 2) (Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun ζ => ?_)) ?_
  · simpa using h ζ
  · exact Asymptotics.isLittleO_norm_pow_id one_lt_two

variable [CompleteSpace E] {f : ℝ → E → E} {Df : ℝ → E → E →L[ℝ] E} {K : ℝ≥0} {M k : ℝ}

/-- The derivative of the flow in the initial data: the solution of the linearized equation. -/
noncomputable def dtraj (f : ℝ → E → E) (Df : ℝ → E → E →L[ℝ] E) (t : ℝ) (z : E) : ℝ → E →L[ℝ] E :=
  traj (fun s (Y : E →L[ℝ] E) => (Df s (traj f t z s)).comp Y) t (ContinuousLinearMap.id ℝ E)

namespace SmoothField

variable (h : SmoothField f Df K M k)
include h

theorem linear_goodField (t : ℝ) (z : E) : GoodField (fun s (Y : E →L[ℝ] E) => (Df s (traj f t z s)).comp Y) K 0 where
  cont := by
    have h1 : Continuous (traj f t z) := continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_traj t z s).continuousAt
    exact (h.cont_D.comp (continuous_fst.prodMk (h1.comp continuous_fst))).clm_comp continuous_snd
  lip s := LipschitzWith.of_dist_le_mul fun Y Y' => by
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (h.norm_D _ _) (norm_nonneg _))
  bdd s := by simp

/-- The remainder solves the linearized equation with a quadratic source. -/
theorem hasDerivAt_remainder (t : ℝ) (z ζ : E) (s : ℝ) :
    HasDerivAt (fun s => traj f t (z + ζ) s - traj f t z s - dtraj f Df t z s ζ)
      (f s (traj f t (z + ζ) s) - f s (traj f t z s) - Df s (traj f t z s) (dtraj f Df t z s ζ)) s := by
  have h1 := (h.linear_goodField t z).hasDerivAt_traj t (ContinuousLinearMap.id ℝ E) s
  have h2 := h1.clm_apply (hasDerivAt_const s ζ)
  exact (((h.hasDerivAt_traj t (z + ζ) s).sub (h.hasDerivAt_traj t z s)).sub h2).congr_deriv (by simp [dtraj])

theorem norm_remainder_deriv (t : ℝ) (z ζ : E) (s : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ z ζ, ‖f s (z + ζ) - f s z - Df s z ζ‖ ≤ q * ‖ζ‖ ^ 2) :
    ‖f s (traj f t (z + ζ) s) - f s (traj f t z s) - Df s (traj f t z s) (dtraj f Df t z s ζ)‖ ≤
      K * ‖traj f t (z + ζ) s - traj f t z s - dtraj f Df t z s ζ‖ + q * (Real.exp (K * |s - t|) * ‖ζ‖) ^ 2 := by
  set a := traj f t (z + ζ) s
  set b := traj f t z s
  set c := dtraj f Df t z s ζ
  have h1 := hq b (a - b)
  rw [add_sub_cancel] at h1
  have h2 : ‖a - b‖ ≤ Real.exp (K * |s - t|) * ‖ζ‖ := by simpa using h.norm_traj_sub_le t s (z + ζ) z
  have h3 : ‖Df s b (a - b - c)‖ ≤ K * ‖a - b - c‖ := (Df s b).le_of_opNorm_le (h.norm_D s b) _
  calc _ = ‖Df s b (a - b - c) + (f s a - f s b - Df s b (a - b))‖ := by rw [map_sub (Df s b) (a - b) c]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h3 (h1.trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hq0

theorem remainder_self (t : ℝ) (z ζ : E) : traj f t (z + ζ) t - traj f t z t - dtraj f Df t z t ζ = 0 := by
  rw [h.traj_self, h.traj_self, dtraj, (h.linear_goodField t z).traj_self]
  simp

/-- Quadratic remainder of the flow, with a constant bound. -/
theorem quad_abs (t s : ℝ) (z ζ : E) : ‖traj f t (z + ζ) s - traj f t z s - dtraj f Df t z s ζ‖ ≤
    (Real.exp (K * |s - t|) * (k * Real.exp (K * |s - t|) ^ 2 * |s - t|)) * ‖ζ‖ ^ 2 := by
  have hk : 0 ≤ k := h.nonneg
  have h1 := gron_abs (f := fun s => traj f t (z + ζ) s - traj f t z s - dtraj f Df t z s ζ) (Λ := K) (c := k * (Real.exp (K * |s - t|) * ‖ζ‖) ^ 2) (t := t) (s := s)
    K.2 (by positivity) (h.hasDerivAt_remainder t z ζ) (fun r hr => by
      refine (h.norm_remainder_deriv t z ζ r hk (h.quad r)).trans (add_le_add_right ?_ _)
      have h2 : |r - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc hr
      have h4 := K.2
      gcongr)
  rw [h.remainder_self, norm_zero, zero_add] at h1
  exact h1.trans (le_of_eq (by ring))

/-- Quadratic remainder of the backward flow from `t` to `0`, with a source that depends on time. -/
theorem quad_back {I k₂ : ℝ → ℝ} (hI : ∀ s, HasDerivAt I (k₂ s) s) (hk : ∀ s, 0 ≤ k₂ s) {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ s ∈ Icc 0 t, ∀ z ζ, ‖f s (z + ζ) - f s z - Df s z ζ‖ ≤ k₂ s * ‖ζ‖ ^ 2) (z ζ : E) :
    ‖traj f t (z + ζ) 0 - traj f t z 0 - dtraj f Df t z 0 ζ‖ ≤ Real.exp (K * t) ^ 3 * (I t - I 0) * ‖ζ‖ ^ 2 := by
  have h1 := gron_back (f := fun s => traj f t (z + ζ) s - traj f t z s - dtraj f Df t z s ζ) (Λ := K) (I := fun s => I s * (Real.exp (K * t) * ‖ζ‖) ^ 2)
    (I' := fun s => k₂ s * (Real.exp (K * t) * ‖ζ‖) ^ 2) K.2 (h.hasDerivAt_remainder t z ζ) (fun s => (hI s).mul_const _)
    (fun s => mul_nonneg (hk s) (sq_nonneg _)) (fun s hs => by
      refine (h.norm_remainder_deriv t z ζ s (hk s) (hq s hs)).trans (add_le_add_right ?_ _)
      have h2 : |s - t| ≤ t := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h3 := hk s
      have h4 := K.2
      gcongr) ht
  simp only [h.remainder_self, norm_zero, zero_add] at h1
  exact h1.trans (le_of_eq (by ring))

theorem hasFDerivAt_traj (t s : ℝ) (z : E) : HasFDerivAt (fun z => traj f t z s) (dtraj f Df t z s) z :=
  hasFDerivAt_of_quad fun ζ => h.quad_abs t s z ζ

theorem continuous_dtraj [FiniteDimensional ℝ E] (s : ℝ) : Continuous fun q : ℝ × E => dtraj f Df q.1 q.2 s :=
  continuous_of_quad (f := fun t z => traj f t z s) (D := fun t z => dtraj f Df t z s) (h.continuous_traj s)
    (B := fun t => Real.exp (K * |s - t|) * (k * Real.exp (K * |s - t|) ^ 2 * |s - t|)) (by fun_prop) (fun t z ζ => h.quad_abs t s z ζ)

end SmoothField

/-- The backward flow for short times. -/
theorem GoodField.hasDerivAt_traj_start (h : GoodField f K M) (t₀ : ℝ) (z : E) : HasDerivAt (fun t => traj f t z t₀) (-f t₀ z) t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (h.cont.continuousAt (x := (t₀, z))) e he
  have h1 : Tendsto (fun r : ℝ => Real.exp (K * r) * ((M + K * ‖z‖) * r)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => Real.exp (K * r) * ((M + K * ‖z‖) * r) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hδ))
  filter_upwards [Metric.ball_mem_nhds t₀ (lt_min hδ hr)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at ht
  have hd : ∀ s ∈ uIcc t t₀, HasDerivWithinAt (fun s => traj f t z s - (s - t₀) • f t₀ z) (f s (traj f t z s) - f t₀ z) (uIcc t t₀) s := fun s _ => by
    exact ((h.hasDerivAt_traj t z s).sub (((hasDerivAt_id s).sub_const t₀).smul_const (f t₀ z))).hasDerivWithinAt.congr_deriv (by simp)
  have hb : ∀ s ∈ uIcc t t₀, ‖f s (traj f t z s) - f t₀ z‖ ≤ e := fun s hs => by
    have h2 : |s - t₀| ≤ |t - t₀| := by
      have := abs_sub_right_of_mem_uIcc hs
      rwa [abs_sub_comm, abs_sub_comm t₀ t] at this
    have h3 : |s - t| ≤ |t - t₀| := by
      have := abs_sub_left_of_mem_uIcc hs
      rwa [abs_sub_comm t₀ t] at this
    have h4 : ‖traj f t z s - z‖ < δ := by
      have hM : 0 ≤ M := (norm_nonneg _).trans (h.bdd 0)
      have hK := K.2
      refine (h.norm_traj_sub_self_le t s z).trans_lt (lt_of_le_of_lt ?_ (hr' (y := |t - t₀|) (by simpa using ht.2)))
      gcongr
    have h5 : dist (s, traj f t z s) (t₀, z) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
      exact ⟨h2.trans_lt ht.1, h4⟩
    exact (dist_eq_norm (f s (traj f t z s)) (f t₀ z) ▸ hδ' h5).le
  have h6 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [h.traj_self, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, abs_sub_comm] at h6
  rw [h.traj_self, Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) h6
  congr 1
  rw [smul_neg]
  abel

namespace SmoothField

variable (h : SmoothField f Df K M k)
include h

theorem hasDerivAt_traj_time (t₀ s : ℝ) (z : E) : HasDerivAt (fun t => traj f t z s) (-(dtraj f Df t₀ z s (f t₀ z))) t₀ := by
  have h1 : (fun t => traj f t z s) = fun t => traj f t₀ (traj f t z t₀) s := by
    funext t
    rw [h.traj_traj]
  have h2 : HasFDerivAt (fun z => traj f t₀ z s) (dtraj f Df t₀ z s) (traj f t₀ z t₀) := by
    rw [h.traj_self]
    exact h.hasFDerivAt_traj t₀ s z
  have h3 := h2.comp_hasDerivAt (f := fun t => traj f t z t₀) t₀ (h.hasDerivAt_traj_start t₀ z)
  rw [h1]
  exact h3.congr_deriv (by rw [map_neg])

/-- The backward flow is `C¹` in time and in the final point. -/
theorem hasFDerivAt_flow [FiniteDimensional ℝ E] (s : ℝ) (q : ℝ × E) : HasFDerivAt (fun q : ℝ × E => traj f q.1 q.2 s)
    (((1 : ℝ →L[ℝ] ℝ).smulRight (-(dtraj f Df q.1 q.2 s (f q.1 q.2)))).coprod (dtraj f Df q.1 q.2 s)) q := by
  have hD := h.continuous_dtraj s
  have h1 : Continuous fun q : ℝ × E => (1 : ℝ →L[ℝ] ℝ).smulRight (-(dtraj f Df q.1 q.2 s (f q.1 q.2))) := by
    refine continuous_clm_apply.2 fun r => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    exact ((hD.clm_apply h.cont).neg).const_smul r
  exact (hasStrictFDerivAt_uncurry_coprod (u := q) (f := fun t z => traj f t z s) (f₁ := fun t z => (1 : ℝ →L[ℝ] ℝ).smulRight (-(dtraj f Df t z s (f t z))))
    (f₂ := fun t z => dtraj f Df t z s) (Eventually.of_forall fun v => (h.hasDerivAt_traj_time v.1 s v.2).hasFDerivAt)
    (Eventually.of_forall fun v => h.hasFDerivAt_traj v.1 s v.2) h1.continuousAt hD.continuousAt).hasFDerivAt

theorem contDiff_flow [FiniteDimensional ℝ E] (s : ℝ) : ContDiff ℝ 1 fun q : ℝ × E => traj f q.1 q.2 s := by
  have hD := h.continuous_dtraj s
  refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, fun q => h.hasFDerivAt_flow s q⟩
  refine continuous_clm_apply.2 fun ⟨r, v⟩ => ?_
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
  exact (((hD.clm_apply h.cont).neg).const_smul r).add (hD.clm_apply continuous_const)

end SmoothField

/-- A good field with a quadratic remainder is a smooth field. -/
theorem GoodField.smoothField [FiniteDimensional ℝ E] (h : GoodField f K M) (hk : 0 ≤ k) (hq : ∀ s z, ∃ D : E →L[ℝ] E, ∀ ζ, ‖f s (z + ζ) - f s z - D ζ‖ ≤ k * ‖ζ‖ ^ 2) :
    SmoothField f (fun s => fderiv ℝ (f s)) K M k := by
  have h1 : ∀ s z ζ, ‖f s (z + ζ) - f s z - fderiv ℝ (f s) z ζ‖ ≤ k * ‖ζ‖ ^ 2 := fun s z ζ => by
    obtain ⟨D, hD⟩ := hq s z
    rw [(hasFDerivAt_of_quad hD).fderiv]
    exact hD ζ
  exact { h with
    cont_D := continuous_of_quad (f := f) (D := fun s => fderiv ℝ (f s)) h.cont (B := fun _ => k) continuous_const h1
    norm_D := fun s z => norm_fderiv_le_of_lipschitz ℝ (h.lip s)
    quad := h1
    nonneg := hk }

end WeibelThreshold.OptExist
