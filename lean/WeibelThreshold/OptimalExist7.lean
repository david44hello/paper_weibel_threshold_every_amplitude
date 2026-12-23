-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist7.lean - the class of fields and the contraction principle
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist6

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The time `t`, stopped at the ends of `[0, T]`. -/
noncomputable def cl (T t : ℝ) : ℝ := max 0 (min t T)

theorem continuous_cl (T : ℝ) : Continuous (cl T) := by unfold cl; fun_prop

theorem cl_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : cl T t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem cl_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : cl T t = t := by rw [cl, min_eq_left ht.2, max_eq_right ht.1]

theorem cl_cl {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : cl T (cl T t) = cl T t := cl_eq (cl_mem hT t)

/-- The class of fields: small, with small Lipschitz constant, and with a quadratic remainder. The bounds grow in time. -/
structure Cls (κ₀ μ K₂ T : ℝ) (F : ℝ → ℝ → FV) : Prop where
  cont : Continuous (Function.uncurry F)
  stop : ∀ t x, F t x = F (cl T t) x
  le : ∀ t x, ‖F t x‖ ≤ κ₀ * Real.exp (μ * cl T t)
  lip : ∀ t x h, ‖F t (x + h) - F t x‖ ≤ κ₀ * Real.exp (μ * cl T t) * |h|
  qq : ∀ t, QQ (F t) (K₂ * Real.exp (μ * cl T t))

section Fixed
variable {κ₀ μ K₂ T : ℝ}

theorem Cls.adm {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ₀) : Adm (κ₀ * Real.exp (μ * T)) F := by
  have h1 : ∀ t, κ₀ * Real.exp (μ * cl T t) ≤ κ₀ * Real.exp (μ * T) := fun t => by
    have := (cl_mem hT t).2
    gcongr
  refine ⟨hF.cont, fun t x => (hF.le t x).trans (h1 t), fun t x y => ?_⟩
  have h2 := hF.lip t y (x - y)
  rw [add_sub_cancel] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (h1 t) (abs_nonneg _))

theorem QQ.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {q q' : ℝ} (hf : QQ f q) (h : q ≤ q') : QQ f q' :=
  fun x h' k => (hf x h' k).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem Cls.qd {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hK : 0 ≤ K₂) (s : ℝ) : QD (F s) (K₂ * Real.exp (μ * T)) := by
  refine ((hF.qq s).mono ?_).qd
  have := (cl_mem hT s).2
  gcongr

theorem Cls.qd_t {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) {s : ℝ} (hs : s ∈ Icc 0 T) : QD (F s) (K₂ * Real.exp (μ * s)) := by
  have := hF.qq s
  rw [cl_eq hs] at this
  exact this.qd

theorem cls_zero (hκ : 0 ≤ κ₀) (hK : 0 ≤ K₂) : Cls κ₀ μ K₂ T (fun _ _ => 0) where
  cont := continuous_const
  stop _ _ := rfl
  le _ _ := by rw [norm_zero]; positivity
  lip _ _ _ := by rw [sub_self, norm_zero]; positivity
  qq _ x h k := by simp only [sub_self, smul_zero, norm_zero]; positivity

/-- A bounded continuous function as a field, with the weight in time. -/
noncomputable def toF (μ T : ℝ) (U : ℝ × ℝ →ᵇ FV) : ℝ → ℝ → FV := fun t x => Real.exp (μ * cl T t) • U (t, x)

set_option maxHeartbeats 800000 in
theorem isClosed_cls : IsClosed {U : ℝ × ℝ →ᵇ FV | Cls κ₀ μ K₂ T (toF μ T U)} := by
  have he : ∀ t x, Continuous fun U : ℝ × ℝ →ᵇ FV => toF μ T U t x := fun t x =>
    Continuous.const_smul (g := fun U : ℝ × ℝ →ᵇ FV => U (t, x)) (continuous_eval_const (t, x)) (Real.exp (μ * cl T t))
  have hd : ∀ t x y, Continuous fun U : ℝ × ℝ →ᵇ FV => toF μ T U t x - toF μ T U t y := fun t x y => (he t x).sub (he t y)
  have hd2 : ∀ (t x h k : ℝ), Continuous fun U : ℝ × ℝ →ᵇ FV => k • (toF μ T U t (x + h) - toF μ T U t x) - h • (toF μ T U t (x + k) - toF μ T U t x) := fun t x h k =>
    (Continuous.const_smul (hd t (x + h) x) k).sub (Continuous.const_smul (hd t (x + k) x) h)
  have h1 : {U : ℝ × ℝ →ᵇ FV | Cls κ₀ μ K₂ T (toF μ T U)} =
      {U | ∀ t x, toF μ T U t x = toF μ T U (cl T t) x} ∩ {U | ∀ t x, ‖toF μ T U t x‖ ≤ κ₀ * Real.exp (μ * cl T t)}
      ∩ {U | ∀ t x h, ‖toF μ T U t (x + h) - toF μ T U t x‖ ≤ κ₀ * Real.exp (μ * cl T t) * |h|}
      ∩ {U | ∀ t x h k, ‖k • (toF μ T U t (x + h) - toF μ T U t x) - h • (toF μ T U t (x + k) - toF μ T U t x)‖
        ≤ K₂ * Real.exp (μ * cl T t) * (|h| * |k| * (|h| + |k|))} := by
    ext U
    constructor
    · intro h
      exact ⟨⟨⟨h.stop, h.le⟩, h.lip⟩, h.qq⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨?_, h1, h2, h3, h4⟩
      have hc := continuous_cl T
      exact (Real.continuous_exp.comp (continuous_const.mul (hc.comp continuous_fst))).smul U.continuous
  rw [h1]
  refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
  · simp only [setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq (he t x) (he (cl T t) x)
  · simp only [setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_le (he t x).norm continuous_const
  · simp only [setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun h => isClosed_le (hd t (x + h) x).norm continuous_const
  · simp only [setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun h => isClosed_iInter fun k =>
      isClosed_le (hd2 t x h k).norm continuous_const

set_option maxHeartbeats 800000 in
/-- A field of the class as a bounded continuous function. -/
theorem Cls.exists_bcf {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) : ∃ U : ℝ × ℝ →ᵇ FV, toF μ T U = F := by
  have hc := continuous_cl T
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun q => Real.exp (-(μ * cl T q.1)) • F q.1 q.2)
    ((Real.continuous_exp.comp (continuous_const.mul (hc.comp continuous_fst)).neg).smul hF.cont) κ₀ (fun q => ?_), ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact hF.le _ _
  · funext t x
    change Real.exp (μ * cl T t) • (Real.exp (-(μ * cl T t)) • F t x) = F t x
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

variable {Φ : (ℝ → ℝ → FV) → ℝ → ℝ → FV}

/-- The contraction principle in the class of fields. -/
theorem exists_fixed (hκ : 0 ≤ κ₀) (hK : 0 ≤ K₂) (hmaps : ∀ F, Cls κ₀ μ K₂ T F → Cls κ₀ μ K₂ T (Φ F))
    (hcon : ∀ F₁ F₂ d, Cls κ₀ μ K₂ T F₁ → Cls κ₀ μ K₂ T F₂ → 0 ≤ d → (∀ t x, ‖F₁ t x - F₂ t x‖ ≤ d * Real.exp (μ * cl T t)) →
      ∀ t x, ‖Φ F₁ t x - Φ F₂ t x‖ ≤ d / 2 * Real.exp (μ * cl T t)) : ∃ F, Cls κ₀ μ K₂ T F ∧ Φ F = F := by
  classical
  let S : Set (ℝ × ℝ →ᵇ FV) := {U | Cls κ₀ μ K₂ T (toF μ T U)}
  let Ψ : (ℝ × ℝ →ᵇ FV) → (ℝ × ℝ →ᵇ FV) := fun U => if h : Cls κ₀ μ K₂ T (toF μ T U) then (hmaps _ h).exists_bcf.choose else U
  have hΨ : ∀ U ∈ S, toF μ T (Ψ U) = Φ (toF μ T U) := fun U hU => by
    have hU' : Cls κ₀ μ K₂ T (toF μ T U) := hU
    simp only [Ψ, dif_pos hU']
    exact (hmaps _ hU').exists_bcf.choose_spec
  have hmS : MapsTo Ψ S S := fun U hU => by
    change Cls κ₀ μ K₂ T (toF μ T (Ψ U))
    rw [hΨ U hU]
    exact hmaps _ hU
  have hsub : ∀ (U V : ℝ × ℝ →ᵇ FV) t x, toF μ T U t x - toF μ T V t x = Real.exp (μ * cl T t) • (U (t, x) - V (t, x)) := fun U V t x => (smul_sub _ _ _).symm
  have hct : ContractingWith (1 / 2) (hmS.restrict Ψ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
    change dist (Ψ U) (Ψ V) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (U : ℝ × ℝ →ᵇ FV) V
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    rintro ⟨t, x⟩
    have h1 := hcon _ _ (dist (U : ℝ × ℝ →ᵇ FV) V) U.2 V.2 dist_nonneg (fun t x => by
      rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist _) (Real.exp_pos _).le) t x
    rw [← hΨ _ U.2, ← hΨ _ V.2, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm] at h1
    rw [dist_eq_norm]
    refine (le_of_mul_le_mul_right h1 (Real.exp_pos _)).trans (le_of_eq ?_)
    push_cast
    ring
  obtain ⟨U₀, hU₀⟩ := (cls_zero (μ := μ) (T := T) hκ hK).exists_bcf
  have hU₀S : U₀ ∈ S := by
    change Cls κ₀ μ K₂ T (toF μ T U₀)
    rw [hU₀]
    exact cls_zero hκ hK
  obtain ⟨U, hU, hfix, -⟩ := hct.exists_fixedPoint' isClosed_cls.isComplete hmS hU₀S (edist_ne_top _ _)
  refine ⟨toF μ T U, hU, ?_⟩
  rw [← hΨ U hU, hfix.eq]

/-- The fixed point is unique in the class. -/
theorem fixed_unique (hκ : 0 ≤ κ₀)
    (hcon : ∀ F₁ F₂ d, Cls κ₀ μ K₂ T F₁ → Cls κ₀ μ K₂ T F₂ → 0 ≤ d → (∀ t x, ‖F₁ t x - F₂ t x‖ ≤ d * Real.exp (μ * cl T t)) →
      ∀ t x, ‖Φ F₁ t x - Φ F₂ t x‖ ≤ d / 2 * Real.exp (μ * cl T t))
    {F₁ F₂ : ℝ → ℝ → FV} (h1 : Cls κ₀ μ K₂ T F₁) (h2 : Cls κ₀ μ K₂ T F₂) (e1 : Φ F₁ = F₁) (e2 : Φ F₂ = F₂) : F₁ = F₂ := by
  have h3 : ∀ (j : ℕ) t x, ‖F₁ t x - F₂ t x‖ ≤ 2 * κ₀ * (1 / 2) ^ j * Real.exp (μ * cl T t) := fun j => by
    induction j with
    | zero =>
      intro t x
      refine (norm_sub_le _ _).trans ((add_le_add (h1.le t x) (h2.le t x)).trans (le_of_eq ?_))
      ring
    | succ j ih =>
      intro t x
      have h4 := hcon F₁ F₂ _ h1 h2 (by positivity) ih t x
      rw [e1, e2] at h4
      exact h4.trans (le_of_eq (by ring))
  funext t x
  have h4 : Tendsto (fun j : ℕ => 2 * κ₀ * (1 / 2 : ℝ) ^ j * Real.exp (μ * cl T t)) atTop (𝓝 (2 * κ₀ * 0 * Real.exp (μ * cl T t))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
  have h5 := ge_of_tendsto' h4 fun j => h3 j t x
  rw [mul_zero, zero_mul] at h5
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)

end Fixed

end WeibelThreshold.OptExist
