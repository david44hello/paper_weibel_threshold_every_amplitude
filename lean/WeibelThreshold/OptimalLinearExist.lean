-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearExist.lean - the linear solution with A = a cos kx, a(0) = 1: existence for all times and the conserved quadratic form
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearSystem

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold.OptLinear

variable {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {x y : Ω → ℝ} {b k κ lam : ℝ}

/-- The linearized equations for the amplitudes `a, a', e`, with `a = 1`, `a' = 0` and no density perturbation `Y` at time zero.
`κ` stands for `(k λ)² - b ⟨u²⟩`. -/
structure LinSol (F : Measure Ω) (x y : Ω → ℝ) (b k κ lam : ℝ) (a ad e : ℝ → ℝ) : Prop where
  start_a : a 0 = 1
  start_ad : ad 0 = 0
  cont_e : Continuous e
  deriv_a : ∀ s, HasDerivAt a (ad s) s
  deriv_ad : ∀ s, HasDerivAt ad ((-κ * a s + ∫ q, y q * ampCos b k ad e s (x q) (y q) ∂F) / lam ^ 2) s
  gauss : ∀ s, lam ^ 2 * (k * e s) = -∫ q, ampCos b k ad e s (x q) (y q) ∂F

theorem abs_integral_sub_le_norm {E : Type*} [NormedAddCommGroup E] {u w : ℝ → E} (hu : Continuous u) (hw : Continuous w) {f : E → ℝ} (hf : Continuous f)
    (hfl : ∀ p q, |f p - f q| ≤ ‖p - q‖) (s : ℝ) : |∫ r in (0 : ℝ)..s, (|f (u r) - f (w r)|)| ≤ |∫ r in (0 : ℝ)..s, ‖u r - w r‖| :=
  abs_integral_le_of_abs_le ((hf.comp hu).sub (hf.comp hw)).abs (hu.sub hw).norm (fun r => by rw [abs_abs]; exact hfl _ _) s

/-- The difference of two moments of the amplitude `C`. -/
theorem Plasma.abs_moment_sub_le (hP : Plasma F x y) {ad e ad' e' : ℝ → ℝ} (had : Continuous ad) (he : Continuous e) (had' : Continuous ad') (he' : Continuous e') {J s : ℝ}
    (h1 : |∫ r in (0 : ℝ)..s, (|ad r - ad' r|)| ≤ J) (h2 : |∫ r in (0 : ℝ)..s, (|e r - e' r|)| ≤ J) :
    |∫ q, y q * ampCos b k ad e s (x q) (y q) ∂F - ∫ q, y q * ampCos b k ad' e' s (x q) (y q) ∂F| ≤ 2 * |b| * (∫ q, wt x y q ∂F) * J ∧
    |∫ q, ampCos b k ad e s (x q) (y q) ∂F - ∫ q, ampCos b k ad' e' s (x q) (y q) ∂F| ≤ 2 * |b| * (∫ q, wt x y q ∂F) * J := by
  have := hP.prob
  have hJ : 0 ≤ J := (abs_nonneg _).trans h1
  have hb := abs_nonneg b
  have hd := fun q => abs_ampCos_sub_le (b := b) (k := k) had he had' he' h1 h2 (x q) (y q)
  have m1 := hP.memLp_ampCos (b := b) (k := k) had he s
  have m2 := hP.memLp_ampCos (b := b) (k := k) had' he' s
  have hi : Integrable (fun q => 2 * |b| * J * wt x y q) F := hP.integrable_wt.const_mul _
  have hv : ∫ q, 2 * |b| * J * wt x y q ∂F = 2 * |b| * (∫ q, wt x y q ∂F) * J := by
    rw [integral_const_mul]
    ring
  have i1 : Integrable (fun q => y q * ampCos b k ad e s (x q) (y q)) F := hP.mem_y.integrable_mul m1
  have i2 : Integrable (fun q => y q * ampCos b k ad' e' s (x q) (y q)) F := hP.mem_y.integrable_mul m2
  constructor
  · rw [← integral_sub i1 i2, ← Real.norm_eq_abs, ← hv]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun q => ?_)
    have h3 := (wt_bounds x y q).2
    have hx := abs_nonneg (x q)
    have hy := abs_nonneg (y q)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    calc |y q| * _ ≤ (|x q| + |y q|) * (|b| * J * (|x q| + |y q|)) := mul_le_mul (by linarith) (hd q) (abs_nonneg _) (by positivity)
      _ = |b| * J * (|x q| + |y q|) ^ 2 := by ring
      _ ≤ |b| * J * (2 * wt x y q) := by gcongr
      _ = _ := by ring
  · rw [← integral_sub (m1.integrable one_le_two) (m2.integrable one_le_two), ← Real.norm_eq_abs, ← hv]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun q => ?_)
    have h3 := (wt_bounds x y q).1
    have hx := abs_nonneg (x q)
    have hy := abs_nonneg (y q)
    have h4 : 0 ≤ |b| * J * wt x y q := by
      have : 0 ≤ wt x y q := by linarith
      positivity
    rw [Real.norm_eq_abs]
    calc _ ≤ |b| * J * (|x q| + |y q|) := hd q
      _ ≤ |b| * J * wt x y q := by gcongr
      _ ≤ _ := by linarith

/-- The map whose fixed point is `(a, a', ∫ v_z C, e)`. -/
noncomputable def sysMap (F : Measure Ω) (x y : Ω → ℝ) (b k κ lam : ℝ) (u : ℝ → ℝ × ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (1 + ∫ r in (0 : ℝ)..s, (u r).2.1,
    ∫ r in (0 : ℝ)..s, (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2,
    ∫ q, y q * ampCos b k (fun r => (u r).2.1) (fun r => (u r).2.2.2) s (x q) (y q) ∂F,
    -(1 / (lam ^ 2 * k)) * ∫ q, ampCos b k (fun r => (u r).2.1) (fun r => (u r).2.2.2) s (x q) (y q) ∂F)

theorem Plasma.continuous_sysMap (hP : Plasma F x y) (κ : ℝ) {u : ℝ → ℝ × ℝ × ℝ × ℝ} (hu : Continuous u) : Continuous (sysMap F x y b k κ lam u) := by
  have h1 : Continuous fun r => (u r).2.1 := by fun_prop
  have h2 : Continuous fun r => (u r).2.2.2 := by fun_prop
  have h3 : Continuous fun r => (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 := by fun_prop
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h1.intervalIntegrable a b) 0)
  · exact intervalIntegral.continuous_primitive (fun a b => h3.intervalIntegrable a b) 0
  · exact hP.continuous_current h1 h2
  · exact continuous_const.mul (continuous_iff_continuousAt.2 fun s => (hP.hasDerivAt_charge h1 h2 s).continuousAt)

theorem Plasma.sysMap_sub_le (hP : Plasma F x y) (b k κ lam : ℝ) : ∃ M, 0 ≤ M ∧ ∀ u w : ℝ → ℝ × ℝ × ℝ × ℝ, Continuous u → Continuous w → ∀ s,
    ‖sysMap F x y b k κ lam u s - sysMap F x y b k κ lam w s‖ ≤ M * |∫ r in (0 : ℝ)..s, ‖u r - w r‖| := by
  have hN : 0 ≤ ∫ q, wt x y q ∂F := integral_nonneg fun q => by
    simp only [wt, Pi.zero_apply]
    positivity
  set N := 2 * |b| * ∫ q, wt x y q ∂F
  have hN0 : 0 ≤ N := by positivity
  set c₂ := (|κ| + 1) / lam ^ 2
  have hc₂ : 0 ≤ c₂ := by positivity
  set c₄ := |1 / (lam ^ 2 * k)| * N
  have hc₄ : 0 ≤ c₄ := by positivity
  refine ⟨1 + c₂ + N + c₄, by positivity, fun u w hu hw s => ?_⟩
  set J := |∫ r in (0 : ℝ)..s, ‖u r - w r‖|
  have hJ : 0 ≤ J := abs_nonneg _
  -- the coordinates
  have n1 : ∀ p : ℝ × ℝ × ℝ × ℝ, |p.1| ≤ ‖p‖ := fun p => norm_fst_le p
  have n2 : ∀ p : ℝ × ℝ × ℝ × ℝ, |p.2.1| ≤ ‖p‖ := fun p => (norm_fst_le p.2).trans (norm_snd_le p)
  have n3 : ∀ p : ℝ × ℝ × ℝ × ℝ, |p.2.2.1| ≤ ‖p‖ := fun p => (norm_fst_le p.2.2).trans ((norm_snd_le p.2).trans (norm_snd_le p))
  have n4 : ∀ p : ℝ × ℝ × ℝ × ℝ, |p.2.2.2| ≤ ‖p‖ := fun p => (norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans (norm_snd_le p))
  have hu1 : Continuous fun r => (u r).2.1 := by fun_prop
  have hu2 : Continuous fun r => (u r).2.2.2 := by fun_prop
  have hw1 : Continuous fun r => (w r).2.1 := by fun_prop
  have hw2 : Continuous fun r => (w r).2.2.2 := by fun_prop
  have e2 := abs_integral_sub_le_norm hu hw (f := fun p => p.2.1) (by fun_prop) (fun p q => n2 (p - q)) s
  have e4 := abs_integral_sub_le_norm hu hw (f := fun p => p.2.2.2) (by fun_prop) (fun p q => n4 (p - q)) s
  obtain ⟨m1, m2⟩ := hP.abs_moment_sub_le (b := b) (k := k) hu1 hu2 hw1 hw2 e2 e4
  have d1 : |(1 + ∫ r in (0 : ℝ)..s, (u r).2.1) - (1 + ∫ r in (0 : ℝ)..s, (w r).2.1)| ≤ 1 * J := by
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hu1.intervalIntegrable _ _) (hw1.intervalIntegrable _ _), one_mul]
    exact abs_integral_le_of_abs_le (hu1.sub hw1) (hu.sub hw).norm (fun r => n2 (u r - w r)) s
  have d2 : |(∫ r in (0 : ℝ)..s, (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2) - ∫ r in (0 : ℝ)..s, (-κ * (w r).1 + (w r).2.2.1) / lam ^ 2| ≤ c₂ * J := by
    have hcu : Continuous fun r => (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 := by fun_prop
    have hcw : Continuous fun r => (-κ * (w r).1 + (w r).2.2.1) / lam ^ 2 := by fun_prop
    rw [← intervalIntegral.integral_sub (hcu.intervalIntegrable _ _) (hcw.intervalIntegrable _ _)]
    refine (abs_integral_le_of_abs_le (g := fun r => c₂ * ‖u r - w r‖) (hcu.sub hcw) (by fun_prop) (fun r => ?_) s).trans_eq ?_
    · have h1 := n1 (u r - w r)
      have h3 := n3 (u r - w r)
      have h4 : (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 - (-κ * (w r).1 + (w r).2.2.1) / lam ^ 2 = (-κ * (u r - w r).1 + (u r - w r).2.2.1) / lam ^ 2 := by
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      change |(-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 - (-κ * (w r).1 + (w r).2.2.1) / lam ^ 2| ≤ _
      rw [h4, abs_div, abs_of_nonneg (sq_nonneg lam), div_mul_eq_mul_div]
      gcongr
      calc _ ≤ |κ| * |(u r - w r).1| + |(u r - w r).2.2.1| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_neg]
        _ ≤ |κ| * ‖u r - w r‖ + ‖u r - w r‖ := by gcongr
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc₂]
  have d4 : |-(1 / (lam ^ 2 * k)) * (∫ q, ampCos b k (fun r => (u r).2.1) (fun r => (u r).2.2.2) s (x q) (y q) ∂F)
      - -(1 / (lam ^ 2 * k)) * ∫ q, ampCos b k (fun r => (w r).2.1) (fun r => (w r).2.2.2) s (x q) (y q) ∂F| ≤ c₄ * J := by
    rw [← mul_sub, abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left m2 (abs_nonneg _)
  have t1 : 0 ≤ 1 * J := by positivity
  have t2 : 0 ≤ c₂ * J := by positivity
  have t3 : 0 ≤ N * J := by positivity
  have t4 : 0 ≤ c₄ * J := by positivity
  have hsum : (1 + c₂ + N + c₄) * J = 1 * J + c₂ * J + N * J + c₄ * J := by ring
  rw [hsum]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩
  · exact d1.trans (by linarith)
  · exact d2.trans (by linarith)
  · exact m1.trans (by linarith)
  · exact d4.trans (by linarith)

/-- **The linear solution exists for all times.** -/
theorem Plasma.exists_linSol (hP : Plasma F x y) (b κ : ℝ) (hk : k ≠ 0) (hlam : lam ≠ 0) : ∃ a ad e : ℝ → ℝ, LinSol F x y b k κ lam a ad e := by
  obtain ⟨M, hM0, hM⟩ := hP.sysMap_sub_le b k κ lam
  have h0 : ∀ s, ‖sysMap F x y b k κ lam 0 s‖ ≤ 1 := fun s => by
    have : sysMap F x y b k κ lam 0 s = (1, 0, 0, 0) := by
      simp [sysMap, ampCos, pastCos, pastSin]
    rw [this]
    simp [Prod.norm_def]
  obtain ⟨u, hu, hfix⟩ := exists_causal_fixedPoint (sysMap F x y b k κ lam) (fun u hu => hP.continuous_sysMap κ hu) hM0 h0 hM
  have hf := fun s => congrFun hfix s
  have hu1 : Continuous fun r => (u r).2.1 := by fun_prop
  have hu2 : Continuous fun r => (u r).2.2.2 := by fun_prop
  have hcu : Continuous fun r => (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 := by fun_prop
  have f1 : ∀ s, (u s).1 = 1 + ∫ r in (0 : ℝ)..s, (u r).2.1 := fun s => (congrArg Prod.fst (hf s)).symm
  have f2 : ∀ s, (u s).2.1 = ∫ r in (0 : ℝ)..s, (-κ * (u r).1 + (u r).2.2.1) / lam ^ 2 := fun s => (congrArg (fun p => p.2.1) (hf s)).symm
  have f3 : ∀ s, (u s).2.2.1 = ∫ q, y q * ampCos b k (fun r => (u r).2.1) (fun r => (u r).2.2.2) s (x q) (y q) ∂F := fun s => (congrArg (fun p => p.2.2.1) (hf s)).symm
  have f4 : ∀ s, (u s).2.2.2 = -(1 / (lam ^ 2 * k)) * ∫ q, ampCos b k (fun r => (u r).2.1) (fun r => (u r).2.2.2) s (x q) (y q) ∂F :=
    fun s => (congrArg (fun p => p.2.2.2) (hf s)).symm
  refine ⟨fun s => (u s).1, fun s => (u s).2.1, fun s => (u s).2.2.2, ?_, ?_, hu2, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · simp only [f1 0, intervalIntegral.integral_same, add_zero]
  · simp only [f2 0, intervalIntegral.integral_same]
  · rw [show (fun s => (u s).1) = fun s => 1 + ∫ r in (0 : ℝ)..s, (u r).2.1 from funext f1]
    exact (hasDerivAt_primitive hu1 s).const_add 1
  · have h1 := hasDerivAt_primitive hcu s
    rw [← f3 s]
    exact h1.congr_of_eventuallyEq (Eventually.of_forall f2)
  · rw [f4 s]
    field_simp

namespace LinSol

variable {a ad e : ℝ → ℝ}

theorem cont_ad (h : LinSol F x y b k κ lam a ad e) : Continuous ad := continuous_iff_continuousAt.2 fun s => (h.deriv_ad s).continuousAt

theorem start_e (h : LinSol F x y b k κ lam a ad e) (hk : k ≠ 0) (hlam : lam ≠ 0) : e 0 = 0 := by
  have h1 := h.gauss 0
  simp only [ampCos_zero, integral_zero, neg_zero] at h1
  simpa [hk, hlam] using h1

/-- Ampère's law along the box. -/
theorem deriv_e (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hk : k ≠ 0) (hlam : lam ≠ 0) (s : ℝ) :
    HasDerivAt e ((∫ q, x q * ampSin b k ad e s (x q) (y q) ∂F) / lam ^ 2) s := by
  have h1 := (hP.hasDerivAt_charge (b := b) (k := k) h.cont_ad h.cont_e s).const_mul (-(1 / (lam ^ 2 * k)))
  have h2 : e = fun s => -(1 / (lam ^ 2 * k)) * ∫ q, ampCos b k ad e s (x q) (y q) ∂F := funext fun s => by
    have h3 := h.gauss s
    have h4 : ∫ q, ampCos b k ad e s (x q) (y q) ∂F = -(lam ^ 2 * (k * e s)) := by linarith
    rw [h4]
    field_simp
  have h5 := h1.congr_deriv (g' := (∫ q, x q * ampSin b k ad e s (x q) (y q) ∂F) / lam ^ 2) (by field_simp)
  exact h5.congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun h2 s)

/-- **The conserved quadratic form.** -/
theorem conserved (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hb : b ≠ 0) (hk : k ≠ 0) (hlam : lam ≠ 0) (s : ℝ) :
    lam ^ 2 * (ad s ^ 2 + e s ^ 2) + κ * a s ^ 2 + 1 / b * ∫ q, (ampCos b k ad e s (x q) (y q) ^ 2 + ampSin b k ad e s (x q) (y q) ^ 2) ∂F = κ := by
  set W : ℝ → ℝ := fun s => lam ^ 2 * (ad s ^ 2 + e s ^ 2) + κ * a s ^ 2
    + 1 / b * ∫ q, (ampCos b k ad e s (x q) (y q) ^ 2 + ampSin b k ad e s (x q) (y q) ^ 2) ∂F with hW
  have h1 : ∀ s, HasDerivAt W 0 s := fun s => by
    have h2 := ((((h.deriv_ad s).pow 2).add ((h.deriv_e hP hk hlam s).pow 2)).const_mul (lam ^ 2)).add (((h.deriv_a s).pow 2).const_mul κ)
    refine (h2.add ((hP.hasDerivAt_square h.cont_ad h.cont_e s).const_mul (1 / b))).congr_deriv ?_
    push_cast
    field_simp
    ring
  have h3 : W s = W 0 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) s 0
  change W s = κ
  rw [h3, hW]
  simp [h.start_a, h.start_ad, h.start_e hk hlam, ampCos_zero, ampSin_zero]

end LinSol

end WeibelThreshold.OptLinear
