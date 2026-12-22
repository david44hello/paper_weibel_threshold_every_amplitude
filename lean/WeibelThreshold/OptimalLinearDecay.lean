-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearDecay.lean - the potential of the linear solution comes close to zero
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearExist

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold.OptLinear

variable {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {x y : Ω → ℝ} {b k κ lam : ℝ} {a ad e : ℝ → ℝ}

namespace LinSol

/-- The conserved form bounds the solution for all times. -/
theorem bounds (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hb : 0 < b) (hk : k ≠ 0) (hlam : lam ≠ 0) (hκ : 0 < κ) (s : ℝ) :
    lam ^ 2 * ad s ^ 2 ≤ κ ∧ lam ^ 2 * e s ^ 2 ≤ κ ∧ ∫ q, ampCos b k ad e s (x q) (y q) ^ 2 ∂F ≤ b * κ ∧ ∫ q, ampSin b k ad e s (x q) (y q) ^ 2 ∂F ≤ b * κ := by
  have h1 := h.conserved hP hb.ne' hk hlam s
  rw [integral_add (hP.memLp_ampCos h.cont_ad h.cont_e s).integrable_sq (hP.memLp_ampSin h.cont_ad h.cont_e s).integrable_sq] at h1
  have h2 : 0 ≤ ∫ q, ampCos b k ad e s (x q) (y q) ^ 2 ∂F := integral_nonneg fun q => sq_nonneg _
  have h3 : 0 ≤ ∫ q, ampSin b k ad e s (x q) (y q) ^ 2 ∂F := integral_nonneg fun q => sq_nonneg _
  have h4 : 0 ≤ lam ^ 2 * ad s ^ 2 := by positivity
  have h5 : 0 ≤ lam ^ 2 * e s ^ 2 := by positivity
  have h6 : 0 ≤ κ * a s ^ 2 := by positivity
  have h7 : 1 / b * (∫ q, ampCos b k ad e s (x q) (y q) ^ 2 ∂F + ∫ q, ampSin b k ad e s (x q) (y q) ^ 2 ∂F) ≤ κ := by linarith
  have h8 : 0 ≤ 1 / b * (∫ q, ampCos b k ad e s (x q) (y q) ^ 2 ∂F + ∫ q, ampSin b k ad e s (x q) (y q) ^ 2 ∂F) := by positivity
  rw [one_div, inv_mul_le_iff₀ hb] at h7
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end LinSol

/-! ### The part of the current that comes from slow particles -/

/-- `m = y (k x) / (θ² + (k x)²)`. -/
noncomputable def slowWeight (k θ x y : ℝ) : ℝ := y * (k * x / (θ ^ 2 + (k * x) ^ 2))

/-- `y (1 - (k x)² / (θ² + (k x)²))`: the velocity `y` of the slow particles. -/
noncomputable def slowPart (k θ x y : ℝ) : ℝ := y * (1 - resEven k θ x)

theorem slowWeight_mul (k θ x y : ℝ) : slowWeight k θ x y * (k * x) = y - slowPart k θ x y := by
  unfold slowWeight slowPart resEven
  ring

theorem abs_slowWeight_le {θ : ℝ} (hθ : 0 < θ) (k x y : ℝ) : |slowWeight k θ x y| ≤ 1 / θ * |y| := by
  unfold slowWeight
  have h1 : 0 < θ ^ 2 + (k * x) ^ 2 := by positivity
  rw [abs_mul, abs_div, abs_of_pos h1, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg y)
  rw [div_le_div_iff₀ h1 hθ, ← sq_abs (k * x)]
  nlinarith [sq_nonneg (|k * x| - θ), abs_nonneg (k * x)]

theorem slowPart_sq_le (k θ x y : ℝ) : slowPart k θ x y ^ 2 ≤ y ^ 2 * (1 - resEven k θ x) := by
  have h1 := resEven_nonneg k θ x
  have h2 := resEven_le_one k θ x
  unfold slowPart
  rw [mul_pow]
  gcongr
  nlinarith

namespace Plasma

theorem memLp_slowPart (hP : Plasma F x y) (k θ : ℝ) : MemLp (fun q => slowPart k θ (x q) (y q)) 2 F := by
  refine hP.mem_y.mono (hP.meas_y.mul (measurable_const.sub ((measurable_resEven k θ).comp hP.meas_x))).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h1 := resEven_nonneg k θ (x q)
  have h2 := resEven_le_one k θ (x q)
  unfold slowPart
  rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - resEven k θ (x q))]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)

theorem measurable_slowWeight (hP : Plasma F x y) (k θ : ℝ) : Measurable fun q => slowWeight k θ (x q) (y q) := by
  have h1 := hP.meas_x
  have h2 := hP.meas_y
  unfold slowWeight
  fun_prop

theorem memLp_slowWeight (hP : Plasma F x y) (k : ℝ) {θ : ℝ} (hθ : 0 < θ) : MemLp (fun q => slowWeight k θ (x q) (y q)) 2 F := by
  refine (hP.mem_y.const_mul (1 / θ)).mono (hP.measurable_slowWeight k θ).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  exact abs_slowWeight_le hθ _ _ _

/-- The slow particles carry little: `∫ (slow part)² → 0` as `θ → 0`, because `x ≠ 0` almost everywhere. -/
theorem exists_slow (hP : Plasma F x y) (hk : k ≠ 0) {c : ℝ} (hc : 0 < c) : ∃ θ : ℝ, 0 < θ ∧ ∫ q, slowPart k θ (x q) (y q) ^ 2 ∂F ≤ c := by
  have hi := hP.mem_y.integrable_sq
  have h1 := (continuous_moment hi hP.meas_x hk hP.ne_zero).tendsto 0
  rw [moment_zero _ hk hP.ne_zero] at h1
  have h2 := (h1.eventually (lt_mem_nhds (sub_lt_self (∫ q, y q ^ 2 ∂F) hc))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨θ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨θ, h4, ?_⟩
  have hr := integrable_mul_resEven hi hP.meas_x k θ
  calc _ ≤ ∫ q, (y q ^ 2 - y q ^ 2 * resEven k θ (x q)) ∂F :=
        integral_mono (hP.memLp_slowPart k θ).integrable_sq (hi.sub hr) fun q => (slowPart_sq_le _ _ _ _).trans_eq (by ring)
    _ ≤ c := by
      rw [integral_sub hi hr]
      linarith

/-- Derivative of `∫ m D`. -/
theorem hasDerivAt_slow (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (hk : k ≠ 0) {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    HasDerivAt (fun s => ∫ q, slowWeight k θ (x q) (y q) * ampSin b k ad e s (x q) (y q) ∂F)
      (∫ q, y q * ampCos b k ad e s (x q) (y q) ∂F - ∫ q, slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q) ∂F
        + b * e s / k * ∫ q, slowPart k θ (x q) (y q) ∂F) s := by
  have := hP.prob
  have hw := hP.measurable_slowWeight k θ
  have h1 := hasDerivAt_moment (F := F) (G := fun s q => slowWeight k θ (x q) (y q) * ampSin b k ad e s (x q) (y q))
    (G' := fun s q => slowWeight k θ (x q) (y q) * (k * x q * ampCos b k ad e s (x q) (y q) - b * x q * e s))
    hP.integrable_wt (fun s => (hw.mul (hP.measurable_ampSin had he s)).aestronglyMeasurable)
    (fun s => (hw.mul (((hP.meas_x.const_mul k).mul (hP.measurable_ampCos had he s)).sub ((hP.meas_x.const_mul b).mul_const _))).aestronglyMeasurable)
    (fun s q => (hasDerivAt_ampSin had he s _ _).const_mul _) (fun T => by
      obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he T
      refine ⟨2 / θ * M + (2 * M + |b / k| * M), fun s hs q => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hM s hs
      obtain ⟨h4, h5⟩ := h3 (x q) (y q)
      obtain ⟨h6, h7⟩ := wt_bounds x y q
      have hx := abs_nonneg (x q)
      have hy := abs_nonneg (y q)
      have hbk := abs_nonneg (b / k)
      have hwt : 0 ≤ wt x y q := by linarith
      have h8 : 0 ≤ 2 / θ * M * wt x y q := by positivity
      have h9 : 0 ≤ (2 * M + |b / k| * M) * wt x y q := by positivity
      have h10 : |y q| * (M * (|x q| + |y q|)) ≤ 2 * M * wt x y q := by
        calc _ ≤ (|x q| + |y q|) * (M * (|x q| + |y q|)) := by
              gcongr
              linarith
          _ = M * (|x q| + |y q|) ^ 2 := by ring
          _ ≤ M * (2 * wt x y q) := by gcongr
          _ = _ := by ring
      constructor
      · rw [abs_mul]
        calc _ ≤ 1 / θ * |y q| * (M * (|x q| + |y q|)) := mul_le_mul (abs_slowWeight_le hθ _ _ _) h5 (abs_nonneg _) (by positivity)
          _ = 1 / θ * (|y q| * (M * (|x q| + |y q|))) := by ring
          _ ≤ 1 / θ * (2 * M * wt x y q) := by gcongr
          _ = 2 / θ * M * wt x y q := by ring
          _ ≤ _ := by linarith
      · have h11 : slowWeight k θ (x q) (y q) * (k * x q * ampCos b k ad e s (x q) (y q) - b * x q * e s)
            = y q * resEven k θ (x q) * (ampCos b k ad e s (x q) (y q) - b / k * e s) := by
          have h12 : slowWeight k θ (x q) (y q) * (k * x q * ampCos b k ad e s (x q) (y q) - b * x q * e s)
              = slowWeight k θ (x q) (y q) * (k * x q) * (ampCos b k ad e s (x q) (y q) - b / k * e s) := by field_simp
          rw [h12, slowWeight_mul]
          unfold slowPart
          ring
        have h13 : |y q * resEven k θ (x q)| ≤ |y q| := by
          rw [abs_mul, abs_of_nonneg (resEven_nonneg _ _ _)]
          exact mul_le_of_le_one_right hy (resEven_le_one _ _ _)
        have h14 : |ampCos b k ad e s (x q) (y q) - b / k * e s| ≤ M * (|x q| + |y q|) + |b / k| * M := by
          refine (abs_sub _ _).trans (add_le_add h4 ?_)
          rw [abs_mul]
          gcongr
        rw [h11, abs_mul]
        calc _ ≤ |y q| * (M * (|x q| + |y q|) + |b / k| * M) := mul_le_mul h13 h14 (abs_nonneg _) hy
          _ = |y q| * (M * (|x q| + |y q|)) + |b / k| * M * |y q| := by ring
          _ ≤ 2 * M * wt x y q + |b / k| * M * wt x y q := by
              gcongr
              linarith
          _ ≤ _ := by linarith) s
  refine h1.congr_deriv ?_
  have mC := hP.memLp_ampCos (b := b) (k := k) had he s
  have mS := hP.memLp_slowPart k θ
  have i1 : Integrable (fun q => y q * ampCos b k ad e s (x q) (y q)) F := hP.mem_y.integrable_mul mC
  have i2 : Integrable (fun q => slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q)) F := mS.integrable_mul mC
  have i3 : Integrable (fun q => slowPart k θ (x q) (y q)) F := mS.integrable one_le_two
  have i4 : Integrable y F := hP.mem_y.integrable one_le_two
  have h2 : (fun q => slowWeight k θ (x q) (y q) * (k * x q * ampCos b k ad e s (x q) (y q) - b * x q * e s))
      = fun q => (y q * ampCos b k ad e s (x q) (y q) - slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q))
        + (b * e s / k * slowPart k θ (x q) (y q) - b * e s / k * y q) := by
    funext q
    have h3 : slowWeight k θ (x q) (y q) * (k * x q * ampCos b k ad e s (x q) (y q) - b * x q * e s)
        = slowWeight k θ (x q) (y q) * (k * x q) * (ampCos b k ad e s (x q) (y q) - b * e s / k) := by field_simp
    rw [h3, slowWeight_mul]
    ring
  have j1 : Integrable (fun q => y q * ampCos b k ad e s (x q) (y q) - slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q)) F := i1.sub i2
  have j2 : Integrable (fun q => b * e s / k * slowPart k θ (x q) (y q) - b * e s / k * y q) F := (i3.const_mul _).sub (i4.const_mul _)
  rw [h2, integral_add j1 j2, integral_sub i1 i2, integral_sub (i3.const_mul _) (i4.const_mul _),
    integral_const_mul, integral_const_mul, hP.mean, mul_zero, sub_zero]

end Plasma

namespace LinSol

/-- Below, `R` is the part of `λ² a'' + κ a` that is not a time derivative. It is small if `θ` is. -/
theorem exists_small_rest (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hb : 0 < b) (hk : k ≠ 0) (hlam : lam ≠ 0) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s, |∫ q, slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q) ∂F - b * e s / k * ∫ q, slowPart k θ (x q) (y q) ∂F| ≤ r := by
  have := hP.prob
  have hl2 : 0 < lam ^ 2 := by positivity
  set E := κ / lam ^ 2 + 1
  have hE : 0 < E := by positivity
  have he : ∀ s, |e s| ≤ E := fun s => by
    have h1 : e s ^ 2 ≤ κ / lam ^ 2 := by
      rw [le_div_iff₀ hl2]
      linarith [(h.bounds hP hb hk hlam hκ s).2.1]
    simp only [E]
    nlinarith [sq_abs (e s), sq_nonneg (|e s| - 1), abs_nonneg (e s)]
  set K := 1 + b * E / |k|
  have hK : 0 < K := by positivity
  set δ := r / (K * (b * κ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ, hc⟩ := hP.exists_slow hk (c := δ * (r / K)) (by positivity)
  refine ⟨θ, hθ, fun s => ?_⟩
  have mS := hP.memLp_slowPart k θ
  have mC := hP.memLp_ampCos (b := b) (k := k) h.cont_ad h.cont_e s
  have hb0 : 0 ≤ b * κ := by positivity
  have key : ∀ {g : Ω → ℝ}, MemLp g 2 F → ∫ q, g q ^ 2 ∂F ≤ b * κ + 1 → |∫ q, slowPart k θ (x q) (y q) * g q ∂F| ≤ r / K := fun {g} hg hg2 => by
    refine (abs_integral_mul_le mS hg hδ).trans ?_
    have h1 : 1 / δ * ∫ q, slowPart k θ (x q) (y q) ^ 2 ∂F ≤ 1 / δ * (δ * (r / K)) := by gcongr
    have h2 : δ * ∫ q, g q ^ 2 ∂F ≤ δ * (b * κ + 1) := by gcongr
    have h3 : 1 / δ * (δ * (r / K)) = r / K := by field_simp
    have h4 : δ * (b * κ + 1) = r / K := by
      simp only [δ]
      field_simp
    linarith
  have h1 := key mC (by linarith [(h.bounds hP hb hk hlam hκ s).2.2.1])
  have h2 := key (memLp_const (1 : ℝ)) (by simp; exact hb0)
  simp only [mul_one] at h2
  have h3 : |b * e s / k| ≤ b * E / |k| := by
    rw [abs_div, abs_mul, abs_of_pos hb]
    gcongr
    exact he s
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc _ ≤ r / K + b * E / |k| * (r / K) := by gcongr
    _ = K * (r / K) := by
      simp only [K]
      ring
    _ = r := by field_simp

/-- **The potential comes close to zero.** -/
theorem exists_le (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hb : 0 < b) (hk : k ≠ 0) (hlam : lam ≠ 0) (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∃ s, 0 < s ∧ a s ≤ η := by
  by_contra hcon
  push Not at hcon
  obtain ⟨θ, hθ, hR⟩ := h.exists_small_rest hP hb hk hlam hκ (r := κ * η / 2) (by positivity)
  have had := h.cont_ad
  have hl2 : 0 < lam ^ 2 := by positivity
  set G : ℝ → ℝ := fun s => lam ^ 2 * ad s - ∫ q, slowWeight k θ (x q) (y q) * ampSin b k ad e s (x q) (y q) ∂F with hG
  set G' : ℝ → ℝ := fun s => -κ * a s + (∫ q, slowPart k θ (x q) (y q) * ampCos b k ad e s (x q) (y q) ∂F - b * e s / k * ∫ q, slowPart k θ (x q) (y q) ∂F)
  have hd : ∀ s, HasDerivAt G (G' s) s := fun s => by
    refine (((h.deriv_ad s).const_mul (lam ^ 2)).sub (hP.hasDerivAt_slow had h.cont_e hk hθ s)).congr_deriv ?_
    simp only [G']
    field_simp
    ring
  -- `G` is bounded below
  set B := (κ + lam ^ 2) / 2 + (∫ q, slowWeight k θ (x q) (y q) ^ 2 ∂F + b * κ) / 2
  have hB : ∀ s, -B ≤ G s := fun s => by
    obtain ⟨b1, -, -, b4⟩ := h.bounds hP hb hk hlam hκ s
    have h1 := abs_integral_mul_le (hP.memLp_slowWeight k hθ) (hP.memLp_ampSin (b := b) (k := k) had h.cont_e s) one_pos
    have h2 := (abs_le.1 h1).2
    have h3 : -(κ + lam ^ 2) / 2 ≤ lam ^ 2 * ad s := by nlinarith [mul_nonneg hl2.le (sq_nonneg (ad s + 1))]
    simp only [hG, B]
    linarith
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ∫ q, slowWeight k θ (x q) (y q) ^ 2 ∂F := integral_nonneg fun q => sq_nonneg _
    positivity
  -- but it decreases at a fixed rate
  have hslope : ∀ s, 0 < s → G' s ≤ -(κ * η / 2) := fun s hs => by
    have h1 := (abs_le.1 (hR s)).2
    have h2 : κ * η < κ * a s := mul_lt_mul_of_pos_left (hcon s hs) hκ
    simp only [G']
    linarith
  have hG0 : G 0 = 0 := by simp [hG, h.start_ad, ampSin_zero]
  set T := (B + 1) / (κ * η / 2)
  have hT : 0 < T := by positivity
  have h1 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) T) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).differentiableAt.differentiableWithinAt) (C := -(κ * η / 2)) (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      exact hslope s hs.1) 0 (left_mem_Icc.2 hT.le) T (right_mem_Icc.2 hT.le) hT.le
  have h2 : κ * η / 2 * T = B + 1 := by
    simp only [T]
    field_simp
  rw [hG0, sub_zero, sub_zero, neg_mul, h2] at h1
  linarith [hB T]

/-- For every `η > 0` there is a time `s > 0` with `|a(s)| ≤ η`. -/
theorem exists_abs_le (h : LinSol F x y b k κ lam a ad e) (hP : Plasma F x y) (hb : 0 < b) (hk : k ≠ 0) (hlam : lam ≠ 0) (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∃ s, 0 < s ∧ |a s| ≤ η := by
  obtain ⟨s, hs, h1⟩ := h.exists_le hP hb hk hlam hκ hη
  rcases le_or_gt 0 (a s) with h2 | h2
  · exact ⟨s, hs, by rwa [abs_of_nonneg h2]⟩
  · have hc : Continuous a := continuous_iff_continuousAt.2 fun s => (h.deriv_a s).continuousAt
    obtain ⟨r, hr, h3⟩ := intermediate_value_Icc' hs.le hc.continuousOn ⟨h2.le, by rw [h.start_a]; exact zero_le_one⟩
    refine ⟨r, lt_of_le_of_ne hr.1 fun h4 => ?_, by rw [h3, abs_zero]; exact hη.le⟩
    rw [← h4, h.start_a] at h3
    exact one_ne_zero h3

end LinSol

end WeibelThreshold.OptLinear
