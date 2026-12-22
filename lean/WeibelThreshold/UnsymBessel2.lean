-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBessel2.lean - drifting relativistic beams: the bounds of the Bessel ratio `K₀/K₁` by comparison of differential equations
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymBessel1

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold

variable {b u : ℝ}

/-! ### Comparison -/

/-- If `D' ≥ w D` with `w ≥ 0` on `(0, ∞)` and `D → 0` at infinity, then `D ≤ 0`. -/
theorem nonpos_of_linear_growth {D D' w : ℝ → ℝ} (hD : ∀ x : ℝ, 0 < x → HasDerivAt D (D' x) x) (hw : ContinuousOn w (Ioi 0))
    (hw0 : ∀ x : ℝ, 0 < x → 0 ≤ w x) (hge : ∀ x : ℝ, 0 < x → w x * D x ≤ D' x) (hlim : Tendsto D atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    D a ≤ 0 := by
  by_contra hcon
  have hDa : 0 < D a := not_le.1 hcon
  set W : ℝ → ℝ := fun x => ∫ s in a..x, w s with hWdef
  have hW : ∀ x : ℝ, a ≤ x → HasDerivAt W (w x) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx
    refine intervalIntegral.integral_hasDerivAt_right ?_ (hw.stronglyMeasurableAtFilter isOpen_Ioi x hx0) (hw.continuousAt (Ioi_mem_nhds hx0))
    refine (hw.mono fun s hs => ?_).intervalIntegrable
    rw [uIcc_of_le hx] at hs
    exact ha.trans_le hs.1
  have hG : ∀ x : ℝ, a ≤ x → HasDerivAt (fun x => D x * Real.exp (-W x)) ((D' x - w x * D x) * Real.exp (-W x)) x := by
    intro x hx
    refine ((hD x (ha.trans_le hx)).mul (hW x hx).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hmono : MonotoneOn (fun x => D x * Real.exp (-W x)) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' : a ≤ x := interior_subset hx
    rw [(hG x hx').deriv]
    exact mul_nonneg (sub_nonneg.2 (hge x (ha.trans_le hx'))) (Real.exp_pos _).le
  have hle : ∀ x : ℝ, a ≤ x → D a ≤ D x := by
    intro x hx
    have h1 := hmono self_mem_Ici hx hx
    simp only [hWdef, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 0 ≤ ∫ s in a..x, w s := intervalIntegral.integral_nonneg hx fun s hs => hw0 s (ha.trans_le hs.1)
    have h3 : Real.exp (-∫ s in a..x, w s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 < D x := pos_of_mul_pos_left (hDa.trans_le h1) (Real.exp_pos _).le
    exact h1.trans (mul_le_of_le_one_right h4.le h3)
  have := ge_of_tendsto hlim ((eventually_ge_atTop a).mono hle)
  linarith

section Compare

variable {k0 k1 w w' : ℝ → ℝ} (h0 : ∀ x : ℝ, 0 < x → HasDerivAt k0 (-k1 x) x) (h1 : ∀ x : ℝ, 0 < x → HasDerivAt k1 (-(k0 x + k1 x / x)) x)
  (hk1 : ∀ x : ℝ, 0 < x → 0 ≤ k1 x) (l0 : Tendsto k0 atTop (𝓝 0)) (l1 : Tendsto k1 atTop (𝓝 0))
  (hw : ∀ x : ℝ, 0 < x → HasDerivAt w (w' x) x) (hw0 : ∀ x : ℝ, 0 < x → 0 ≤ w x) (hw1 : ∀ x : ℝ, 0 < x → w x ≤ 1)
include h0 h1 hk1 l0 l1 hw hw0 hw1

theorem tendsto_mul_bounded : Tendsto (fun x => w x * k1 x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using mul_nonneg (hw0 x hx) (hk1 x hx)
  · filter_upwards [eventually_gt_atTop 0] with x hx using mul_le_of_le_one_left (hk1 x hx) (hw1 x hx)

/-- A function with `w' ≤ w² + w/x - 1` is an upper bound of `k₀/k₁`. -/
theorem k0_le_mul_k1 (hric : ∀ x : ℝ, 0 < x → w' x ≤ w x ^ 2 + w x / x - 1) {x : ℝ} (hx : 0 < x) : k0 x ≤ w x * k1 x := by
  have h := nonpos_of_linear_growth (D := fun x => k0 x - w x * k1 x) (D' := fun x => -k1 x - (w' x * k1 x + w x * -(k0 x + k1 x / x))) (w := w)
    (fun x hx => (h0 x hx).sub ((hw x hx).mul (h1 x hx))) (fun x hx => (hw x hx).continuousAt.continuousWithinAt) hw0
    (fun x hx => by
      have h2 := mul_nonneg (sub_nonneg.2 (hric x hx)) (hk1 x hx)
      have h3 : w x * (k1 x / x) = w x / x * k1 x := by ring
      nlinarith)
    (by simpa using l0.sub (tendsto_mul_bounded h0 h1 hk1 l0 l1 hw hw0 hw1)) hx
  linarith

/-- A function with `w' ≥ w² + w/x - 1` is a lower bound of `k₀/k₁`. -/
theorem mul_k1_le_k0 (hric : ∀ x : ℝ, 0 < x → w x ^ 2 + w x / x - 1 ≤ w' x) {x : ℝ} (hx : 0 < x) : w x * k1 x ≤ k0 x := by
  have h := nonpos_of_linear_growth (D := fun x => w x * k1 x - k0 x) (D' := fun x => w' x * k1 x + w x * -(k0 x + k1 x / x) - -k1 x) (w := w)
    (fun x hx => ((hw x hx).mul (h1 x hx)).sub (h0 x hx)) (fun x hx => (hw x hx).continuousAt.continuousWithinAt) hw0
    (fun x hx => by
      have h2 := mul_nonneg (sub_nonneg.2 (hric x hx)) (hk1 x hx)
      have h3 : w x * (k1 x / x) = w x / x * k1 x := by ring
      nlinarith)
    (by simpa using (tendsto_mul_bounded h0 h1 hk1 l0 l1 hw hw0 hw1).sub l0) hx
  linarith

end Compare

/-! ### The two comparison functions -/

theorem hasDerivAt_upper {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => √(x / (x + 1))) (1 / (2 * √(x / (x + 1)) * (x + 1) ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / (x + 1)) (1 / (x + 1) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).add_const 1) (by simp only [id]; positivity)).congr_deriv ?_
    simp only [id]
    ring
  have h2 : 0 < x / (x + 1) := by positivity
  refine (h1.sqrt h2.ne').congr_deriv ?_
  have := Real.sqrt_pos.2 h2
  field_simp

theorem upper_riccati {x : ℝ} (hx : 0 < x) :
    1 / (2 * √(x / (x + 1)) * (x + 1) ^ 2) ≤ √(x / (x + 1)) ^ 2 + √(x / (x + 1)) / x - 1 := by
  have h2 : 0 < x / (x + 1) := by positivity
  have hw := Real.sqrt_pos.2 h2
  have hsq := Real.sq_sqrt h2.le
  set w := √(x / (x + 1))
  have hsq' : w ^ 2 * (x + 1) = x := by rw [hsq]; field_simp
  have h3 : 2 * (x + 1) * w ≤ 2 * x + 1 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  have h4 : w ^ 2 + w / x - 1 - 1 / (2 * w * (x + 1) ^ 2) = (2 * x + 1 - 2 * (x + 1) * w) / (2 * w * (x + 1) ^ 2) := by
    have h5 : w / x = 1 / (w * (x + 1)) := by
      rw [div_eq_div_iff hx.ne' (by positivity)]
      linear_combination hsq'
    have h6 : w ^ 2 - 1 = -1 / (x + 1) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hsq'
    have h7 : w ^ 2 + w / x - 1 = -1 / (x + 1) + 1 / (w * (x + 1)) := by rw [← h5, ← h6]; ring
    rw [h7]
    field_simp
    ring
  have h5 : 0 ≤ (2 * x + 1 - 2 * (x + 1) * w) / (2 * w * (x + 1) ^ 2) := div_nonneg (by linarith) (by positivity)
  linarith

theorem hasDerivAt_lower {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x / √(x ^ 2 + x + 1 / 10)) ((x + 1 / 5) / (2 * √(x ^ 2 + x + 1 / 10) ^ 3)) x := by
  have h2 : 0 < x ^ 2 + x + 1 / 10 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + x + 1 / 10) (2 * x + 1) x := by
    refine (((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add_const (1 / 10)).congr_deriv ?_
    norm_num
  have hw := Real.sqrt_pos.2 h2
  have hsq := Real.sq_sqrt h2.le
  refine ((hasDerivAt_id x).div (h1.sqrt h2.ne') hw.ne').congr_deriv ?_
  simp only [id]
  set q := √(x ^ 2 + x + 1 / 10)
  field_simp
  linear_combination 10 * hsq

theorem lower_riccati {x : ℝ} (hx : 0 < x) :
    (x / √(x ^ 2 + x + 1 / 10)) ^ 2 + x / √(x ^ 2 + x + 1 / 10) / x - 1 ≤ (x + 1 / 5) / (2 * √(x ^ 2 + x + 1 / 10) ^ 3) := by
  have h2 : 0 < x ^ 2 + x + 1 / 10 := by positivity
  have hw := Real.sqrt_pos.2 h2
  have hsq := Real.sq_sqrt h2.le
  set q := √(x ^ 2 + x + 1 / 10)
  have h3 : x * (x + 1 / 2) ≤ (x + 1 / 10) * q := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow (x + 1 / 10), hsq]
    have := pow_pos hx 3
    nlinarith [sq_nonneg x]
  have h4 : (x + 1 / 5) / (2 * q ^ 3) - ((x / q) ^ 2 + x / q / x - 1) = ((x + 1 / 10) * q - x * (x + 1 / 2)) / q ^ 3 := by
    field_simp
    linear_combination 100 * (q - 1) * hsq
  have h5 : 0 ≤ ((x + 1 / 10) * q - x * (x + 1 / 2)) / q ^ 3 := div_nonneg (by linarith) (by positivity)
  linarith

/-! ### The Bessel ratio of a beam -/

/-- `y = γ J / I₀ = K₀(ζ) / K₁(ζ)`. -/
noncomputable def beamRatio (b u : ℝ) : ℝ := mom b u (fun P => (relMass P)⁻¹) / (√(1 - u ^ 2) * mom b u fun _ => 1)

theorem one_sub_sq_pos (hu : |u| < 1) : 0 < 1 - u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]

theorem ratioBounds_beamRatio (hb : 0 < b) (hu : |u| < 1) : RatioBounds (driftZeta b u) (beamRatio b u) := by
  have hs2 := one_sub_sq_pos hu
  have hs : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hs2
  have hssq := Real.sq_sqrt hs2.le
  unfold driftZeta beamRatio
  set s := √(1 - u ^ 2)
  set k0 : ℝ → ℝ := fun x => mom (x / s) u fun P => (relMass P)⁻¹ with hk0
  set k1 : ℝ → ℝ := fun x => s * mom (x / s) u fun _ => 1 with hk1
  have hin : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x / s) (1 / s) x := fun x => (hasDerivAt_id x).div_const s
  have h0 : ∀ x : ℝ, 0 < x → HasDerivAt k0 (-k1 x) x := fun x hx => by
    refine ((hasDerivAt_inv_cold (div_pos hx hs) hu).comp x (hin x)).congr_deriv ?_
    rw [← hssq]
    simp only [hk1]
    field_simp
  have h1 : ∀ x : ℝ, 0 < x → HasDerivAt k1 (-(k0 x + k1 x / x)) x := fun x hx => by
    refine (((hasDerivAt_one_cold (div_pos hx hs) hu).comp x (hin x)).const_mul s).congr_deriv ?_
    simp only [hk1, hk0]
    field_simp
  have hk1p : ∀ x : ℝ, 0 < x → 0 < k1 x := fun x hx => mul_pos hs (mom_one_pos (div_pos hx hs) hu)
  have hat : Tendsto (fun x : ℝ => x / s) atTop atTop := tendsto_id.atTop_div_const hs
  have l0 : Tendsto k0 atTop (𝓝 0) := (tendsto_inv_cold hu).comp hat
  have l1 : Tendsto k1 atTop (𝓝 0) := by simpa using ((tendsto_one_cold hu).comp hat).const_mul s
  have hz : 0 < b * s := mul_pos hb hs
  have hzs : b * s / s = b := by field_simp
  have hU := k0_le_mul_k1 h0 h1 (fun x hx => (hk1p x hx).le) l0 l1 (fun x hx => hasDerivAt_upper hx) (fun x _ => Real.sqrt_nonneg _)
    (fun x hx => Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by linarith))) (fun x hx => upper_riccati hx) hz
  have hL := mul_k1_le_k0 h0 h1 (fun x hx => (hk1p x hx).le) l0 l1 (fun x hx => hasDerivAt_lower hx) (fun x hx => by positivity)
    (fun x hx => (div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le (by linarith))) (fun x hx => lower_riccati hx) hz
  have hp := hk1p _ hz
  simp only [hk0, hk1, hzs] at hU hL hp
  exact ⟨(le_div_iff₀ hp).2 hL, (div_le_iff₀ hp).2 hU⟩

/-! ### Algebraic consequences -/

/-- What the monotonicity proofs use about `r = ζ y`: `0 < r ≤ ζ` and `0 ≤ r² + r - ζ² ≤ 2`. -/
theorem ratio_algebra {ζ y : ℝ} (hζ : 0 < ζ) (h : RatioBounds ζ y) :
    0 < ζ * y ∧ ζ * y ≤ ζ ∧ ζ ^ 2 ≤ (ζ * y) ^ 2 + ζ * y ∧ (ζ * y) ^ 2 + ζ * y ≤ ζ ^ 2 + 2 := by
  obtain ⟨hl, hu⟩ := h
  have h2 : 0 < ζ ^ 2 + ζ + 1 / 10 := by positivity
  have hq := Real.sqrt_pos.2 h2
  have hsq := Real.sq_sqrt h2.le
  set q := √(ζ ^ 2 + ζ + 1 / 10)
  have hy : 0 < y := (div_pos hζ hq).trans_le hl
  have hw2 : 0 < ζ / (ζ + 1) := by positivity
  have hwsq := Real.sq_sqrt hw2.le
  have hw0 := Real.sqrt_pos.2 hw2
  have hw1 : √(ζ / (ζ + 1)) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by linarith))
  set w := √(ζ / (ζ + 1))
  have hy1 : y ≤ 1 := hu.trans hw1
  have hy2 : y ^ 2 * (ζ + 1) ≤ ζ := by
    have h3 : y ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hy.le hu 2
    rw [hwsq] at h3
    rwa [le_div_iff₀ (by positivity)] at h3
  refine ⟨by positivity, by nlinarith, ?_, ?_⟩
  · have h3 : ζ + 1 / 10 ≤ q := Real.le_sqrt_of_sq_le (by nlinarith)
    have h4 : 1 ≤ (ζ / q) ^ 2 + ζ / q / ζ := by
      have h5 : (ζ / q) ^ 2 + ζ / q / ζ - 1 = (q - (ζ + 1 / 10)) / q ^ 2 := by
        field_simp
        linear_combination -10 * hsq
      have h6 : 0 ≤ (q - (ζ + 1 / 10)) / q ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have h5 : 1 ≤ y ^ 2 + y / ζ := h4.trans (by gcongr)
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ζ)
    have h7 : ζ ^ 2 * (y ^ 2 + y / ζ) = (ζ * y) ^ 2 + ζ * y := by field_simp
    linarith
  · have h3 : ζ ^ 2 * y ^ 2 ≤ ζ ^ 2 - ζ + 1 := by
      have h4 : ζ ^ 2 * (y ^ 2 * (ζ + 1)) ≤ ζ ^ 2 * ζ := mul_le_mul_of_nonneg_left hy2 (sq_nonneg ζ)
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ζ + 1)
      nlinarith
    nlinarith

end WeibelThreshold
