-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Instances.lean - nonrelativistic and relativistic electrons
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Main

@[expose] public section

open MeasureTheory Filter
open scoped Real

namespace WeibelThreshold

theorem integrable_exp_neg_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c * ‖x‖)) μ := by
  set n : ℕ := Module.finrank ℝ E + 1 with hn
  have hbase : Integrable (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) μ :=
    integrable_one_add_norm (by rw [hn]; push_cast; linarith)
  refine (hbase.const_mul (Real.exp c * n.factorial / c ^ n)).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : 0 < 1 + ‖x‖ := by positivity
  have h2 := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) n
  rw [Real.rpow_neg h1.le, Real.rpow_natCast]
  have h3 : Real.exp (c * (1 + ‖x‖)) = Real.exp c * Real.exp (c * ‖x‖) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, mul_pow] at h2
  have h4 : Real.exp (-c * ‖x‖) = (Real.exp (c * ‖x‖))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have he := Real.exp_pos (c * ‖x‖)
  have hp : 0 < (1 + ‖x‖) ^ n := by positivity
  have hcn : 0 < c ^ n := by positivity
  rw [h4, inv_le_iff_one_le_mul₀ he]
  rw [div_le_iff₀ hf] at h2
  have h5 : Real.exp c * n.factorial / c ^ n * ((1 + ‖x‖) ^ n)⁻¹ * Real.exp (c * ‖x‖)
      = (Real.exp c * Real.exp (c * ‖x‖) * n.factorial) / (c ^ n * (1 + ‖x‖) ^ n) := by
    field_simp
  rw [h5, one_le_div (by positivity)]
  exact h2

/-! ### Nonrelativistic electrons -/

theorem energyLaw_NR (d : ℕ) {b : ℝ} (hb : 0 < b) : EnergyLaw (volume : Measure (Mom d)) energyNR b where
  measurable := by
    unfold energyNR Function.uncurry
    fun_prop
  nonneg w p := by unfold energyNR; positivity
  integrable_exp p := by
    have h1 : Integrable (fun w : Mom d => Real.exp (-(b / 2) * ‖w‖ ^ 2)) := by
      by_contra hcon
      have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Mom d) (half_pos hb)
      rw [integral_undef hcon] at h
      have : 0 < (π / (b / 2)) ^ ((Module.finrank ℝ (Mom d) : ℝ) / 2) := by positivity
      exact this.ne h
    refine (h1.mul_const (Real.exp (-(b / 2) * p ^ 2))).congr (Eventually.of_forall fun w => ?_)
    simp only [energyNR]
    rw [← Real.exp_add]
    congr 1
    ring
  shift w p a := by
    have h : energyNR w (p - a) - energyNR w p = a * (a - 2 * p) / 2 := by unfold energyNR; ring
    rw [h, abs_div, abs_mul, abs_two]
    have h1 : |a - 2 * p| ≤ |a| + 2 * |p| := by
      calc |a - 2 * p| ≤ |a| + |2 * p| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_two]
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    nlinarith [abs_nonneg a, abs_nonneg p, mul_nonneg (abs_nonneg a) (abs_nonneg a)]
  growth w w' p := by
    have h : energyNR w p - energyNR w 0 = p ^ 2 / 2 := by unfold energyNR; ring
    rw [h, abs_of_nonneg (by positivity)]
    unfold energyNR
    nlinarith [sq_nonneg ‖w'‖]
  moment w p := by
    unfold energyNR
    nlinarith [sq_nonneg ‖w‖, sq_nonneg (|p| - 1), sq_abs p]

theorem partitionFn_NR (d : ℕ) (b p : ℝ) :
    partitionFn (volume : Measure (Mom d)) energyNR b p
      = Real.exp (-(b / 2) * p ^ 2) * partitionFn (volume : Measure (Mom d)) energyNR b 0 := by
  unfold partitionFn
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [energyNR]
  rw [← Real.exp_add]
  congr 1
  ring

theorem beamFinite_NR (d : ℕ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    BeamFinite (volume : Measure (Mom d)) energyNR b u := by
  have h := (((integrable_exp_neg_mul_sq (half_pos hb)).comp_sub_right u).const_mul
    (partitionFn (volume : Measure (Mom d)) energyNR b 0 * Real.exp (b / 2 * u ^ 2)))
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only
  rw [partitionFn_NR d b p, mul_assoc, ← Real.exp_add, mul_comm (Real.exp _) (partitionFn _ _ _ _), mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- In the nonrelativistic case the beam with drift `u` is the Gaussian with mean `u` and variance `T = 1/b`. -/
theorem beamDensity_NR (d : ℕ) {b : ℝ} (hb : 0 < b) (u P : ℝ) :
    beamDensity (volume : Measure (Mom d)) energyNR b u P = √(b / (2 * π)) * Real.exp (-(b / 2) * (P - u) ^ 2) := by
  have hε := energyLaw_NR d hb
  have hZ := (hε.partitionFn_pos 0).ne'
  have hform : ∀ p : ℝ, partitionFn (volume : Measure (Mom d)) energyNR b p * Real.exp (b * u * p)
      = partitionFn (volume : Measure (Mom d)) energyNR b 0 * Real.exp (b / 2 * u ^ 2)
        * Real.exp (-(b / 2) * (p - u) ^ 2) := by
    intro p
    have h1 : Real.exp (-(b / 2) * p ^ 2) * Real.exp (b * u * p)
        = Real.exp (b / 2 * u ^ 2) * Real.exp (-(b / 2) * (p - u) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [partitionFn_NR d b p]
    linear_combination partitionFn (volume : Measure (Mom d)) energyNR b 0 * h1
  have hN : beamNorm (volume : Measure (Mom d)) energyNR b u
      = partitionFn (volume : Measure (Mom d)) energyNR b 0 * Real.exp (b / 2 * u ^ 2) * √(π / (b / 2)) := by
    unfold beamNorm
    simp_rw [hform]
    rw [integral_const_mul, integral_sub_right_eq_self (fun p => Real.exp (-(b / 2) * p ^ 2)) u, integral_gaussian]
  have hs : √(b / (2 * π)) = (√(π / (b / 2)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    have := Real.pi_pos
    field_simp
  have hpos : 0 < √(π / (b / 2)) := Real.sqrt_pos.2 (by positivity)
  rw [beamDensity, hform, hN, hs]
  have := (Real.exp_pos (b / 2 * u ^ 2)).ne'
  field_simp

/-- **Nonrelativistic threshold in one dimension.** The electrons are any mixture of Maxwellian beams of temperature `T = 1/b`
(units `m = c = 1`) with drift velocities `u` distributed by `ν`, zero mean drift and finite mean square drift. The initial potential is arbitrary. -/
theorem weibel_threshold_nonrelativistic (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ}
    (hsol : IsEvolution volume energyNR (beamMomentum (volume : Measure (Mom d)) energyNR b ν) L lam I Em A A' ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget volume energyNR b (beamMomentum (volume : Measure (Mom d)) energyNR b ν) L (Em 0) (A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) :=
  weibel_threshold (energyLaw_NR d hb) hb hL (Eventually.of_forall (beamFinite_NR d hb)) hν2 hν0 hsol hthr ht

/-! ### Relativistic electrons -/

theorem sqrt_add_sq_le {c x y : ℝ} (hc : 0 ≤ c) : √(c + x ^ 2) ≤ √(c + y ^ 2) + |x - y| := by
  have hy : |y| ≤ √(c + y ^ 2) := Real.abs_le_sqrt (by linarith)
  have hs : √(c + y ^ 2) ^ 2 = c + y ^ 2 := Real.sq_sqrt (by positivity)
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h1 : y * (x - y) ≤ √(c + y ^ 2) * |x - y| := by
    calc y * (x - y) ≤ |y * (x - y)| := le_abs_self _
      _ = |y| * |x - y| := abs_mul _ _
      _ ≤ _ := by gcongr
  nlinarith [sq_abs (x - y)]

theorem abs_sqrt_sub_le {c x y : ℝ} (hc : 0 ≤ c) : |√(c + x ^ 2) - √(c + y ^ 2)| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have := sqrt_add_sq_le (x := y) (y := x) hc
    rw [abs_sub_comm] at this
    linarith
  · linarith [sqrt_add_sq_le (x := x) (y := y) hc]

/-- `α|p| + β|w| ≤ ε + 1` for `α² + β² = 1`. -/
theorem energyRel_lower {d : ℕ} (w : Mom d) (p : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α ^ 2 + β ^ 2 = 1) :
    α * |p| + β * ‖w‖ ≤ energyRel w p + 1 := by
  have h : α * |p| + β * ‖w‖ ≤ √(1 + ‖w‖ ^ 2 + p ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have := sq_abs p
    nlinarith [sq_nonneg (α * ‖w‖ - β * |p|)]
  unfold energyRel
  linarith

theorem energyLaw_Rel (d : ℕ) {b : ℝ} (hb : 0 < b) : EnergyLaw (volume : Measure (Mom d)) energyRel b where
  measurable := by
    unfold energyRel Function.uncurry
    fun_prop
  nonneg w p := by
    unfold energyRel
    have : 1 ≤ √(1 + ‖w‖ ^ 2 + p ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖, sq_nonneg p])
    linarith
  integrable_exp p := by
    refine ((integrable_exp_neg_norm (volume : Measure (Mom d)) hb).const_mul (Real.exp b)).mono' ?_
      (Eventually.of_forall fun w => ?_)
    · unfold energyRel
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have := energyRel_lower w p (α := 0) (β := 1) le_rfl zero_le_one (by norm_num)
      nlinarith
  shift w p a := by
    have h := abs_sqrt_sub_le (c := 1 + ‖w‖ ^ 2) (x := p - a) (y := p) (by positivity)
    have h1 : energyRel w (p - a) - energyRel w p = √(1 + ‖w‖ ^ 2 + (p - a) ^ 2) - √(1 + ‖w‖ ^ 2 + p ^ 2) := by
      unfold energyRel
      ring
    have h2 : |p - a - p| = |a| := by
      rw [show p - a - p = -a by ring, abs_neg]
    rw [h1]
    rw [h2] at h
    nlinarith [abs_nonneg a, abs_nonneg p, mul_nonneg (abs_nonneg a) (abs_nonneg p),
      mul_nonneg (abs_nonneg a) (abs_nonneg a)]
  growth w w' p := by
    have h := abs_sqrt_sub_le (c := 1 + ‖w‖ ^ 2) (x := p) (y := 0) (by positivity)
    have h1 : energyRel w p - energyRel w 0 = √(1 + ‖w‖ ^ 2 + p ^ 2) - √(1 + ‖w‖ ^ 2 + 0 ^ 2) := by
      unfold energyRel
      ring
    rw [h1]
    rw [sub_zero] at h
    have h2 := energyRel_lower w' p (α := 1) (β := 0) zero_le_one le_rfl (by norm_num)
    linarith
  moment w p := by
    have h2 := energyRel_lower w p (α := 1) (β := 0) zero_le_one le_rfl (by norm_num)
    linarith

theorem beamFinite_Rel (d : ℕ) {b : ℝ} (hb : 0 < b) {u : ℝ} (hu : |u| < 1) :
    BeamFinite (volume : Measure (Mom d)) energyRel b u := by
  have hε := energyLaw_Rel d hb
  set α : ℝ := (1 + |u|) / 2 with hα
  have hu0 := abs_nonneg u
  have hα1 : α < 1 := by rw [hα]; linarith
  have hα0 : 0 < α := by rw [hα]; linarith
  have hαu : 0 < α - |u| := by rw [hα]; linarith
  set β : ℝ := √(1 - α ^ 2) with hβ
  have hβpos : 0 < 1 - α ^ 2 := by nlinarith
  have hβ0 : 0 < β := Real.sqrt_pos.2 hβpos
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    rw [hβ, Real.sq_sqrt hβpos.le]
    ring
  set C : ℝ := ∫ w : Mom d, Real.exp (-(b * β) * ‖w‖) with hC
  have hZ : ∀ p, partitionFn (volume : Measure (Mom d)) energyRel b p ≤ Real.exp (b - b * α * |p|) * C := by
    intro p
    unfold partitionFn
    rw [hC, ← integral_const_mul]
    refine integral_mono (hε.integrable_exp p)
      ((integrable_exp_neg_norm (volume : Measure (Mom d)) (mul_pos hb hβ0)).const_mul _) fun w => ?_
    simp only
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (energyRel_lower w p hα0.le hβ0.le hαβ) hb.le
    linarith
  have hC0 : 0 ≤ C := integral_nonneg fun w => (Real.exp_pos _).le
  have hdom := ((integrable_exp_neg_norm (volume : Measure ℝ) (mul_pos hb hαu)).const_mul (Real.exp b * C))
  refine hdom.mono' (hε.measurable_partitionFn.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hε.partitionFn_pos p).le (Real.exp_pos _).le)]
  calc partitionFn (volume : Measure (Mom d)) energyRel b p * Real.exp (b * u * p)
      ≤ (Real.exp (b - b * α * |p|) * C) * Real.exp (b * u * p) :=
        mul_le_mul_of_nonneg_right (hZ p) (Real.exp_pos _).le
    _ = C * Real.exp (b - b * α * |p| + b * u * p) := by rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (b + -(b * (α - |u|)) * ‖p‖) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
        have h1 : u * p ≤ |u| * |p| := by rw [← abs_mul]; exact le_abs_self _
        have h2 := mul_le_mul_of_nonneg_left h1 hb.le
        rw [Real.norm_eq_abs]
        linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- **Relativistic threshold in one dimension.** The electrons are any mixture of drifting Maxwell-Jüttner beams with common
parameter `b = m c² / T` (units `m = c = 1`) and drift velocities `|u| < 1` distributed by `ν`, with zero mean drift. The initial potential is arbitrary. -/
theorem weibel_threshold_relativistic (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| < 1) (hν0 : ∫ u, u ∂ν = 0)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ}
    (hsol : IsEvolution volume energyRel (beamMomentum (volume : Measure (Mom d)) energyRel b ν) L lam I Em A A' ρ)
    (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget volume energyRel b (beamMomentum (volume : Measure (Mom d)) energyRel b ν) L (Em 0) (A 0) (ρ 0)
      / (1 - b * (∫ u, u ^ 2 ∂ν) / (2 * π / L * lam) ^ 2) := by
  have hν2 : Integrable (fun u : ℝ => u ^ 2) ν := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [hν] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg u), ← sq_abs]
    nlinarith [abs_nonneg u]
  exact weibel_threshold (energyLaw_Rel d hb) hb hL (hν.mono fun u hu => beamFinite_Rel d hb hu) hν2 hν0 hsol hthr ht

end WeibelThreshold
