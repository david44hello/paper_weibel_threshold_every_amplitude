-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchExample.lean - pinched states of two cold beams: every mean square momentum, and the numerical example with the drifts -0.3 and 3
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Pinch
public import WeibelThreshold.PoissonMeans

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

namespace Pinch

/-! ### The entropy of the two beams

The fast beam has the density `h = pker (4/5)`, the slow beam `1 - (h - 1)/10 = (121/125) |1 - (10/11) e^{iθ}|² / |1 - (4/5) e^{iθ}|²`. -/

theorem mean_ent_example_fast : mean (2 * π) (fun θ => ent (pker (4 / 5) θ - 1)) = -Real.log (9 / 25) := by
  have hc : Continuous (pker (4 / 5)) := (contDiff_pker (n := 0) (by norm_num) (by norm_num)).continuous
  have hl : Continuous fun θ => Real.log (den (4 / 5) θ) := continuous_log_den (by norm_num) (by norm_num)
  have h : (fun θ => ent (pker (4 / 5) θ - 1)) = fun θ => Real.log (9 / 25) * pker (4 / 5) θ - pker (4 / 5) θ * Real.log (den (4 / 5) θ) := by
    funext θ
    have h1 : Real.log (pker (4 / 5) θ) = Real.log (9 / 25) - Real.log (den (4 / 5) θ) := by
      rw [pker, Real.log_div (by norm_num) (den_pos (by norm_num) (by norm_num) θ).ne']
      norm_num
    rw [ent, add_sub_cancel, h1]
    ring
  rw [h, mean_sub (by fun_prop) (by fun_prop), mean_const_mul, mean_pker (by norm_num) (by norm_num),
    mean_pker_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  ring

theorem slow_density (θ : ℝ) : 1 + -(1 / 10 * (pker (4 / 5) θ - 1)) = 121 / 125 * (den (10 / 11) θ / den (4 / 5) θ) := by
  have h : den (4 / 5) θ ≠ 0 := (den_pos (by norm_num) (by norm_num) θ).ne'
  rw [pker]
  field_simp
  unfold den
  ring

theorem mean_ent_example_slow : mean (2 * π) (fun θ => ent (-(1 / 10 * (pker (4 / 5) θ - 1))))
    = Real.log (121 / 125) - 1 / 5 * (Real.log (3 / 11) - Real.log (9 / 25)) := by
  have hc : Continuous (pker (4 / 5)) := (contDiff_pker (n := 0) (by norm_num) (by norm_num)).continuous
  have hl : Continuous fun θ => Real.log (den (4 / 5) θ) := continuous_log_den (by norm_num) (by norm_num)
  have hl' : Continuous fun θ => Real.log (den (10 / 11) θ) := continuous_log_den (by norm_num) (by norm_num)
  have h : (fun θ => ent (-(1 / 10 * (pker (4 / 5) θ - 1))))
      = fun θ => ((11 / 10 * Real.log (121 / 125) + -(1 / 10 * Real.log (121 / 125)) * pker (4 / 5) θ)
        + (11 / 10 * Real.log (den (10 / 11) θ) - 11 / 10 * Real.log (den (4 / 5) θ)))
        - (1 / 10 * (pker (4 / 5) θ * Real.log (den (10 / 11) θ)) - 1 / 10 * (pker (4 / 5) θ * Real.log (den (4 / 5) θ))) := by
    funext θ
    have hd₁ := den_pos (r := 4 / 5) (by norm_num) (by norm_num) θ
    have hd₂ := den_pos (r := 10 / 11) (by norm_num) (by norm_num) θ
    have h1 : Real.log (1 + -(1 / 10 * (pker (4 / 5) θ - 1)))
        = Real.log (121 / 125) + (Real.log (den (10 / 11) θ) - Real.log (den (4 / 5) θ)) := by
      rw [slow_density, Real.log_mul (by norm_num) (div_pos hd₂ hd₁).ne', Real.log_div hd₂.ne' hd₁.ne']
    rw [ent, h1]
    ring
  rw [h, mean_sub (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop),
    mean_sub (by fun_prop) (by fun_prop), mean_sub (by fun_prop) (by fun_prop), mean_const (by positivity)]
  simp only [mean_const_mul]
  rw [mean_pker (by norm_num) (by norm_num), mean_log_den (by norm_num) (by norm_num), mean_log_den (by norm_num) (by norm_num),
    mean_pker_log (by norm_num) (by norm_num) (by norm_num) (by norm_num), mean_pker_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  ring

/-- `2 ln 11 - (32/11) ln 5 < 0.1141`. -/
theorem entropy_number : 22 * Real.log 11 - 32 * Real.log 5 ≤ 1.255 := by
  have h1 : 22 * Real.log 11 - 32 * Real.log 5 = Real.log (11 ^ 22 / 5 ^ 32) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [h1, Real.log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Both beams together. -/
theorem entropy_example : 10 / 11 * (Real.log (121 / 125) - 1 / 5 * (Real.log (3 / 11) - Real.log (9 / 25))) + 1 / 11 * -Real.log (9 / 25) ≤ 1.255 / 11 := by
  have h1 : Real.log (121 / 125) = 2 * Real.log 11 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (121 : ℝ) = 11 ^ 2 by norm_num, show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  have h2 : Real.log (3 / 11) = Real.log 3 - Real.log 11 := Real.log_div (by norm_num) (by norm_num)
  have h3 : Real.log (9 / 25) = 2 * Real.log 3 - 2 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    norm_num
  rw [h1, h2, h3]
  linarith [entropy_number]

/-! ### The potential: ten harmonics of the solution of Ampère's law -/

/-- Fourier coefficients of the potential at `(kλ)² = 1/20`. -/
noncomputable def exCoeff (i : ℕ) : ℝ := 3 / 5 * (4 / 5) ^ (i + 1) / (1 + 1 / 20 * ((i + 1 : ℕ) : ℝ) ^ 2)

/-- The potential. -/
noncomputable def exA (θ : ℝ) : ℝ := ∑ i ∈ Finset.range 10, exCoeff i * Real.cos ((i + 1 : ℕ) * θ)

theorem contDiff_exA {n : WithTop ℕ∞} : ContDiff ℝ n exA :=
  ContDiff.sum fun _ _ => contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem periodic_exA : Function.Periodic exA (2 * π) := by
  intro θ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Real.cos_add_nat_mul_two_pi]

theorem hasDerivAt_exA (θ : ℝ) : HasDerivAt exA (∑ i ∈ Finset.range 10, -(exCoeff i * (i + 1 : ℕ)) * Real.sin ((i + 1 : ℕ) * θ)) θ := by
  unfold exA
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (((hasDerivAt_id θ).const_mul ((i + 1 : ℕ) : ℝ)).cos).const_mul (exCoeff i)
  refine h.congr_deriv ?_
  simp only [id]
  ring

theorem mean_exA_sq : mean (2 * π) (fun θ => exA θ ^ 2) = ∑ i ∈ Finset.range 10, exCoeff i ^ 2 / 2 :=
  mean_sum_sq (φ := fun i x => Real.cos ((i + 1 : ℕ) * x)) (fun i => by fun_prop) mean_cos_mul_cos 10 exCoeff

theorem mean_deriv_exA_sq : mean (2 * π) (fun θ => deriv exA θ ^ 2) = ∑ i ∈ Finset.range 10, (-(exCoeff i * (i + 1 : ℕ))) ^ 2 / 2 := by
  have h : (fun θ => deriv exA θ ^ 2)
      = fun θ => (∑ i ∈ Finset.range 10, -(exCoeff i * (i + 1 : ℕ)) * Real.sin ((i + 1 : ℕ) * θ)) ^ 2 := by
    funext θ
    rw [(hasDerivAt_exA θ).deriv]
  rw [h]
  exact mean_sum_sq (φ := fun i x => Real.sin ((i + 1 : ℕ) * x)) (fun i => by fun_prop) mean_sin_mul_sin 10 fun i => -(exCoeff i * (i + 1 : ℕ))

theorem mean_pker_exA : mean (2 * π) (fun θ => 1 / 3 * (pker (4 / 5) θ - 1) * exA θ) = ∑ i ∈ Finset.range 10, 1 / 3 * exCoeff i * (4 / 5) ^ (i + 1) := by
  have hc : Continuous (pker (4 / 5)) := (contDiff_pker (n := 0) (by norm_num) (by norm_num)).continuous
  have h : (fun θ => 1 / 3 * (pker (4 / 5) θ - 1) * exA θ)
      = fun θ => ∑ i ∈ Finset.range 10, (1 / 3 * exCoeff i * (pker (4 / 5) θ * Real.cos ((i + 1 : ℕ) * θ)) - 1 / 3 * exCoeff i * Real.cos ((i + 1 : ℕ) * θ)) := by
    funext θ
    rw [exA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, mean_sum (f := fun i θ => 1 / 3 * exCoeff i * (pker (4 / 5) θ * Real.cos ((i + 1 : ℕ) * θ)) - 1 / 3 * exCoeff i * Real.cos ((i + 1 : ℕ) * θ)) _
    fun i => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_sub (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_pker_cos (by norm_num) (by norm_num) (i + 1),
    mean_cos_nat (Nat.succ_ne_zero i), mul_zero, sub_zero]

/-- The field part of the budget. -/
theorem field_example :
    1 / 20 / 2 * mean (2 * π) (fun θ => deriv exA θ ^ 2) + 1 / 2 * mean (2 * π) (fun θ => exA θ ^ 2)
      - 3 / 10 * 3 * mean (2 * π) (fun θ => 1 / 3 * (pker (4 / 5) θ - 1) * exA θ) < -0.1189 := by
  rw [mean_exA_sq, mean_deriv_exA_sq, mean_pker_exA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, exCoeff]
  norm_num

theorem profileBudget_example : profileBudget (1 / 20) (3 / 10) 3 (fun θ => 1 / 3 * (pker (4 / 5) θ - 1)) exA < -0.0047 := by
  have h₁ : (fun θ => ent (-(3 / 10) * (1 / 3 * (pker (4 / 5) θ - 1)))) = fun θ => ent (-(1 / 10 * (pker (4 / 5) θ - 1))) := by
    funext θ
    congr 1
    ring
  have h₂ : (fun θ => ent (3 * (1 / 3 * (pker (4 / 5) θ - 1)))) = fun θ => ent (pker (4 / 5) θ - 1) := by
    funext θ
    congr 1
    ring
  have w₁ : (3 : ℝ) / (3 / 10 + 3) = 10 / 11 := by norm_num
  have w₂ : (3 / 10 : ℝ) / (3 / 10 + 3) = 1 / 11 := by norm_num
  unfold profileBudget
  rw [h₁, h₂, mean_ent_example_fast, mean_ent_example_slow, w₁, w₂]
  have := field_example
  have := entropy_example
  norm_num at *
  linarith

end Pinch

/-! ### The theorems -/

/-- **Proposition 17, two beams.** For every `s > 0` there are two cold beams with `b E[P²] = s`, a wavelength, and a neutral state without electric field
that has the same distribution of canonical momentum and a negative budget. -/
theorem pinch_two_beams (n : ℕ) {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) {s : ℝ} (hs : 0 < s) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ b * ∫ P, P ^ 2 ∂twoColdBeams u₁ u₂ = s ∧ ∃ L : ℝ, 0 < L ∧
      ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams u₁ u₂) L A ρ ∧
        budget volume energyNR b (twoColdBeams u₁ u₂) L (magneticEnergy1 L lam A) A ρ < 0 := by
  obtain ⟨v₁, v₂, hv₁, hv₂, hv, f, A, hf, hA, hfp, hAp, hf0, h₁, h₂, hneg⟩ := Pinch.hasProfile_zero hs
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsq : √b ^ 2 = b := Real.sq_sqrt hb.le
  obtain ⟨L, hL, -, H⟩ := Pinch.exists_state_of_profile (n + 1) hb hlam le_rfl hv₁ hv₂ hf hA hfp hAp hf0 h₁ h₂ hneg
  refine ⟨v₁ / √b, v₂ / √b, div_pos hv₁ hsb, div_pos hv₂ hsb, ?_, L, hL, H⟩
  rw [integral_twoColdBeams (div_pos hv₁ hsb) (div_pos hv₂ hsb), ← hv, neg_sq, div_pow, div_pow, hsq]
  field_simp

/-- The two beams of the example: density ratio 10 : 1, mean momentum zero and mean square momentum 0.9, so no mode grows at any wavelength. -/
theorem pinch_example_beams :
    twoColdBeams (3 / 10) 3 = ENNReal.ofReal (10 / 11) • Measure.dirac (-(3 / 10)) + ENNReal.ofReal (1 / 11) • Measure.dirac 3 ∧
      ∫ P, P ∂twoColdBeams (3 / 10) 3 = 0 ∧ ∫ P, P ^ 2 ∂twoColdBeams (3 / 10) 3 = 9 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold twoColdBeams
    norm_num
  · rw [integral_twoColdBeams (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_twoColdBeams (by norm_num) (by norm_num)]
    norm_num

/-- The state of the example in explicit form: the density `(1 + P f(x)) M(w)` with a Maxwellian `M`. -/
theorem pinch_example_form (n : ℕ) {L lam : ℝ} (hL : 0 < L) (hk : (2 * π / L * lam) ^ 2 = 1 / 20) :
    ∃ A f : ℝ → ℝ, ContDiff ℝ 1 f ∧ IsNeutralState1 energyNR (twoColdBeams (3 / 10) 3) L A (Pinch.pinchState (n + 1) 1 f) ∧
      budget volume energyNR 1 (twoColdBeams (3 / 10) 3) L (magneticEnergy1 L lam A) A (Pinch.pinchState (n + 1) 1 f) < -0.0047 := by
  have hf : ContDiff ℝ 1 fun θ => 1 / 3 * (Pinch.pker (4 / 5) θ - 1) :=
    contDiff_const.mul ((Pinch.contDiff_pker (by norm_num) (by norm_num)).sub contDiff_const)
  have hc : Continuous (Pinch.pker (4 / 5)) := (Pinch.contDiff_pker (n := 0) (by norm_num) (by norm_num)).continuous
  have hf0 : mean (2 * π) (fun θ => 1 / 3 * (Pinch.pker (4 / 5) θ - 1)) = 0 := by
    rw [mean_const_mul, mean_sub hc continuous_const, Pinch.mean_pker (by norm_num) (by norm_num), mean_const (by positivity)]
    ring
  have hfp : Function.Periodic (fun θ => 1 / 3 * (Pinch.pker (4 / 5) θ - 1)) (2 * π) := fun θ => by simp only [Pinch.periodic_pker _ θ]
  have h₁ : ∀ θ, 0 ≤ 1 + -(3 / 10) * (1 / 3 * (Pinch.pker (4 / 5) θ - 1)) := by
    intro θ
    have h : 1 + -(3 / 10) * (1 / 3 * (Pinch.pker (4 / 5) θ - 1)) = 1 + -(1 / 10 * (Pinch.pker (4 / 5) θ - 1)) := by ring
    rw [h, Pinch.slow_density]
    have := Pinch.den_pos (r := 4 / 5) (by norm_num) (by norm_num) θ
    have := Pinch.den_pos (r := 10 / 11) (by norm_num) (by norm_num) θ
    positivity
  have h₂ : ∀ θ, 0 ≤ 1 + 3 * (1 / 3 * (Pinch.pker (4 / 5) θ - 1)) := by
    intro θ
    linarith [Pinch.pker_pos (r := 4 / 5) (by norm_num) (by norm_num) θ]
  have hstate := Pinch.isNeutralState1_profile (n + 1) one_pos hL (by norm_num) (by norm_num) hf Pinch.contDiff_exA hfp Pinch.periodic_exA hf0 h₁ h₂
  have hbudget := Pinch.budget_profile (lam := lam) (n + 1) one_pos hL (by norm_num) (by norm_num) hf.continuous Pinch.contDiff_exA hf0 h₁ h₂
  rw [hk, one_mul] at hbudget
  rw [Real.sqrt_one, div_one, div_one] at hstate hbudget
  exact ⟨_, _, contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id)), hstate, hbudget.trans_lt Pinch.profileBudget_example⟩

/-- **Proposition 17, the example.** At the temperature `T = 1` the beams with the drifts `-0.3` and `3` and the density ratio 10 : 1 have, at
`(kλ)² = 1/20`, a neutral state without electric field whose budget is below `-0.0047` per electron. -/
theorem pinch_example (n : ℕ) {L lam : ℝ} (hL : 0 < L) (hk : (2 * π / L * lam) ^ 2 = 1 / 20) :
    ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ), IsNeutralState1 energyNR (twoColdBeams (3 / 10) 3) L A ρ ∧
      budget volume energyNR 1 (twoColdBeams (3 / 10) 3) L (magneticEnergy1 L lam A) A ρ < -0.0047 := by
  obtain ⟨A, f, -, h1, h2⟩ := pinch_example_form n hL hk
  exact ⟨A, _, h1, h2⟩

end WeibelThreshold
