-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Direction.lean - the direction in which the functional of the theorem "every momentum distribution" decreases
-/
-- version 1.4, December 2026
module

public import WeibelThreshold.Fejer

@[expose] public section

open MeasureTheory Finset Filter
open scoped Real Topology

namespace WeibelThreshold

/-- The coordinate `θ` with `dθ = q dx` for a weight `q > 0` of mean one, and its inverse `σ`. -/
theorem exists_coordinate {L : ℝ} (hL : 0 < L) {q : ℝ → ℝ} (hqc : Continuous q) (hqper : Function.Periodic q L) (hq0 : ∀ x, 0 < q x)
    (hq1 : mean L q = 1) : ∃ θ σ : ℝ → ℝ, (∀ x, HasDerivAt θ (q x) x) ∧ (∀ t, HasDerivAt σ (q (σ t))⁻¹ t) ∧ (∀ x, σ (θ x) = x) ∧ (∀ t, θ (σ t) = t)
      ∧ (∀ x, θ (x + L) = θ x + L) ∧ (∀ t, σ (t + L) = σ t + L) ∧ ∀ F : ℝ → ℝ, Continuous F → mean L (fun t => F (σ t)) = mean L (fun x => q x * F x) := by
  set τ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, q s with hτ
  have hint : ∀ a b, IntervalIntegrable q volume a b := fun a b => hqc.intervalIntegrable a b
  have hτd : ∀ x, HasDerivAt τ (q x) x := fun x => intervalIntegral.integral_hasDerivAt_right (hint _ _)
    hqc.stronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun x => (hτd x).continuousAt
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτL : τ L = L := by
    have h := hq1
    unfold mean at h
    rw [inv_mul_eq_iff_eq_mul₀ hL.ne', mul_one] at h
    exact h
  have hτper : ∀ x, τ (x + L) = τ x + L := by
    intro x
    have h1 : ∫ s in x..(x + L), q s = ∫ s in (0 : ℝ)..(0 + L), q s := hqper.intervalIntegral_add_eq x 0
    rw [zero_add] at h1
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x (x + L))
    rw [h1] at h2
    exact h2.symm.trans (congrArg (fun z => τ x + z) hτL)
  have hmono : StrictMono τ := strictMono_of_hasDerivAt_pos hτd hq0
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ x, c ≤ q x := by
    obtain ⟨x0, _, hx0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_isMinOn ⟨0, Set.left_mem_Icc.2 hL.le⟩ hqc.continuousOn
    refine ⟨q x0, hq0 x0, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hqper.exists_mem_Ico₀ hL x
    rw [hxy]
    exact hx0 (Set.Ico_subset_Icc_self hy)
  have hlin : Monotone fun x => τ x - c * x := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun x => q x - c) (fun x => ?_) fun x => sub_nonneg.2 (hc x)
    exact (hτd x).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hsurj : Function.Surjective τ := by
    refine hτc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc0)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have h := hlin hx
      simp only [hτ0, mul_zero, sub_zero] at h
      simp only [id]
      linarith
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc0)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      have h := hlin hx
      simp only [hτ0, mul_zero, sub_zero] at h
      simp only [id]
      linarith
  set e := (hmono.orderIsoOfSurjective τ hsurj).toHomeomorph with he
  set σ : ℝ → ℝ := fun t => e.symm t with hσ
  have hσc : Continuous σ := e.symm.continuous
  have hτσ : ∀ t, τ (σ t) = t := fun t => e.apply_symm_apply t
  have hστ : ∀ x, σ (τ x) = x := fun x => e.symm_apply_apply x
  have hσd : ∀ t, HasDerivAt σ (q (σ t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse hσc.continuousAt (hτd (σ t)) (hq0 _).ne' (Eventually.of_forall hτσ)
  have hσper : ∀ t, σ (t + L) = σ t + L := fun t => hmono.injective (by rw [hτσ, hτper, hτσ])
  refine ⟨τ, σ, hτd, hσd, hστ, hτσ, hτper, hσper, fun F hF => ?_⟩
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L) (f := τ) (f' := q) (g := fun t => F (σ t)) (fun x _ => hτd x)
    hqc.continuousOn (hF.comp hσc)
  rw [hτ0, hτL] at h
  unfold mean
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp, hστ]
  ring

/-! ### Two increasing functions -/

/-- `Y(r) = ∫₀ʳ exp (u²/4) du`. -/
noncomputable def bigY (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, Real.exp (u ^ 2 / 4)

theorem hasDerivAt_bigY (r : ℝ) : HasDerivAt bigY (Real.exp (r ^ 2 / 4)) r := by
  have hc : Continuous fun u : ℝ => Real.exp (u ^ 2 / 4) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem continuous_bigY : Continuous bigY := continuous_iff_continuousAt.2 fun r => (hasDerivAt_bigY r).continuousAt

theorem monotone_bigY : Monotone bigY := monotone_of_hasDerivAt_nonneg hasDerivAt_bigY fun _ => (Real.exp_pos _).le

theorem bigY_zero : bigY 0 = 0 := intervalIntegral.integral_same

/-- `Y(r) - r` increases. -/
theorem monotone_bigY_sub : Monotone fun r => bigY r - r := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun r => Real.exp (r ^ 2 / 4) - 1) (fun r => (hasDerivAt_bigY r).sub (hasDerivAt_id r)) fun r => ?_
  exact sub_nonneg.2 (Real.one_le_exp (by positivity))

/-- `r exp (r²/4) - Y(r)` increases. -/
theorem monotone_U_sub_bigY : Monotone fun r => r * Real.exp (r ^ 2 / 4) - bigY r := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun r => r ^ 2 / 2 * Real.exp (r ^ 2 / 4)) (fun r => ?_) fun r => by positivity
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 4) (r / 2) r := by
    refine ((hasDerivAt_pow 2 r).div_const 4).congr_deriv ?_
    simp
    ring
  refine (((hasDerivAt_id r).mul h1.exp).sub (hasDerivAt_bigY r)).congr_deriv ?_
  simp only [id]
  ring

theorem monotone_exp34 : Monotone fun r : ℝ => r * Real.exp (3 * r ^ 2 / 4) := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun r => (1 + 3 * r ^ 2 / 2) * Real.exp (3 * r ^ 2 / 4)) (fun r => ?_) fun r => by positivity
  have h1 : HasDerivAt (fun r : ℝ => 3 * r ^ 2 / 4) (3 * r / 2) r := by
    refine (((hasDerivAt_pow 2 r).const_mul 3).div_const 4).congr_deriv ?_
    push_cast
    ring
  refine ((hasDerivAt_id r).mul h1.exp).congr_deriv ?_
  simp only [id]
  ring

theorem mul_sub_nonneg_of_monotone {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (a b : ℝ) : 0 ≤ (f a - f b) * (g a - g b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf h)) (sub_nonpos.2 (hg h))
  · exact mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))

theorem abs_bigY_le {r R : ℝ} (hr : |r| ≤ R) : |bigY r| ≤ R * Real.exp (R ^ 2 / 4) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hr
  have hle : ∀ r, 0 ≤ r → bigY r ≤ r * Real.exp (r ^ 2 / 4) := fun r hr0 => by
    have := monotone_U_sub_bigY hr0
    simp only [zero_mul, bigY_zero, sub_zero] at this
    linarith
  have hodd : ∀ r, bigY (-r) = -bigY r := fun r => by
    unfold bigY
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun u : ℝ => Real.exp (u ^ 2 / 4))
    simp only [neg_sq, neg_zero] at h
    rw [h, intervalIntegral.integral_symm]
  have habs : |bigY r| = bigY |r| := by
    rcases le_total 0 r with h | h
    · have h1 := monotone_bigY h
      rw [bigY_zero] at h1
      rw [abs_of_nonneg h, abs_of_nonneg h1]
    · have h1 := monotone_bigY h
      rw [bigY_zero] at h1
      rw [abs_of_nonpos h, abs_of_nonpos h1, hodd]
  rw [habs]
  calc bigY |r| ≤ |r| * Real.exp (|r| ^ 2 / 4) := hle _ (abs_nonneg _)
    _ ≤ R * Real.exp (R ^ 2 / 4) := by gcongr

/-! ### The direction -/

/-- A continuously differentiable function on the circle of length `2π`, with its derivative. -/
structure Adm (x x' : ℝ → ℝ) : Prop where
  periodic : Function.Periodic x (2 * π)
  deriv : ∀ t, HasDerivAt x (x' t) t
  cont : Continuous x'

theorem Adm.continuous {x x' : ℝ → ℝ} (h : Adm x x') : Continuous x := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt

theorem Adm.periodic' {x x' : ℝ → ℝ} (h : Adm x x') : Function.Periodic x' (2 * π) := by
  intro t
  have h1 : HasDerivAt x (x' (t + 2 * π)) t := by
    have h2 := (h.deriv (t + 2 * π)).comp_add_const t (2 * π)
    have h3 : (fun s => x (s + 2 * π)) = x := funext h.periodic
    rwa [h3] at h2
  exact h1.unique (h.deriv t)

/-- `⟨exp (x²/2)⟩`. -/
noncomputable def wbar (x : ℝ → ℝ) : ℝ := mean (2 * π) fun t => Real.exp (x t ^ 2 / 2)

/-- `⟨exp (x²/2)⟩ ⟨x'² exp (-x²/2)⟩`. -/
noncomputable def bigD (x x' : ℝ → ℝ) : ℝ := wbar x * mean (2 * π) fun t => x' t ^ 2 * Real.exp (-(x t ^ 2 / 2))

/-- The derivative of the functional `functional` below at `x` in the direction `φ`. -/
noncomputable def dirDeriv (s κ δ : ℝ) (N : ℕ) (x x' φ φ' : ℝ → ℝ) : ℝ :=
  (1 + κ / 2 * bigD x x') * (mean (2 * π) (fun t => Real.exp (x t ^ 2 / 2) * (x t * φ t)) / wbar x)
    + κ / 2 * (wbar x * mean (2 * π) (fun t => (2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2))))
    - s * mean (2 * π) (fun t => φ t * opA N x t) + δ * mean (2 * π) (fun t => 2 * (x t * φ t) * Real.exp (x t ^ 2))

theorem one_le_wbar {x : ℝ → ℝ} (hx : Continuous x) : 1 ≤ wbar x := by
  have h := mean_mono Real.two_pi_pos (continuous_const (y := (1 : ℝ))) (by fun_prop : Continuous fun t => Real.exp (x t ^ 2 / 2))
    fun t => Real.one_le_exp (by positivity)
  rwa [mean_const Real.two_pi_pos] at h

set_option maxHeartbeats 1600000 in
/-- **The direction.** For every `x` there is a `φ` along which the derivative is at most `-(κ/2) D V`, where `V ≥ (⟨x²⟩ - ⟨x⟩²)/⟨W⟩²`,
with explicit bounds of `φ` and `φ'`. -/
theorem exists_direction {s κ δ : ℝ} {N : ℕ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hN1 : 1 ≤ N) (hsκ : ∀ n : ℕ, 1 ≤ n → s * n ≤ 1 + κ * n ^ 2)
    (hN : s ≤ κ * N) {x x' : ℝ → ℝ} (hx : Adm x x') {R : ℝ} (hR : ∀ t, |x t| ≤ R) :
    ∃ φ φ' : ℝ → ℝ, Adm φ φ'
      ∧ dirDeriv s κ δ N x x' φ φ' ≤ -(κ / 2 * bigD x x' * ((mean (2 * π) (fun t => x t ^ 2) - mean (2 * π) x ^ 2) / wbar x ^ 2))
      ∧ (∀ t, |φ t| ≤ Real.exp (R ^ 2 / 4) * ((2 * N + 4 * N ^ 2) * (R * Real.exp (R ^ 2 / 4))))
      ∧ mean (2 * π) (fun t => φ' t ^ 2) ≤ (2 * Real.exp (R ^ 2 / 2) ^ 3 * N ^ 2
          + Real.exp (R ^ 2 / 2) * (R * ((2 * N + 4 * N ^ 2) * (R * Real.exp (R ^ 2 / 4)))) ^ 2) * mean (2 * π) (fun t => x' t ^ 2) := by
  have h2π := Real.two_pi_pos
  have hxc := hx.continuous
  have hx'c := hx.cont
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  set w := wbar x with hw
  have hw1 : 1 ≤ w := one_le_wbar hxc
  have hw0 : 0 < w := by linarith
  set W : ℝ → ℝ := fun t => Real.exp (x t ^ 2 / 2) with hW
  have hWc : Continuous W := by fun_prop
  have hW0 : ∀ t, 0 < W t := fun t => Real.exp_pos _
  have hW1 : ∀ t, 1 ≤ W t := fun t => Real.one_le_exp (by positivity)
  set q : ℝ → ℝ := fun t => w⁻¹ * W t with hq
  have hqc : Continuous q := by fun_prop
  have hq0 : ∀ t, 0 < q t := fun t => mul_pos (inv_pos.2 hw0) (hW0 t)
  have hqper : Function.Periodic q (2 * π) := fun t => by simp only [hq, hW, hx.periodic t]
  have hq1 : mean (2 * π) q = 1 := by
    rw [hq, mean_const_mul]
    exact inv_mul_cancel₀ hw0.ne'
  have hqW : ∀ t, w * q t = W t := fun t => mul_inv_cancel_left₀ hw0.ne' _
  obtain ⟨θ, σ, hθd, hσd, hσθ, hθσ, hθper, hσper, hsub⟩ := exists_coordinate h2π hqc hqper hq0 hq1
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθd t).continuousAt
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt
  -- `F` in the coordinate `τ` for a function given in `θ`
  have hsub' : ∀ G : ℝ → ℝ, Continuous G → mean (2 * π) (fun t => q t * G (θ t)) = mean (2 * π) G := by
    intro G hG
    rw [← hsub (fun t => G (θ t)) (hG.comp hθc)]
    simp only [hθσ]
  -- the function y in the coordinate θ
  set y : ℝ → ℝ := fun t => bigY (x (σ t)) with hy
  set y' : ℝ → ℝ := fun t => Real.exp (x (σ t) ^ 2 / 4) * (x' (σ t) * (q (σ t))⁻¹) with hy'
  have hyA : Adm y y' := by
    refine ⟨fun t => by simp only [hy, hσper, hx.periodic (σ t)], fun t => ?_, ?_⟩
    · exact (hasDerivAt_bigY _).comp t ((hx.deriv (σ t)).comp t (hσd t))
    · have : Continuous fun t => (q (σ t))⁻¹ := (hqc.comp hσc).inv₀ fun t => (hq0 _).ne'
      fun_prop
  have hyc := hyA.continuous
  set ψ : ℝ → ℝ := opA N y with hψ
  set ψ' : ℝ → ℝ := opA N y' with hψ'
  have hψc : Continuous ψ := continuous_opA N hyc
  have hψ'c : Continuous ψ' := continuous_opA N hyA.cont
  have hψd : ∀ t, HasDerivAt ψ (ψ' t) t := hasDerivAt_opA N hyA.periodic hyA.deriv hyA.cont
  have hψper : Function.Periodic ψ (2 * π) := periodic_opA N hyA.periodic
  -- the direction
  set φ : ℝ → ℝ := fun t => -(Real.exp (x t ^ 2 / 4) * ψ (θ t)) with hφ
  set φ' : ℝ → ℝ := fun t => -(Real.exp (x t ^ 2 / 4) * (x t * x' t / 2 * ψ (θ t) + ψ' (θ t) * q t)) with hφ'
  have hφA : Adm φ φ' := by
    refine ⟨fun t => ?_, fun t => ?_, by fun_prop⟩
    · simp only [hφ, hx.periodic t, hθper, hψper (θ t)]
    · have h1 : HasDerivAt (fun t => x t ^ 2 / 4) (x t * x' t / 2) t := by
        refine (((hx.deriv t).pow 2).div_const 4).congr_deriv ?_
        simp
        ring
      refine ((h1.exp.mul ((hψd (θ t)).comp t (hθd t))).neg).congr_deriv ?_
      simp only [hφ', Function.comp]
      ring
  have hφc := hφA.continuous
  have hφ'c := hφA.cont
  have he4 : ∀ t, Real.exp (x t ^ 2 / 4) ^ 2 = W t := fun t => by
    rw [← Real.exp_nat_mul]
    simp only [hW]
    congr 1
    push_cast
    ring
  -- bounds
  have hyB : ∀ t, |y t| ≤ R * Real.exp (R ^ 2 / 4) := fun t => abs_bigY_le (hR _)
  set B1 : ℝ := (2 * N + 4 * N ^ 2) * (R * Real.exp (R ^ 2 / 4)) with hB1
  have hψB : ∀ t, |ψ t| ≤ B1 := fun t => abs_opA_le N hyc hyB t
  have hB10 : 0 ≤ B1 := (abs_nonneg _).trans (hψB 0)
  have hxR : ∀ t, x t ^ 2 ≤ R ^ 2 := fun t => sq_le_sq' (by linarith [(abs_le.1 (hR t)).1]) (abs_le.1 (hR t)).2
  have hWE : ∀ t, W t ≤ Real.exp (R ^ 2 / 2) := fun t => Real.exp_le_exp.2 (by linarith [hxR t])
  set E := Real.exp (R ^ 2 / 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hwE : w ≤ E := by
    have := mean_mono h2π hWc (continuous_const (y := E)) hWE
    rwa [mean_const h2π] at this
  have hqE : ∀ t, q t ≤ E := fun t => by
    have h1 : q t ≤ W t := by
      have h2 := hqW t
      nlinarith [hq0 t]
    exact h1.trans (hWE t)
  -- identities
  have hy'sq : ∀ t, q t * y' (θ t) ^ 2 = w * x' t ^ 2 := by
    intro t
    simp only [hy', hσθ]
    rw [mul_pow, he4, ← hqW]
    have := (hq0 t).ne'
    field_simp
  have hDy : mean (2 * π) (fun t => y' t ^ 2) = w * mean (2 * π) (fun t => x' t ^ 2) := by
    rw [← hsub' (fun t => y' t ^ 2) (hyA.cont.pow 2), ← mean_const_mul]
    simp only [hy'sq]
  have hψ2 : mean (2 * π) (fun t => φ t ^ 2) = w * mean (2 * π) (fun t => ψ t ^ 2) := by
    rw [← hsub' (fun t => ψ t ^ 2) (hψc.pow 2), ← mean_const_mul]
    congr 1
    ext t
    simp only [hφ]
    rw [neg_sq, mul_pow, he4, ← hqW]
    ring
  have hDy0 : 0 ≤ mean (2 * π) (fun t => y' t ^ 2) := mean_nonneg h2π fun t => sq_nonneg _
  have hDx0 : 0 ≤ mean (2 * π) (fun t => x' t ^ 2) := mean_nonneg h2π fun t => sq_nonneg _
  refine ⟨φ, φ', hφA, ?_, fun t => ?_, ?_⟩
  · -- the derivative
    set U : ℝ → ℝ := fun t => x (σ t) * Real.exp (x (σ t) ^ 2 / 4) with hU
    have hUc : Continuous U := by fun_prop
    have h1 : mean (2 * π) (fun t => Real.exp (x t ^ 2 / 2) * (x t * φ t)) / w = -mean (2 * π) (fun t => U t * ψ t) := by
      rw [← hsub' (fun t => U t * ψ t) (hUc.mul hψc), div_eq_inv_mul, ← mean_const_mul, ← neg_one_mul, ← mean_const_mul]
      congr 1
      ext t
      simp only [hU, hσθ, hφ, hq, hW]
      ring
    have h2 : w * mean (2 * π) (fun t => (2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2))) = -2 * mean (2 * π) (fun t => y' t * ψ' t) := by
      rw [← hsub' (fun t => y' t * ψ' t) (hyA.cont.mul hψ'c), ← mean_const_mul, ← mean_const_mul]
      congr 1
      ext t
      have h3 : Real.exp (-(x t ^ 2 / 2)) = (w * q t)⁻¹ := by rw [hqW, Real.exp_neg]
      simp only [hy', hσθ, hφ, hφ']
      rw [h3]
      have := (hq0 t).ne'
      field_simp
      ring
    have h3 : -mean (2 * π) (fun t => φ t * opA N x t) ≤ mean (2 * π) (fun t => y' t ^ 2) := by
      have h4 := mean_mul_opA_le N hx.periodic hx.deriv hx'c (g := fun t => -φ t) (by fun_prop) (l := w⁻¹) (inv_pos.2 hw0)
      have h5 : (fun t => -φ t * opA N x t) = fun t => -1 * (φ t * opA N x t) := by
        ext t
        ring
      have h6 : mean (2 * π) (fun t => ψ t ^ 2) ≤ mean (2 * π) (fun t => y' t ^ 2) := mean_opA_sq_le N hyA.periodic hyA.deriv hyA.cont
      simp only [neg_sq] at h4
      rw [h5, mean_const_mul, hψ2] at h4
      have h7 : w⁻¹ / 2 * (w * mean (2 * π) fun t => ψ t ^ 2) + (2 * w⁻¹)⁻¹ * mean (2 * π) (fun t => x' t ^ 2)
          = 1 / 2 * mean (2 * π) (fun t => ψ t ^ 2) + 1 / 2 * mean (2 * π) (fun t => y' t ^ 2) := by
        rw [hDy]
        field_simp
      rw [h7] at h4
      linarith
    have h4 : mean (2 * π) (fun t => 2 * (x t * φ t) * Real.exp (x t ^ 2)) ≤ 0 := by
      have h5 := mean_mul_opA_nonneg N (f := y) (g := fun t => x (σ t) * Real.exp (3 * x (σ t) ^ 2 / 4)) hyc (by fun_prop)
        fun a b => mul_sub_nonneg_of_monotone monotone_exp34 monotone_bigY _ _
      have h6 : mean (2 * π) (fun t => 2 * (x t * φ t) * Real.exp (x t ^ 2))
          = -(2 * w) * mean (2 * π) (fun t => x (σ t) * Real.exp (3 * x (σ t) ^ 2 / 4) * opA N y t) := by
        rw [← hsub' (fun t => x (σ t) * Real.exp (3 * x (σ t) ^ 2 / 4) * opA N y t) ((by fun_prop : Continuous fun t => x (σ t) * Real.exp (3 * x (σ t) ^ 2 / 4)).mul hψc), ← mean_const_mul]
        congr 1
        ext t
        simp only [hσθ, hφ]
        have h7 : Real.exp (x t ^ 2 / 4) * Real.exp (x t ^ 2) = w * q t * Real.exp (3 * x t ^ 2 / 4) := by
          rw [hqW]
          simp only [hW]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination (-2 * x t * ψ (θ t)) * h7
      rw [h6]
      nlinarith
    have h5 : mean (2 * π) (fun t => y t * ψ t) ≤ mean (2 * π) (fun t => U t * ψ t) := by
      have h6 := mean_mul_opA_nonneg N (f := y) (g := fun t => U t - y t) hyc (by fun_prop)
        fun a b => mul_sub_nonneg_of_monotone monotone_U_sub_bigY monotone_bigY _ _
      have h7 : (fun t => (U t - y t) * opA N y t) = fun t => U t * ψ t - y t * ψ t := by
        ext t
        simp only [hψ]
        ring
      rw [h7, mean_sub (by fun_prop) (by fun_prop)] at h6
      linarith
    have h6 := key_opA hκ hsκ hN hyA.periodic hyA.deriv hyA.cont
    have h7 : (mean (2 * π) (fun t => x t ^ 2) - mean (2 * π) x ^ 2) / w ^ 2 ≤ mean (2 * π) (fun t => y t * ψ t) := by
      refine le_trans ?_ (variance_le_opA hN1 hyc)
      have h8 := variance_form_mono h2π (f := x) (g := fun t => bigY (x t)) (α := fun _ => 1) (β := W) hxc (continuous_bigY.comp hxc) continuous_const hWc
        fun a b => by
          have h9 : (x a - x b) ^ 2 ≤ (bigY (x a) - bigY (x b)) ^ 2 := by
            rw [sq_le_sq]
            rcases le_total (x a) (x b) with h | h
            · have h10 := monotone_bigY_sub h
              have h11 := monotone_bigY h
              simp only at h10
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              linarith
            · have h10 := monotone_bigY_sub h
              have h11 := monotone_bigY h
              simp only at h10
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              linarith
          have h12 : 1 ≤ W a * W b := one_le_mul_of_one_le_of_one_le (hW1 a) (hW1 b)
          rw [mul_one, mul_one]
          exact h9.trans (le_mul_of_one_le_right (sq_nonneg _) h12)
      simp only [one_mul, mean_const h2π] at h8
      have h13 : mean (2 * π) (fun t => W t * bigY (x t) ^ 2) = w * mean (2 * π) (fun t => y t ^ 2) := by
        rw [← hsub' (fun t => y t ^ 2) (hyc.pow 2), ← mean_const_mul]
        congr 1
        ext t
        simp only [hy, hσθ]
        rw [← hqW]
        ring
      have h14 : mean (2 * π) (fun t => W t * bigY (x t)) = w * mean (2 * π) y := by
        rw [← hsub' y hyc, ← mean_const_mul]
        congr 1
        ext t
        simp only [hy, hσθ]
        rw [← hqW]
        ring
      rw [h13, h14] at h8
      have h15 : mean (2 * π) W = w := rfl
      rw [h15] at h8
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := h8
        _ = _ := by ring
    have hD0 : 0 ≤ bigD x x' := mul_nonneg hw0.le (mean_nonneg h2π fun t => by positivity)
    unfold dirDeriv
    rw [← hw, h1, h2]
    have h8 : s * -mean (2 * π) (fun t => φ t * opA N x t) ≤ s * mean (2 * π) (fun t => y' t ^ 2) := mul_le_mul_of_nonneg_left h3 hs
    have h9 : δ * mean (2 * π) (fun t => 2 * (x t * φ t) * Real.exp (x t ^ 2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ h4
    have h10 : 0 ≤ κ / 2 * bigD x x' := by positivity
    have h11 := mul_le_mul_of_nonneg_left h7 h10
    have h12 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 + κ / 2 * bigD x x')
    change _ ≤ mean (2 * π) (fun t => y t * ψ t) + κ * mean (2 * π) (fun t => y' t * ψ' t) at h6
    linarith
  · -- the size of φ
    simp only [hφ, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (x t ^ 2 / 4) ≤ Real.exp (R ^ 2 / 4) := Real.exp_le_exp.2 (by linarith [hxR t])
    exact mul_le_mul h1 (hψB _) (abs_nonneg _) (Real.exp_pos _).le
  · -- the size of φ'
    have h1 : ∀ t, φ' t ^ 2 ≤ 2 * E ^ 2 * (q t * ψ' (θ t) ^ 2) + E * (R * B1) ^ 2 * x' t ^ 2 := by
      intro t
      have h2 : φ' t ^ 2 = W t * (x t * x' t / 2 * ψ (θ t) + ψ' (θ t) * q t) ^ 2 := by
        simp only [hφ']
        rw [neg_sq, mul_pow, he4]
      have h3 : (x t * ψ (θ t)) ^ 2 ≤ (R * B1) ^ 2 := by
        rw [← sq_abs, abs_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hR t) (hψB _) (abs_nonneg _) hR0) 2
      have h4 : (x t * x' t / 2 * ψ (θ t) + ψ' (θ t) * q t) ^ 2 ≤ 1 / 2 * ((R * B1) ^ 2 * x' t ^ 2) + 2 * (E * (q t * ψ' (θ t) ^ 2)) := by
        have h5 : (x t * x' t / 2 * ψ (θ t)) ^ 2 ≤ 1 / 4 * ((R * B1) ^ 2 * x' t ^ 2) := by
          calc _ = 1 / 4 * ((x t * ψ (θ t)) ^ 2 * x' t ^ 2) := by ring
            _ ≤ _ := by gcongr
        have h6 : (ψ' (θ t) * q t) ^ 2 ≤ E * (q t * ψ' (θ t) ^ 2) := by
          calc _ = q t * (q t * ψ' (θ t) ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hqE t) (mul_nonneg (hq0 t).le (sq_nonneg _))
        nlinarith [sq_nonneg (x t * x' t / 2 * ψ (θ t) - ψ' (θ t) * q t)]
      rw [h2]
      have h7 : 0 ≤ 1 / 2 * ((R * B1) ^ 2 * x' t ^ 2) + 2 * (E * (q t * ψ' (θ t) ^ 2)) := le_trans (sq_nonneg _) h4
      calc _ ≤ E * (1 / 2 * ((R * B1) ^ 2 * x' t ^ 2) + 2 * (E * (q t * ψ' (θ t) ^ 2))) := mul_le_mul (hWE t) h4 (sq_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ E) (mul_nonneg (sq_nonneg (R * B1)) (sq_nonneg (x' t)))]
    have h2 := mean_mono h2π (hφ'c.pow 2) (by fun_prop) h1
    rw [mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, hsub' (fun t => ψ' t ^ 2) (hψ'c.pow 2)] at h2
    have h3 : mean (2 * π) (fun t => ψ' t ^ 2) ≤ (N : ℝ) ^ 2 * (E * mean (2 * π) (fun t => x' t ^ 2)) := by
      refine (mean_opA_sq_le' N hyA.cont).trans ?_
      rw [hDy]
      gcongr
    calc _ ≤ _ := h2
      _ ≤ 2 * E ^ 2 * ((N : ℝ) ^ 2 * (E * mean (2 * π) (fun t => x' t ^ 2))) + E * (R * B1) ^ 2 * mean (2 * π) (fun t => x' t ^ 2) := by gcongr
      _ = _ := by ring

end WeibelThreshold
