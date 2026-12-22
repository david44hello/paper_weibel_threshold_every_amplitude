-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Variance.lean - Wirtinger's inequality, its weighted form, and the variance inequality for log-concave weights on the circle
-/
-- version 1.3, December 2026
module

public import WeibelThreshold.CircleBound
public import WeibelThreshold.FreeEnergy

@[expose] public section

open MeasureTheory Filter
open scoped Real Topology

namespace WeibelThreshold

theorem mean_mono {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) : mean L f ≤ mean L g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL.le (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun x _ => h x)
    (inv_nonneg.2 hL.le)

theorem mean_const {L : ℝ} (hL : 0 < L) (c : ℝ) : mean L (fun _ => c) = c := by
  unfold mean
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

theorem mean_add {L : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : mean L (fun x => f x + g x) = mean L f + mean L g := by
  unfold mean
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]

theorem mean_const_mul {L : ℝ} (c : ℝ) (f : ℝ → ℝ) : mean L (fun x => c * f x) = c * mean L f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

theorem mean_nonneg {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean L f :=
  mul_nonneg (inv_nonneg.2 hL.le) (intervalIntegral.integral_nonneg hL.le fun x _ => h x)

theorem mean_pos {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 0 < f x) : 0 < mean L f :=
  mul_pos (inv_pos.2 hL) (intervalIntegral.intervalIntegral_pos_of_pos (hf.intervalIntegrable _ _) h hL)

theorem two_add_sq_le_exp_add_exp_neg (y : ℝ) : 2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
  have h1 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rcases le_total 0 y with h | h
    · exact pow_le_pow_left₀ (by linarith) (Real.self_le_sinh_iff.2 (by linarith)) 2
    · have h2 := Real.self_le_sinh_iff.2 (show 0 ≤ -(y / 2) by linarith)
      rw [Real.sinh_neg] at h2
      nlinarith
  have h3 := Real.cosh_two_mul (y / 2)
  have h4 := Real.cosh_sq (y / 2)
  have h5 := Real.cosh_eq y
  rw [show 2 * (y / 2) = y by ring] at h3
  nlinarith

/-- Wirtinger's inequality on the circle of length `L`. -/
theorem wirtinger {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ} (hper : Function.Periodic f L) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    mean L (fun x => f x ^ 2) - mean L f ^ 2 ≤ (L / (2 * π)) ^ 2 * mean L (fun x => f' x ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set a := mean L f with ha
  set C := (L / (2 * π)) ^ 2 * mean L (fun x => f' x ^ 2) with hC
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg _) (mean_nonneg hL fun x => sq_nonneg _)
  have hexp : ∀ s : ℝ, mean L (fun x => Real.exp (s * (f x - a))) ≤ Real.exp (s ^ 2 * C / 2) := by
    intro s
    have h := mean_exp_le hL (f := fun x => s * (f x - a)) (f' := fun x => s * f' x) (fun x => by simp only [hper x])
      (fun x => ((hd x).sub_const a).const_mul s) (hc.const_mul s)
    have h1 : L⁻¹ * ∫ x in (0 : ℝ)..L, s * (f x - a) = 0 := by
      have h2 : mean L (fun x => s * (f x - a)) = s * (a - a) := by
        rw [mean_const_mul]
        congr 1
        have h3 := mean_add (L := L) hfc (continuous_const (y := -a))
        rw [mean_const hL] at h3
        exact h3
      rw [sub_self, mul_zero] at h2
      exact h2
    have h4 : L⁻¹ * ∫ x in (0 : ℝ)..L, (s * f' x) ^ 2 = s ^ 2 * mean L (fun x => f' x ^ 2) := by
      rw [← mean_const_mul]
      unfold mean
      simp only [mul_pow]
    rw [h1, h4] at h
    refine h.trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [hC]
    ring
  set W := mean L (fun x => (f x - a) ^ 2) with hW
  have hWe : W = mean L (fun x => f x ^ 2) - a ^ 2 := by
    have h1 : (fun x => (f x - a) ^ 2) = fun x => f x ^ 2 + (-(2 * a) * f x + a ^ 2) := by
      ext x
      ring
    rw [hW, h1, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) continuous_const, mean_const_mul, mean_const hL, ← ha]
    ring
  rw [← hWe]
  have hstep : ∀ s : ℝ, 0 < s → s ^ 2 * C / 2 ≤ 1 → W ≤ C + s ^ 2 * C ^ 2 / 2 := by
    intro s hs hs1
    have h1 := hexp s
    have h2 := hexp (-s)
    rw [neg_sq] at h2
    have h3 : mean L (fun x => 2 + s ^ 2 * (f x - a) ^ 2) ≤ mean L (fun x => Real.exp (s * (f x - a)) + Real.exp (-s * (f x - a))) :=
      mean_mono hL (by fun_prop) (by fun_prop) fun x => by
        have := two_add_sq_le_exp_add_exp_neg (s * (f x - a))
        rw [mul_pow, ← neg_mul] at this
        exact this
    rw [mean_add continuous_const (by fun_prop), mean_const hL, mean_const_mul, mean_add (by fun_prop) (by fun_prop), ← hW] at h3
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := s ^ 2 * C / 2) (by rw [abs_of_nonneg (by positivity)]; exact hs1))).2
    have h5 : s ^ 2 * W ≤ s ^ 2 * (C + s ^ 2 * C ^ 2 / 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- choose the step small enough
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 * C / 2 ≤ 1 ∧ s ^ 2 * C ^ 2 / 2 ≤ η := by
    have hden : 0 < 1 + C + C ^ 2 := by positivity
    refine ⟨√(min 1 η / (1 + C + C ^ 2)), Real.sqrt_pos.2 (div_pos (lt_min one_pos hη) hden), ?_, ?_⟩
    · rw [Real.sq_sqrt (div_nonneg (le_min zero_le_one hη.le) hden.le), div_mul_eq_mul_div, div_div, div_le_one (by positivity)]
      nlinarith [min_le_left 1 η, lt_min one_pos hη, sq_nonneg C]
    · rw [Real.sq_sqrt (div_nonneg (le_min zero_le_one hη.le) hden.le), div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      have h1 : min 1 η * C ^ 2 ≤ η * C ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      nlinarith [mul_nonneg hη.le hC0, mul_nonneg hη.le (sq_nonneg C)]
  linarith [hstep s hs hs1]

/-- Wirtinger's inequality for a weight `q > 0` of mean one, by the change of variables `dτ = q dx`. -/
theorem wirtinger_weight {L : ℝ} (hL : 0 < L) {G G' q : ℝ → ℝ} (hGper : Function.Periodic G L) (hG : ∀ x, HasDerivAt G (G' x) x)
    (hG' : Continuous G') (hqc : Continuous q) (hqper : Function.Periodic q L) (hq0 : ∀ x, 0 < q x) (hq1 : mean L q = 1) :
    mean L (fun x => q x * G x ^ 2) - mean L (fun x => q x * G x) ^ 2 ≤ (L / (2 * π)) ^ 2 * mean L (fun x => G' x ^ 2 / q x) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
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
  -- a positive lower bound makes `τ` surjective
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
  have hsub : ∀ F : ℝ → ℝ, Continuous F → mean L (fun t => F (σ t)) = mean L (fun x => q x * F x) := by
    intro F hF
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L) (f := τ) (f' := q) (g := fun t => F (σ t)) (fun x _ => hτd x)
      hqc.continuousOn (hF.comp hσc)
    rw [hτ0, hτL] at h
    unfold mean
    rw [← h]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Function.comp, hστ]
    ring
  have hw := wirtinger hL (f := fun t => G (σ t)) (f' := fun t => G' (σ t) * (q (σ t))⁻¹) (fun t => by simp only [hσper, hGper (σ t)])
    (fun t => (hG (σ t)).comp t (hσd t)) ((hG'.comp hσc).mul ((hqc.comp hσc).inv₀ fun t => (hq0 _).ne'))
  rw [hsub (fun x => G x ^ 2) (by fun_prop), hsub G hGc,
    hsub (fun x => (G' x * (q x)⁻¹) ^ 2) ((hG'.mul (hqc.inv₀ fun t => (hq0 _).ne')).pow 2)] at hw
  refine hw.trans (le_of_eq ?_)
  congr 2
  ext x
  have := (hq0 x).ne'
  field_simp

/-- For a convex function `U`: `|b - a| exp (-(U(a) + U(b))/2) ≤ |∫ₐᵇ exp (-U)|`. -/
theorem convex_segment {U : ℝ → ℝ} (hU : ConvexOn ℝ Set.univ U) (hUc : Continuous U) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * Real.exp (-(U a + U b) / 2) ≤ ∫ s in a..b, Real.exp (-U s) := by
  have hc1 : Continuous fun s => Real.exp (-U s) := by fun_prop
  have hc2 : Continuous fun s => Real.exp (-U (a + b - s)) := by fun_prop
  have h1 : ∫ s in a..b, Real.exp (-U (a + b - s)) = ∫ s in a..b, Real.exp (-U s) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-U s)) (a + b)]
    congr 1 <;> ring
  have h2 : ∫ s in a..b, 2 * Real.exp (-(U a + U b) / 2) ≤ ∫ s in a..b, (Real.exp (-U s) + Real.exp (-U (a + b - s))) := by
    refine intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _) ((hc1.add hc2).intervalIntegrable _ _) fun s hs => ?_
    have h3 : U s + U (a + b - s) ≤ U a + U b := by
      rcases hab.eq_or_lt with h | h
      · have hsa : s = a := le_antisymm (h ▸ hs.2) hs.1
        rw [hsa, ← h]
        simp
      · have hba : 0 < b - a := by linarith
        have h4 := hU.2 (Set.mem_univ a) (Set.mem_univ b) 
          (show 0 ≤ (b - s) / (b - a) from div_nonneg (by linarith [hs.2]) hba.le) (show 0 ≤ (s - a) / (b - a) from div_nonneg (by linarith [hs.1]) hba.le)
          (by field_simp; ring)
        have h5 := hU.2 (Set.mem_univ a) (Set.mem_univ b) 
          (show 0 ≤ (s - a) / (b - a) from div_nonneg (by linarith [hs.1]) hba.le) (show 0 ≤ (b - s) / (b - a) from div_nonneg (by linarith [hs.2]) hba.le)
          (by field_simp; ring)
        simp only [smul_eq_mul] at h4 h5
        rw [show (b - s) / (b - a) * a + (s - a) / (b - a) * b = s by field_simp; ring] at h4
        rw [show (s - a) / (b - a) * a + (b - s) / (b - a) * b = a + b - s by field_simp; ring] at h5
        have h6 : (b - s) / (b - a) * U a + (s - a) / (b - a) * U b + ((s - a) / (b - a) * U a + (b - s) / (b - a) * U b) = U a + U b := by
          field_simp
          ring
        linarith
    have h7 : Real.exp (-(U a + U b) / 2) ≤ Real.exp (-(U s) / 2) * Real.exp (-(U (a + b - s)) / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h8 : Real.exp (-U s) = Real.exp (-(U s) / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h9 : Real.exp (-U (a + b - s)) = Real.exp (-(U (a + b - s)) / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h8, h9]
    nlinarith [sq_nonneg (Real.exp (-(U s) / 2) - Real.exp (-(U (a + b - s)) / 2))]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), h1] at h2
  linarith

/-- If `(f x - f y)² α x α y ≤ (g x - g y)² β x β y` for all `x`, `y`, the same holds for the averaged forms. -/
theorem variance_form_mono {L : ℝ} (hL : 0 < L) {f g α β : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ x y, (f x - f y) ^ 2 * (α x * α y) ≤ (g x - g y) ^ 2 * (β x * β y)) :
    mean L α * mean L (fun x => α x * f x ^ 2) - mean L (fun x => α x * f x) ^ 2
      ≤ mean L β * mean L (fun x => β x * g x ^ 2) - mean L (fun x => β x * g x) ^ 2 := by
  have hform : ∀ {k ω : ℝ → ℝ}, Continuous k → Continuous ω → mean L (fun y => mean L (fun x => (k x - k y) ^ 2 * (ω x * ω y)))
      = 2 * (mean L ω * mean L (fun x => ω x * k x ^ 2) - mean L (fun x => ω x * k x) ^ 2) := by
    intro k ω hk hω
    have h1 : ∀ y, mean L (fun x => (k x - k y) ^ 2 * (ω x * ω y))
        = mean L (fun x => ω x * k x ^ 2) * ω y + (-(2 * mean L (fun x => ω x * k x)) * (ω y * k y) + mean L ω * (ω y * k y ^ 2)) := by
      intro y
      have h2 : (fun x => (k x - k y) ^ 2 * (ω x * ω y))
          = fun x => ω y * (ω x * k x ^ 2) + (-(2 * (ω y * k y)) * (ω x * k x) + ω y * k y ^ 2 * ω x) := by
        ext x
        ring
      rw [h2, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_const_mul]
      ring
    simp_rw [h1]
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_const_mul]
    ring
  have hcont : ∀ {k ω : ℝ → ℝ}, Continuous k → Continuous ω → Continuous fun y => mean L (fun x => (k x - k y) ^ 2 * (ω x * ω y)) := by
    intro k ω hk hω
    unfold mean
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
  have h1 := mean_mono hL (hcont hf hα) (hcont hg hβ) fun y => mean_mono hL (by fun_prop) (by fun_prop) fun x => h x y
  rw [hform hf hα, hform hg hβ] at h1
  linarith

/-- `(∫ w²)³ ≤ (∫ w³)²` for a function `w > 0` on the circle. -/
theorem mean_sq_cube_le {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x) :
    mean L (fun x => w x ^ 2) ^ 3 ≤ mean L (fun x => w x ^ 3) ^ 2 := by
  set a := mean L (fun x => w x ^ 2) with ha
  have ha0 : 0 < a := mean_pos hL (by fun_prop) fun x => pow_pos (hw0 x) 2
  set s := √a with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hsa : s ^ 2 = a := Real.sq_sqrt ha0.le
  have h1 : mean L (fun x => 3 / 2 * s * w x ^ 2 + -(s ^ 3 / 2)) ≤ mean L (fun x => w x ^ 3) := by
    refine mean_mono hL (by fun_prop) (by fun_prop) fun x => ?_
    nlinarith [mul_nonneg (sq_nonneg (w x - s)) (by linarith [hw0 x] : 0 ≤ 2 * w x + s)]
  rw [mean_add (by fun_prop) continuous_const, mean_const_mul, mean_const hL, ← ha, ← hsa] at h1
  have h2 : s ^ 3 ≤ mean L (fun x => w x ^ 3) := by nlinarith
  have h3 := pow_le_pow_left₀ (pow_nonneg hs0.le 3) h2 2
  calc a ^ 3 = (s ^ 3) ^ 2 := by rw [← hsa]; ring
    _ ≤ _ := h3

/-- **Variance inequality.** Let `A` be periodic and continuously differentiable and `V` convex. With the weight `p = exp (-V(A)) / ⟨exp (-V(A))⟩`
the variance of `A` is at most `(L/2π)² ⟨A'²⟩`. (Both sides are multiplied by `⟨exp (-V(A))⟩²`.) -/
theorem variance_le {L : ℝ} (hL : 0 < L) {A A' V : ℝ → ℝ} (hper : Function.Periodic A L) (hA : ∀ x, HasDerivAt A (A' x) x) (hA' : Continuous A')
    (hV : ConvexOn ℝ Set.univ V) :
    mean L (fun x => Real.exp (-V (A x))) * mean L (fun x => Real.exp (-V (A x)) * A x ^ 2) - mean L (fun x => Real.exp (-V (A x)) * A x) ^ 2
      ≤ (L / (2 * π)) ^ 2 * mean L (fun x => A' x ^ 2) * mean L (fun x => Real.exp (-V (A x))) ^ 2 := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have hVc : Continuous V := continuousOn_univ.1 (hV.continuousOn isOpen_univ)
  set U : ℝ → ℝ := fun y => V y / 3 with hU
  have hUc : Continuous U := by fun_prop
  have hUconv : ConvexOn ℝ Set.univ U := by
    have := hV.smul (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    refine this.congr fun y _ => ?_
    simp only [hU, smul_eq_mul]
    ring
  set w : ℝ → ℝ := fun x => Real.exp (-U (A x)) with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hw3 : ∀ x, Real.exp (-V (A x)) = w x ^ 3 := fun x => by
    simp only [hw, hU]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  set Γ : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, Real.exp (-U s) with hΓ
  have hec : Continuous fun s => Real.exp (-U s) := by fun_prop
  have hΓd : ∀ y, HasDerivAt Γ (Real.exp (-U y)) y := fun y => intervalIntegral.integral_hasDerivAt_right (hec.intervalIntegrable _ _)
    hec.stronglyMeasurable.stronglyMeasurableAtFilter hec.continuousAt
  set G : ℝ → ℝ := fun x => Γ (A x) with hG
  have hGd : ∀ x, HasDerivAt G (w x * A' x) x := fun x => (hΓd (A x)).comp x (hA x)
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  set W2 := mean L (fun x => w x ^ 2) with hW2
  have hW20 : 0 < W2 := mean_pos hL (by fun_prop) fun x => pow_pos (hw0 x) 2
  set D := mean L (fun x => A' x ^ 2) with hD
  have hD0 : 0 ≤ D := mean_nonneg hL fun x => sq_nonneg _
  -- the weighted Wirtinger inequality
  have h1 := wirtinger_weight hL (G := G) (G' := fun x => w x * A' x) (q := fun x => W2⁻¹ * w x ^ 2) (fun x => by simp only [hG, hper x]) hGd
    (hwc.mul hA') (by fun_prop) (fun x => by simp only [hw, hper x]) (fun x => mul_pos (inv_pos.2 hW20) (pow_pos (hw0 x) 2))
    (by rw [mean_const_mul]; exact inv_mul_cancel₀ hW20.ne')
  have e1 : mean L (fun x => W2⁻¹ * w x ^ 2 * G x ^ 2) = W2⁻¹ * mean L (fun x => w x ^ 2 * G x ^ 2) := by
    rw [← mean_const_mul]
    simp only [mul_assoc]
  have e2 : mean L (fun x => W2⁻¹ * w x ^ 2 * G x) = W2⁻¹ * mean L (fun x => w x ^ 2 * G x) := by
    rw [← mean_const_mul]
    simp only [mul_assoc]
  have e3 : mean L (fun x => (w x * A' x) ^ 2 / (W2⁻¹ * w x ^ 2)) = W2 * D := by
    rw [← mean_const_mul]
    congr 1
    ext x
    have := (hw0 x).ne'
    field_simp
  rw [e1, e2, e3] at h1
  have h2 : W2 * mean L (fun x => w x ^ 2 * G x ^ 2) - mean L (fun x => w x ^ 2 * G x) ^ 2 ≤ (L / (2 * π)) ^ 2 * D * W2 ^ 3 := by
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg W2)
    calc _ = W2 ^ 2 * (W2⁻¹ * mean L (fun x => w x ^ 2 * G x ^ 2) - (W2⁻¹ * mean L (fun x => w x ^ 2 * G x)) ^ 2) := by field_simp
      _ ≤ _ := h3
      _ = _ := by ring
  -- comparison of the two quadratic forms
  have hseg : ∀ x y, (A x - A y) ^ 2 * (w x * w y) ≤ (G x - G y) ^ 2 := by
    have hle : ∀ x y, A x ≤ A y → (A x - A y) ^ 2 * (w x * w y) ≤ (G x - G y) ^ 2 := by
      intro x y hxy
      have h4 := convex_segment hUconv hUc hxy
      have h5 : ∫ s in (A x)..(A y), Real.exp (-U s) = G y - G x := by
        have h6 := intervalIntegral.integral_add_adjacent_intervals (hec.intervalIntegrable (μ := volume) 0 (A x)) (hec.intervalIntegrable (A x) (A y))
        simp only [hG, hΓ]
        linarith
      rw [h5] at h4
      have h7 : w x * w y = Real.exp (-(U (A x) + U (A y)) / 2) ^ 2 := by
        simp only [hw]
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h8 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxy) (Real.exp_pos _).le) h4 2
      rw [h7]
      nlinarith
    intro x y
    rcases le_total (A x) (A y) with h | h
    · exact hle x y h
    · have := hle y x h
      nlinarith
  have h9 := variance_form_mono hL (f := A) (g := G) (α := fun x => w x ^ 3) (β := fun x => w x ^ 2) hAc hGc (by fun_prop) (by fun_prop) fun x y => by
    have h10 := mul_le_mul_of_nonneg_right (hseg x y) (mul_nonneg (sq_nonneg (w x)) (sq_nonneg (w y)))
    calc _ = (A x - A y) ^ 2 * (w x * w y) * (w x ^ 2 * w y ^ 2) := by ring
      _ ≤ _ := h10
  have h11 := mean_sq_cube_le hL hwc hw0
  simp_rw [hw3]
  refine h9.trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left h11 (mul_nonneg (sq_nonneg _) hD0)

end WeibelThreshold
