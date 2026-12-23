-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Elementary.lean - the functions `κ_*` and `κ`, the condition at every wavelength, and the Kearns-Saul inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Instances

@[expose] public section

open MeasureTheory Set Filter
open scoped Real NNReal

namespace WeibelThreshold

/-! ### The function `κ_*` -/

theorem kappaStar_term_le (s : ℝ) (j : ℕ) : (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2 ≤ s ^ 2 / 4 := by
  have h1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (s * (j + 1 : ℝ) - 2)]

theorem kappaStar_bddAbove (s : ℝ) : BddAbove (Set.range fun j : ℕ => (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2) :=
  ⟨s ^ 2 / 4, by rintro _ ⟨j, rfl⟩; exact kappaStar_term_le s j⟩

/-- For `s > 0` one of the terms is the largest one, and it is positive. -/
theorem kappaStar_exists_max {s : ℝ} (hs : 0 < s) :
    ∃ j : ℕ, 0 < (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2 ∧
      ∀ i : ℕ, (s * (i + 1 : ℝ) - 1) / (i + 1 : ℝ) ^ 2 ≤ (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2 := by
  set f : ℕ → ℝ := fun j => (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2 with hf
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / s)
  have hpos : 0 < f n₀ := by
    have h1 : 1 < n₀ * s := (div_lt_iff₀ hs).1 hn₀
    have h2 : (0 : ℝ) < s * (n₀ + 1 : ℝ) - 1 := by nlinarith
    exact div_pos h2 (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (s / f n₀)
  have hfar : ∀ i : ℕ, N ≤ i → f i ≤ f n₀ := by
    intro i hi
    have hi' : (N : ℝ) ≤ i := by exact_mod_cast hi
    have h1 : s < N * f n₀ := (div_lt_iff₀ hpos).1 hN
    have h2 : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    have h3 : s ≤ (i + 1 : ℝ) * f n₀ := by nlinarith
    simp only [hf] at h3 hpos ⊢
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 h2.le]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (N + n₀ + 1)) f ⟨n₀, Finset.mem_range.2 (by omega)⟩
  have h0 : f n₀ ≤ f j := hmax n₀ (Finset.mem_range.2 (by omega))
  refine ⟨j, hpos.trans_le h0, fun i => ?_⟩
  rcases lt_or_ge i (N + n₀ + 1) with hi | hi
  · exact hmax i (by simpa using hi)
  · exact (hfar i (by omega)).trans h0

/-- The maximum in `κ_*` is attained and positive. -/
theorem kappaStar_attained {s : ℝ} (hs : 0 < s) : (∃ j : ℕ, kappaStar s = (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2) ∧ 0 < kappaStar s := by
  obtain ⟨j, hj, hmax⟩ := kappaStar_exists_max hs
  have h : kappaStar s = (s * (j + 1 : ℝ) - 1) / (j + 1 : ℝ) ^ 2 := le_antisymm (ciSup_le hmax) (le_ciSup (kappaStar_bddAbove s) j)
  exact ⟨⟨j, h⟩, h ▸ hj⟩

/-- **Theorem 19(b).** With part (a) and `linear_threshold_nonrelativistic`, the linear threshold is exact for `s ≥ 3/2`. -/
theorem kappaStar_eq {s : ℝ} (hs : 3 / 2 ≤ s) : kappaStar s = s - 1 := by
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rw [div_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 3 / 2) (by positivity : (0 : ℝ) ≤ (j : ℝ) * (j + 1)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ (j : ℝ)) (by linarith : (0 : ℝ) ≤ (j : ℝ) - 1)]
  · have h : (s * (((0 : ℕ) : ℝ) + 1) - 1) / (((0 : ℕ) : ℝ) + 1) ^ 2 ≤ kappaStar s := le_ciSup (kappaStar_bddAbove s) 0
    norm_num at h ⊢
    exact h

/-! ### The function `κ` of Theorem 10 -/

theorem cubic_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem kappaNR_term_le (h : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    D + D ^ 2 / 2 - Real.exp (-h) * (Real.exp D - 1) ≤ 3 * (1 + h ^ 2) := by
  have h1 := cubic_le_exp hD
  rcases le_total h 0 with hh | hh
  · have h2 : 1 ≤ Real.exp (-h) := Real.one_le_exp (by linarith)
    have h3 : 0 ≤ D ^ 3 := by positivity
    have h4 : 0 ≤ Real.exp D - 1 := by nlinarith [sq_nonneg D]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h4, sq_nonneg h]
  · have h2 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : Real.exp (-h) * (Real.exp D - 1) = Real.exp (D - h) - Real.exp (-h) := by
      rw [mul_sub, ← Real.exp_add, mul_one]
      congr 2
      ring
    rw [h3]
    rcases le_total D h with hDh | hDh
    · have h4 := Real.exp_pos (D - h)
      nlinarith [mul_self_le_mul_self hD hDh, sq_nonneg (h - 1)]
    · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = D - h := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := by linarith
      have h4 := cubic_le_exp hx0
      rw [← hx]
      obtain rfl : D = h + x := by linarith
      nlinarith [sq_nonneg (h - x), sq_nonneg (h - 1), mul_nonneg hx0 (sq_nonneg (x - 2)), sq_nonneg (x - 2)]

theorem kappaNR_bddAbove (h : ℝ) :
    BddAbove (Set.range fun D : Set.Ici (0 : ℝ) => (D : ℝ) + (D : ℝ) ^ 2 / 2 - Real.exp (-h) * (Real.exp D - 1)) :=
  ⟨3 * (1 + h ^ 2), by rintro _ ⟨D, rfl⟩; exact kappaNR_term_le h D.2⟩

theorem le_kappaNR (h : ℝ) {D : ℝ} (hD : 0 ≤ D) : D + D ^ 2 / 2 - Real.exp (-h) * (Real.exp D - 1) ≤ kappaNR h :=
  le_ciSup (kappaNR_bddAbove h) (⟨D, hD⟩ : Set.Ici (0 : ℝ))

theorem kappaNR_nonneg (h : ℝ) : 0 ≤ kappaNR h := by
  simpa using le_kappaNR h le_rfl

theorem kappaNR_le (h : ℝ) : kappaNR h ≤ 3 * (1 + h ^ 2) := ciSup_le fun D => kappaNR_term_le h D.2

theorem kappaNR_growth : ∃ C : ℝ, ∀ h : ℝ, kappaNR h ≤ C * (1 + h ^ 2) := ⟨3, kappaNR_le⟩

/-- `κ(h) ≤ 8 h^{3/2}` for `0 ≤ h ≤ 1/2`, written with `r = √h`. -/
theorem kappaNR_term_small {r D : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 2) (hD : 0 ≤ D) :
    D + D ^ 2 / 2 - Real.exp (-r ^ 2) * (Real.exp D - 1) ≤ 8 * r ^ 3 := by
  have h1 := cubic_le_exp hD
  have h2 : 1 - r ^ 2 ≤ Real.exp (-r ^ 2) := by linarith [Real.add_one_le_exp (-r ^ 2)]
  have h3 : 0 ≤ D ^ 3 := by positivity
  have hr1 : r ≤ 1 := by nlinarith
  have h4 : (1 - r ^ 2) * (D + D ^ 2 / 2 + D ^ 3 / 6) ≤ Real.exp (-r ^ 2) * (Real.exp D - 1) :=
    mul_le_mul h2 (by linarith) (by positivity) (Real.exp_pos _).le
  have h5 : r ^ 2 * D ^ 2 ≤ r * D ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg D)
  have h6 : r ^ 2 * D ^ 3 ≤ 1 / 2 * D ^ 3 := mul_le_mul_of_nonneg_right hr2 h3
  have h7 : 0 ≤ D * (D - 5 * r) ^ 2 := by positivity
  have h8 : 0 ≤ r * (8 * r ^ 2 - 37 / 12 * r * D + D ^ 2 / 3) := by
    refine mul_nonneg hr ?_
    nlinarith [sq_nonneg (D - 37 / 8 * r), sq_nonneg r]
  nlinarith

/-- **Theorem 10, the function `κ`:** it is `O(h^{3/2})` as `h ↓ 0`, and at most `C (1 + h²)` for all `h`. -/
theorem kappaNR_small : (fun h : ℝ => kappaNR h) =O[nhdsWithin 0 (Set.Ioi 0)] fun h : ℝ => h ^ (3 / 2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with h hh
  have h0 : 0 ≤ h := hh.1.le
  have hpow : h ^ (3 / 2 : ℝ) = √h ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hsq : √h ^ 2 = h := Real.sq_sqrt h0
  rw [Real.norm_of_nonneg (kappaNR_nonneg h), Real.norm_of_nonneg (by positivity), hpow]
  refine ciSup_le fun D => ?_
  have := kappaNR_term_small (Real.sqrt_nonneg h) (by rw [hsq]; exact hh.2.le) D.2
  rwa [hsq] at this

/-! ### The condition of Theorem 6(a) for nonrelativistic electrons -/

/-- The condition in the nonrelativistic case: `E[exp (b a P)] ≤ exp (b a² / 2)`. -/
theorem every_wavelength_condition {g : Measure ℝ} {b : ℝ} (d : ℕ) (hb : 0 < b) (a : ℝ) :
    ∫⁻ P, ENNReal.ofReal (partitionFn (volume : Measure (Mom d)) energyNR b (P - a) / partitionFn (volume : Measure (Mom d)) energyNR b P) ∂g ≤ 1 ↔
      ∫⁻ P, ENNReal.ofReal (Real.exp (b * a * P)) ∂g ≤ ENNReal.ofReal (Real.exp (b * a ^ 2 / 2)) := by
  have hZ := ((energyLaw_NR d hb).partitionFn_pos 0).ne'
  have hratio : ∀ P : ℝ, ENNReal.ofReal (partitionFn (volume : Measure (Mom d)) energyNR b (P - a) / partitionFn (volume : Measure (Mom d)) energyNR b P)
      = ENNReal.ofReal (Real.exp (b * a ^ 2 / 2))⁻¹ * ENNReal.ofReal (Real.exp (b * a * P)) := by
    intro P
    rw [← ENNReal.ofReal_mul (by positivity), partitionFn_NR d b (P - a), partitionFn_NR d b P, mul_div_mul_right _ _ hZ, ← Real.exp_sub,
      ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hratio]
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_inv_of_pos (Real.exp_pos _), mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top, one_mul]

/-! ### The Kearns-Saul inequality -/

/-- `sinh t / t` increases on `t > 0`. -/
theorem mul_sinh_le_mul_sinh {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : t * Real.sinh s ≤ s * Real.sinh t := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn ?_
    intro x hx y hy hxy
    rw [interior_Ici, Set.mem_Ioi] at hx hy
    rw [Real.deriv_sinh, Real.cosh_le_cosh, abs_of_pos hx, abs_of_pos hy]
    exact hxy
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  have ht : 0 < t := hs'.trans_le hst
  have h := hconv.2 (Set.mem_Ici.2 ht.le) (Set.mem_Ici.2 le_rfl) (div_nonneg hs ht.le) (sub_nonneg.2 ((div_le_one ht).2 hst)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero, div_mul_cancel₀ s ht.ne'] at h
  calc t * Real.sinh s ≤ t * (s / t * Real.sinh t) := mul_le_mul_of_nonneg_left h ht.le
    _ = s * Real.sinh t := by field_simp

/-- `tanh x / x` decreases on `x > 0`, without division. -/
theorem mul_sinh_mul_cosh_le {x m : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) :
    x * (Real.sinh m * Real.cosh x) ≤ m * (Real.sinh x * Real.cosh m) := by
  have h := mul_sinh_le_mul_sinh (s := m - x) (t := m + x) (by linarith) (by linarith)
  rw [Real.sinh_add, Real.sinh_sub] at h
  nlinarith

/-- The function `ln cosh x` lies below the parabola in `x` that touches it at `±m`. -/
theorem log_cosh_le {m : ℝ} (hm : 0 < m) (x : ℝ) :
    Real.log (Real.cosh x) ≤ Real.log (Real.cosh m) + Real.sinh m / (2 * m * Real.cosh m) * (x ^ 2 - m ^ 2) := by
  set c : ℝ := Real.sinh m / (2 * m * Real.cosh m) with hc
  set G : ℝ → ℝ := fun y => c * (y ^ 2 - m ^ 2) - Real.log (Real.cosh y) with hG
  have hcm := Real.cosh_pos m
  have hd : ∀ y : ℝ, HasDerivAt G (c * (2 * y) - Real.sinh y / Real.cosh y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => c * (y ^ 2 - m ^ 2)) (c * (2 * y)) y := by
      simpa using (((hasDerivAt_pow 2 y).sub_const (m ^ 2)).const_mul c)
    exact h1.sub ((Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne')
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hform : ∀ y : ℝ, c * (2 * y) - Real.sinh y / Real.cosh y
      = (y * (Real.sinh m * Real.cosh y) - m * (Real.sinh y * Real.cosh m)) / (m * Real.cosh m * Real.cosh y) := by
    intro y
    have := (Real.cosh_pos y).ne'
    rw [hc]
    field_simp
  have hmin : ∀ y : ℝ, 0 ≤ y → G m ≤ G y := by
    intro y hy
    rcases le_total y m with hym | hym
    · have hanti : AntitoneOn G (Set.Icc 0 m) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 m) hcont.continuousOn (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
        rw [interior_Icc] at hz
        rw [(hd z).deriv, hform]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mul_sinh_mul_cosh_le hz.1.le hz.2.le)) (by have := Real.cosh_pos z; positivity)
      exact hanti ⟨hy, hym⟩ ⟨hm.le, le_rfl⟩ hym
    · have hmono : MonotoneOn G (Set.Ici m) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici m) hcont.continuousOn (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
        rw [interior_Ici, Set.mem_Ioi] at hz
        rw [(hd z).deriv, hform]
        have h := mul_sinh_mul_cosh_le hm.le hz.le
        exact div_nonneg (by linarith) (by have := Real.cosh_pos z; positivity)
      exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hym) hym
  have h := hmin |x| (abs_nonneg x)
  simp only [hG, sq_abs, Real.cosh_abs, sub_self, mul_zero] at h
  linarith

/-- **The Kearns-Saul inequality** for `0 < q < 1/2`. -/
theorem kearns_saul {q : ℝ} (hq : 0 < q) (hq2 : q < 1 / 2) (h : ℝ) :
    q * Real.exp ((1 - q) * h) + (1 - q) * Real.exp (-q * h) ≤ Real.exp ((1 - 2 * q) * h ^ 2 / (4 * Real.log ((1 - q) / q))) := by
  have hratio : 1 < (1 - q) / q := by rw [one_lt_div hq]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.log ((1 - q) / q) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact half_pos (Real.log_pos hratio)
  have hlog : Real.log ((1 - q) / q) = 2 * m := by linarith
  have hem := Real.exp_pos m
  have hexp : q * Real.exp m = (1 - q) * Real.exp (-m) := by
    have h1 : Real.exp m * Real.exp m = (1 - q) / q := by
      rw [← Real.exp_add, ← two_mul, ← hlog, Real.exp_log (by linarith)]
    rw [eq_div_iff hq.ne'] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff hem.ne']
    linarith
  have htanh : Real.sinh m = (1 - 2 * q) * Real.cosh m := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith
  have hone : 2 * (q * Real.exp m) * Real.cosh m = 1 := by
    have h1 : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add]; simp
    rw [Real.cosh_eq]
    have h2 : 2 * (q * Real.exp m) * ((Real.exp m + Real.exp (-m)) / 2) = q * Real.exp m * Real.exp m + q * (Real.exp m * Real.exp (-m)) := by ring
    rw [h2, hexp, mul_assoc, mul_comm (Real.exp (-m)), h1]
    ring
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = h / 2 - m := ⟨_, rfl⟩
  have hh : h = 2 * (m + x) := by linarith
  have hcm := Real.cosh_pos m
  have hcx := Real.cosh_pos x
  have hleft : q * Real.exp ((1 - q) * h) + (1 - q) * Real.exp (-q * h) = Real.exp ((1 - 2 * q) * (m + x)) * (Real.cosh x / Real.cosh m) := by
    have h1 : Real.exp ((1 - q) * h) = Real.exp ((1 - 2 * q) * (m + x)) * (Real.exp m * Real.exp x) := by
      rw [← Real.exp_add, ← Real.exp_add, hh]
      congr 1
      ring
    have h2 : Real.exp (-q * h) = Real.exp ((1 - 2 * q) * (m + x)) * (Real.exp (-m) * Real.exp (-x)) := by
      rw [← Real.exp_add, ← Real.exp_add, hh]
      congr 1
      ring
    have h3 : Real.cosh x / Real.cosh m = q * Real.exp m * (Real.exp x + Real.exp (-x)) := by
      rw [div_eq_iff hcm.ne', Real.cosh_eq x]
      linear_combination (-(Real.exp x + Real.exp (-x)) / 2) * hone
    rw [h1, h2, h3]
    linear_combination (-Real.exp ((1 - 2 * q) * (m + x)) * Real.exp (-x)) * hexp
  have hcosh : Real.cosh x / Real.cosh m ≤ Real.exp ((1 - 2 * q) / (2 * m) * (x ^ 2 - m ^ 2)) := by
    rw [← Real.log_le_iff_le_exp (div_pos hcx hcm), Real.log_div hcx.ne' hcm.ne']
    have h1 := log_cosh_le hm0 x
    have h2 : Real.sinh m / (2 * m * Real.cosh m) = (1 - 2 * q) / (2 * m) := by
      rw [htanh]
      field_simp
    rw [h2] at h1
    linarith
  rw [hleft, hlog]
  calc Real.exp ((1 - 2 * q) * (m + x)) * (Real.cosh x / Real.cosh m)
      ≤ Real.exp ((1 - 2 * q) * (m + x)) * Real.exp ((1 - 2 * q) / (2 * m) * (x ^ 2 - m ^ 2)) := mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = Real.exp ((1 - 2 * q) * h ^ 2 / (4 * (2 * m))) := by
        rw [← Real.exp_add, hh]
        congr 1
        field_simp
        ring

/-! ### Theorem 6(c): two cold beams -/

theorem integral_twoColdBeams {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (f : ℝ → ℝ) :
    ∫ P, f P ∂twoColdBeams u₁ u₂ = u₂ / (u₁ + u₂) * f (-u₁) + u₁ / (u₁ + u₂) * f u₂ := by
  unfold twoColdBeams
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

/-- The mean of `exp (b a P)` in the variables `q = u₁ / (u₁ + u₂)` and `h = b a (u₁ + u₂)`. -/
theorem integral_exp_twoColdBeams {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (b a : ℝ) :
    ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂
      = u₁ / (u₁ + u₂) * Real.exp ((1 - u₁ / (u₁ + u₂)) * (b * a * (u₁ + u₂)))
        + (1 - u₁ / (u₁ + u₂)) * Real.exp (-(u₁ / (u₁ + u₂)) * (b * a * (u₁ + u₂))) := by
  have hS : u₁ + u₂ ≠ 0 := by positivity
  have h1 : (1 - u₁ / (u₁ + u₂)) * (b * a * (u₁ + u₂)) = b * a * u₂ := by field_simp; ring
  have h2 : -(u₁ / (u₁ + u₂)) * (b * a * (u₁ + u₂)) = b * a * -u₁ := by field_simp
  have h3 : u₂ / (u₁ + u₂) = 1 - u₁ / (u₁ + u₂) := by field_simp; ring
  rw [integral_twoColdBeams hu₁ hu₂, h1, h2, h3, add_comm]

/-- Two different speeds. -/
theorem two_beams_of_lt {b u₁ u₂ : ℝ} (hb : 0 < b) (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    (∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂ ≤ Real.exp (b * a ^ 2 / 2)) ↔
      b / 2 * (u₂ ^ 2 - u₁ ^ 2) ≤ Real.log (u₂ / u₁) := by
  have hu₂ : 0 < u₂ := hu₁.trans hu
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = u₁ + u₂ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = u₁ / (u₁ + u₂) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq2 : q < 1 / 2 := by rw [hq, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hratio : (1 - q) / q = u₂ / u₁ := by rw [hq]; field_simp; ring
  have hℓ : 0 < Real.log (u₂ / u₁) := Real.log_pos ((one_lt_div hu₁).2 hu)
  have hdiff : u₂ ^ 2 - u₁ ^ 2 = S ^ 2 * (1 - 2 * q) := by rw [hq, hS]; field_simp; ring
  have hmean : ∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂
      = q * Real.exp ((1 - q) * (b * a * S)) + (1 - q) * Real.exp (-q * (b * a * S)) := by
    intro a
    rw [integral_exp_twoColdBeams hu₁ hu₂, hq, hS]
  simp_rw [hmean]
  rw [hdiff]
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (u₂ / u₁) := ⟨_, rfl⟩
  rw [← hl] at hℓ ⊢
  constructor
  · intro H
    have h1 := H (2 * l / (b * S))
    have h2 : b * (2 * l / (b * S)) * S = 2 * l := by field_simp
    have h3 : b * (2 * l / (b * S)) ^ 2 / 2 = 2 * l ^ 2 / (b * S ^ 2) := by field_simp
    have h4 : q * Real.exp l = 1 - q := by
      rw [hl, Real.exp_log (by positivity), ← hratio]
      field_simp
    have h5 : Real.exp ((1 - q) * (2 * l)) = Real.exp ((1 - 2 * q) * l) * Real.exp l := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h6 : Real.exp ((1 - 2 * q) * l) = Real.exp (-q * (2 * l)) * Real.exp l := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 : q * Real.exp ((1 - q) * (2 * l)) + (1 - q) * Real.exp (-q * (2 * l)) = Real.exp ((1 - 2 * q) * l) := by
      rw [h5]
      linear_combination (Real.exp ((1 - 2 * q) * l) - Real.exp (-q * (2 * l))) * h4 - q * h6
    rw [h2, h3, h7, Real.exp_le_exp, le_div_iff₀ (by positivity)] at h1
    have h8 : l * ((1 - 2 * q) * (b * S ^ 2)) ≤ l * (2 * l) := by nlinarith
    have h9 := le_of_mul_le_mul_left h8 hℓ
    linarith
  · intro H a
    have h1 := kearns_saul hq0 hq2 (b * a * S)
    rw [hratio, ← hl] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 0 ≤ b * a ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left H h2]

/-- Two equal speeds. -/
theorem two_beams_of_eq {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    (∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u u ≤ Real.exp (b * a ^ 2 / 2)) ↔ b * u ^ 2 ≤ 1 := by
  have hmean : ∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u u = Real.cosh (b * a * u) := by
    intro a
    have h1 : u / (u + u) = 1 / 2 := by rw [div_eq_div_iff (by positivity) two_ne_zero]; ring
    rw [integral_twoColdBeams hu hu, h1, Real.cosh_eq, mul_neg]
    ring
  simp_rw [hmean]
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min 1 ((b * u ^ 2 - 1) / 2) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact lt_min one_pos (by linarith)
    have ht1 : t ≤ 1 := by rw [ht]; exact min_le_left _ _
    have ht2 : t ≤ (b * u ^ 2 - 1) / 2 := by rw [ht]; exact min_le_right _ _
    have h1 := H √(2 * t / b)
    have hsq : √(2 * t / b) ^ 2 = 2 * t / b := Real.sq_sqrt (by positivity)
    have h2 : b * √(2 * t / b) ^ 2 / 2 = t := by rw [hsq]; field_simp
    have h3 : (b * √(2 * t / b) * u) ^ 2 = 2 * t * (b * u ^ 2) := by rw [mul_pow, mul_pow, hsq]; field_simp
    have h4 : 1 + (b * √(2 * t / b) * u) ^ 2 / 2 ≤ Real.cosh (b * √(2 * t / b) * u) := by
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = b * √(2 * t / b) * u := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := by rw [hy]; positivity
      rw [← hy]
      have h5 : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
        have h6 := Real.cosh_two_mul (y / 2)
        rw [mul_div_cancel₀ y two_ne_zero] at h6
        have h7 := Real.cosh_sq (y / 2)
        linarith
      have h8 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by positivity)
      nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ y / 2) h8]
    rw [h2] at h1
    rw [h3] at h4
    have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, ht1⟩))).2
    nlinarith
  · intro H a
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have h1 : 0 ≤ b * a ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left H h1]

/-- **Theorem 6(c).** The condition of part (a) for two cold nonrelativistic beams with speeds `0 < u₁ ≤ u₂`. -/
theorem every_wavelength_two_beams {b u₁ u₂ : ℝ} (hb : 0 < b) (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) :
    (∀ a : ℝ, ∫ P, Real.exp (b * a * P) ∂twoColdBeams u₁ u₂ ≤ Real.exp (b * a ^ 2 / 2)) ↔
      (u₁ < u₂ → b / 2 * (u₂ ^ 2 - u₁ ^ 2) ≤ Real.log (u₂ / u₁)) ∧ (u₁ = u₂ → b * u₁ ^ 2 ≤ 1) := by
  rcases hu.lt_or_eq with h | rfl
  · rw [two_beams_of_lt hb hu₁ h]
    exact ⟨fun H => ⟨fun _ => H, fun h' => absurd h' h.ne⟩, fun H => H.1 h⟩
  · rw [two_beams_of_eq hb hu₁]
    exact ⟨fun H => ⟨fun h' => absurd h' (lt_irrefl _), fun _ => H⟩, fun H => H.2 rfl⟩

end WeibelThreshold
