-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymMono.lean - relativistic beams with unsymmetric drifts: monotonicity of the terms of the simplified inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymPoint

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- The denominator of `k` decreases with `s` and increases with `g`. -/
theorem pK_den_le {s s' g g' : ℝ} (hs' : s' ≤ 1) (hss : s ≤ s') (hg : 1 ≤ 10 * g') (hgg : g' ≤ g) :
    s' + 10 * (1 - s') * g' ≤ s + 10 * (1 - s) * g := by
  nlinarith [mul_nonneg (sub_nonneg.2 hss) (sub_nonneg.2 hg), mul_nonneg (sub_nonneg.2 (hss.trans hs')) (sub_nonneg.2 hgg)]

theorem pK_den_pos {s g : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hg : 1 ≤ 10 * g) : 0 < s + 10 * (1 - s) * g := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hg)]

theorem pK_pos {s g : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hg : 1 ≤ 10 * g) : 0 < pK s g :=
  one_div_pos.2 (pK_den_pos hs hs1 hg)

theorem pK_le {s s' g g' : ℝ} (hs : 0 ≤ s) (hs' : s' ≤ 1) (hss : s ≤ s') (hg : 1 ≤ 10 * g') (hgg : g' ≤ g) : pK s g ≤ pK s' g' :=
  one_div_le_one_div_of_le (pK_den_pos (hs.trans hss) hs' hg) (pK_den_le hs' hss hg hgg)

/-- `e = s k ≤ 1`. -/
theorem s_pK_le_one {s g : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hg : 1 ≤ 10 * g) : s * pK s g ≤ 1 := by
  rw [pK, mul_one_div, div_le_one (pK_den_pos hs hs1 hg)]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hg)]

theorem s_pK_le {s s' g g' : ℝ} (hs : 0 ≤ s) (hs' : s' ≤ 1) (hss : s ≤ s') (hg : 1 ≤ 10 * g') (hgg : g' ≤ g) :
    s * pK s g ≤ s' * pK s' g' :=
  mul_le_mul hss (pK_le hs hs' hss hg hgg) (pK_pos hs (hss.trans hs') (by linarith)).le (hs.trans hss)

/-- `x (1 - c x / 2)` increases as long as `c x ≤ 1`. -/
theorem half_mono {c x y : ℝ} (hxy : x ≤ y) (hc : 0 ≤ c) (hy : c * y ≤ 1) : x * (1 - c * x / 2) ≤ y * (1 - c * y / 2) := by
  have hx : c * x ≤ 1 := (mul_le_mul_of_nonneg_left hxy hc).trans hy
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ 2 - c * x - c * y)]

theorem pPi_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ pPi x := by
  refine mul_nonneg hx ?_
  nlinarith [mul_nonneg hx (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg hx hx) (sub_nonneg.2 hx1), pow_nonneg hx 3]

theorem pPi_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : pPi x ≤ pPi y := by
  obtain ⟨p, rfl⟩ : ∃ p, y = 1 - p := ⟨1 - y, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, x = 1 - p - q := ⟨1 - p - x, by ring⟩
  have hp : 0 ≤ p := by linarith
  have hq : 0 ≤ q := by linarith
  have hpq : p + q ≤ 1 := by linarith
  have key : pPi (1 - p) - pPi (1 - p - q)
      = q * (7 / 2 * p + 7 / 4 * q - p ^ 3 - 3 / 2 * p ^ 2 * q - 3 / 2 * p ^ 2 - p * q ^ 2 - 3 / 2 * p * q - q ^ 3 / 4 - q ^ 2 / 2) := by
    unfold pPi; ring
  have h1 : p ^ 2 ≤ p := by nlinarith
  have h2 : q ^ 2 ≤ q := by nlinarith
  have h3 : p ^ 3 ≤ p := by nlinarith [mul_nonneg hp hp]
  have h4 : q ^ 3 ≤ q := by nlinarith [mul_nonneg hq hq]
  have h5 : p * q ≤ p := by nlinarith
  have h6 : p * q ≤ q := by nlinarith
  have hpq0 : 0 ≤ p * q := mul_nonneg hp hq
  have h7 : 0 ≤ 7 / 2 * p + 7 / 4 * q - p ^ 3 - 3 / 2 * p ^ 2 * q - 3 / 2 * p ^ 2 - p * q ^ 2 - 3 / 2 * p * q - q ^ 3 / 4 - q ^ 2 / 2 := by
    nlinarith [mul_nonneg hpq0 (sub_nonneg.2 hpq), mul_nonneg (mul_nonneg hp hp) (sub_nonneg.2 hpq), mul_nonneg (mul_nonneg hq hq) (sub_nonneg.2 hpq),
      mul_nonneg hp (sub_nonneg.2 hpq), mul_nonneg hq (sub_nonneg.2 hpq)]
  nlinarith [mul_nonneg hq h7]

/-- `(1 - s)² k (1 - s k / 2)` decreases with `s` and with `g`. -/
theorem pKq_part_le {s s' g g' : ℝ} (hs' : 0 ≤ s') (hs : s ≤ 1) (hss : s' ≤ s) (hg : 1 ≤ 10 * g') (hgg : g' ≤ g) :
    (1 - s) ^ 2 * pK s g * (1 - s * pK s g / 2) ≤ (1 - s') ^ 2 * pK s' g' * (1 - s' * pK s' g' / 2) := by
  have hs0 : 0 ≤ s := hs'.trans hss
  have hg0 : 0 ≤ g' := by linarith
  have h1 : pK s g * (1 - s * pK s g / 2) ≤ pK s g' * (1 - s * pK s g' / 2) :=
    half_mono (pK_le hs0 hs le_rfl hg hgg) hs0 (s_pK_le_one hs0 hs hg)
  have hd : 0 < s + 10 * (1 - s) * g' := pK_den_pos hs0 hs hg
  have hd' : 0 < s' + 10 * (1 - s') * g' := pK_den_pos hs' (hss.trans hs) hg
  have h2 : (1 - s) * pK s g' ≤ (1 - s') * pK s' g' := by
    rw [pK, pK, mul_one_div, mul_one_div, div_le_div_iff₀ hd hd']; nlinarith
  have h3 : s' * pK s' g' ≤ s * pK s g' := by
    rw [pK, pK, mul_one_div, mul_one_div, div_le_div_iff₀ hd' hd]; nlinarith [mul_nonneg (sub_nonneg.2 hss) hg0]
  have h4 : s * pK s g' ≤ 1 := s_pK_le_one hs0 hs hg
  have h5 : (1 - s) * (1 - s * pK s g' / 2) ≤ (1 - s') * (1 - s' * pK s' g' / 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h6 : 0 ≤ (1 - s) * pK s g' := mul_nonneg (by linarith) (pK_pos hs0 hs hg).le
  calc (1 - s) ^ 2 * pK s g * (1 - s * pK s g / 2) = (1 - s) ^ 2 * (pK s g * (1 - s * pK s g / 2)) := by ring
    _ ≤ (1 - s) ^ 2 * (pK s g' * (1 - s * pK s g' / 2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (1 - s) * pK s g' * ((1 - s) * (1 - s * pK s g' / 2)) := by ring
    _ ≤ (1 - s') * pK s' g' * ((1 - s') * (1 - s' * pK s' g' / 2)) :=
        mul_le_mul h2 h5 (mul_nonneg (by linarith) (by linarith)) (h6.trans h2)
    _ = _ := by ring

/-- Upper bound of the ratio `R`. -/
theorem ratio_le {s T u g Ω : ℝ} (h : PointVars s T u g Ω) : (T + 2 * s) / (Ω + 2 * s) ≤ u * (s + T) / (u * s + T) := by
  obtain ⟨hs, -, hT, hu, hu9, -, -, hO, hE⟩ := h
  have h1 : 0 < u * s + T := by positivity
  rw [div_le_div_iff₀ (by positivity) h1]
  by_contra hcon
  push Not at hcon
  have h2 : u * (s + T) * (Ω + s) < T ^ 2 + 2 * s * T + u * s ^ 2 := by nlinarith
  have h3 : (u * (s + T) * (Ω + s)) ^ 2 < (T ^ 2 + 2 * s * T + u * s ^ 2) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  have h4 : (u * (s + T) * (Ω + s)) ^ 2 = (s + T) ^ 2 * (T * (T + 2 * s) + u ^ 2 * s ^ 2) := by rw [← hE]; ring
  have h5 : (s + T) ^ 2 * (T * (T + 2 * s) + u ^ 2 * s ^ 2) - (T ^ 2 + 2 * s * T + u * s ^ 2) ^ 2 = s ^ 2 * (1 - u) ^ 2 * (T * (T + 2 * s)) := by ring
  have h6 : 0 ≤ s ^ 2 * (1 - u) ^ 2 * (T * (T + 2 * s)) := by positivity
  linarith

/-- Lower bound of the ratio `R`. -/
theorem le_ratio {s T u g Ω : ℝ} (h : PointVars s T u g Ω) :
    u + (1 - u) * (2 * u ^ 2 * s) / (2 * u ^ 2 * s + (1 + u) * T) ≤ (T + 2 * s) / (Ω + 2 * s) := by
  obtain ⟨hs, -, hT, hu, hu9, -, -, hO, hE⟩ := h
  have h1 : 0 < 2 * u ^ 2 * s + (1 + u) * T := by positivity
  have h0 : u + (1 - u) * (2 * u ^ 2 * s) / (2 * u ^ 2 * s + (1 + u) * T) = u * (2 * u * s + (1 + u) * T) / (2 * u ^ 2 * s + (1 + u) * T) := by
    field_simp; ring
  rw [h0, div_le_div_iff₀ h1 (by positivity)]
  by_contra hcon
  push Not at hcon
  have h2 : (1 + u) * T ^ 2 + s * T * (u ^ 2 + u + 2) + 2 * u ^ 2 * s ^ 2 < u * (2 * u * s + (1 + u) * T) * (Ω + s) := by nlinarith
  have h3 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  have h4 : (u * (2 * u * s + (1 + u) * T) * (Ω + s)) ^ 2 = (2 * u * s + (1 + u) * T) ^ 2 * (T * (T + 2 * s) + u ^ 2 * s ^ 2) := by rw [← hE]; ring
  have h5 : ((1 + u) * T ^ 2 + s * T * (u ^ 2 + u + 2) + 2 * u ^ 2 * s ^ 2) ^ 2 - (2 * u * s + (1 + u) * T) ^ 2 * (T * (T + 2 * s) + u ^ 2 * s ^ 2)
      = 2 * T ^ 2 * s * (T + 2 * s) * (u - 1) ^ 2 * (u + 1) := by ring
  have h6 : 0 ≤ 2 * T ^ 2 * s * (T + 2 * s) * (u - 1) ^ 2 * (u + 1) := by positivity
  linarith

theorem u_le_ratio {s T u g Ω : ℝ} (h : PointVars s T u g Ω) : u ≤ (T + 2 * s) / (Ω + 2 * s) := by
  refine le_trans ?_ (le_ratio h)
  obtain ⟨hs, -, hT, hu, hu9, -, -, hO, hE⟩ := h
  have : 0 ≤ (1 - u) * (2 * u ^ 2 * s) / (2 * u ^ 2 * s + (1 + u) * T) := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  linarith

end WeibelThreshold
