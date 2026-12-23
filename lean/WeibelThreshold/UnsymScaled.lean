-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymScaled.lean - relativistic beams with unsymmetric drifts: the scaled variables of a point `(b, z, u, y)`
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymReduce2

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- The scaled variables that belong to `(b, z, u, y)`, with all identities that the final step needs.
`c = χ`, `P = K₁ K₃ / K₂²`, `t = θ - 1`, `r = √(1 + 2 s t a)`. -/
structure Scaled (b z u y s t g Ω ζ q r : ℝ) : Prop where
  pv : PointVars s (s * t) u g Ω
  rv : RatioVars s u g ζ q
  t_pos : 0 < t
  theta : thetaF z u = 1 + t
  zu : z * u ^ 2 = t * (t + 2)
  gam : driftGamma u = 1 / g
  bs : s * b = 10 * (1 - s)
  chi : chiF b u y = g ^ 2 / q
  tur : turanF b u y = (ζ / q) ^ 2 + 4 / q
  slow : slowF b z = 2 * (s * t * pA s (s * t) u Ω)
  r_pos : 0 < r
  r_sq : r ^ 2 = 1 + 2 * (s * t * pA s (s * t) u Ω)
  hat : rHat b z = 1 / r

/-- The bounds for `y` give the bounds for `q = 2 + ζ y`. -/
theorem q_bounds {ζ y : ℝ} (hζ : 0 < ζ) (hy : RatioBounds ζ y) :
    (ζ + 1) ^ 2 / (ζ + 1 / 2) ≤ 2 + ζ * y ∧ (2 + ζ * y) ^ 2 - 3 * (2 + ζ * y) ≤ ζ ^ 2 := by
  obtain ⟨h1, h2⟩ := hy
  have h3 : √(ζ ^ 2 + ζ + 1 / 10) ≤ ζ + 1 / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h4 : 0 < √(ζ ^ 2 + ζ + 1 / 10) := Real.sqrt_pos.2 (by positivity)
  have h5 : ζ / (ζ + 1 / 2) ≤ y := (div_le_div_of_nonneg_left hζ.le h4 h3).trans h1
  have hy0 : 0 ≤ y := le_trans (by positivity) h5
  constructor
  · have h6 : (ζ + 1) ^ 2 / (ζ + 1 / 2) = 2 + ζ * (ζ / (ζ + 1 / 2)) := by field_simp; ring
    rw [h6]; linarith [mul_le_mul_of_nonneg_left h5 hζ.le]
  · have h7 : y ^ 2 ≤ ζ / (ζ + 1) := by
      have := pow_le_pow_left₀ hy0 h2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h8 : y ^ 2 * (ζ + 1) ≤ ζ := (le_div_iff₀ (by positivity)).1 h7
    have h9 : y ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h10 : 1 < y ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right h10 (by positivity : 0 < ζ + 1)]
    have h10 : ζ ^ 2 * y ^ 2 * (ζ + 1) ≤ ζ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg ζ)]
    have h11 : (ζ ^ 2 * y ^ 2 + ζ * y - 2 - ζ ^ 2) * (ζ + 1) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h9 hζ.le]
    have h12 : ζ ^ 2 * y ^ 2 + ζ * y - 2 - ζ ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hcon (by positivity : 0 < ζ + 1)]
    nlinarith

theorem exists_scaled {b z u y : ℝ} (hb : 0 < b) (hz : 0 < z) (hu : 0 < u) (hu9 : u ≤ 9 / 10) (hy : RatioBounds (driftZeta b u) y) :
    ∃ s t g Ω ζ q r : ℝ, Scaled b z u y s t g Ω ζ q r := by
  have hG : 0 < 1 - u ^ 2 := by nlinarith
  have hg : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hG
  have hg2 : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hG.le
  have hζ : 0 < driftZeta b u := mul_pos hb hg
  obtain ⟨hq1, hq2⟩ := q_bounds hζ hy
  have hs : 0 < 10 / (10 + b) := by positivity
  have hs1 : 10 / (10 + b) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hbs : 10 / (10 + b) * b = 10 * (1 - 10 / (10 + b)) := by field_simp; ring
  have hw : 1 < √(1 + z) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hw2 : √(1 + z) ^ 2 = 1 + z := Real.sq_sqrt (by positivity)
  have hθ : 1 < √(1 + z * u ^ 2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith [mul_pos hz (pow_pos hu 2)]
  have hθ2 : √(1 + z * u ^ 2) ^ 2 = 1 + z * u ^ 2 := Real.sq_sqrt (by positivity)
  have hslow : slowF b z = 1 / 10 * (10 / (10 + b)) * (√(1 + z) - 1) + 1 / 50 * (10 / (10 + b)) ^ 2 * (√(1 + z) - 1) * (√(1 + z) + 1) := rfl
  have hhat : rHat b z = 1 / √(1 + slowF b z) := rfl
  have hgam : driftGamma u = 1 / √(1 - u ^ 2) := rfl
  have hζe : driftZeta b u = b * √(1 - u ^ 2) := rfl
  have hq0 : 0 < 2 + driftZeta b u * y := lt_of_lt_of_le (by positivity) hq1
  have hchi : chiF b u y = √(1 - u ^ 2) ^ 2 / (2 + driftZeta b u * y) := by rw [chiF, hgam]; field_simp
  have hzu : z * u ^ 2 = (√(1 + z * u ^ 2) - 1) * ((√(1 + z * u ^ 2) - 1) + 2) := by linarith [hθ2]
  have hth : thetaF z u = 1 + (√(1 + z * u ^ 2) - 1) := by rw [thetaF]; ring
  generalize √(1 + z * u ^ 2) - 1 = t at hzu hth
  have ht : 0 < t := by
    have h1 : 0 < z * u ^ 2 := by positivity
    have h2 : thetaF z u = √(1 + z * u ^ 2) := rfl
    linarith
  generalize 10 / (10 + b) = s at hs hs1 hbs hslow
  generalize √(1 - u ^ 2) = g at hg hg2 hgam hζe hchi
  generalize √(1 + z) = w at hw hw2 hslow
  have hOm : 0 < s * (w - 1) := mul_pos hs (by linarith)
  have hOe : s * (w - 1) * (s * (w - 1) + 2 * s) * u ^ 2 = s * t * (s * t + 2 * s) := by
    have h1 : s * (w - 1) * (s * (w - 1) + 2 * s) * u ^ 2 = s ^ 2 * ((w ^ 2 - 1) * u ^ 2) := by ring
    have h2 : (w ^ 2 - 1) * u ^ 2 = t * (t + 2) := by rw [hw2, ← hzu]; ring
    rw [h1, h2]; ring
  have pv : PointVars s (s * t) u g (s * (w - 1)) := ⟨hs, hs1, mul_pos hs ht, hu, hu9, hg, hg2, hOm, hOe⟩
  have hsl : slowF b z = 2 * (s * t * pA s (s * t) u (s * (w - 1))) := by
    have h1 : 0 < s * (w - 1) + 2 * s := by linarith
    have h2 : 2 * (s * t * pA s (s * t) u (s * (w - 1))) = 2 * (s * t * (s * t + 2 * s)) / u ^ 2 * (1 / (20 * (s * (w - 1) + 2 * s)) + 1 / 100) := by
      rw [pA]; field_simp
    rw [h2, ← hOe, hslow]; field_simp; ring
  have hsig : 0 < 1 + 2 * (s * t * pA s (s * t) u (s * (w - 1))) := by
    rw [← hsl, hslow]
    have : 0 < w - 1 := by linarith
    positivity
  refine ⟨s, t, g, s * (w - 1), driftZeta b u, 2 + driftZeta b u * y, √(1 + 2 * (s * t * pA s (s * t) u (s * (w - 1)))), ?_⟩
  exact { pv := pv, rv := ⟨hs, hs1, hu, hg, hg2, by rw [hζe, ← mul_assoc, hbs], hq1, hq2⟩, t_pos := ht, theta := hth, zu := hzu, gam := hgam, bs := hbs, chi := hchi,
          tur := rfl, slow := hsl, r_pos := Real.sqrt_pos.2 hsig, r_sq := Real.sq_sqrt hsig.le, hat := by rw [hhat, hsl] }

end WeibelThreshold
