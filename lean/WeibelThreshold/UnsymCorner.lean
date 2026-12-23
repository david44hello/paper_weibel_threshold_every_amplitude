-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymCorner.lean - relativistic beams with unsymmetric drifts: the values at the corners of a box bound the terms of the simplified inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymMono

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- A point in a box on a strip. -/
structure InBox (u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g : ℝ) : Prop where
  u₀_pos : 0 < u₀
  u₀_le : u₀ ≤ u
  le_u₁ : u ≤ u₁
  u₁_lt : u₁ < 1
  g₀_ge : 1 ≤ 10 * g₀
  g₀_le : g₀ ≤ g
  s₀_nonneg : 0 ≤ s₀
  s₀_le : s₀ ≤ s
  le_s₁ : s ≤ s₁
  s₁_le : s₁ ≤ 1
  T₀_nonneg : 0 ≤ T₀
  T₀_le : T₀ ≤ T
  le_T₁ : T ≤ T₁
  s_pos : 0 < s
  T_pos : 0 < T

namespace InBox

variable {u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g : ℝ}

theorem u_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < u := h.u₀_pos.trans_le h.u₀_le
theorem u₁_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < u₁ := h.u_pos.trans_le h.le_u₁
theorem s₁_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < s₁ := h.s_pos.trans_le h.le_s₁
theorem T₁_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < T₁ := h.T_pos.trans_le h.le_T₁
theorem s_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : s ≤ 1 := h.le_s₁.trans h.s₁_le
theorem g₀_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < g₀ := by linarith [h.g₀_ge]
theorem G_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < 1 - u₁ ^ 2 := by nlinarith [h.u₁_pos, h.u₁_lt]
theorem G_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 1 - u₁ ^ 2 ≤ 1 - u ^ 2 := by nlinarith [h.u_pos, h.le_u₁]
theorem le_G (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 1 - u ^ 2 ≤ 1 - u₀ ^ 2 := by nlinarith [h.u₀_pos, h.u₀_le]
theorem g_ge (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 1 ≤ 10 * g := by linarith [h.g₀_ge, h.g₀_le]
theorem s₁_nonneg (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 ≤ s₁ := h.s₁_pos.le

theorem k_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : pK s g ≤ pK s₁ g₀ := pK_le h.s_pos.le h.s₁_le h.le_s₁ h.g₀_ge h.g₀_le
theorem e_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : s * pK s g ≤ s₁ * pK s₁ g₀ := s_pK_le h.s_pos.le h.s₁_le h.le_s₁ h.g₀_ge h.g₀_le
theorem e₁_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : s₁ * pK s₁ g₀ ≤ 1 := s_pK_le_one h.s₁_nonneg h.s₁_le h.g₀_ge
theorem k_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < pK s g := pK_pos h.s_pos.le h.s_le h.g_ge
theorem e_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < s * pK s g := mul_pos h.s_pos h.k_pos

theorem chi_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    pChi s u g ≤ (1 - u₀ ^ 2) * (s₁ * pK s₁ g₀) * (1 - s₁ * pK s₁ g₀ / 2) := by
  have h1 := half_mono (c := 1) h.e_le zero_le_one (by linarith [h.e₁_le])
  rw [one_mul, one_mul] at h1
  have h2 := h.e_pos
  have h3 := h.e_le.trans h.e₁_le
  calc pChi s u g = (1 - u ^ 2) * (s * pK s g * (1 - s * pK s g / 2)) := by rw [pChi]; ring
    _ ≤ (1 - u₀ ^ 2) * (s₁ * pK s₁ g₀ * (1 - s₁ * pK s₁ g₀ / 2)) :=
        mul_le_mul h.le_G h1 (mul_nonneg h2.le (by linarith)) (by linarith [h.G_pos, h.G_le, h.le_G])
    _ = _ := by ring

theorem kq_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    pKq s u g ≤ 4 * s₁ / (1 - u₁ ^ 2) + 100 * ((1 - s₀) ^ 2 * pK s₀ g₀ * (1 - s₀ * pK s₀ g₀ / 2)) := by
  have h1 := pKq_part_le h.s₀_nonneg h.s_le h.s₀_le h.g₀_ge h.g₀_le
  have h2 : 4 * s / (1 - u ^ 2) ≤ 4 * s₁ / (1 - u₁ ^ 2) :=
    div_le_div₀ (by linarith [h.s₁_pos]) (by linarith [h.le_s₁]) h.G_pos h.G_le
  rw [pKq]; linarith

theorem kq_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < pKq s u g := by
  have h1 : 0 < 4 * s / (1 - u ^ 2) := div_pos (by linarith [h.s_pos]) (by linarith [h.G_pos, h.G_le])
  have h2 : 0 ≤ (1 - s) ^ 2 * pK s g * (1 - s * pK s g / 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) h.k_pos.le) (by linarith [h.e_le, h.e₁_le])
  rw [pKq]; linarith

theorem q_ge (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {Kq : ℝ} (hK : pKq s u g ≤ Kq) :
    1 / (Kq + T₁ * pPi (s₁ * pK s₁ g₀)) ≤ pQ s T u g := by
  have h1 := h.kq_pos
  have h2 := pPi_mono h.e_pos.le h.e_le h.e₁_le
  have h3 := pPi_nonneg h.e_pos.le (h.e_le.trans h.e₁_le)
  have h4 : T * pPi (s * pK s g) ≤ T₁ * pPi (s₁ * pK s₁ g₀) := mul_le_mul h.le_T₁ h2 h3 h.T₁_pos.le
  have h5 : 0 ≤ T * pPi (s * pK s g) := mul_nonneg h.T_pos.le h3
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem q_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < pQ s T u g := by
  have h1 := h.kq_pos
  have h3 := pPi_nonneg h.e_pos.le (h.e_le.trans h.e₁_le)
  have h5 : 0 ≤ T * pPi (s * pK s g) := mul_nonneg h.T_pos.le h3
  exact one_div_pos.2 (by linarith)

theorem ratio_le_corner (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    u * (s + T) / (u * s + T) ≤ u₁ * (s₁ + T₀) / (u₁ * s₁ + T₀) := by
  have hu := h.u_pos
  have hu1 := h.u₁_pos
  have hs := h.s_pos
  have hs1 := h.s₁_pos
  have hT := h.T_pos
  have hT0 := h.T₀_nonneg
  have h1 : u * (s + T) / (u * s + T) ≤ u₁ * (s + T) / (u₁ * s + T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg hs.le hT.le) hT.le) (sub_nonneg.2 h.le_u₁)]
  have h2 : u₁ * (s + T) / (u₁ * s + T) ≤ u₁ * (s₁ + T) / (u₁ * s₁ + T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hu1.le hT.le) (sub_nonneg.2 h.le_s₁)) (sub_nonneg.2 h.u₁_lt.le)]
  have h3 : u₁ * (s₁ + T) / (u₁ * s₁ + T) ≤ u₁ * (s₁ + T₀) / (u₁ * s₁ + T₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hu1.le hs1.le) (sub_nonneg.2 h.T₀_le)) (sub_nonneg.2 h.u₁_lt.le)]
  exact h1.trans (h2.trans h3)

theorem corner_le_ratio (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    u₀ + (1 - u₀) * (2 * u₀ ^ 2 * s₀) / (2 * u₀ ^ 2 * s₀ + (1 + u₀) * T₁) ≤ u + (1 - u) * (2 * u ^ 2 * s) / (2 * u ^ 2 * s + (1 + u) * T) := by
  have hu := h.u_pos
  have hu0 := h.u₀_pos
  have hs := h.s_pos
  have hs0 := h.s₀_nonneg
  have hT := h.T_pos
  have hT1 := h.T₁_pos
  have huu := h.u₀_le
  have h1 : 2 * u₀ ^ 2 * s₀ / (2 * u₀ ^ 2 * s₀ + (1 + u₀) * T₁) ≤ 2 * u ^ 2 * s / (2 * u ^ 2 * s + (1 + u) * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : u₀ ^ 2 * (1 + u) ≤ u ^ 2 * (1 + u₀) := by nlinarith [mul_pos hu hu0, mul_nonneg (sub_nonneg.2 huu) (mul_pos hu hu0).le]
    have h3 : s₀ * T ≤ s * T₁ := mul_le_mul h.s₀_le h.le_T₁ hT.le hs.le
    have h4 : u₀ ^ 2 * (1 + u) * (s₀ * T) ≤ u ^ 2 * (1 + u₀) * (s * T₁) := mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith
  have h5 : 2 * u ^ 2 * s / (2 * u ^ 2 * s + (1 + u) * T) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [mul_pos hu hT])
  have hu1 : u < 1 := h.le_u₁.trans_lt h.u₁_lt
  rw [mul_div_assoc (1 - u₀) (2 * u₀ ^ 2 * s₀), mul_div_assoc (1 - u) (2 * u ^ 2 * s)]
  set x := 2 * u₀ ^ 2 * s₀ / (2 * u₀ ^ 2 * s₀ + (1 + u₀) * T₁)
  set y := 2 * u ^ 2 * s / (2 * u ^ 2 * s + (1 + u) * T)
  nlinarith [mul_nonneg (sub_nonneg.2 huu) (sub_nonneg.2 h5), mul_nonneg (by linarith : 0 ≤ 1 - u₀) (sub_nonneg.2 h1)]

/-- Upper bound for `a`. -/
theorem a_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {Ω : ℝ} (hv : PointVars s T u g Ω) :
    pA s T u Ω ≤ (u₁ * (s₁ + T₀) / (u₁ * s₁ + T₀) / 20 + (T₁ + 2 * s₁) / 100) / u₀ ^ 2 := by
  have h1 := (ratio_le hv).trans h.ratio_le_corner
  have hs := h.s_pos
  have hT := h.T_pos
  have hO := hv.Om_pos
  have hu := h.u₀_pos
  have h0 : 0 < (T + 2 * s) / (Ω + 2 * s) := by positivity
  refine div_le_div₀ ?_ ?_ (by positivity) (pow_le_pow_left₀ hu.le h.u₀_le 2)
  · have := h.T₁_pos
    have := h.s₁_pos
    linarith
  · linarith [h.le_T₁, h.le_s₁]

/-- Lower bound for `a`. -/
theorem le_a (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {Ω : ℝ} (hv : PointVars s T u g Ω) :
    ((u₀ + (1 - u₀) * (2 * u₀ ^ 2 * s₀) / (2 * u₀ ^ 2 * s₀ + (1 + u₀) * T₁)) / 20 + (T₀ + 2 * s₀) / 100) / u₁ ^ 2 ≤ pA s T u Ω := by
  have h1 := h.corner_le_ratio.trans (le_ratio hv)
  have hs := h.s_pos
  have hT := h.T_pos
  have hO := hv.Om_pos
  have hu := h.u_pos
  have h0 : 0 < (T + 2 * s) / (Ω + 2 * s) := by positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hu.le h.le_u₁ 2)
  linarith [h.T₀_le, h.s₀_le]

theorem s_ge (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {a al χ : ℝ} (ha : al ≤ a) (hal : 0 ≤ al) (hχ : pChi s u g ≤ χ) :
    1 / 20 + T₀ / (6 * s₁ + 4 * T₀) + 6 / 5 * (T₀ + 2 * s₀) * al - χ ≤ pS s T u g a := by
  have hs := h.s_pos
  have hT := h.T_pos
  have hs1 := h.s₁_pos
  have hT0 := h.T₀_nonneg
  have hs0 := h.s₀_nonneg
  have h1 : T₀ / (6 * s₁ + 4 * T₀) ≤ T / (6 * s + 4 * T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h.T₀_le h.le_s₁ hs.le hT.le]
  have h2 : 6 / 5 * (T₀ + 2 * s₀) * al ≤ 6 / 5 * (T + 2 * s) * a :=
    mul_le_mul (by linarith [h.T₀_le, h.s₀_le]) ha hal (by positivity)
  rw [pS]; linarith

theorem l_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    pL s u g ≤ u₁ ^ 2 * (s₁ * (4 + 4 * u₁ ^ 2) / (1 - u₁ ^ 2) ^ 2 + 10 * (1 - s₀) / ((1 - u₁ ^ 2) * g₀)) := by
  have hu := h.u_pos
  have hu2 : u ^ 2 ≤ u₁ ^ 2 := pow_le_pow_left₀ hu.le h.le_u₁ 2
  have hG := h.G_pos
  have hG' := h.G_le
  have hG0 : 0 < 1 - u ^ 2 := hG.trans_le hG'
  have hg := h.g₀_pos
  have hs := h.s_pos
  have hs1 := h.s₁_pos
  have hsl := h.s_le
  have h1 : s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 ≤ s₁ * (4 + 4 * u₁ ^ 2) / (1 - u₁ ^ 2) ^ 2 :=
    div_le_div₀ (by positivity) (mul_le_mul h.le_s₁ (by linarith) (by positivity) hs1.le) (by positivity) (pow_le_pow_left₀ hG.le hG' 2)
  have h2 : 10 * (1 - s) / ((1 - u ^ 2) * g) ≤ 10 * (1 - s₀) / ((1 - u₁ ^ 2) * g₀) :=
    div_le_div₀ (by linarith [h.s₀_le]) (by linarith [h.s₀_le]) (by positivity) (mul_le_mul hG' h.g₀_le hg.le hG0.le)
  have h3 : 0 ≤ s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 := by positivity
  have h4 : 0 ≤ 10 * (1 - s) / ((1 - u ^ 2) * g) := div_nonneg (by linarith) (mul_nonneg hG0.le (hg.le.trans h.g₀_le))
  exact mul_le_mul hu2 (add_le_add h1 h2) (add_nonneg h3 h4) (by positivity)

theorem l_nonneg (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 ≤ pL s u g := by
  have hG0 : 0 < 1 - u ^ 2 := h.G_pos.trans_le h.G_le
  have hs := h.s_pos
  have h4 : 0 ≤ 10 * (1 - s) / ((1 - u ^ 2) * g) := div_nonneg (by linarith [h.s_le]) (mul_nonneg hG0.le (h.g₀_pos.le.trans h.g₀_le))
  exact mul_nonneg (sq_nonneg u) (add_nonneg (by positivity) h4)

theorem m_le (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) :
    pM s u g ≤ 1 / (1 / ((1 - u₀ ^ 2) * (pK s₁ g₀ * (1 - s₀ * pK s₁ g₀ / 2))) + s₀) := by
  have hk := h.k_pos
  have hk1 := h.k_le
  have he := h.e_le.trans h.e₁_le
  have h5 : s₀ * pK s₁ g₀ ≤ 1 := (mul_le_mul_of_nonneg_right (h.s₀_le.trans h.le_s₁) (hk.le.trans hk1)).trans h.e₁_le
  have h1 : pK s g * (1 - s₀ * pK s g / 2) ≤ pK s₁ g₀ * (1 - s₀ * pK s₁ g₀ / 2) := half_mono hk1 h.s₀_nonneg h5
  have h2 : pK s g * (1 - s * pK s g / 2) ≤ pK s g * (1 - s₀ * pK s g / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [h.s₀_le]) hk.le
  have h3 : 0 < pK s g * (1 - s * pK s g / 2) := mul_pos hk (by linarith)
  have hG0 : 0 < 1 - u ^ 2 := h.G_pos.trans_le h.G_le
  have h4 : (1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2)) ≤ (1 - u₀ ^ 2) * (pK s₁ g₀ * (1 - s₀ * pK s₁ g₀ / 2)) :=
    mul_le_mul h.le_G (h2.trans h1) h3.le (hG0.le.trans h.le_G)
  have h6 : 0 < (1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2)) := mul_pos hG0 h3
  have h7 := one_div_le_one_div_of_le h6 h4
  have h8 : 0 < 1 / ((1 - u₀ ^ 2) * (pK s₁ g₀ * (1 - s₀ * pK s₁ g₀ / 2))) := one_div_pos.2 (h6.trans_le h4)
  exact one_div_le_one_div_of_le (by linarith [h.s₀_nonneg]) (by linarith [h.s₀_le])

theorem m_pos (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) : 0 < pM s u g := by
  have hk := h.k_pos
  have he := h.e_le.trans h.e₁_le
  have h3 : 0 < pK s g * (1 - s * pK s g / 2) := mul_pos hk (by linarith)
  have hG0 : 0 < 1 - u ^ 2 := h.G_pos.trans_le h.G_le
  have hs := h.s_pos
  rw [pM]; positivity

end InBox

end WeibelThreshold
