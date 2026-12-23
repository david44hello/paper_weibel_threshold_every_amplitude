-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymSlow.lean - relativistic beams with unsymmetric drifts: the simplified inequality for slow drifts `u ≤ 3/10`
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymHand

@[expose] public section

open scoped Real

namespace WeibelThreshold

namespace PointVars

variable {s T u g Ω : ℝ}

theorem slow_facts (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : 91 / 100 ≤ 1 - u ^ 2 ∧ 95 / 100 ≤ g := by
  have h1 : 91 / 100 ≤ 1 - u ^ 2 := by nlinarith [h.u_pos]
  exact ⟨h1, by nlinarith [h.g_pos, h.g_sq]⟩

theorem up_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : PointUp s T u g (pA s T u Ω) := by
  left
  obtain ⟨hG, hg⟩ := h.slow_facts hu3
  have hs := h.s_pos
  have hs1 := h.s_lt
  have ha := h.a_ge
  have hu := h.u_pos
  have hT := h.T_pos
  have hm := h.m_le
  have hm0 := h.m_pos
  have hz := h.z_nonneg
  have hkh := h.k_half
  have hu2 : u ^ 2 ≤ 9 / 100 := by nlinarith
  have hm1 : pM s u g ≤ 2 / 5 := by
    refine hm.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sq_nonneg u]
  have hm2 : pM s u g ≤ (3 + 4 * s) / 18 := by
    set z := 10 * (1 - s) * g
    have hz1 : 95 / 10 * (1 - s) ≤ z := by
      change _ ≤ 10 * (1 - s) * g
      nlinarith
    have h1 : 0 < z + s / 2 := by positivity
    have h2 : 0 < z + s := by positivity
    have hG1 : 1 - u ^ 2 ≤ 1 := by linarith [sq_nonneg u]
    have key : (18 - s * (3 + 4 * s)) * (z + s / 2) ≤ (3 + 4 * s) * (z + s) ^ 2 := by
      obtain ⟨d, hd⟩ : ∃ d, z = 95 / 10 * (1 - s) + d := ⟨z - 95 / 10 * (1 - s), by ring⟩
      have hd0 : 0 ≤ d := by linarith
      obtain ⟨r, rfl⟩ : ∃ r, s = 1 - r := ⟨1 - s, by ring⟩
      have hr : 0 < r := by linarith
      have hr1 : 0 < 1 - r := hs
      rw [hd]
      nlinarith [mul_nonneg hd0 hr.le, mul_nonneg hd0 hr1.le, mul_nonneg (mul_nonneg hd0 hr.le) hr1.le, mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hr1.le, mul_pos hr hr1,
        mul_pos (mul_pos hr hr1) hr, sq_nonneg (r - 1 / 10), mul_nonneg hr.le (sq_nonneg (r - 1 / 10))]
    have h3 : 1 / ((1 - u ^ 2) * (pK s g * (1 - s * pK s g / 2))) = (z + s) ^ 2 / ((1 - u ^ 2) * (z + s / 2)) := by
      rw [hkh]
      have : (1 - u ^ 2) ≠ 0 := by linarith
      field_simp
    have h4 : 18 / (3 + 4 * s) - s ≤ (z + s) ^ 2 / ((1 - u ^ 2) * (z + s / 2)) := by
      have h5 : (z + s) ^ 2 / (z + s / 2) ≤ (z + s) ^ 2 / ((1 - u ^ 2) * (z + s / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) h1) (by nlinarith)
      refine le_trans ?_ h5
      have h6 : 18 / (3 + 4 * s) - s = (18 - s * (3 + 4 * s)) / (3 + 4 * s) := by field_simp
      rw [h6, div_le_div_iff₀ (by positivity) h1]
      linarith
    have h7 : (3 + 4 * s) / 18 = 1 / (18 / (3 + 4 * s)) := by rw [one_div_div]
    rw [pM, h3, h7]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 : (3 + 4 * s) / 18 + 2 / 25 * T ≤ pA s T u Ω := by
    have h2 : ((3 + 4 * s) / 18 + 2 / 25 * T) * u ^ 2 ≤ pA s T u Ω * u ^ 2 := by
      refine le_trans ?_ ha
      nlinarith [mul_nonneg hs.le (sub_nonneg.2 hu2), mul_nonneg hT.le (sub_nonneg.2 hu2)]
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h2 : pM s u g ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ hm0.le hm1 2
  rw [pGap]
  nlinarith

/-- `a ≥ 1/6 + 2 s / 9`. -/
theorem ta_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : 1 / 6 + 2 / 9 * s ≤ pA s T u Ω := by
  have hs := h.s_pos
  have hu := h.u_pos
  have hT := h.T_pos
  have hu2 : u ^ 2 ≤ 9 / 100 := by nlinarith
  have h2 : (1 / 6 + 2 / 9 * s) * u ^ 2 ≤ pA s T u Ω * u ^ 2 := by
    refine le_trans ?_ h.a_ge
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hu2)]
  exact le_of_mul_le_mul_right h2 (by positivity)

theorem chi_slow_aux {r d : ℝ} (hd0 : 0 ≤ d) (hr : 0 < r) (hr1 : 0 < 1 - r) :
    (1 - r) * (95 / 10 * r + d + (1 - r) / 2) ≤ (1 / 20 + 91 / 100 * ((1 - r) / 3 + 4 / 9 * (1 - r) ^ 2)) * (95 / 10 * r + d + (1 - r)) ^ 2 := by
  nlinarith [mul_nonneg hd0 hr.le, mul_nonneg hd0 hr1.le, mul_nonneg (mul_nonneg hd0 hr.le) hr1.le, mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) hr1.le, mul_pos hr hr1,
    mul_pos (mul_pos hr hr1) hr, mul_pos (mul_pos hr hr1) hr1, sq_nonneg (r - 1 / 10), mul_nonneg hr.le (sq_nonneg (r - 1 / 10)), sq_nonneg (r * (1 - r))]

theorem chi_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : pChi s u g ≤ 1 / 20 + 91 / 100 * (s / 3 + 4 / 9 * s ^ 2) := by
  obtain ⟨hG, hg⟩ := h.slow_facts hu3
  have hs := h.s_pos
  have hs1 := h.s_lt
  have hz := h.z_nonneg
  have e : pChi s u g = (1 - u ^ 2) * (s * (pK s g * (1 - s * pK s g / 2))) := by rw [pChi]; ring
  have hz1 : 95 / 10 * (1 - s) ≤ 10 * (1 - s) * g := by nlinarith
  rw [e, h.k_half]
  generalize 10 * (1 - s) * g = z at hz hz1
  have h3 : 0 ≤ s * ((z + s / 2) / (z + s) ^ 2) := by positivity
  refine (mul_le_of_le_one_left h3 (by linarith [sq_nonneg u])).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have key := chi_slow_aux (r := 1 - s) (d := z - 95 / 10 * (1 - s)) (by linarith) (by linarith) (by linarith)
  have e1 : 95 / 10 * (1 - s) + (z - 95 / 10 * (1 - s)) = z := by ring
  have e2 : 1 - (1 - s) = s := by ring
  rwa [e1, e2] at key

theorem d_slow (h : PointVars s T u g Ω) : max (pD s T u g (pA s T u Ω)) 0 ≤ pA s T u Ω / (1 + T * pA s T u Ω) := by
  have ha0 := h.a_pos
  have hT := h.T_pos
  have hq := h.q_nonneg
  generalize pA s T u Ω = a at ha0
  rw [pD]
  generalize pQ s T u g = q at hq
  refine max_le ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ T * a := by positivity
  generalize T * a = σ at h4
  have h5 : (2 * (a - q) + σ * (a - 2 * q)) * (1 + σ) ≤ a * (2 + σ) * (1 + σ) := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg h4 hq]) (by linarith)
  nlinarith [mul_nonneg ha0.le h4]

theorem l_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : pL s u g ≤ u ^ 2 * (116 / 10 - 63 / 10 * s) := by
  obtain ⟨hG, hg⟩ := h.slow_facts hu3
  have hs := h.s_pos
  have hs1 := h.s_lt
  have hu2 : u ^ 2 ≤ 9 / 100 := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
  have h5 : s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 ≤ 53 / 10 * s := by
    rw [div_le_iff₀ (by positivity)]
    have : (91 / 100 : ℝ) ^ 2 ≤ (1 - u ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hG 2
    nlinarith
  have h6 : 10 * (1 - s) / ((1 - u ^ 2) * g) ≤ 116 / 10 * (1 - s) := by
    have h7 : 91 / 100 * (95 / 100) ≤ (1 - u ^ 2) * g := mul_le_mul hG hg (by norm_num) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem lam_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) :
    u ^ 2 * (116 / 10 - 63 / 10 * s) * (pA s T u Ω / (1 + T * pA s T u Ω)) ^ 2 ≤ 58 / 100 * pA s T u Ω := by
  have hs := h.s_pos
  have hs1 := h.s_lt
  have hT := h.T_pos
  have ha' := h.a_le
  have ha0 := h.a_pos
  have h8 : 1 / 6 ≤ pA s T u Ω := by linarith [h.ta_slow hu3]
  generalize pA s T u Ω = a at ha' ha0 h8
  have h6 : 1 + T / 3 ≤ (1 + T * a) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h8 hT.le, sq_nonneg (T * a)]
  have h7 : (116 / 10 - 63 / 10 * s) * (a * u ^ 2) ≤ 58 / 100 * (1 + T / 3) := by
    have h8 : (116 / 10 - 63 / 10 * s) * (a * u ^ 2) ≤ (116 / 10 - 63 / 10 * s) * (1 / 20 + T / 100 + s / 50) := mul_le_mul_of_nonneg_left ha' (by linarith)
    nlinarith [mul_pos hs hT, sq_nonneg s]
  have h9 : u ^ 2 * (116 / 10 - 63 / 10 * s) * (a / (1 + T * a)) ^ 2 = (116 / 10 - 63 / 10 * s) * (a * u ^ 2) * a / (1 + T * a) ^ 2 := by field_simp
  rw [h9, div_le_iff₀ (by positivity)]
  have h10 : (116 / 10 - 63 / 10 * s) * (a * u ^ 2) ≤ 58 / 100 * (1 + T * a) ^ 2 := h7.trans (by linarith)
  linarith [mul_le_mul_of_nonneg_right h10 ha0.le]

theorem down_slow (h : PointVars s T u g Ω) (hu3 : u ≤ 3 / 10) : PointDown s T u g (pA s T u Ω) := by
  have hs := h.s_pos
  have hs1 := h.s_lt
  have hT := h.T_pos
  have ha0 := h.a_pos
  have h1 := h.ta_slow hu3
  have h2 := h.chi_slow hu3
  have h7 : pL s u g * max (pD s T u g (pA s T u Ω)) 0 ^ 2 ≤ 58 / 100 * pA s T u Ω :=
    (mul_le_mul (h.l_slow hu3) (pow_le_pow_left₀ (le_max_right _ _) h.d_slow 2) (sq_nonneg _) (mul_nonneg (sq_nonneg u) (by linarith))).trans (h.lam_slow hu3)
  generalize pA s T u Ω = a at ha0 h1 h7
  have h3 : s / 3 + 4 / 9 * s ^ 2 ≤ (T + 2 * s) * a := by nlinarith [mul_pos hT ha0]
  have h6 : (s + T) / 2 * pL s u g * max (pD s T u g a) 0 ^ 2 ≤ 29 / 100 * ((T + 2 * s) * a) := by
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (s + T) / 2)
    nlinarith [mul_pos hs ha0]
  have h9 : 29 / 100 * ((T + 2 * s) * a) ≤ pS s T u g a := by
    have h8 : 0 ≤ T / (6 * s + 4 * T) := by positivity
    rw [pS]; linarith
  exact ⟨le_trans (by positivity) h9, h6.trans h9⟩

end PointVars

end WeibelThreshold
