-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymHand.lean - relativistic beams with unsymmetric drifts: the simplified inequality for slow drifts `u ≤ 3/10` and for strong heating `T ≥ 40`
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymMono

@[expose] public section

open scoped Real

namespace WeibelThreshold

namespace PointVars

variable {s T u g Ω : ℝ}

theorem G_ge (h : PointVars s T u g Ω) : 19 / 100 ≤ 1 - u ^ 2 := by nlinarith [h.u_pos, h.u_le]

theorem g_ge (h : PointVars s T u g Ω) : 43 / 100 ≤ g := by
  have h1 := h.G_ge
  rw [← h.g_sq] at h1
  nlinarith [h.g_pos]

theorem g_le (h : PointVars s T u g Ω) : g ≤ 1 := by nlinarith [h.g_pos, h.g_sq, sq_nonneg u]

theorem ratio_le_one (h : PointVars s T u g Ω) : (T + 2 * s) / (Ω + 2 * s) ≤ 1 := by
  have hs := h.s_pos
  have hT := h.T_pos
  have hO := h.Om_pos
  refine (div_le_one (by positivity)).2 ?_
  by_contra hcon
  push Not at hcon
  have h1 : Ω < T := by linarith
  have h2 : Ω * (Ω + 2 * s) < T * (T + 2 * s) := by nlinarith
  have h3 : u ^ 2 ≤ 1 := by nlinarith [h.G_ge]
  nlinarith [h.Om_eq, mul_pos hO (by positivity : 0 < Ω + 2 * s)]

/-- `a u² ≥ u / 20 + T / 100 + s / 50`. -/
theorem a_ge (h : PointVars s T u g Ω) : u / 20 + T / 100 + s / 50 ≤ pA s T u Ω * u ^ 2 := by
  have hu := h.u_pos
  have h1 := u_le_ratio h
  rw [pA, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem a_le (h : PointVars s T u g Ω) : pA s T u Ω * u ^ 2 ≤ 1 / 20 + T / 100 + s / 50 := by
  have hu := h.u_pos
  have h1 := h.ratio_le_one
  rw [pA, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem a_pos (h : PointVars s T u g Ω) : 0 < pA s T u Ω := by
  have h1 := h.a_ge
  have hu := h.u_pos
  have hs := h.s_pos
  have hT := h.T_pos
  have h2 : 0 < pA s T u Ω * u ^ 2 := lt_of_lt_of_le (by positivity) h1
  exact (pos_iff_pos_of_mul_pos h2).2 (by positivity)

theorem k_pos (h : PointVars s T u g Ω) : 0 < pK s g := pK_pos h.s_pos.le h.s_lt.le (by linarith [h.g_ge])

theorem e_le (h : PointVars s T u g Ω) : s * pK s g ≤ 1 := s_pK_le_one h.s_pos.le h.s_lt.le (by linarith [h.g_ge])

theorem q_nonneg (h : PointVars s T u g Ω) : 0 ≤ pQ s T u g := by
  have hs := h.s_pos
  have hk := h.k_pos
  have he := h.e_le
  have hG := h.G_ge
  have h1 : 0 ≤ 4 * s / (1 - u ^ 2) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - s) ^ 2 * pK s g * (1 - s * pK s g / 2) := mul_nonneg (mul_nonneg (sq_nonneg _) hk.le) (by linarith)
  have h3 : 0 ≤ T * pPi (s * pK s g) := mul_nonneg h.T_pos.le (pPi_nonneg (mul_pos hs hk).le he)
  rw [pQ, pKq]
  exact one_div_nonneg.2 (by linarith)

/-- `k (1 - e/2) = (z + s/2) / (z + s)²` with `z = 10 (1 - s) g`. -/
theorem k_half (h : PointVars s T u g Ω) : pK s g * (1 - s * pK s g / 2) = (10 * (1 - s) * g + s / 2) / (10 * (1 - s) * g + s) ^ 2 := by
  have h1 : 0 < s + 10 * (1 - s) * g := pK_den_pos h.s_pos.le h.s_lt.le (by linarith [h.g_ge])
  have h2 : 0 < 10 * (1 - s) * g + s := by linarith
  rw [pK]; field_simp; ring

theorem z_nonneg (h : PointVars s T u g Ω) : 0 ≤ 10 * (1 - s) * g := mul_nonneg (by linarith [h.s_lt]) h.g_pos.le

theorem chi_le_half (h : PointVars s T u g Ω) : pChi s u g ≤ 1 / 2 := by
  have h1 := mul_pos h.s_pos h.k_pos
  have h2 := h.e_le
  have h3 : s * pK s g * (1 - s * pK s g / 2) ≤ 1 / 2 := by nlinarith [sq_nonneg (1 - s * pK s g)]
  have h4 : 0 ≤ s * pK s g * (1 - s * pK s g / 2) := mul_nonneg h1.le (by linarith)
  have h5 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have h6 : pChi s u g = (1 - u ^ 2) * (s * pK s g * (1 - s * pK s g / 2)) := by rw [pChi]; ring
  rw [h6]
  exact (mul_le_of_le_one_left h4 h5).trans h3

/-- `m ≤ s · 2 (1 - u²) / (4 + 1 - u²)`. -/
theorem m_le (h : PointVars s T u g Ω) : pM s u g ≤ 2 * (1 - u ^ 2) / (5 - u ^ 2) := by
  have hs := h.s_pos
  have hs1 := h.s_lt
  have hG := h.G_ge
  have hz := h.z_nonneg
  have hg := h.g_ge
  have hg1 := h.g_le
  have hgs := h.g_sq
  have key : (10 * (1 - s) * g + s / 2) * (2 + g ^ 2 / 2 - s * g ^ 2) ≤ (10 * (1 - s) * g + s) ^ 2 := by
    obtain ⟨r, rfl⟩ : ∃ r, s = 1 - r := ⟨1 - s, by ring⟩
    have hr : 0 < r := by linarith
    have hr1 : r < 1 := by linarith
    have e : (10 * (1 - (1 - r)) * g + (1 - r)) ^ 2 - (10 * (1 - (1 - r)) * g + (1 - r) / 2) * (2 + g ^ 2 / 2 - (1 - r) * g ^ 2)
        = g ^ 2 / 4 + r * (5 * g ^ 3 - 3 / 4 * g ^ 2 - 1) + r ^ 2 * ((10 * g - 1) ^ 2 - (10 * g - 1 / 2) * g ^ 2) := by ring
    have h1 : (10 * g - 1 / 2) * g ^ 2 ≤ (10 * g - 1 / 2) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : 7 ≤ (10 * g - 1) ^ 2 - (10 * g - 1 / 2) * g ^ 2 := by nlinarith
    have h3 : -(3 / 4) ≤ 5 * g ^ 3 - 3 / 4 * g ^ 2 - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hg) (sq_nonneg g), mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 hg)]
    have h4 : (43 / 100) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hg 2
    have h5 : 0 ≤ g ^ 2 / 4 + r * (5 * g ^ 3 - 3 / 4 * g ^ 2 - 1) + r ^ 2 * ((10 * g - 1) ^ 2 - (10 * g - 1 / 2) * g ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hr.le, mul_le_mul_of_nonneg_left h2 (sq_nonneg r), sq_nonneg (r - 3 / 56)]
    linarith
  have h1 : 0 < 10 * (1 - s) * g + s / 2 := by linarith
  have h2 : 0 < 10 * (1 - s) * g + s := by linarith
  have h3 : 0 < 1 - u ^ 2 := by linarith
  rw [pM, h.k_half, ← hgs]
  rw [← hgs] at h3
  have h4 : 1 / (g ^ 2 * ((10 * (1 - s) * g + s / 2) / (10 * (1 - s) * g + s) ^ 2)) = (10 * (1 - s) * g + s) ^ 2 / (g ^ 2 * (10 * (1 - s) * g + s / 2)) := by field_simp
  have h5 : (4 + g ^ 2) / (2 * g ^ 2) - s ≤ (10 * (1 - s) * g + s) ^ 2 / (g ^ 2 * (10 * (1 - s) * g + s / 2)) := by
    have h6 : (4 + g ^ 2) / (2 * g ^ 2) - s = (2 + g ^ 2 / 2 - s * g ^ 2) / g ^ 2 := by field_simp; ring
    rw [h6, div_le_div_iff₀ h3 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key h3.le]
  have h7 : 2 * g ^ 2 / (5 - u ^ 2) = 1 / ((4 + g ^ 2) / (2 * g ^ 2)) := by rw [one_div_div, hgs]; congr 1; ring
  rw [h4, h7]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem m_pos (h : PointVars s T u g Ω) : 0 < pM s u g := by
  have h3 : 0 < pK s g * (1 - s * pK s g / 2) := mul_pos h.k_pos (by linarith [h.e_le])
  have hG0 : 0 < 1 - u ^ 2 := by linarith [h.G_ge]
  have hs := h.s_pos
  rw [pM]; positivity

/-! ### Strong heating -/

theorem s_ge_tail (h : PointVars s T u g Ω) (hT : 40 ≤ T) : 20 ≤ pS s T u g (pA s T u Ω) := by
  have h1 := h.a_ge
  have h2 := h.chi_le_half
  have hs := h.s_pos
  have hu := h.u_pos
  have ha := h.a_pos
  have h3 : 0 ≤ T / (6 * s + 4 * T) := by positivity
  have h4 : u ^ 2 ≤ 81 / 100 := by nlinarith [h.u_le]
  have h5 : 48 / 100 ≤ pA s T u Ω := by nlinarith
  have h6 : 40 * (48 / 100) ≤ (T + 2 * s) * pA s T u Ω := mul_le_mul (by linarith) h5 (by norm_num) (by linarith)
  rw [pS]; nlinarith

theorem down_tail (h : PointVars s T u g Ω) (hT : 40 ≤ T) : PointDown s T u g (pA s T u Ω) := by
  have hS := h.s_ge_tail hT
  have hs := h.s_pos
  have hs1 := h.s_lt
  have ha := h.a_pos
  have hq := h.q_nonneg
  have hG := h.G_ge
  have hg := h.g_ge
  have hT0 := h.T_pos
  have hu2 : u ^ 2 ≤ 81 / 100 := by nlinarith [h.u_pos, h.u_le]
  refine ⟨by linarith, ?_⟩
  set a := pA s T u Ω
  have h1 : max (pD s T u g a) 0 ≤ 1 / T := by
    refine max_le ?_ (by positivity)
    rw [pD, div_le_div_iff₀ (by positivity) hT0]
    have h2 : 0 ≤ T * pQ s T u g := by positivity
    have h3 : 0 ≤ T * a := by positivity
    nlinarith [mul_nonneg h2 h3]
  have h2 : max (pD s T u g a) 0 ^ 2 ≤ (1 / T) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  have h3 : s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 ≤ 210 * s := by
    rw [div_le_iff₀ (by positivity)]
    have : (19 / 100 : ℝ) ^ 2 ≤ (1 - u ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hG 2
    nlinarith
  have h4 : 10 * (1 - s) / ((1 - u ^ 2) * g) ≤ 210 * (1 - s) := by
    have h5 : 19 / 100 * (43 / 100) ≤ (1 - u ^ 2) * g := mul_le_mul hG hg (by norm_num) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h5 : 0 ≤ s * (4 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 := by positivity
  have h6 : 0 ≤ 10 * (1 - s) / ((1 - u ^ 2) * g) := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h7 : pL s u g ≤ 1 * 210 := mul_le_mul (by linarith) (by linarith) (add_nonneg h5 h6) (by norm_num)
  have h8 : 0 ≤ pL s u g := mul_nonneg (sq_nonneg u) (add_nonneg h5 h6)
  have h9 : (s + T) / 2 * pL s u g ≤ T * 210 := mul_le_mul (by linarith) (by linarith) h8 (by linarith)
  have h10 : (s + T) / 2 * pL s u g * max (pD s T u g a) 0 ^ 2 ≤ T * 210 * (1 / T) ^ 2 := mul_le_mul h9 h2 (sq_nonneg _) (by positivity)
  have h11 : T * 210 * (1 / T) ^ 2 = 210 / T := by field_simp
  have h12 : 210 / T ≤ 20 := (div_le_iff₀ hT0).2 (by linarith)
  linarith

/-- `u² m` and `u m` are small. -/
theorem um_le (h : PointVars s T u g Ω) : u ^ 2 * pM s u g ≤ 1115 / 10000 ∧ u * pM s u g ≤ 1 / 6 := by
  have hu := h.u_pos
  have hu2 : u ^ 2 ≤ 81 / 100 := by nlinarith [h.u_le]
  have h5 : 0 < 5 - u ^ 2 := by linarith
  constructor
  · refine (mul_le_mul_of_nonneg_left h.m_le (sq_nonneg u)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h5]
    nlinarith [sq_nonneg (u ^ 2 - 528 / 1000)]
  · refine (mul_le_mul_of_nonneg_left h.m_le hu.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h5]
    nlinarith [mul_nonneg hu.le (sq_nonneg (u - 6 / 10)), sq_nonneg (u - 6 / 10)]

theorem sig_ge (h : PointVars s T u g Ω) : u ^ 2 + T * u / 10 + T ^ 2 / 50 ≤ u ^ 2 * (1 + 2 * (T * pA s T u Ω)) := by
  nlinarith [mul_le_mul_of_nonneg_left h.a_ge h.T_pos.le, mul_pos h.s_pos h.T_pos]

theorem sq_bound1 (h : PointVars s T u g Ω) (hT : 40 ≤ T) :
    (u ^ 2 * (1 + T * pM s u g)) ^ 2 ≤ 4 / 5 * (u ^ 2 + T * u / 10 + T ^ 2 / 50) := by
  have hu := h.u_pos
  have hu9 := h.u_le
  have hm0 := h.m_pos
  have hT0 := h.T_pos
  have hu2 : u ^ 2 ≤ 81 / 100 := by nlinarith
  have h1 : u ^ 2 * (1 + T * pM s u g) ≤ u ^ 2 + 1115 / 10000 * T := by nlinarith [mul_le_mul_of_nonneg_left h.um_le.1 hT0.le]
  refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
  obtain ⟨τ, rfl⟩ : ∃ τ, T = 40 + τ := ⟨T - 40, by ring⟩
  have hτ : 0 ≤ τ := by linarith
  nlinarith [mul_nonneg hτ hτ, mul_nonneg hτ hu.le, mul_nonneg hτ (sub_nonneg.2 hu9), mul_nonneg hu.le (sub_nonneg.2 hu9), mul_nonneg (mul_nonneg hτ hu.le) (sub_nonneg.2 hu9),
    mul_nonneg (sq_nonneg u) (sub_nonneg.2 hu2)]

theorem sq_bound2 (h : PointVars s T u g Ω) (hT : 40 ≤ T) :
    (u * (1 + T * pM s u g)) ^ 2 ≤ 2 * (u ^ 2 + T * u / 10 + T ^ 2 / 50) := by
  have hu := h.u_pos
  have hu9 := h.u_le
  have hm0 := h.m_pos
  have hT0 := h.T_pos
  have h1 : u * (1 + T * pM s u g) ≤ u + 1 / 6 * T := by nlinarith [mul_le_mul_of_nonneg_left h.um_le.2 hT0.le]
  refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
  nlinarith [mul_nonneg hT0.le (by linarith : 0 ≤ T - 40), mul_nonneg hT0.le (sub_nonneg.2 hu9), sq_nonneg u]

theorem r_pos (h : PointVars s T u g Ω) : 0 < 1 + 2 * (T * pA s T u Ω) := by
  have := h.a_pos
  have := h.T_pos
  positivity

theorem w_tail (h : PointVars s T u g Ω) (hT : 40 ≤ T) : pW s T u g (pA s T u Ω) ≤ 4 / 5 := by
  have hu := h.u_pos
  rw [pW, div_le_iff₀ h.r_pos]
  have h1 : u ^ 2 * (u ^ 2 * (1 + T * pM s u g) ^ 2) ≤ u ^ 2 * (4 / 5 * (1 + 2 * (T * pA s T u Ω))) := by linarith [h.sq_bound1 hT, h.sig_ge]
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem gap_tail (h : PointVars s T u g Ω) (hT : 40 ≤ T) : pGap s T u g (pA s T u Ω) / (1 + 2 * (T * pA s T u Ω)) ≤ 1 / (2 * T) := by
  have hu := h.u_pos
  have hT0 := h.T_pos
  have hE2 : (1 + T * pM s u g) ^ 2 ≤ 2 * (1 + 2 * (T * pA s T u Ω)) := by
    have h1 : u ^ 2 * (1 + T * pM s u g) ^ 2 ≤ u ^ 2 * (2 * (1 + 2 * (T * pA s T u Ω))) := by linarith [h.sq_bound2 hT, h.sig_ge]
    exact le_of_mul_le_mul_left h1 (by positivity)
  rw [div_le_div_iff₀ h.r_pos (by positivity), pGap]
  linarith

/-- `pLam ≤ 250` for `W ≤ 4/5`. -/
theorem lam_tail (h : PointVars s T u g Ω) {W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ 4 / 5) : 0 ≤ pLam s W ∧ pLam s W ≤ 250 := by
  have hs := h.s_pos
  have hs1 := h.s_lt
  have h1 : (1 / 5 : ℝ) ^ 2 ≤ (1 - W) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 : s * (4 + 4 * W) ≤ s * 10 := mul_le_mul_of_nonneg_left (by linarith) hs.le
  have h3 : 10 * (1 - s) * (1 - W / 2) ≤ 10 * (1 - s) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg hs.le (by linarith)) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  · rw [pLam, div_le_iff₀ (by linarith)]
    linarith

theorem up_tail (h : PointVars s T u g Ω) (hT : 40 ≤ T) : PointUp s T u g (pA s T u Ω) := by
  rcases le_or_gt (pGap s T u g (pA s T u Ω)) 0 with h0 | h0
  · exact Or.inl h0
  right
  have hs := h.s_pos
  have hT0 := h.T_pos
  have hr := h.r_pos
  have hu2 : u ^ 2 ≤ 1 := by linarith [h.G_ge]
  have hW := h.w_tail hT
  have hW0 : 0 ≤ pW s T u g (pA s T u Ω) := div_nonneg (by positivity) hr.le
  have hE0 : 0 ≤ pGap s T u g (pA s T u Ω) / (1 + 2 * (T * pA s T u Ω)) := div_nonneg h0.le hr.le
  have hE3 := pow_le_pow_left₀ hE0 (h.gap_tail hT) 2
  obtain ⟨hL0, hL⟩ := h.lam_tail hW0 hW
  refine ⟨by linarith, le_trans ?_ (h.s_ge_tail hT)⟩
  have h9 : (s + T) / 2 * u ^ 2 ≤ T * 1 := mul_le_mul (by linarith [h.s_lt]) hu2 (sq_nonneg u) hT0.le
  refine (mul_le_mul (mul_le_mul h9 hE3 (sq_nonneg _) (by positivity)) hL hL0 (by positivity)).trans ?_
  have h11 : T * 1 * (1 / (2 * T)) ^ 2 * 250 = 62.5 / T := by field_simp; norm_num
  rw [h11]
  exact (div_le_iff₀ hT0).2 (by linarith)

end PointVars

end WeibelThreshold
