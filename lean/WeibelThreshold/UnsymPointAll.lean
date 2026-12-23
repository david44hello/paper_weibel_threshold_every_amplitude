-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymPointAll.lean - relativistic beams with unsymmetric drifts: the simplified inequality holds at every point
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymSound
public import WeibelThreshold.UnsymSlow
public import WeibelThreshold.UnsymStripsA
public import WeibelThreshold.UnsymStripsB
public import WeibelThreshold.UnsymStripsC
public import WeibelThreshold.UnsymStripsD

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- A finite check on a strip gives the simplified inequality on this strip for `T ≤ 40`. -/
theorem strip_ok {u₀ u₁ g₀ : ℚ} (hc : boxCheck u₀ u₁ g₀ 24 0 1 0 40 = true) (hd : 0 < u₀ ∧ u₁ < 1 ∧ 1 ≤ 10 * g₀ ∧ g₀ ^ 2 ≤ 1 - u₁ ^ 2)
    {s T u g Ω : ℝ} (h : PointVars s T u g Ω) (hT : T ≤ 40) (h0 : (u₀ : ℝ) ≤ u) (h1 : u ≤ (u₁ : ℝ)) :
    PointDown s T u g (pA s T u Ω) ∧ PointUp s T u g (pA s T u Ω) := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have e1 : (0 : ℝ) < u₀ := by exact_mod_cast d1
  have e2 : (u₁ : ℝ) < 1 := by exact_mod_cast d2
  have e3 : (1 : ℝ) ≤ 10 * g₀ := by exact_mod_cast d3
  have e4 : (g₀ : ℝ) ^ 2 ≤ 1 - (u₁ : ℝ) ^ 2 := by exact_mod_cast d4
  have e5 : (g₀ : ℝ) ^ 2 ≤ g ^ 2 := by rw [h.g_sq]; nlinarith [h.u_pos]
  have e6 : (g₀ : ℝ) ≤ g := le_of_sq_le_sq e5 h.g_pos.le
  refine boxCheck_sound h 24 0 1 0 40 hc ?_
  exact { u₀_pos := e1, u₀_le := h0, le_u₁ := h1, u₁_lt := e2, g₀_ge := e3, g₀_le := e6, s₀_nonneg := by simp, s₀_le := by simpa using h.s_pos.le,
          le_s₁ := by simpa using h.s_lt.le, s₁_le := by simp, T₀_nonneg := by simp, T₀_le := by simpa using h.T_pos.le, le_T₁ := by simpa using hT,
          s_pos := h.s_pos, T_pos := h.T_pos }

/-- **The simplified inequality at every point.** -/
theorem point_all {s T u g Ω : ℝ} (h : PointVars s T u g Ω) : PointDown s T u g (pA s T u Ω) ∧ PointUp s T u g (pA s T u Ω) := by
  rcases le_or_gt u (3 / 10) with hu | hu
  · exact ⟨h.down_slow hu, h.up_slow hu⟩
  rcases le_or_gt 40 T with hT | hT
  · exact ⟨h.down_tail hT, h.up_tail hT⟩
  have hT' := hT.le
  have hu9 := h.u_le
  rcases le_or_gt u (40 / 100) with h1 | h1
  · exact strip_ok strip_30_40 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (50 / 100) with h2 | h2
  · exact strip_ok strip_40_50 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (60 / 100) with h3 | h3
  · exact strip_ok strip_50_60 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (65 / 100) with h4 | h4
  · exact strip_ok strip_60_65 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (70 / 100) with h5 | h5
  · exact strip_ok strip_65_70 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (72 / 100) with h6 | h6
  · exact strip_ok strip_70_72 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (74 / 100) with h7 | h7
  · exact strip_ok strip_72_74 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (76 / 100) with h8 | h8
  · exact strip_ok strip_74_76 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (78 / 100) with h9 | h9
  · exact strip_ok strip_76_78 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (80 / 100) with h10 | h10
  · exact strip_ok strip_78_80 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (82 / 100) with h11 | h11
  · exact strip_ok strip_80_82 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (84 / 100) with h12 | h12
  · exact strip_ok strip_82_84 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (86 / 100) with h13 | h13
  · exact strip_ok strip_84_86 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (88 / 100) with h14 | h14
  · exact strip_ok strip_86_88 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt u (89 / 100) with h15 | h15
  · exact strip_ok strip_88_89 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)
  · exact strip_ok strip_89_90 (by norm_num) h hT' (by push_cast; linarith) (by push_cast; linarith)

end WeibelThreshold
