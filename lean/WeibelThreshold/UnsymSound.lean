-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymSound.lean - relativistic beams with unsymmetric drifts: the finite check is sound
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymCorner
public import WeibelThreshold.UnsymCheck

@[expose] public section

open scoped Real

namespace WeibelThreshold

/-- `pLam` increases with `W`. -/
theorem pLam_mono {s s₀ s₁ W W' : ℝ} (hs0 : 0 ≤ s₀) (hs : s₀ ≤ s) (hs' : s ≤ s₁) (hs1 : s₁ ≤ 1) (hW : 0 ≤ W) (hWW : W ≤ W') (hW1 : W' < 1) :
    pLam s W ≤ (s₁ * (4 + 4 * W') + 10 * (1 - s₀) * (1 - W' / 2)) / (1 - W') ^ 2 := by
  have h1 : 0 < 1 - W' := by linarith
  have h2 : 0 < 1 - W := by linarith
  have h3 : s * (4 + 4 * W) ≤ s₁ * (4 + 4 * W') := mul_le_mul hs' (by linarith) (by linarith) (by linarith)
  have h4 : (1 - W / 2) / (1 - W) ^ 2 ≤ (1 - W' / 2) / (1 - W') ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hWW) h1.le, mul_nonneg (sub_nonneg.2 hWW) h2.le, mul_pos h1 h2, mul_nonneg (mul_nonneg (sub_nonneg.2 hWW) h1.le) h2.le]
  have h5 : 0 ≤ (1 - W / 2) / (1 - W) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have h6 : s * (4 + 4 * W) / (1 - W) ^ 2 ≤ s₁ * (4 + 4 * W') / (1 - W') ^ 2 :=
    div_le_div₀ (mul_nonneg (by linarith) (by linarith)) h3 (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 2)
  have h7 : 10 * (1 - s) * ((1 - W / 2) / (1 - W) ^ 2) ≤ 10 * (1 - s₀) * ((1 - W' / 2) / (1 - W') ^ 2) :=
    mul_le_mul (by linarith) h4 h5 (by linarith)
  calc pLam s W = s * (4 + 4 * W) / (1 - W) ^ 2 + 10 * (1 - s) * ((1 - W / 2) / (1 - W) ^ 2) := by rw [pLam]; ring
    _ ≤ s₁ * (4 + 4 * W') / (1 - W') ^ 2 + 10 * (1 - s₀) * ((1 - W' / 2) / (1 - W') ^ 2) := add_le_add h6 h7
    _ = _ := by ring

theorem pLam_nonneg {s W : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hW : 0 ≤ W) (hW1 : W < 1) : 0 ≤ pLam s W :=
  div_nonneg (add_nonneg (mul_nonneg hs (by linarith)) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)

namespace InBox

variable {u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g : ℝ}

/-- The test for the slower beam. -/
theorem down (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {a al ah q S L n : ℝ} (h1 : al ≤ a) (h2 : a ≤ ah) (hal : 0 ≤ al)
    (hq : q ≤ pQ s T u g) (hS : S ≤ pS s T u g a) (hL : pL s u g ≤ L)
    (hn : n = 2 * (ah - q) + if 0 ≤ ah - 2 * q then T₁ * ah * (ah - 2 * q) else T₀ * al * (ah - 2 * q)) (hS0 : 0 ≤ S)
    (ht : n ≤ 0 ∨ (s₁ + T₁) / 2 * L * (n / (2 + T₀ * al * (4 + T₀ * al))) ^ 2 ≤ S) : PointDown s T u g a := by
  have hT := h.T_pos
  have ha : 0 ≤ a := hal.trans h1
  have hx : T₀ * al ≤ T * a := mul_le_mul h.T₀_le h1 hal hT.le
  have hx0 : 0 ≤ T₀ * al := mul_nonneg h.T₀_nonneg hal
  have hy : T * a ≤ T₁ * ah := mul_le_mul h.le_T₁ h2 ha h.T₁_pos.le
  have hnum : 2 * (a - pQ s T u g) + T * a * (a - 2 * pQ s T u g) ≤ n := by
    have h3 : a - 2 * pQ s T u g ≤ ah - 2 * q := by linarith
    have h4 : T * a * (a - 2 * pQ s T u g) ≤ T * a * (ah - 2 * q) := mul_le_mul_of_nonneg_left h3 (hx0.trans hx)
    rw [hn]
    split_ifs with h5
    · linarith [mul_le_mul_of_nonneg_right hy h5]
    · linarith [mul_le_mul_of_nonpos_right hx (not_le.1 h5).le]
  have hd0 : 0 < 2 + T₀ * al * (4 + T₀ * al) := by positivity
  have hd : 2 + T₀ * al * (4 + T₀ * al) ≤ 2 + T * a * (4 + T * a) := by nlinarith
  refine ⟨hS0.trans hS, ?_⟩
  rcases le_or_gt n 0 with hn0 | hn0
  · have h6 : pD s T u g a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hnum.trans hn0) (hd0.le.trans hd)
    rw [max_eq_right h6]
    simpa using hS0.trans hS
  · have h6 : max (pD s T u g a) 0 ≤ n / (2 + T₀ * al * (4 + T₀ * al)) := by
      refine max_le ?_ (div_nonneg hn0.le hd0.le)
      exact div_le_div₀ hn0.le hnum hd0 hd
    have h7 : max (pD s T u g a) 0 ^ 2 ≤ (n / (2 + T₀ * al * (4 + T₀ * al))) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h6 2
    have h8 : (s + T) / 2 * pL s u g ≤ (s₁ + T₁) / 2 * L :=
      mul_le_mul (by linarith [h.le_s₁, h.le_T₁]) hL h.l_nonneg (by linarith [h.s₁_pos, h.T₁_pos])
    have h9 : 0 ≤ (s₁ + T₁) / 2 * L := mul_nonneg (by linarith [h.s₁_pos, h.T₁_pos]) (h.l_nonneg.trans hL)
    exact (mul_le_mul h8 h7 (sq_nonneg _) h9).trans ((ht.resolve_left (not_le.2 hn0)).trans hS)

/-- The test for the faster beam. -/
theorem up (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) {a al m S : ℝ} (h1 : al ≤ a) (hal : 0 ≤ al)
    (hm : pM s u g ≤ m) (hS : S ≤ pS s T u g a)
    (ht : m + m ^ 2 * T₁ / 2 - al ≤ 0 ∨ u₁ ^ 2 * (1 + T₁ * m) ^ 2 / (1 + 2 * (T₀ * al)) < 1 ∧
      (s₁ + T₁) / 2 * u₁ ^ 2 * ((m + m ^ 2 * T₁ / 2 - al) / (1 + 2 * (T₀ * al))) ^ 2 *
        ((s₁ * (4 + 4 * (u₁ ^ 2 * (1 + T₁ * m) ^ 2 / (1 + 2 * (T₀ * al)))) + 10 * (1 - s₀) * (1 - u₁ ^ 2 * (1 + T₁ * m) ^ 2 / (1 + 2 * (T₀ * al)) / 2)) /
          (1 - u₁ ^ 2 * (1 + T₁ * m) ^ 2 / (1 + 2 * (T₀ * al))) ^ 2) ≤ S) : PointUp s T u g a := by
  have hT := h.T_pos
  have hT1 := h.T₁_pos
  have hs := h.s_pos
  have hs1 := h.s₁_pos
  have hu := h.u_pos
  have hu1 := h.u₁_pos
  have hM := h.m_pos
  have hm0 := hM.trans_le hm
  have ha : 0 ≤ a := hal.trans h1
  have hx : T₀ * al ≤ T * a := mul_le_mul h.T₀_le h1 hal hT.le
  have hx0 : 0 ≤ T₀ * al := mul_nonneg h.T₀_nonneg hal
  have hF : pGap s T u g a ≤ m + m ^ 2 * T₁ / 2 - al := by
    have h3 : pM s u g ^ 2 * T ≤ m ^ 2 * T₁ := mul_le_mul (pow_le_pow_left₀ hM.le hm 2) h.le_T₁ hT.le (sq_nonneg m)
    rw [pGap]; linarith
  rcases le_or_gt (pGap s T u g a) 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨hW1, ht⟩ := ht.resolve_left (not_le.2 (h0.trans_le hF))
  set W₁ := u₁ ^ 2 * (1 + T₁ * m) ^ 2 / (1 + 2 * (T₀ * al))
  have hr : 0 < 1 + 2 * (T₀ * al) := by linarith
  have hr' : 1 + 2 * (T₀ * al) ≤ 1 + 2 * (T * a) := by linarith
  have hW : pW s T u g a ≤ W₁ := by
    refine div_le_div₀ (by positivity) ?_ hr hr'
    have h4 : 1 + T * pM s u g ≤ 1 + T₁ * m := by linarith [mul_le_mul h.le_T₁ hm hM.le hT1.le]
    exact mul_le_mul (pow_le_pow_left₀ hu.le h.le_u₁ 2) (pow_le_pow_left₀ (by positivity) h4 2) (by positivity) (by positivity)
  have hW0 : 0 ≤ pW s T u g a := div_nonneg (by positivity) (hr.le.trans hr')
  refine ⟨hW.trans_lt hW1, le_trans ?_ (ht.trans hS)⟩
  have h5 : pGap s T u g a / (1 + 2 * (T * a)) ≤ (m + m ^ 2 * T₁ / 2 - al) / (1 + 2 * (T₀ * al)) := div_le_div₀ (h0.le.trans hF) hF hr hr'
  have h6 : 0 ≤ pGap s T u g a / (1 + 2 * (T * a)) := div_nonneg h0.le (hr.le.trans hr')
  have h7 := pLam_mono h.s₀_nonneg h.s₀_le h.le_s₁ h.s₁_le hW0 hW hW1
  have h8 := pLam_nonneg hs.le h.s_le hW0 (hW.trans_lt hW1)
  refine mul_le_mul (mul_le_mul (mul_le_mul (by linarith [h.le_s₁, h.le_T₁]) (pow_le_pow_left₀ hu.le h.le_u₁ 2) (by positivity) (by positivity))
    (pow_le_pow_left₀ h6 h5 2) (by positivity) (by positivity)) h7 h8 (by positivity)

end InBox

/-- **The test of one box is sound.** -/
theorem boxTest_sound {u₀ u₁ g₀ s₀ s₁ T₀ T₁ : ℚ} (ht : boxTest u₀ u₁ g₀ s₀ s₁ T₀ T₁ = true) {s T u g Ω : ℝ}
    (h : InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g) (hv : PointVars s T u g Ω) : PointDown s T u g (pA s T u Ω) ∧ PointUp s T u g (pA s T u Ω) := by
  unfold boxTest at ht
  extract_lets G₀ G₁ k₁ e₁ χ k₂ Kq Pm q Rh v Rl X₀ ah al sh sl S L A n c d m F r E f W V at ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hS0, hdown⟩, hup⟩ := ht
  have eG₀ : (G₀ : ℝ) = 1 - (u₁ : ℝ) ^ 2 := by simp only [G₀]; push_cast; ring
  have eG₁ : (G₁ : ℝ) = 1 - (u₀ : ℝ) ^ 2 := by simp only [G₁]; push_cast; ring
  have ek₁ : (k₁ : ℝ) = pK s₁ g₀ := by simp only [k₁, pK]; push_cast; ring
  have ee₁ : (e₁ : ℝ) = s₁ * pK s₁ g₀ := by simp only [e₁]; push_cast; rw [ek₁]
  have eχ : (χ : ℝ) = (1 - (u₀ : ℝ) ^ 2) * (s₁ * pK s₁ g₀) * (1 - s₁ * pK s₁ g₀ / 2) := by simp only [χ]; push_cast; rw [eG₁, ee₁]
  have ek₂ : (k₂ : ℝ) = pK s₀ g₀ := by simp only [k₂, pK]; push_cast; ring
  have eKq : (Kq : ℝ) = 4 * s₁ / (1 - (u₁ : ℝ) ^ 2) + 100 * ((1 - (s₀ : ℝ)) ^ 2 * pK s₀ g₀ * (1 - s₀ * pK s₀ g₀ / 2)) := by
    simp only [Kq]; push_cast; rw [eG₀, ek₂]; ring
  have ePm : (Pm : ℝ) = pPi (s₁ * pK s₁ g₀) := by simp only [Pm, pPi]; push_cast; rw [ee₁]
  have eq : (q : ℝ) = 1 / (Kq + T₁ * pPi (s₁ * pK s₁ g₀)) := by simp only [q]; push_cast; rw [ePm]
  have eah : (ah : ℝ) = ((u₁ : ℝ) * (s₁ + T₀) / (u₁ * s₁ + T₀) / 20 + ((T₁ : ℝ) + 2 * s₁) / 100) / (u₀ : ℝ) ^ 2 := by
    simp only [ah, Rh]; push_cast; ring
  have eal : (al : ℝ) = (((u₀ : ℝ) + (1 - (u₀ : ℝ)) * (2 * (u₀ : ℝ) ^ 2 * s₀) / (2 * (u₀ : ℝ) ^ 2 * s₀ + (1 + (u₀ : ℝ)) * T₁)) / 20
      + ((T₀ : ℝ) + 2 * s₀) / 100) / (u₁ : ℝ) ^ 2 := by
    simp only [al, Rl, v, X₀]; push_cast; rw [← pow_two (u₀ : ℝ), ← pow_two (u₁ : ℝ)]
  have hχ := h.chi_le; rw [← eχ] at hχ
  have hKq := h.kq_le; rw [← eKq] at hKq
  have hq := h.q_ge hKq; rw [← eq] at hq
  have hah := h.a_le hv; rw [← eah] at hah
  have hal := h.le_a hv; rw [← eal] at hal
  have hal0 : (0 : ℝ) ≤ al := by
    have h1 := h.u₀_pos
    have h2 := h.s₀_nonneg
    have h3 := h.T₁_pos
    have h4 := h.T₀_nonneg
    have h5 : (0 : ℝ) ≤ 1 - (u₀ : ℝ) := by linarith [h.u₀_le, h.le_u₁, h.u₁_lt]
    rw [eal]; positivity
  have hS := h.s_ge hal hal0 hχ
  have eS : (S : ℝ) = 1 / 20 + (T₀ : ℝ) / (6 * s₁ + 4 * T₀) + 6 / 5 * ((T₀ : ℝ) + 2 * s₀) * al - χ := by simp only [S, X₀]; push_cast; ring
  rw [← eS] at hS
  have hL := h.l_le
  have eL : (L : ℝ) = (u₁ : ℝ) ^ 2 * (s₁ * (4 + 4 * (u₁ : ℝ) ^ 2) / (1 - (u₁ : ℝ) ^ 2) ^ 2 + 10 * (1 - (s₀ : ℝ)) / ((1 - (u₁ : ℝ) ^ 2) * g₀)) := by
    simp only [L]; push_cast; rw [eG₀]; ring
  rw [← eL] at hL
  have hS0' : (0 : ℝ) ≤ S := by exact_mod_cast hS0
  have em : (m : ℝ) = 1 / (1 / ((1 - (u₀ : ℝ) ^ 2) * (pK s₁ g₀ * (1 - s₀ * pK s₁ g₀ / 2))) + s₀) := by
    simp only [m]; push_cast; rw [eG₁, ek₁, mul_assoc]
  have hm := h.m_le; rw [← em] at hm
  have esl : (sl : ℝ) = T₀ * al := by simp only [sl]; push_cast; ring
  have en : (n : ℝ) = 2 * ((ah : ℝ) - q) + if 0 ≤ (ah : ℝ) - 2 * q then (T₁ : ℝ) * ah * (ah - 2 * q) else (T₀ : ℝ) * al * (ah - 2 * q) := by
    have hA : (0 ≤ A) ↔ (0 ≤ (ah : ℝ) - 2 * q) := by
      rw [← Rat.cast_nonneg (K := ℝ)]; simp only [A]; push_cast; rfl
    by_cases h0 : 0 ≤ A
    · simp only [n]; rw [if_pos h0, if_pos (hA.1 h0)]; simp only [sh, A]; push_cast; ring
    · simp only [n]; rw [if_neg h0, if_neg (fun h1 ↦ h0 (hA.2 h1))]; simp only [sl, A]; push_cast; ring
  refine ⟨h.down hal hah hal0 hq hS hL en hS0' ?_, h.up hal hal0 hm hS ?_⟩
  · refine hdown.imp (fun h1 ↦ by exact_mod_cast h1) (fun h1 ↦ ?_)
    have h2 : ((c * L * (d * d) : ℚ) : ℝ) ≤ S := by exact_mod_cast h1
    refine le_trans (le_of_eq ?_) h2
    simp only [c, d]; push_cast; rw [esl]; ring
  · have eF : (F : ℝ) = (m : ℝ) + (m : ℝ) ^ 2 * T₁ / 2 - al := by simp only [F]; push_cast; ring
    have er : (r : ℝ) = 1 + 2 * ((T₀ : ℝ) * al) := by simp only [r]; push_cast; rw [esl]
    have eW : (W : ℝ) = (u₁ : ℝ) ^ 2 * (1 + T₁ * m) ^ 2 / r := by simp only [W, f]; push_cast; ring
    rw [← eF, ← er, ← eW]
    refine hup.imp (fun h1 ↦ by exact_mod_cast h1) (fun h1 ↦ ⟨by exact_mod_cast h1.1, ?_⟩)
    have h2 := h1.2
    have h3 := (Rat.cast_le (K := ℝ)).2 h2
    refine le_trans (le_of_eq ?_) h3
    simp only [c, V, E]; push_cast; ring

/-- **The bisection is sound.** -/
theorem boxCheck_sound {u₀ u₁ g₀ : ℚ} {s T u g Ω : ℝ} (hv : PointVars s T u g Ω) (fuel : ℕ) :
    ∀ s₀ s₁ T₀ T₁ : ℚ, boxCheck u₀ u₁ g₀ fuel s₀ s₁ T₀ T₁ = true → InBox u₀ u₁ g₀ s₀ s₁ T₀ T₁ s T u g →
      PointDown s T u g (pA s T u Ω) ∧ PointUp s T u g (pA s T u Ω) := by
  induction fuel with
  | zero => intro s₀ s₁ T₀ T₁ h; simp [boxCheck] at h
  | succ fuel ih =>
    intro s₀ s₁ T₀ T₁ h hb
    rw [boxCheck] at h
    have cT : (((T₀ + T₁) / 2 : ℚ) : ℝ) = ((T₀ : ℝ) + T₁) / 2 := by push_cast; ring
    have cs : (((s₀ + s₁) / 2 : ℚ) : ℝ) = ((s₀ : ℝ) + s₁) / 2 := by push_cast; ring
    have b1 := hb.T₀_le
    have b2 := hb.le_T₁
    have b3 := hb.s₀_le
    have b4 := hb.le_s₁
    have b5 := hb.T₀_nonneg
    have b6 := hb.s₀_nonneg
    have b7 := hb.s₁_le
    split_ifs at h with h1 h2
    · exact boxTest_sound h1 hb hv
    · rw [Bool.and_eq_true] at h
      rcases le_total T (((T₀ + T₁) / 2 : ℚ) : ℝ) with h3 | h3
      · exact ih _ _ _ _ h.1 { hb with le_T₁ := h3 }
      · exact ih _ _ _ _ h.2 { hb with T₀_le := h3, T₀_nonneg := by rw [cT]; linarith }
    · rw [Bool.and_eq_true] at h
      rcases le_total s (((s₀ + s₁) / 2 : ℚ) : ℝ) with h3 | h3
      · exact ih _ _ _ _ h.1 { hb with le_s₁ := h3, s₁_le := by rw [cs]; linarith }
      · exact ih _ _ _ _ h.2 { hb with s₀_le := h3, s₀_nonneg := by rw [cs]; linarith }

end WeibelThreshold
