-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
UnsymBoxes.lean - relativistic beams with unsymmetric drifts: the elementary inequality
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.UnsymPointAll
public import WeibelThreshold.UnsymScaled

@[expose] public section

open scoped Real

/-!
The proof has three parts.
1. `UnsymReduce`, `UnsymScaled`: with the scaled variables `s = 10 / (10 + b)`, `T = s t` and `u` the logarithms, powers and Bessel ratios are replaced by rational bounds.
2. `UnsymHand`, `UnsymSlow`: the simplified inequality for `T ≥ 40` and for `u ≤ 3/10`.
3. `UnsymCheck`, `UnsymSound`, `UnsymStripsA` to `UnsymStripsD`: the remaining compact region, by bisection in exact rational arithmetic, evaluated by the kernel.
-/

namespace WeibelThreshold

/-- `s Λ(v) ≤ pLam s (v²)`. -/
theorem s_lambda_le {b s v : ℝ} (hs1 : s < 1) (hbs : s * b = 10 * (1 - s)) (hv : 0 < v) (hv1 : v < 1) :
    s * lambdaF b v ≤ pLam s (v ^ 2) := by
  have hx : 0 < 1 - v ^ 2 := by nlinarith
  have hg : 0 < √(1 - v ^ 2) := Real.sqrt_pos.2 hx
  have hg2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hx.le
  have e : driftGamma v = 1 / √(1 - v ^ 2) := rfl
  rw [lambdaF, e, pLam]
  generalize √(1 - v ^ 2) = g at hg hg2
  have hv2 : v ^ 2 = 1 - g ^ 2 := by linarith
  rw [hv2]
  have h1 : s * ((1 / g) ^ 4 * (4 + 4 * (1 - g ^ 2)) + b * (1 / g) ^ 3) = (s * (4 + 4 * (1 - g ^ 2)) + s * b * g) / g ^ 4 := by field_simp
  have h2 : (1 - (1 - g ^ 2)) ^ 2 = g ^ 4 := by ring
  rw [h1, h2, hbs]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : g ≤ 1 - (1 - g ^ 2) / 2 := by nlinarith [sq_nonneg (g - 1)]
  linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 10 * (1 - s))]

namespace Scaled

variable {b z u y s t g Ω ζ q r : ℝ}

theorem u_pos (h : Scaled b z u y s t g Ω ζ q r) : 0 < u := h.pv.u_pos

theorem s_pos (h : Scaled b z u y s t g Ω ζ q r) : 0 < s := h.pv.s_pos

theorem chi_pos (h : Scaled b z u y s t g Ω ζ q r) : 0 < g ^ 2 / q := by
  have h1 := h.rv.q_pos
  have h2 := h.rv.g_pos
  positivity

/-- What the entropy term may cost. -/
theorem finish (h : Scaled b z u y s t g Ω ζ q r) {X Y : ℝ} (hX : X ≤ t ^ 2 * Y) (hY : Y ≤ pS s (s * t) u g (pA s (s * t) u Ω)) :
    heatCost b z u y + X ≤ heatGain b z u := by
  have ht := h.t_pos
  have hs := h.s_pos
  have hc1 : g ^ 2 / q ≤ 1 := by linarith [h.rv.chi_le, h.pv.chi_le_half]
  have h1 : heatCost b z u y ≤ t ^ 2 * ((3 + t) / (6 + 4 * t) + g ^ 2 / q) := by
    rw [heatCost, h.theta, h.chi]
    exact heatCost_le ht.le h.chi_pos.le hc1
  have h2 : heatGain b z u = t ^ 2 * (11 / 20 + 6 / 5 * (s * t + 2 * s) * pA s (s * t) u Ω) := by
    have e : heatGain b z u = 11 / 20 * (thetaF z u - 1) ^ 2 + 3 / 5 * slowF b z * (z * u ^ 2) := by rw [heatGain]; ring
    rw [e, h.theta, h.zu, h.slow]; ring
  have h3 : 11 / 20 - (3 + t) / (6 + 4 * t) = 1 / 20 + s * t / (6 * s + 4 * (s * t)) := by field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left hY (sq_nonneg t)
  have h5 := mul_le_mul_of_nonneg_left h.rv.chi_le (sq_nonneg t)
  rw [pS, ← h3] at h4
  rw [h2]
  linarith

/-- `r ≤ (2 + 4 σ + σ²) / (2 (1 + σ))` with `r² = 1 + 2 σ`. -/
theorem r_le (h : Scaled b z u y s t g Ω ζ q r) :
    r * (2 * (1 + s * t * pA s (s * t) u Ω)) ≤ 2 + s * t * pA s (s * t) u Ω * (4 + s * t * pA s (s * t) u Ω) := by
  have hr := h.r_pos
  have hr2 := h.r_sq
  have h1 : 0 ≤ s * t * pA s (s * t) u Ω := mul_nonneg h.pv.T_pos.le h.pv.a_pos.le
  generalize s * t * pA s (s * t) u Ω = σ at h1 hr2
  have h2 : (r * (2 * (1 + σ))) ^ 2 ≤ (2 + σ * (4 + σ)) ^ 2 := by
    have e : (2 + σ * (4 + σ)) ^ 2 - (r * (2 * (1 + σ))) ^ 2 = σ ^ 4 := by rw [mul_pow, hr2]; ring
    have : 0 ≤ σ ^ 4 := by positivity
    linarith
  exact le_of_sq_le_sq h2 (by positivity)

/-- `u - u₋ ≤ u T pD`. -/
theorem minus_ge (h : Scaled b z u y s t g Ω ζ q r) : u - uMinus b z u y ≤ u * (s * t) * pD s (s * t) u g (pA s (s * t) u Ω) := by
  have hu := h.u_pos
  have hr := h.r_pos
  have hT := h.pv.T_pos
  have h1 := h.rv.power_ge h.t_pos
  have hP : uMinus b z u y = 1 / r * u * (1 + t * (g ^ 2 / q / (1 + g ^ 2 / q))) ^ ((1 + g ^ 2 / q) / ((ζ / q) ^ 2 + 4 / q)) := by
    rw [uMinus, h.hat, h.theta, mF, pF, h.chi, h.tur]; congr 2; ring
  have hq := h.pv.q_nonneg
  have h2 := h.r_le
  have h3 : 0 ≤ s * t * pA s (s * t) u Ω := mul_nonneg hT.le h.pv.a_pos.le
  rw [hP, pD]
  generalize (1 + t * (g ^ 2 / q / (1 + g ^ 2 / q))) ^ ((1 + g ^ 2 / q) / ((ζ / q) ^ 2 + 4 / q)) = P at h1
  generalize pQ s (s * t) u g = k at h1 hq
  generalize pA s (s * t) u Ω = a at h2 h3
  generalize s * t = T at h1 h2 h3 hT
  have hD : 0 < 2 + T * a * (4 + T * a) := by positivity
  have h4 : 2 * (1 + T * a) / (2 + T * a * (4 + T * a)) ≤ 1 / r := by
    rw [div_le_div_iff₀ hD hr]; linarith
  have h5 : 0 ≤ T * k := by positivity
  have h6 : 2 * (1 + T * a) / (2 + T * a * (4 + T * a)) * (1 + T * k) ≤ 1 / r * P :=
    mul_le_mul h4 h1 (by positivity) (by positivity)
  have h7 : u * T * ((2 * (a - k) + T * a * (a - 2 * k)) / (2 + T * a * (4 + T * a))) = u * (1 - 2 * (1 + T * a) / (2 + T * a * (4 + T * a)) * (1 + T * k)) := by
    field_simp; ring
  rw [h7]
  linarith [mul_le_mul_of_nonneg_left h6 hu.le]

/-- **The second case of the elementary inequality.** -/
theorem down (h : Scaled b z u y s t g Ω ζ q r) :
    heatCost b z u y + thetaF z u / 2 * lambdaF b u * max (u - uMinus b z u y) 0 ^ 2 ≤ heatGain b z u := by
  have hu := h.u_pos
  have hs := h.s_pos
  have ht := h.t_pos
  have hT := h.pv.T_pos
  have hg := h.rv.g_pos
  refine h.finish ?_ (point_all h.pv).1.2
  have h1 : max (u - uMinus b z u y) 0 ≤ u * (s * t) * max (pD s (s * t) u g (pA s (s * t) u Ω)) 0 := by
    refine max_le (h.minus_ge.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  generalize max (pD s (s * t) u g (pA s (s * t) u Ω)) 0 = d at h2
  have hL : u ^ 2 * (s * lambdaF b u) = pL s u g := by
    rw [lambdaF, h.gam, pL, ← h.pv.g_sq]
    have e : s * ((1 / g) ^ 4 * (4 + 4 * u ^ 2) + b * (1 / g) ^ 3) = s * (4 + 4 * u ^ 2) / g ^ 4 + s * b / g ^ 3 := by field_simp
    rw [e, h.bs, show (g ^ 2) ^ 2 = g ^ 4 by ring, show g ^ 2 * g = g ^ 3 by ring]
  have hLam : 0 ≤ thetaF z u / 2 * lambdaF b u := by
    have h3 : 0 ≤ u ^ 2 * (s * lambdaF b u) := by rw [hL]; exact mul_nonneg (sq_nonneg u) (add_nonneg (by have := h.pv.G_ge; positivity)
      (div_nonneg (by linarith [h.pv.s_lt]) (mul_nonneg (by linarith [h.pv.G_ge]) hg.le)))
    have h4 : 0 ≤ lambdaF b u := by
      by_contra hcon
      push Not at hcon
      have : u ^ 2 * (s * lambdaF b u) < 0 := mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hs hcon)
      linarith
    rw [h.theta]; positivity
  refine (mul_le_mul_of_nonneg_left h2 hLam).trans (le_of_eq ?_)
  rw [← hL, h.theta]; ring

/-- `u₊ = u ρ` with `1 < ρ` implies the bounds for the faster beam. -/
theorem plus_facts (h : Scaled b z u y s t g Ω ζ q r) (hup : u < uPlus b z u y) :
    uPlus b z u y ^ 2 ≤ pW s (s * t) u g (pA s (s * t) u Ω) ∧
      uPlus b z u y - u ≤ u * (s * t) * (pGap s (s * t) u g (pA s (s * t) u Ω) / (1 + 2 * (s * t * pA s (s * t) u Ω))) := by
  have hu := h.u_pos
  have hr := h.r_pos
  have hT := h.pv.T_pos
  have ht := h.t_pos
  have hm := h.rv.m_le
  have hc := h.chi_pos
  have hm0 := h.pv.m_pos
  have hP : uPlus b z u y = u * ((1 + t * (g ^ 2 / q / (1 + g ^ 2 / q))) / r) := by
    rw [uPlus, h.hat, h.theta, mF, h.chi]; ring
  have hX : 1 + t * (g ^ 2 / q / (1 + g ^ 2 / q)) ≤ 1 + s * t * pM s u g := by linarith [mul_le_mul_of_nonneg_left hm ht.le]
  have hX0 : 0 < 1 + t * (g ^ 2 / q / (1 + g ^ 2 / q)) := by positivity
  rw [hP] at hup ⊢
  rw [pW, pGap, ← h.r_sq]
  have hr2 := h.r_sq
  generalize 1 + t * (g ^ 2 / q / (1 + g ^ 2 / q)) = X at hX hX0 hup
  generalize pM s u g = m at hX hm0
  generalize pA s (s * t) u Ω = a at hr2
  generalize s * t = T at hX hr2 hT
  have hρ : 1 < X / r := by
    by_contra hcon
    push Not at hcon
    linarith [mul_le_mul_of_nonneg_left hcon hu.le]
  have h1 : (X / r) ^ 2 ≤ (1 + T * m) ^ 2 / r ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hX0.le hX 2) (by positivity)
  constructor
  · rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
  · have h2 : X / r - 1 ≤ ((1 + T * m) ^ 2 / r ^ 2 - 1) / 2 := by nlinarith [sq_nonneg (X / r - 1)]
    have h3 : ((1 + T * m) ^ 2 / r ^ 2 - 1) / 2 = T * ((m + m ^ 2 * T / 2 - a) / r ^ 2) := by
      have : (1 + T * m) ^ 2 / r ^ 2 - 1 = ((1 + T * m) ^ 2 - r ^ 2) / r ^ 2 := by field_simp
      rw [this, show (1 + T * m) ^ 2 - r ^ 2 = 2 * (T * (m + m ^ 2 * T / 2 - a)) by rw [hr2]; ring]; ring
    rw [h3] at h2
    linarith [mul_le_mul_of_nonneg_left h2 hu.le]

/-- **The first case of the elementary inequality.** -/
theorem up (h : Scaled b z u y s t g Ω ζ q r) (hup : u < uPlus b z u y) : uPlus b z u y < 1 ∧
    heatCost b z u y + thetaF z u / 2 * lambdaF b (uPlus b z u y) * (uPlus b z u y - u) ^ 2 ≤ heatGain b z u := by
  have hu := h.u_pos
  have hs := h.s_pos
  have hs1 := h.pv.s_lt
  have ht := h.t_pos
  have hT := h.pv.T_pos
  have hr := h.pv.r_pos
  obtain ⟨h1, h2⟩ := h.plus_facts hup
  rcases (point_all h.pv).2 with h0 | ⟨hW, hF⟩
  · exfalso
    have h3 : pGap s (s * t) u g (pA s (s * t) u Ω) / (1 + 2 * (s * t * pA s (s * t) u Ω)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hr.le
    have h4 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ u * (s * t)) h3
    linarith
  have hv : 0 < uPlus b z u y := hu.trans hup
  have hv1 : uPlus b z u y < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨hv1, h.finish ?_ hF⟩
  have h5 := (s_lambda_le hs1 h.bs hv hv1).trans (pLam_mono (s₀ := s) (s₁ := s) hs.le le_rfl le_rfl hs1.le (sq_nonneg _) h1 hW)
  have h6 : (s * (4 + 4 * pW s (s * t) u g (pA s (s * t) u Ω)) + 10 * (1 - s) * (1 - pW s (s * t) u g (pA s (s * t) u Ω) / 2)) /
      (1 - pW s (s * t) u g (pA s (s * t) u Ω)) ^ 2 = pLam s (pW s (s * t) u g (pA s (s * t) u Ω)) := rfl
  rw [h6] at h5
  have h7 := pow_le_pow_left₀ (by linarith) h2 2
  have h8 : 0 ≤ pLam s (pW s (s * t) u g (pA s (s * t) u Ω)) := pLam_nonneg hs.le hs1.le ((sq_nonneg _).trans h1) hW
  generalize pLam s (pW s (s * t) u g (pA s (s * t) u Ω)) = Λ at h5 h8
  generalize pGap s (s * t) u g (pA s (s * t) u Ω) / (1 + 2 * (s * t * pA s (s * t) u Ω)) = E at h7
  generalize uPlus b z u y = v at h5 h7
  rw [h.theta]
  have h9 : s * lambdaF b v * (v - u) ^ 2 ≤ Λ * (u * (s * t) * E) ^ 2 := mul_le_mul h5 h7 (sq_nonneg _) h8
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ (1 + t) / 2)
  have h11 : s * ((1 + t) / 2 * lambdaF b v * (v - u) ^ 2) ≤ s * (t ^ 2 * ((s + s * t) / 2 * u ^ 2 * E ^ 2 * Λ)) := by linarith
  exact le_of_mul_le_mul_left h11 hs

end Scaled

/-- **The elementary inequality** of the theorem on unsymmetric beams. -/
theorem unsym_inequality : UnsymInequality := by
  intro b z u y hb hz hu hu9 hy
  obtain ⟨s, t, g, Ω, ζ, q, r, h⟩ := exists_scaled hb hz hu hu9 hy
  exact ⟨h.up, h.down⟩

end WeibelThreshold
