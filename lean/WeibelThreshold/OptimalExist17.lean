-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist17.lean - the velocities of nonrelativistic and relativistic electrons satisfy the assumptions of the construction
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist15

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

namespace WeibelThreshold.OptExist

variable {n : ℕ}

theorem Tame.mono {C C' : ℝ} {φ : Mom (n + 1) → ℝ → ℝ} (h : Tame C φ) (hC : C ≤ C') : Tame C' φ where
  lip w p w' p' := (h.lip w p w' p').trans (by gcongr)
  quad w p := by
    obtain ⟨D, h1, h2⟩ := h.quad w p
    exact ⟨D, fun ω π => (h1 ω π).trans (by gcongr), fun ω π => (h2 ω π).trans (by gcongr)⟩

/-- A linear function of the momenta is tame. -/
theorem tame_linear (c : Mom (n + 1) × ℝ →L[ℝ] ℝ) (hc : ∀ ω π, |c (ω, π)| ≤ ‖ω‖ + |π|) : Tame 1 fun (w : Mom (n + 1)) p => c (w, p) where
  lip w p w' p' := by
    rw [← map_sub, one_mul]
    exact hc _ _
  quad w p := by
    refine ⟨c, fun ω π => by rw [one_mul]; exact hc ω π, fun ω π => ?_⟩
    have h1 : c (w + ω, p + π) = c (w, p) + c (ω, π) := by rw [← map_add]; rfl
    rw [h1, add_sub_cancel_left, sub_self, abs_zero]
    positivity

/-! ### The relativistic velocities -/

/-- The Taylor remainder of `z/γ`, as an inequality between numbers. -/
theorem quot_remainder {g g' s q N c c' : ℝ} (hg : 1 ≤ g) (hg' : 1 ≤ g') (hN : 0 ≤ N) (h1 : g' ^ 2 - g ^ 2 = 2 * s + q) (hs : |s| ≤ g * N) (hq0 : 0 ≤ q)
    (hq : q ≤ N ^ 2) (hd : |g - g'| ≤ N) (hc : |c| ≤ g) (hcc : |c' - c| ≤ N) :
    |c' / g' - c / g - ((c' - c) / g - c * s / g ^ 3)| ≤ 4 * N ^ 2 := by
  have hg0 : 0 < g := by linarith
  have hg0' : 0 < g' := by linarith
  have e1 : c' / g' - c / g - ((c' - c) / g - c * s / g ^ 3)
      = (c' - c) * ((g - g') / (g * g')) - c * q / (g * g' * (g + g')) - c * s * (g - g') * (2 * g + g') / (g ^ 3 * g' * (g + g')) := by
    have h2 : q = g' ^ 2 - g ^ 2 - 2 * s := by linarith
    rw [h2]
    field_simp
    ring
  have hgg : 1 ≤ g * g' := one_le_mul_of_one_le_of_one_le hg hg'
  have b1 : |(c' - c) * ((g - g') / (g * g'))| ≤ N ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < g * g'), sq]
    refine mul_le_mul hcc ((div_le_self (abs_nonneg _) hgg).trans hd) (by positivity) hN
  have b2 : |c * q / (g * g' * (g + g'))| ≤ N ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hq0, abs_of_pos (by positivity : 0 < g * g' * (g + g')), div_le_iff₀ (by positivity)]
    calc |c| * q ≤ g * N ^ 2 := by gcongr
      _ = N ^ 2 * (g * 1 * 1) := by ring
      _ ≤ N ^ 2 * (g * g' * (g + g')) := by gcongr; linarith
  have b3 : |c * s * (g - g') * (2 * g + g') / (g ^ 3 * g' * (g + g'))| ≤ 2 * N ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * g + g'), abs_of_pos (by positivity : 0 < g ^ 3 * g' * (g + g')), div_le_iff₀ (by positivity)]
    calc |c| * |s| * |g - g'| * (2 * g + g') ≤ g * (g * N) * N * (2 * (g + g')) := by gcongr; linarith
      _ = 2 * N ^ 2 * (g ^ 2 * 1 * (g + g')) := by ring
      _ ≤ 2 * N ^ 2 * (g ^ 2 * (g * g') * (g + g')) := by gcongr
      _ = _ := by ring
  rw [e1]
  have h3 := abs_sub ((c' - c) * ((g - g') / (g * g')) - c * q / (g * g' * (g + g'))) (c * s * (g - g') * (2 * g + g') / (g ^ 3 * g' * (g + g')))
  have h4 := abs_sub ((c' - c) * ((g - g') / (g * g'))) (c * q / (g * g' * (g + g')))
  linarith

theorem one_le_lorentz (w : Mom (n + 1)) (p : ℝ) : 1 ≤ lorentz w p := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖, sq_nonneg p])

theorem abs_inner_le_lorentz (w ω : Mom (n + 1)) (p π : ℝ) : |⟪w, ω⟫ + p * π| ≤ lorentz w p * (‖ω‖ + |π|) := by
  have h1 : ‖w‖ ≤ lorentz w p := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p])
  have h2 : |p| ≤ lorentz w p := Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖w‖])
  calc _ ≤ ‖w‖ * ‖ω‖ + |p| * |π| := (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm w ω) (abs_mul p π).le)
    _ ≤ lorentz w p * ‖ω‖ + lorentz w p * |π| := by gcongr
    _ = _ := by ring

theorem lorentz_shift (w ω : Mom (n + 1)) (p π : ℝ) : lorentz (w + ω) (p + π) ^ 2 - lorentz w p ^ 2 = 2 * (⟪w, ω⟫ + p * π) + (‖ω‖ ^ 2 + π ^ 2) := by
  rw [lorentz_sq, lorentz_sq, norm_add_sq_real]
  ring

theorem abs_lorentz_sub_le (w ω : Mom (n + 1)) (p π : ℝ) : |lorentz w p - lorentz (w + ω) (p + π)| ≤ ‖ω‖ + |π| := by
  have hg := one_le_lorentz w p
  have hg' := one_le_lorentz (w + ω) (p + π)
  have h1 := lorentz_shift w ω p π
  have h2 := abs_inner_le_lorentz w ω p π
  have h3 := lorentz_shift (w + ω) (-ω) (p + π) (-π)
  have h4 := abs_inner_le_lorentz (w + ω) (-ω) (p + π) (-π)
  rw [add_neg_cancel_right, add_neg_cancel_right, norm_neg, neg_sq] at h3
  rw [norm_neg, abs_neg] at h4
  set N := ‖ω‖ + |π| with hN
  have hN0 : 0 ≤ N := by positivity
  have hq : ‖ω‖ ^ 2 + π ^ 2 ≤ N ^ 2 := by
    rw [hN, ← sq_abs π]
    nlinarith [norm_nonneg ω, abs_nonneg π, mul_nonneg (norm_nonneg ω) (abs_nonneg π)]
  have h5 := (abs_le.1 h2).2
  have h6 := (abs_le.1 h4).2
  refine abs_le.2 ⟨?_, ?_⟩
  · -- `γ' ≤ γ + N`
    have h7 : lorentz (w + ω) (p + π) ^ 2 ≤ (lorentz w p + N) ^ 2 := by nlinarith
    have h8 := pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero |>.1 h7
    linarith
  · have h7 : lorentz w p ^ 2 ≤ (lorentz (w + ω) (p + π) + N) ^ 2 := by nlinarith
    have h8 := pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero |>.1 h7
    linarith

/-- A linear function divided by the Lorentz factor is tame. -/
theorem tame_quot (c : Mom (n + 1) × ℝ →L[ℝ] ℝ) (hc : ∀ ω π, |c (ω, π)| ≤ ‖ω‖ + |π|) (hc' : ∀ w p, |c (w, p)| ≤ lorentz w p) :
    Tame 4 fun (w : Mom (n + 1)) p => c (w, p) * (1 / lorentz w p) := by
  have hadd : ∀ w ω p π, c (w + ω, p + π) - c (w, p) = c (ω, π) := fun w ω p π => by
    rw [← map_sub]; congr 1; ext <;> simp
  refine ⟨fun w p w' p' => ?_, fun w p => ?_⟩
  · have hg := one_le_lorentz w p
    have hg' := one_le_lorentz w' p'
    have h1 := hadd w' (w - w') p' (p - p')
    rw [add_sub_cancel, add_sub_cancel] at h1
    have h2 := abs_lorentz_sub_le w' (w - w') p' (p - p')
    rw [add_sub_cancel, add_sub_cancel] at h2
    have h3 := hc (w - w') (p - p')
    rw [← h1] at h3
    have h4 := hc' w' p'
    set N := ‖w - w'‖ + |p - p'|
    set g := lorentz w p
    set g' := lorentz w' p'
    have hg0 : 0 < g := by linarith
    have hg0' : 0 < g' := by linarith
    have hN0 : 0 ≤ N := by positivity
    have e1 : c (w, p) * (1 / g) - c (w', p') * (1 / g') = (c (w, p) - c (w', p')) / g + c (w', p') * (g' - g) / (g * g') := by field_simp; ring
    rw [e1]
    have b1 : |(c (w, p) - c (w', p')) / g| ≤ N := by
      rw [abs_div, abs_of_pos hg0]
      exact (div_le_self (abs_nonneg _) hg).trans h3
    have b2 : |c (w', p') * (g' - g) / (g * g')| ≤ N := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < g * g'), div_le_iff₀ (by positivity)]
      calc |c (w', p')| * |g' - g| ≤ g' * N := by gcongr
        _ = N * (1 * g') := by ring
        _ ≤ N * (g * g') := by gcongr
    linarith [abs_add_le ((c (w, p) - c (w', p')) / g) (c (w', p') * (g' - g) / (g * g'))]
  · have hg := one_le_lorentz w p
    have hg0 : 0 < lorentz w p := by linarith
    let l : Mom (n + 1) × ℝ →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ _ _) + p • ContinuousLinearMap.snd ℝ _ _
    have hl : ∀ ω π, l (ω, π) = ⟪w, ω⟫ + p * π := fun ω π => by simp [l]
    let D : Mom (n + 1) × ℝ →L[ℝ] ℝ := (1 / lorentz w p) • c - (c (w, p) / lorentz w p ^ 3) • l
    have hD : ∀ ω π, D (ω, π) = c (ω, π) / lorentz w p - c (w, p) * (⟪w, ω⟫ + p * π) / lorentz w p ^ 3 := fun ω π => by
      simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hl, smul_eq_mul]
      ring
    refine ⟨D, fun ω π => ?_, fun ω π => ?_⟩
    · have h1 := abs_inner_le_lorentz w ω p π
      have h2 := hc ω π
      have h3 := hc' w p
      rw [hD]
      set N := ‖ω‖ + |π|
      have hN0 : 0 ≤ N := by positivity
      set g := lorentz w p
      have b1 : |c (ω, π) / g| ≤ N := by
        rw [abs_div, abs_of_pos hg0]
        exact (div_le_self (abs_nonneg _) hg).trans h2
      have b2 : |c (w, p) * (⟪w, ω⟫ + p * π) / g ^ 3| ≤ N := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < g ^ 3), div_le_iff₀ (by positivity)]
        calc _ ≤ g * (g * N) := by gcongr
          _ = N * (g ^ 2 * 1) := by ring
          _ ≤ N * (g ^ 2 * g) := by gcongr
          _ = _ := by ring
      linarith [abs_sub (c (ω, π) / g) (c (w, p) * (⟪w, ω⟫ + p * π) / g ^ 3)]
    · have h1 := quot_remainder (c := c (w, p)) (c' := c (w + ω, p + π)) hg (one_le_lorentz (w + ω) (p + π)) (by positivity : 0 ≤ ‖ω‖ + |π|)
        (lorentz_shift w ω p π) (abs_inner_le_lorentz w ω p π) (by positivity)
        (by rw [← sq_abs π]; nlinarith [norm_nonneg ω, abs_nonneg π, mul_nonneg (norm_nonneg ω) (abs_nonneg π)]) (abs_lorentz_sub_le w ω p π) (hc' w p)
        (by rw [hadd]; exact hc ω π)
      rw [hadd] at h1
      rw [hD]
      simpa [div_eq_mul_inv] using h1

/-! ### Both energies -/

/-- The coordinate `w i` as a linear function of the momenta. -/
noncomputable def cw (i : Fin (n + 1)) : Mom (n + 1) × ℝ →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (Mom (n + 1)) ℝ)

theorem cw_apply (i : Fin (n + 1)) (w : Mom (n + 1)) (p : ℝ) : cw i (w, p) = w i := rfl

theorem tame_vel {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) : (∀ i, Tame 4 (velW ε i)) ∧ Tame 4 (velZ ε) := by
  have c1 : ∀ i ω π, |cw (n := n) i (ω, π)| ≤ ‖ω‖ + |π| := fun i ω π => (abs_coord_le i ω).trans (by linarith [abs_nonneg π])
  have c2 : ∀ (ω : Mom (n + 1)) (π : ℝ), |ContinuousLinearMap.snd ℝ (Mom (n + 1)) ℝ (ω, π)| ≤ ‖ω‖ + |π| := fun ω π => by
    change |π| ≤ _
    linarith [norm_nonneg ω]
  rcases hε with rfl | rfl
  · have hK := kinetic_NR (d := n + 1)
    constructor
    · intro i
      have h1 : velW (energyNR (d := n + 1)) i = fun w p => cw i (w, p) := by funext w p; rw [hK.velW_eq, mul_one, cw_apply]
      rw [h1]
      exact (tame_linear _ (c1 i)).mono (by norm_num)
    · have h1 : velZ (energyNR (d := n + 1)) = fun w p => ContinuousLinearMap.snd ℝ (Mom (n + 1)) ℝ (w, p) := by funext w p; rw [hK.velZ_eq, mul_one]; rfl
      rw [h1]
      exact (tame_linear _ c2).mono (by norm_num)
  · have hK := kinetic_Rel (d := n + 1)
    constructor
    · intro i
      have h1 : velW (energyRel (d := n + 1)) i = fun w p => cw i (w, p) * (1 / lorentz w p) := by funext w p; rw [hK.velW_eq, cw_apply]
      rw [h1]
      exact tame_quot _ (c1 i) fun w p => (abs_coord_le i w).trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
    · have h1 : velZ (energyRel (d := n + 1)) = fun w p => ContinuousLinearMap.snd ℝ (Mom (n + 1)) ℝ (w, p) * (1 / lorentz w p) := by
        funext w p; rw [hK.velZ_eq]; rfl
      rw [h1]
      refine tame_quot _ c2 fun w p => ?_
      change |p| ≤ _
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖w‖])

/-- The factor `h` depends on the length of `w` only. -/
theorem velW_flip {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (i j : Fin (n + 1)) (w : Mom (n + 1)) (p : ℝ) :
    velW ε i (flipW j w) p = (if i = j then -1 else 1) * velW ε i w p := by
  have h1 : (flipW j w) i = (if i = j then -1 else 1) * w i := by
    by_cases h : i = j
    · subst h; simp [flipW]
    · simp [flipW, h]
  rcases hε with rfl | rfl
  · rw [kinetic_NR.velW_eq, kinetic_NR.velW_eq, h1, mul_assoc]
  · rw [kinetic_Rel.velW_eq, kinetic_Rel.velW_eq, h1, mul_assoc]
    simp only [lorentz, OptStart.norm_flipW]

theorem velZ_flip {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (j : Fin (n + 1)) (w : Mom (n + 1)) (p : ℝ) : velZ ε (flipW j w) p = velZ ε w p := by
  rcases hε with rfl | rfl
  · rw [kinetic_NR.velZ_eq, kinetic_NR.velZ_eq]
  · rw [kinetic_Rel.velZ_eq, kinetic_Rel.velZ_eq]
    simp only [lorentz, OptStart.norm_flipW]

/-- **The velocities satisfy all assumptions,** with the constant 4. -/
theorem velocity_facts {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) : ∃ vp, Vel 4 (velW ε 0) (velZ ε) ∧ VelD 4 (velW ε 0) (velZ ε) vp ∧
    VelS (velW ε 0) (velZ ε) ∧ VelT 4 ε ∧ ∀ i : Fin n, Continuous (Function.uncurry (velW ε i.succ)) := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  obtain ⟨t1, t2⟩ := tame_vel hε
  have hh : ∀ w p, |h w p| ≤ 1 := fun w p => by rw [abs_of_nonneg (hK.h_nonneg w p)]; exact hK.h_le_one w p
  have hwle : ∀ i w p, |velW ε i w p| ≤ ‖w‖ := fun i w p => by
    rw [hK.velW_eq, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh w p)).trans (abs_coord_le i w)
  have hzle : ∀ w p, |velZ ε w p| ≤ |p| := fun w p => by
    rw [hK.velZ_eq, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh w p)
  have hdv : ∀ w p, HasDerivAt (velW ε 0 w) (w 0 * (p * k w p)) p := fun w p => by
    have h1 : velW ε 0 w = fun p => w 0 * h w p := funext fun p => hK.velW_eq 0 w p
    rw [h1]
    exact (hK.deriv_h_p w p).const_mul _
  refine ⟨fun w p => w 0 * (p * k w p), ⟨by norm_num, t1 0, t2, fun w p => (hwle 0 w p).trans (by linarith [norm_nonneg w]), fun w p => (hzle w p).trans (by linarith [abs_nonneg p])⟩,
    ⟨hdv, fun w p => ?_, fun w p => ?_, ?_⟩, ⟨fun w p => ?_, fun w p => velZ_flip hε 0 w p, fun i w p => ?_, fun i w p => velZ_flip hε i.succ w p⟩,
    ⟨fun i => ⟨t1 i.succ, fun w p => (hwle i.succ w p).trans (by linarith [norm_nonneg w, abs_nonneg p])⟩, fun i w p => ?_⟩, fun i => (t1 i.succ).continuous⟩
  · have h1 : (fun w' => velZ ε w' p) = fun w' => p * h w' p := funext fun w' => hK.velZ_eq w' p
    rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => h (w + t • EuclideanSpace.single 0 (1 : ℝ)) p) (w 0 * k w p) 0 := hK.deriv_h_w 0 w p
    exact (h2.const_mul p).congr_deriv (by ring)
  · have h1 := (hdv w p).le_of_lip' (C := 4) (by norm_num) (Eventually.of_forall fun p' => by
      have := (t1 0).lip w p' w p
      rw [sub_self, norm_zero, zero_add] at this
      exact this)
    exact h1
  · have h0 : Continuous fun q : Mom (n + 1) × ℝ => q.1 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_fst
    exact h0.mul (continuous_snd.mul hK.cont_k)
  · rw [velW_flip hε]; simp
  · rw [velW_flip hε]; simp [(Fin.succ_ne_zero i).symm]
  · rw [velW_flip hε]; simp

end WeibelThreshold.OptExist
