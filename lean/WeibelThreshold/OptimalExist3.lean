-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist3.lean - the characteristic equations at fixed canonical momentum, for given fields
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist2
public import WeibelThreshold.OptimalStart

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

/-- The values of the fields: `A`, `∂ₜA + ∂ₓA`, `∂ₜA - ∂ₓA`, `E_x`. -/
abbrev FV := Fin 4 → ℝ

/-- Phase space at fixed canonical momentum: position and momentum. -/
abbrev PS (n : ℕ) := ℝ × Mom (n + 1)

variable {n : ℕ}

theorem abs_apply_le (f : FV) (i : Fin 4) : |f i| ≤ ‖f‖ := norm_le_pi_norm f i

/-- A function of `(w, p)` with bounded derivatives of first and second order. -/
structure Tame (C : ℝ) (φ : Mom (n + 1) → ℝ → ℝ) : Prop where
  lip : ∀ w p w' p', |φ w p - φ w' p'| ≤ C * (‖w - w'‖ + |p - p'|)
  quad : ∀ w p, ∃ D : Mom (n + 1) × ℝ →L[ℝ] ℝ, (∀ ω π, |D (ω, π)| ≤ C * (‖ω‖ + |π|)) ∧
    ∀ ω π, |φ (w + ω) (p + π) - φ w p - D (ω, π)| ≤ C * (‖ω‖ + |π|) ^ 2

/-- What the construction uses about the velocities `v` along `x` and `vz` along `z`. -/
structure Vel (C : ℝ) (v vz : Mom (n + 1) → ℝ → ℝ) : Prop where
  one_le : 1 ≤ C
  tame_v : Tame C v
  tame_vz : Tame C vz
  v_le : ∀ w p, |v w p| ≤ C * (1 + ‖w‖)
  vz_le : ∀ w p, |vz w p| ≤ C * (1 + |p|)

theorem Tame.continuous {C : ℝ} {φ : Mom (n + 1) → ℝ → ℝ} (h : Tame C φ) : Continuous (Function.uncurry φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, p⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun q => norm_nonneg _) (fun q => h.lip q.1 q.2 w p) ?_)
  have : Continuous fun q : Mom (n + 1) × ℝ => C * (‖q.1 - w‖ + |q.2 - p|) := by fun_prop
  simpa using this.tendsto (w, p)

/-- The force along `w 0`. -/
noncomputable def gam (vz : Mom (n + 1) → ℝ → ℝ) (P : ℝ) (f : FV) (w : Mom (n + 1)) : ℝ := vz w (P - f 0) * ((f 1 - f 2) / 2) - f 3

/-- The unit vector along `w 0`. -/
noncomputable def e0 (n : ℕ) : Mom (n + 1) := EuclideanSpace.single 0 1

theorem norm_e0 : ‖e0 n‖ = 1 := by simp [e0]

/-- The right side of the characteristic equations, for given values of the fields. -/
noncomputable def rhs (v vz : Mom (n + 1) → ℝ → ℝ) (P : ℝ) (f : FV) (w : Mom (n + 1)) : PS n := (v w (P - f 0), gam vz P f w • e0 n)

/-- The vector field of the characteristic equations. -/
noncomputable def pField (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (P : ℝ) (s : ℝ) (z : PS n) : PS n := rhs v vz P (F s z.1) z.2

/-- Admissible fields: continuous, bounded by `κ`, and with the Lipschitz constant `κ` in space. -/
structure Adm (κ : ℝ) (F : ℝ → ℝ → FV) : Prop where
  cont : Continuous (Function.uncurry F)
  le : ∀ t x, ‖F t x‖ ≤ κ
  lip : ∀ t x y, ‖F t x - F t y‖ ≤ κ * |x - y|

section
variable {C : ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} (hv : Vel C v vz)
include hv

theorem Vel.vz_le' {P : ℝ} {f : FV} (hf : ‖f‖ ≤ 1) (w : Mom (n + 1)) : |vz w (P - f 0)| ≤ C * (2 + |P|) := by
  have hC := hv.one_le
  have h1 := abs_apply_le f 0
  have h2 := abs_sub P (f 0)
  exact (hv.vz_le _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

theorem Vel.gam_le {P κ : ℝ} {f : FV} (hκ : κ ≤ 1) (hf : ‖f‖ ≤ κ) (w : Mom (n + 1)) : |gam vz P f w| ≤ 2 * C * (2 + |P|) * κ := by
  have hC := hv.one_le
  have h0 : 0 ≤ κ := (norm_nonneg _).trans hf
  have h1 := hv.vz_le' (P := P) (hf.trans hκ) w
  have h2 : |(f 1 - f 2) / 2| ≤ κ := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (f 1) (f 2), abs_apply_le f 1, abs_apply_le f 2]
  have h3 := (abs_apply_le f 3).trans hf
  calc _ ≤ |vz w (P - f 0) * ((f 1 - f 2) / 2)| + |f 3| := abs_sub _ _
    _ ≤ C * (2 + |P|) * κ + κ := by rw [abs_mul]; gcongr
    _ ≤ _ := by nlinarith [mul_nonneg h0 (abs_nonneg P), mul_le_mul_of_nonneg_right hC (mul_nonneg h0 (by positivity : 0 ≤ 2 + |P|))]

theorem Vel.gam_sub_le {P : ℝ} {f f' : FV} (hf : ‖f‖ ≤ 1) (hf' : ‖f'‖ ≤ 1) (w w' : Mom (n + 1)) :
    |gam vz P f w - gam vz P f' w'| ≤ C * ‖w - w'‖ + 4 * C * (2 + |P|) * ‖f - f'‖ := by
  have hC := hv.one_le
  have hd : ∀ i, |f i - f' i| ≤ ‖f - f'‖ := fun i => abs_apply_le (f - f') i
  have h1 := hv.vz_le' (P := P) hf' w'
  have h2 := hv.tame_vz.lip w (P - f 0) w' (P - f' 0)
  rw [show P - f 0 - (P - f' 0) = -(f 0 - f' 0) by ring, abs_neg] at h2
  have h3 : |(f 1 - f 2) / 2| ≤ 1 := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (f 1) (f 2), abs_apply_le f 1, abs_apply_le f 2]
  have h4 : |(f 1 - f 2) / 2 - (f' 1 - f' 2) / 2| ≤ ‖f - f'‖ := by
    rw [show (f 1 - f 2) / 2 - (f' 1 - f' 2) / 2 = ((f 1 - f' 1) - (f 2 - f' 2)) / 2 by ring, abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (f 1 - f' 1) (f 2 - f' 2), hd 1, hd 2]
  have hp := norm_nonneg (f - f')
  have hw := norm_nonneg (w - w')
  have hP := abs_nonneg P
  calc |gam vz P f w - gam vz P f' w'| = |(vz w (P - f 0) - vz w' (P - f' 0)) * ((f 1 - f 2) / 2)
        + vz w' (P - f' 0) * ((f 1 - f 2) / 2 - (f' 1 - f' 2) / 2) - (f 3 - f' 3)| := by unfold gam; congr 1; ring
    _ ≤ |vz w (P - f 0) - vz w' (P - f' 0)| * |(f 1 - f 2) / 2| + |vz w' (P - f' 0)| * |(f 1 - f 2) / 2 - (f' 1 - f' 2) / 2| + |f 3 - f' 3| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ C * (‖w - w'‖ + ‖f - f'‖) * 1 + C * (2 + |P|) * ‖f - f'‖ + ‖f - f'‖ := by
        gcongr
        · exact h2.trans (by gcongr; exact hd 0)
        · exact hd 3
    _ ≤ _ := by nlinarith [mul_nonneg hp hP, mul_le_mul_of_nonneg_right hC hp, mul_nonneg (mul_nonneg hp hP) (zero_le_one.trans hC)]

/-- The right side depends on the fields and on the momentum in a Lipschitz way. -/
theorem Vel.rhs_sub_le {P : ℝ} {f f' : FV} (hf : ‖f‖ ≤ 1) (hf' : ‖f'‖ ≤ 1) (w w' : Mom (n + 1)) :
    ‖rhs v vz P f w - rhs v vz P f' w'‖ ≤ C * ‖w - w'‖ + 4 * C * (2 + |P|) * ‖f - f'‖ := by
  have hC := hv.one_le
  have hp := norm_nonneg (f - f')
  have hP := abs_nonneg P
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h2 := hv.tame_v.lip w (P - f 0) w' (P - f' 0)
    rw [show P - f 0 - (P - f' 0) = -(f 0 - f' 0) by ring, abs_neg] at h2
    have h3 : |f 0 - f' 0| ≤ ‖f - f'‖ := abs_apply_le (f - f') 0
    change |v w (P - f 0) - v w' (P - f' 0)| ≤ _
    refine h2.trans ?_
    calc C * (‖w - w'‖ + |f 0 - f' 0|) ≤ C * ‖w - w'‖ + C * ‖f - f'‖ := by rw [mul_add]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hp hP, mul_nonneg (mul_nonneg hp hP) (zero_le_one.trans hC), mul_nonneg hp (zero_le_one.trans hC)]
  · change ‖gam vz P f w • e0 n - gam vz P f' w' • e0 n‖ ≤ _
    rw [← sub_smul, norm_smul, norm_e0, mul_one]
    exact hv.gam_sub_le hf hf' w w'

theorem Vel.rhs_sub_P_le {P P' : ℝ} {f : FV} (hf : ‖f‖ ≤ 1) (w : Mom (n + 1)) : ‖rhs v vz P f w - rhs v vz P' f w‖ ≤ C * |P - P'| := by
  have hC := hv.one_le
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h2 := hv.tame_v.lip w (P - f 0) w (P' - f 0)
    change |v w (P - f 0) - v w (P' - f 0)| ≤ _
    simpa using h2
  · change ‖gam vz P f w • e0 n - gam vz P' f w • e0 n‖ ≤ _
    rw [← sub_smul, norm_smul, norm_e0, mul_one]
    have h2 := hv.tame_vz.lip w (P - f 0) w (P' - f 0)
    have h3 : |(f 1 - f 2) / 2| ≤ 1 := by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      linarith [abs_sub (f 1) (f 2), abs_apply_le f 1, abs_apply_le f 2]
    calc |gam vz P f w - gam vz P' f w| = |vz w (P - f 0) - vz w (P' - f 0)| * |(f 1 - f 2) / 2| := by rw [← abs_mul]; unfold gam; congr 1; ring
      _ ≤ C * |P - P'| * 1 := by
          gcongr
          simpa using h2
      _ = _ := mul_one _

/-- The Lipschitz constant of the characteristic equations. -/
noncomputable def lipK (C κ P : ℝ) : ℝ := C + 4 * C * (2 + |P|) * κ

theorem Vel.lipK_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (P : ℝ) : 0 ≤ lipK C κ P := by
  have hC := zero_le_one.trans hv.one_le
  unfold lipK
  positivity

theorem Vel.continuous_rhs : Continuous fun q : ℝ × FV × Mom (n + 1) => rhs v vz q.1 q.2.1 q.2.2 := by
  have h1 : Continuous fun q : ℝ × FV × Mom (n + 1) => v q.2.2 (q.1 - q.2.1 0) := hv.tame_v.continuous.comp (by fun_prop : Continuous fun q : ℝ × FV × Mom (n + 1) => (q.2.2, q.1 - q.2.1 0))
  have h2 : Continuous fun q : ℝ × FV × Mom (n + 1) => vz q.2.2 (q.1 - q.2.1 0) := hv.tame_vz.continuous.comp (by fun_prop : Continuous fun q : ℝ × FV × Mom (n + 1) => (q.2.2, q.1 - q.2.1 0))
  unfold rhs gam
  exact h1.prodMk (((h2.mul (by fun_prop)).sub (by fun_prop)).smul continuous_const)

/-- The vector field of the characteristic equations is good. -/
theorem Vel.goodField {κ : ℝ} (hκ1 : κ ≤ 1) {F : ℝ → ℝ → FV} (hF : Adm κ F) (P : ℝ) :
    GoodField (pField v vz F P) (lipK C κ P).toNNReal (C * (1 + ‖(0 : Mom (n + 1))‖) + 2 * C * (2 + |P|) * κ) where
  cont := hv.continuous_rhs.comp (continuous_const.prodMk ((hF.cont.comp (by fun_prop : Continuous fun q : ℝ × PS n => (q.1, q.2.1))).prodMk (by fun_prop)) :
    Continuous fun q : ℝ × PS n => (P, F q.1 q.2.1, q.2.2))
  lip s := by
    have hκ : 0 ≤ κ := (norm_nonneg _).trans (hF.le 0 0)
    have hC := zero_le_one.trans hv.one_le
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.coe_toNNReal _ (hv.lipK_nonneg hκ P), dist_eq_norm, dist_eq_norm]
    refine (hv.rhs_sub_le ((hF.le _ _).trans hκ1) ((hF.le _ _).trans hκ1) z.2 z'.2).trans ?_
    have h1 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
    have h2 : |z.1 - z'.1| ≤ ‖z - z'‖ := norm_fst_le (z - z')
    calc _ ≤ C * ‖z - z'‖ + 4 * C * (2 + |P|) * (κ * ‖z - z'‖) := by
          gcongr
          exact (hF.lip _ _ _).trans (by gcongr)
      _ = _ := by unfold lipK; ring
  bdd s := by
    have hκ : 0 ≤ κ := (norm_nonneg _).trans (hF.le 0 0)
    have hC := zero_le_one.trans hv.one_le
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have h1 := hv.v_le (0 : Mom (n + 1)) (P - F s 0 0)
      have h2 : 0 ≤ 2 * C * (2 + |P|) * κ := by positivity
      change |v 0 (P - F s 0 0)| ≤ _
      linarith
    · change ‖gam vz P (F s 0) 0 • e0 n‖ ≤ _
      rw [norm_smul, norm_e0, mul_one]
      have h1 := hv.gam_le (P := P) hκ1 (hF.le s 0) 0
      have h2 : 0 ≤ C * (1 + ‖(0 : Mom (n + 1))‖) := by positivity
      rw [Real.norm_eq_abs]
      linarith

/-- Fields with a quadratic remainder in space give a quadratic remainder of the characteristic equations. -/
theorem Vel.quad_rhs {κ q P : ℝ} (hκ1 : κ ≤ 1) (hq : 0 ≤ q) {F : ℝ → FV} (hF : ∀ x, ‖F x‖ ≤ κ) (hL : ∀ x y, ‖F x - F y‖ ≤ κ * |x - y|) {x : ℝ} {m : FV}
    (hm : ∀ h, ‖F (x + h) - F x - h • m‖ ≤ q * h ^ 2) (w : Mom (n + 1)) : ∃ D : PS n →L[ℝ] PS n, ∀ ζ,
    ‖rhs v vz P (F (x + ζ.1)) (w + ζ.2) - rhs v vz P (F x) w - D ζ‖ ≤ 12 * C * (2 + |P|) * (1 + q) * ‖ζ‖ ^ 2 := by
  have hC := hv.one_le
  have hC0 := zero_le_one.trans hC
  have hP := abs_nonneg P
  -- the shift of the kinetic momentum
  let π : PS n → ℝ := fun ζ => -(F (x + ζ.1) 0 - F x 0)
  let l : PS n →L[ℝ] Mom (n + 1) × ℝ := (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))).prod (-(m 0) • ContinuousLinearMap.fst ℝ ℝ (Mom (n + 1)))
  have hl : ∀ ζ, l ζ = (ζ.2, -(m 0) * ζ.1) := fun ζ => by simp [l]
  have hn1 : ∀ ζ : PS n, |ζ.1| ≤ ‖ζ‖ := fun ζ => norm_fst_le ζ
  have hn2 : ∀ ζ : PS n, ‖ζ.2‖ ≤ ‖ζ‖ := fun ζ => norm_snd_le ζ
  have hsq : ∀ ζ : PS n, ζ.1 ^ 2 ≤ ‖ζ‖ ^ 2 := fun ζ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hn1 ζ) 2
  have hD : ∀ (ζ : PS n) i, |F (x + ζ.1) i - F x i| ≤ ‖ζ‖ := fun ζ i => by
    have h1 := hL (x + ζ.1) x
    rw [add_sub_cancel_left] at h1
    refine (abs_apply_le (F (x + ζ.1) - F x) i).trans (h1.trans ?_)
    have h2 : 0 ≤ κ := (norm_nonneg _).trans (hF 0)
    calc κ * |ζ.1| ≤ 1 * ‖ζ‖ := by gcongr; exact hn1 ζ
      _ = _ := one_mul _
  have hR : ∀ (ζ : PS n) i, |F (x + ζ.1) i - F x i - ζ.1 * m i| ≤ q * ‖ζ‖ ^ 2 := fun ζ i =>
    (abs_apply_le (F (x + ζ.1) - F x - ζ.1 • m) i).trans ((hm ζ.1).trans (mul_le_mul_of_nonneg_left (hsq ζ) hq))
  have hcomp : ∀ φ : Mom (n + 1) → ℝ → ℝ, Tame C φ → ∃ D : PS n →L[ℝ] ℝ, ∀ ζ : PS n,
      |φ (w + ζ.2) (P - F (x + ζ.1) 0) - φ w (P - F x 0) - D ζ| ≤ C * (4 + q) * ‖ζ‖ ^ 2 := fun φ hφ => by
    obtain ⟨D, hD1, hD2⟩ := hφ.quad w (P - F x 0)
    refine ⟨D.comp l, fun ζ => ?_⟩
    have h1 := hD2 ζ.2 (π ζ)
    rw [show P - F x 0 + π ζ = P - F (x + ζ.1) 0 by simp only [π]; ring] at h1
    have h2 : |π ζ| ≤ ‖ζ‖ := by simp only [π]; rw [abs_neg]; exact hD ζ 0
    have h3 : D (ζ.2, π ζ) - D (l ζ) = D (0, -(F (x + ζ.1) 0 - F x 0 - ζ.1 * m 0)) := by
      rw [← map_sub, hl]
      congr 1
      ext
      · simp
      · simp only [π, Prod.snd_sub]; ring
    have h4 := hD1 0 (-(F (x + ζ.1) 0 - F x 0 - ζ.1 * m 0))
    rw [norm_zero, zero_add, abs_neg, ← h3] at h4
    have h5 := hR ζ 0
    calc _ = |(φ (w + ζ.2) (P - F (x + ζ.1) 0) - φ w (P - F x 0) - D (ζ.2, π ζ)) + (D (ζ.2, π ζ) - D (l ζ))| := by
          congr 1; rw [ContinuousLinearMap.comp_apply]; ring
      _ ≤ C * (‖ζ.2‖ + |π ζ|) ^ 2 + C * (q * ‖ζ‖ ^ 2) := (abs_add_le _ _).trans (add_le_add h1 (h4.trans (by gcongr)))
      _ ≤ C * (‖ζ‖ + ‖ζ‖) ^ 2 + C * (q * ‖ζ‖ ^ 2) := by gcongr; exact hn2 ζ
      _ = _ := by ring
  obtain ⟨D1, hD1⟩ := hcomp v hv.tame_v
  obtain ⟨D2, hD2⟩ := hcomp vz hv.tame_vz
  set a : ℝ := (F x 1 - F x 2) / 2 with ha
  set b : ℝ := vz w (P - F x 0) with hb
  have ha1 : |a| ≤ 1 := by
    rw [ha, abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (F x 1) (F x 2), abs_apply_le (F x) 1, abs_apply_le (F x) 2, hF x]
  have hb1 : |b| ≤ C * (2 + |P|) := hv.vz_le' ((hF x).trans hκ1) w
  let D3 : PS n →L[ℝ] ℝ := a • D2 + (b * ((m 1 - m 2) / 2) - m 3) • ContinuousLinearMap.fst ℝ ℝ (Mom (n + 1))
  refine ⟨D1.prod (D3.smulRight (e0 n)), fun ζ => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · change |v (w + ζ.2) (P - F (x + ζ.1) 0) - v w (P - F x 0) - D1 ζ| ≤ _
    refine (hD1 ζ).trans ?_
    gcongr ?_ * _
    nlinarith [mul_nonneg hC0 hq, mul_nonneg hC0 hP, mul_nonneg (mul_nonneg hC0 hP) hq]
  · change ‖gam vz P (F (x + ζ.1)) (w + ζ.2) • e0 n - gam vz P (F x) w • e0 n - D3 ζ • e0 n‖ ≤ _
    rw [← sub_smul, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    set a' : ℝ := (F (x + ζ.1) 1 - F (x + ζ.1) 2) / 2 with ha'
    set b' : ℝ := vz (w + ζ.2) (P - F (x + ζ.1) 0) with hb'
    have h1 : gam vz P (F (x + ζ.1)) (w + ζ.2) - gam vz P (F x) w - D3 ζ
        = a * (b' - b - D2 ζ) + (b' - b) * (a' - a) + b * (a' - a - ζ.1 * ((m 1 - m 2) / 2)) - (F (x + ζ.1) 3 - F x 3 - ζ.1 * m 3) := by
      simp only [gam, D3, ← ha, ← hb, ← ha', ← hb', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
      ring
    have h2 : |a' - a| ≤ ‖ζ‖ := by
      rw [ha, ha', show (F (x + ζ.1) 1 - F (x + ζ.1) 2) / 2 - (F x 1 - F x 2) / 2 = ((F (x + ζ.1) 1 - F x 1) - (F (x + ζ.1) 2 - F x 2)) / 2 by ring, abs_div, abs_two,
        div_le_iff₀ two_pos]
      linarith [abs_sub (F (x + ζ.1) 1 - F x 1) (F (x + ζ.1) 2 - F x 2), hD ζ 1, hD ζ 2]
    have h3 : |a' - a - ζ.1 * ((m 1 - m 2) / 2)| ≤ q * ‖ζ‖ ^ 2 := by
      rw [ha, ha', show (F (x + ζ.1) 1 - F (x + ζ.1) 2) / 2 - (F x 1 - F x 2) / 2 - ζ.1 * ((m 1 - m 2) / 2)
        = ((F (x + ζ.1) 1 - F x 1 - ζ.1 * m 1) - (F (x + ζ.1) 2 - F x 2 - ζ.1 * m 2)) / 2 by ring, abs_div, abs_two, div_le_iff₀ two_pos]
      linarith [abs_sub (F (x + ζ.1) 1 - F x 1 - ζ.1 * m 1) (F (x + ζ.1) 2 - F x 2 - ζ.1 * m 2), hR ζ 1, hR ζ 2]
    have h4 : |b' - b| ≤ C * (‖ζ‖ + ‖ζ‖) := by
      have h5 := hv.tame_vz.lip (w + ζ.2) (P - F (x + ζ.1) 0) w (P - F x 0)
      rw [add_sub_cancel_left, show P - F (x + ζ.1) 0 - (P - F x 0) = -(F (x + ζ.1) 0 - F x 0) by ring, abs_neg] at h5
      exact h5.trans (by gcongr; exacts [hn2 ζ, hD ζ 0])
    rw [h1]
    calc _ ≤ |a| * |b' - b - D2 ζ| + |b' - b| * |a' - a| + |b| * |a' - a - ζ.1 * ((m 1 - m 2) / 2)| + |F (x + ζ.1) 3 - F x 3 - ζ.1 * m 3| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ 1 * (C * (4 + q) * ‖ζ‖ ^ 2) + C * (‖ζ‖ + ‖ζ‖) * ‖ζ‖ + C * (2 + |P|) * (q * ‖ζ‖ ^ 2) + q * ‖ζ‖ ^ 2 := by
          gcongr
          exacts [hD2 ζ, hR ζ 3]
      _ = (C * (4 + q) + 2 * C + C * (2 + |P|) * q + q) * ‖ζ‖ ^ 2 := by ring
      _ ≤ _ := by
          gcongr ?_ * _
          nlinarith [mul_nonneg hC0 hq, mul_nonneg hC0 hP, mul_nonneg (mul_nonneg hC0 hP) hq, mul_le_mul_of_nonneg_right hC hq]

end

end WeibelThreshold.OptExist
