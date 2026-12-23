-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearSmooth.lean - derivatives of the amplitudes of the density perturbation with respect to the velocities
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearSystem

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptLinear

variable {b k : ℝ} {ad e : ℝ → ℝ}

/-- `r ↦ r φ(r)`. -/
def timesId (φ : ℝ → ℝ) (r : ℝ) : ℝ := r * φ r

theorem continuous_timesId {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (timesId φ) := by unfold timesId; fun_prop

/-- Derivative of `pastCos φ s` with respect to the frequency. -/
noncomputable def pastCosD (φ : ℝ → ℝ) (s v : ℝ) : ℝ := -(s * pastSin φ s v - pastSin (timesId φ) s v)

/-- Derivative of `pastSin φ s` with respect to the frequency. -/
noncomputable def pastSinD (φ : ℝ → ℝ) (s v : ℝ) : ℝ := s * pastCos φ s v - pastCos (timesId φ) s v

/-- Derivative of the amplitude `C` if the velocities `x, y` change at the rates `x', y'`. -/
noncomputable def ampCosD (b k : ℝ) (ad e : ℝ → ℝ) (s x y x' y' : ℝ) : ℝ :=
  (b * x' * pastSin e s (k * x) + b * x * (pastSinD e s (k * x) * (k * x'))) - (b * y' * pastCos ad s (k * x) + b * y * (pastCosD ad s (k * x) * (k * x')))

/-- Derivative of the amplitude `D`. -/
noncomputable def ampSinD (b k : ℝ) (ad e : ℝ → ℝ) (s x y x' y' : ℝ) : ℝ :=
  -(b * x' * pastCos e s (k * x) + b * x * (pastCosD e s (k * x) * (k * x'))) - (b * y' * pastSin ad s (k * x) + b * y * (pastSinD ad s (k * x) * (k * x')))

theorem hasDerivAt_pastCos_comp {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) {X : ℝ → ℝ} {X' t : ℝ} (hX : HasDerivAt X X' t) (k : ℝ) :
    HasDerivAt (fun t => pastCos φ s (k * X t)) (pastCosD φ s (k * X t) * (k * X')) t :=
  HasDerivAt.comp t (h₂ := pastCos φ s) (h := fun t => k * X t) (hasDerivAt_pastCos_freq hφ s (k * X t)) (hX.const_mul k)

theorem hasDerivAt_pastSin_comp {φ : ℝ → ℝ} (hφ : Continuous φ) (s : ℝ) {X : ℝ → ℝ} {X' t : ℝ} (hX : HasDerivAt X X' t) (k : ℝ) :
    HasDerivAt (fun t => pastSin φ s (k * X t)) (pastSinD φ s (k * X t) * (k * X')) t :=
  HasDerivAt.comp t (h₂ := pastSin φ s) (h := fun t => k * X t) (hasDerivAt_pastSin_freq hφ s (k * X t)) (hX.const_mul k)

theorem hasDerivAt_ampCos_comp (had : Continuous ad) (he : Continuous e) (s : ℝ) {X Z : ℝ → ℝ} {X' Z' t : ℝ} (hX : HasDerivAt X X' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun t => ampCos b k ad e s (X t) (Z t)) (ampCosD b k ad e s (X t) (Z t) X' Z') t :=
  ((hX.const_mul b).mul (hasDerivAt_pastSin_comp he s hX k)).sub ((hZ.const_mul b).mul (hasDerivAt_pastCos_comp had s hX k))

theorem hasDerivAt_ampSin_comp (had : Continuous ad) (he : Continuous e) (s : ℝ) {X Z : ℝ → ℝ} {X' Z' t : ℝ} (hX : HasDerivAt X X' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun t => ampSin b k ad e s (X t) (Z t)) (ampSinD b k ad e s (X t) (Z t) X' Z') t :=
  ((hX.const_mul b).mul (hasDerivAt_pastCos_comp he s hX k)).neg.sub ((hZ.const_mul b).mul (hasDerivAt_pastSin_comp had s hX k))

section Continuity

variable {T : Type*} [TopologicalSpace T] {s x y x' y' : T → ℝ}

theorem continuous_pastCosD {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : Continuous s) (hx : Continuous x) : Continuous fun z => pastCosD φ (s z) (x z) :=
  ((hs.mul (continuous_pastSin_comp hφ hs hx)).sub (continuous_pastSin_comp (continuous_timesId hφ) hs hx)).neg

theorem continuous_pastSinD {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : Continuous s) (hx : Continuous x) : Continuous fun z => pastSinD φ (s z) (x z) :=
  (hs.mul (continuous_pastCos_comp hφ hs hx)).sub (continuous_pastCos_comp (continuous_timesId hφ) hs hx)

theorem continuous_ampCosD (had : Continuous ad) (he : Continuous e) (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) (hx' : Continuous x') (hy' : Continuous y') :
    Continuous fun z => ampCosD b k ad e (s z) (x z) (y z) (x' z) (y' z) := by
  have hkx : Continuous fun z => k * x z := continuous_const.mul hx
  have hkx' : Continuous fun z => k * x' z := continuous_const.mul hx'
  exact (((continuous_const.mul hx').mul (continuous_pastSin_comp he hs hkx)).add ((continuous_const.mul hx).mul ((continuous_pastSinD he hs hkx).mul hkx'))).sub
    (((continuous_const.mul hy').mul (continuous_pastCos_comp had hs hkx)).add ((continuous_const.mul hy).mul ((continuous_pastCosD had hs hkx).mul hkx')))

theorem continuous_ampSinD (had : Continuous ad) (he : Continuous e) (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) (hx' : Continuous x') (hy' : Continuous y') :
    Continuous fun z => ampSinD b k ad e (s z) (x z) (y z) (x' z) (y' z) := by
  have hkx : Continuous fun z => k * x z := continuous_const.mul hx
  have hkx' : Continuous fun z => k * x' z := continuous_const.mul hx'
  exact (((continuous_const.mul hx').mul (continuous_pastCos_comp he hs hkx)).add ((continuous_const.mul hx).mul ((continuous_pastCosD he hs hkx).mul hkx'))).neg.sub
    (((continuous_const.mul hy').mul (continuous_pastSin_comp had hs hkx)).add ((continuous_const.mul hy).mul ((continuous_pastSinD had hs hkx).mul hkx')))

end Continuity

/-- At fixed time the amplitudes are smooth functions of the velocities. -/
theorem contDiff_ampCos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (had : Continuous ad) (he : Continuous e) (s : ℝ) {x y : E → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun z => ampCos b k ad e s (x z) (y z) :=
  ((contDiff_const.mul hx).mul (ContDiff.comp (g := pastSin e s) (contDiff_pastSin he s) (contDiff_const.mul hx))).sub
    ((contDiff_const.mul hy).mul (ContDiff.comp (g := pastCos ad s) (contDiff_pastCos had s) (contDiff_const.mul hx)))

theorem contDiff_ampSin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (had : Continuous ad) (he : Continuous e) (s : ℝ) {x y : E → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun z => ampSin b k ad e s (x z) (y z) :=
  ((contDiff_const.mul hx).mul (ContDiff.comp (g := pastCos e s) (contDiff_pastCos he s) (contDiff_const.mul hx))).neg.sub
    ((contDiff_const.mul hy).mul (ContDiff.comp (g := pastSin ad s) (contDiff_pastSin had s) (contDiff_const.mul hx)))

theorem abs_block_le {b k x x' x'' p q M : ℝ} (hx' : |x'| ≤ 2) (hx'' : |x''| ≤ 2) (hp : |p| ≤ M) (hq : |q| ≤ M) :
    |b * x' * p + b * x * (q * (k * x''))| ≤ 2 * |b| * M + 2 * |b| * |k| * M * |x| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hp
  have h1 : |b * x' * p| ≤ |b| * 2 * M := by
    rw [abs_mul, abs_mul]
    gcongr
  have h2 : |b * x * (q * (k * x''))| ≤ |b| * |x| * (M * (|k| * 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    gcongr
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The derivatives grow at most linearly in the velocities, uniformly on `[-T, T]`. -/
theorem exists_ampD_bound (b k : ℝ) (had : Continuous ad) (he : Continuous e) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |s| ≤ T → ∀ x y x' y', |x'| ≤ 2 → |y'| ≤ 2 →
      |ampCosD b k ad e s x y x' y'| ≤ M * (1 + |x| + |y|) ∧ |ampSinD b k ad e s x y x' y'| ≤ M * (1 + |x| + |y|) := by
  obtain ⟨M₁, h1, h1'⟩ := exists_past_bound had T
  obtain ⟨M₂, h2, h2'⟩ := exists_past_bound he T
  obtain ⟨M₃, h3, h3'⟩ := exists_past_bound (continuous_timesId had) T
  obtain ⟨M₄, h4, h4'⟩ := exists_past_bound (continuous_timesId he) T
  set J := M₁ + M₂ + M₃ + M₄
  have hJ : 0 ≤ J := by positivity
  have hprod : 0 ≤ |T| * J := by positivity
  set Q := J + |T| * J
  have hQ : 0 ≤ Q := by positivity
  have hb := abs_nonneg b
  have hk := abs_nonneg k
  refine ⟨4 * |b| * Q + 2 * |b| * |k| * Q, by positivity, fun s hs x y x' y' hx' hy' => ?_⟩
  have hsT : |s| ≤ |T| := hs.trans (le_abs_self T)
  have dc : ∀ φ : ℝ → ℝ, ∀ {A B : ℝ}, 0 ≤ A → A + B ≤ J → (∀ v, |pastCos φ s v| ≤ A ∧ |pastSin φ s v| ≤ A) → (∀ v, |pastCos (timesId φ) s v| ≤ B ∧ |pastSin (timesId φ) s v| ≤ B) →
      0 ≤ B → ∀ v, |pastCos φ s v| ≤ Q ∧ |pastSin φ s v| ≤ Q ∧ |pastCosD φ s v| ≤ Q ∧ |pastSinD φ s v| ≤ Q := by
    intro φ A B hA hAB h5 h6 hB v
    have h7 : |T| * A ≤ |T| * J := by
      gcongr
      linarith
    have h8 : |s * pastSin φ s v| ≤ |T| * A := by
      rw [abs_mul]
      exact mul_le_mul hsT (h5 v).2 (abs_nonneg _) (abs_nonneg _)
    have h9 : |s * pastCos φ s v| ≤ |T| * A := by
      rw [abs_mul]
      exact mul_le_mul hsT (h5 v).1 (abs_nonneg _) (abs_nonneg _)
    refine ⟨by linarith [(h5 v).1], by linarith [(h5 v).2], ?_, ?_⟩
    · unfold pastCosD
      rw [abs_neg]
      exact (abs_sub _ _).trans (by linarith [(h6 v).2])
    · exact (abs_sub _ _).trans (by linarith [(h6 v).1])
  obtain ⟨a1, a2, a3, a4⟩ := dc ad h1 (by linarith) (h1' s hs).2 (h3' s hs).2 h3 (k * x)
  obtain ⟨e1, e2, e3, e4⟩ := dc e h2 (by linarith) (h2' s hs).2 (h4' s hs).2 h4 (k * x)
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hfin : (2 * |b| * Q + 2 * |b| * |k| * Q * |x|) + (2 * |b| * Q + 2 * |b| * |k| * Q * |y|) ≤ (4 * |b| * Q + 2 * |b| * |k| * Q) * (1 + |x| + |y|) := by
    have h5 : 0 ≤ |b| * Q * (|x| + |y|) := by positivity
    have h6 : 0 ≤ |b| * |k| * Q := by positivity
    nlinarith
  constructor
  · exact ((abs_sub _ _).trans (add_le_add (abs_block_le hx' hx' e2 e4) (abs_block_le hy' hx' a1 a3))).trans hfin
  · refine ((abs_sub _ _).trans ?_).trans hfin
    rw [abs_neg]
    exact add_le_add (abs_block_le hx' hx' e1 e3) (abs_block_le hy' hx' a2 a4)

end WeibelThreshold.OptLinear
