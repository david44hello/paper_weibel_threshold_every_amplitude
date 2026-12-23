-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
SharpTorusAux2.lean - the test density for the sharp torus inequality: entropy
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SharpTorusAux1

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

/-- The test density minus one: `a (cos x + cos y) + a² ((cos 2x + cos 2y)/3 + 2 cos x cos y)`. -/
noncomputable def testR (a : ℝ) (z : Circ × Circ) : ℝ :=
  a * (cosK 1 z.1 + cosK 1 z.2) + a ^ 2 * (1 / 3 * (cosK 2 z.1 + cosK 2 z.2) + 2 * (cosK 1 z.1 * cosK 1 z.2))

/-- The test density. -/
noncomputable def testP (a : ℝ) (z : Circ × Circ) : ℝ := 1 + testR a z

theorem continuous_testR (a : ℝ) : Continuous (testR a) := by
  have h1 := continuous_cosK 1
  have h2 := continuous_cosK 2
  unfold testR
  fun_prop

theorem abs_pow_mul_pow_le {F G : ℝ} (hF : |F| ≤ 2) (hG : |G| ≤ 3) (i j : ℕ) : |F ^ i * G ^ j| ≤ 2 ^ i * 3 ^ j := by
  rw [abs_mul, abs_pow, abs_pow]
  gcongr

theorem abs_add_small {F G a : ℝ} (hF : |F| ≤ 2) (hG : |G| ≤ 3) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) : |a * F + a ^ 2 * G| ≤ 3 * a := by
  calc |a * F + a ^ 2 * G| ≤ |a * F| + |a ^ 2 * G| := abs_add_le _ _
    _ = a * |F| + a ^ 2 * |G| := by rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (sq_nonneg a)]
    _ ≤ a * 2 + a ^ 2 * 3 := by gcongr
    _ ≤ 3 * a := by nlinarith

/-- Pointwise upper bound of `(1+r) log (1+r)` for `r = a F + a² G`, up to `a⁵`. -/
theorem entropy_pointwise {F G a : ℝ} (hF : |F| ≤ 2) (hG : |G| ≤ 3) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) :
    (1 + (a * F + a ^ 2 * G)) * Real.log (1 + (a * F + a ^ 2 * G))
      ≤ (a * F + a ^ 2 * G) + (a ^ 2 * F ^ 2 + 2 * a ^ 3 * (F * G) + a ^ 4 * G ^ 2) / 2 - (a ^ 3 * F ^ 3 + 3 * a ^ 4 * (F ^ 2 * G)) / 6
        + a ^ 4 * F ^ 4 / 12 + 1100 * a ^ 5 := by
  set r := a * F + a ^ 2 * G with hr
  have h1 := abs_add_small hF hG ha0 ha
  have h2 := mul_log_taylor (r := r) (by linarith)
  have h3 : |r| ^ 5 ≤ 243 * a ^ 5 := by
    calc |r| ^ 5 ≤ (3 * a) ^ 5 := by gcongr
      _ = _ := by ring
  have b1 := abs_le.1 (abs_pow_mul_pow_le hF hG 1 2)
  have b2 := abs_le.1 (abs_pow_mul_pow_le hF hG 0 3)
  have b3 := abs_le.1 (abs_pow_mul_pow_le hF hG 3 1)
  have b4 := abs_le.1 (abs_pow_mul_pow_le hF hG 2 2)
  have b5 := abs_le.1 (abs_pow_mul_pow_le hF hG 1 3)
  have b6 := abs_le.1 (abs_pow_mul_pow_le hF hG 0 4)
  norm_num at b1 b2 b3 b4 b5 b6
  have e1 : r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 12
      = (a * F + a ^ 2 * G) + (a ^ 2 * F ^ 2 + 2 * a ^ 3 * (F * G) + a ^ 4 * G ^ 2) / 2 - (a ^ 3 * F ^ 3 + 3 * a ^ 4 * (F ^ 2 * G)) / 6
        + a ^ 4 * F ^ 4 / 12 + a ^ 5 * (-(3 * (F * G ^ 2) + a * G ^ 3) / 6
          + (4 * (F ^ 3 * G) + 6 * a * (F ^ 2 * G ^ 2) + 4 * a ^ 2 * (F * G ^ 3) + a ^ 3 * G ^ 4) / 12) := by
    rw [hr]
    ring
  have a2 : a ^ 2 ≤ 1 := by nlinarith
  have a3 : a ^ 3 ≤ 1 := by nlinarith [mul_nonneg ha0 (sq_nonneg a)]
  have a20 : 0 ≤ a ^ 2 := by positivity
  have a30 : 0 ≤ a ^ 3 := by positivity
  have e2 : -(3 * (F * G ^ 2) + a * G ^ 3) / 6
      + (4 * (F ^ 3 * G) + 6 * a * (F ^ 2 * G ^ 2) + 4 * a ^ 2 * (F * G ^ 3) + a ^ 3 * G ^ 4) / 12 ≤ 100 := by
    nlinarith [mul_le_mul_of_nonneg_left b2.1 ha0, mul_le_mul_of_nonneg_left b4.2 ha0, mul_le_mul_of_nonneg_left b5.2 a20,
      mul_le_mul_of_nonneg_left b6.2 a30]
  have e3 := mul_le_mul_of_nonneg_left e2 (pow_nonneg ha0 5)
  have e4 := pow_nonneg ha0 5
  linarith

theorem test_F_le (z : Circ × Circ) : |cosK 1 z.1 + cosK 1 z.2| ≤ 2 := by
  have h1 := abs_cosK_le 1 z.1
  have h2 := abs_cosK_le 1 z.2
  have := abs_add_le (cosK 1 z.1) (cosK 1 z.2)
  linarith

theorem test_G_le (z : Circ × Circ) : |1 / 3 * (cosK 2 z.1 + cosK 2 z.2) + 2 * (cosK 1 z.1 * cosK 1 z.2)| ≤ 3 := by
  have h1 := abs_le.1 (abs_cosK_le 2 z.1)
  have h2 := abs_le.1 (abs_cosK_le 2 z.2)
  have h3 : |cosK 1 z.1 * cosK 1 z.2| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_cosK_le 1 z.1) (abs_nonneg _) (abs_cosK_le 1 z.2)
  have h4 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_testR_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) (z : Circ × Circ) : |testR a z| ≤ 3 * a :=
  abs_add_small (test_F_le z) (test_G_le z) ha0 ha

theorem integral_testR (a : ℝ) : Integrable (testR a) torM ∧ ∫ z, testR a z ∂torM = 0 := by
  have h := integral_cos_poly ![![-2*a^2/3, a, 2*a^2/3, 0, 0], ![a, 2*a^2, 0, 0, 0], ![2*a^2/3, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  have he : (fun z : Circ × Circ => ∑ i, ∑ j, (![![-2*a^2/3, a, 2*a^2/3, 0, 0], ![a, 2*a^2, 0, 0, 0], ![2*a^2/3, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → ℝ) i j * (cosK 1 z.1 ^ (i : ℕ) * cosK 1 z.2 ^ (j : ℕ))) = testR a := by
    ext z
    simp [Fin.sum_univ_five, testR, cosK_two]
    ring
  rw [he] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp [Fin.sum_univ_five, cosMom]
  ring

theorem testP_isDensity {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) : IsDensity torM (testP a) where
  measurable := (continuous_const.add (continuous_testR a)).measurable
  nonneg := fun z => by
    have := abs_le.1 (abs_testR_le ha0 ha z)
    simp only [testP]
    linarith
  mass := by
    simp only [testP]
    rw [integral_add (integrable_const _) (integral_testR a).1, (integral_testR a).2]
    simp
  finite_entropy := by
    have h : Continuous fun z => testP a z * Real.log (testP a z) :=
      Real.continuous_mul_log.comp (continuous_const.add (continuous_testR a))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Entropy of the test density, up to `a⁵`. -/
theorem entropy_testP_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10) :
    entropy torM (testP a) ≤ a ^ 2 / 2 + 23 / 144 * a ^ 4 + 1100 * a ^ 5 := by
  set c : Fin 5 → Fin 5 → ℝ := ![![2*a^2*(a^2 - 3)/9 + 1100 * a ^ 5, -a*(2*a^2 - 3)/3, -a^2*(2*a^2 - 21)/18, a^3/2, -a^4/36],
    ![-a*(2*a^2 - 3)/3, -a^2*(2*a^2 - 9)/3, 13*a^3/6, 0, 0], ![-a^2*(2*a^2 - 21)/18, 13*a^3/6, 5*a^4/18, 0, 0],
    ![a^3/2, 0, 0, 0, 0], ![-a^4/36, 0, 0, 0, 0]] with hc
  have h := integral_cos_poly c
  have hle : ∀ z : Circ × Circ, testP a z * Real.log (testP a z)
      ≤ ∑ i, ∑ j, c i j * (cosK 1 z.1 ^ (i : ℕ) * cosK 1 z.2 ^ (j : ℕ)) := by
    intro z
    have h1 := entropy_pointwise (test_F_le z) (test_G_le z) ha0 ha
    refine h1.trans (le_of_eq ?_)
    rw [cosK_two, cosK_two]
    simp [Fin.sum_univ_five, hc]
    ring
  refine (integral_mono (testP_isDensity ha0 ha).finite_entropy h.1 hle).trans (le_of_eq ?_)
  rw [h.2]
  simp [Fin.sum_univ_five, cosMom, hc]
  ring

end WeibelThreshold
