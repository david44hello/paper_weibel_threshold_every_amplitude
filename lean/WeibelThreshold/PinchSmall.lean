-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
PinchSmall.lean - states of small amplitude with a negative budget just above the linear threshold, for a mean square momentum between 1 and 3/2
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.PinchLarge

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold.Pinch

/-- `cos x + β cos 2x`, written as a polynomial in `cos x`. -/
noncomputable def wave (β x : ℝ) : ℝ := Real.cos x + β * (2 * Real.cos x ^ 2 - 1)

section Wave

variable {n : WithTop ℕ∞} {β β' G t : ℝ}

theorem contDiff_wave (β : ℝ) : ContDiff ℝ n (wave β) :=
  Real.contDiff_cos.add (contDiff_const.mul ((contDiff_const.mul (Real.contDiff_cos.pow 2)).sub contDiff_const))

theorem periodic_wave (β : ℝ) : Function.Periodic (wave β) (2 * π) := fun x => by simp only [wave, Real.cos_add_two_pi]

@[fun_prop]
theorem continuous_wave (β : ℝ) : Continuous (wave β) := (contDiff_wave (n := 0) β).continuous

theorem abs_wave_le (β x : ℝ) : |wave β x| ≤ 1 + |β| := by
  unfold wave
  refine (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one x) ?_)
  rw [abs_mul, ← Real.cos_two_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem mean_wave (β : ℝ) : mean (2 * π) (wave β) = 0 := by
  have h : wave β = fun x => (-β) + 1 * Real.cos x ^ 1 + (2 * β) * Real.cos x ^ 2 + 0 * Real.cos x ^ 3 + 0 * Real.cos x ^ 4 + 0 * Real.cos x ^ 5
      + 0 * Real.cos x ^ 6 + 0 * Real.cos x ^ 7 + 0 * Real.cos x ^ 8 := by
    funext x
    unfold wave
    ring
  rw [h, mean_cos_poly]
  ring

theorem mean_wave_mul (β β' : ℝ) : mean (2 * π) (fun x => wave β x * wave β' x) = (1 + β * β') / 2 := by
  have h : (fun x => wave β x * wave β' x) = fun x => (β * β') + (-β - β') * Real.cos x ^ 1 + (1 - 4 * (β * β')) * Real.cos x ^ 2
      + (2 * β + 2 * β') * Real.cos x ^ 3 + (4 * (β * β')) * Real.cos x ^ 4 + 0 * Real.cos x ^ 5 + 0 * Real.cos x ^ 6 + 0 * Real.cos x ^ 7
      + 0 * Real.cos x ^ 8 := by
    funext x
    unfold wave
    ring
  rw [h, mean_cos_poly]
  ring

theorem hasDerivAt_wave (β x : ℝ) : HasDerivAt (wave β) (-Real.sin x * (1 + 4 * β * Real.cos x)) x := by
  have h : HasDerivAt (wave β) (-Real.sin x + β * (2 * (2 * Real.cos x ^ (2 - 1) * -Real.sin x))) x :=
    (Real.hasDerivAt_cos x).add ((((Real.hasDerivAt_cos x).pow 2).const_mul 2).sub_const 1 |>.const_mul β)
  convert h using 1
  ring

theorem mean_deriv_wave (α β : ℝ) : mean (2 * π) (fun x => deriv (fun y => α * wave β y) x ^ 2) = α ^ 2 * (1 + 4 * β ^ 2) / 2 := by
  have h : (fun x => deriv (fun y => α * wave β y) x ^ 2) = fun x => α ^ 2 + (8 * α ^ 2 * β) * Real.cos x ^ 1
      + (α ^ 2 * (16 * β ^ 2 - 1)) * Real.cos x ^ 2 + (-(8 * α ^ 2 * β)) * Real.cos x ^ 3 + (-(16 * α ^ 2 * β ^ 2)) * Real.cos x ^ 4
      + 0 * Real.cos x ^ 5 + 0 * Real.cos x ^ 6 + 0 * Real.cos x ^ 7 + 0 * Real.cos x ^ 8 := by
    funext x
    rw [((hasDerivAt_wave β x).const_mul α).deriv]
    have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
    linear_combination α ^ 2 * (1 + 4 * β * Real.cos x) ^ 2 * hs
  rw [h, mean_cos_poly]
  ring

/-- The mean entropy of `1 + t (cos x + β cos 2x)`, up to the fourth order in `t`. -/
theorem mean_ent_wave (hG : 1 + |β| ≤ G) (ht : |t| * G ≤ 1 / 2) :
    mean (2 * π) (fun x => ent (t * wave β x))
      ≤ t ^ 2 * (1 + β ^ 2) / 4 - t ^ 3 * β / 8 + t ^ 4 * (3 / 8 + 3 / 2 * β ^ 2 + 3 / 8 * β ^ 4) / 12 + 4 * (|t| * G) ^ 5 := by
  have hb : ∀ x, |t * wave β x| ≤ |t| * G := by
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_wave_le β x).trans hG) (abs_nonneg _)
  have h1 : ∀ x, ent (t * wave β x)
      ≤ t * wave β x + (t * wave β x) ^ 2 / 2 - (t * wave β x) ^ 3 / 6 + (t * wave β x) ^ 4 / 12 + 4 * (|t| * G) ^ 5 := by
    intro x
    have h2 := ent_le_poly ((hb x).trans ht)
    have h3 : |t * wave β x| ^ 5 ≤ (|t| * G) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 5
    linarith
  refine (mean_mono (by positivity) (by fun_prop) (by fun_prop) h1).trans (le_of_eq ?_)
  have h : (fun x => t * wave β x + (t * wave β x) ^ 2 / 2 - (t * wave β x) ^ 3 / 6 + (t * wave β x) ^ 4 / 12 + 4 * (|t| * G) ^ 5)
      = fun x => (-(t * β) + t ^ 2 * β ^ 2 / 2 + t ^ 3 * β ^ 3 / 6 + t ^ 4 * β ^ 4 / 12 + 4 * (|t| * G) ^ 5)
        + (t - t ^ 2 * β - t ^ 3 * β ^ 2 / 2 - t ^ 4 * β ^ 3 / 3) * Real.cos x ^ 1
        + (2 * t * β + t ^ 2 * (1 - 4 * β ^ 2) / 2 - t ^ 3 * (6 * β ^ 3 - 3 * β) / 6 + t ^ 4 * (6 * β ^ 2 - 8 * β ^ 4) / 12) * Real.cos x ^ 2
        + (2 * t ^ 2 * β - t ^ 3 * (1 - 12 * β ^ 2) / 6 + t ^ 4 * (24 * β ^ 3 - 4 * β) / 12) * Real.cos x ^ 3
        + (2 * t ^ 2 * β ^ 2 - t ^ 3 * (6 * β - 12 * β ^ 3) / 6 + t ^ 4 * (24 * β ^ 4 - 24 * β ^ 2 + 1) / 12) * Real.cos x ^ 4
        + (-(2 * t ^ 3 * β ^ 2) + t ^ 4 * (8 * β - 48 * β ^ 3) / 12) * Real.cos x ^ 5
        + (-(8 * t ^ 3 * β ^ 3) / 6 + t ^ 4 * (24 * β ^ 2 - 32 * β ^ 4) / 12) * Real.cos x ^ 6
        + (32 * t ^ 4 * β ^ 3 / 12) * Real.cos x ^ 7 + (16 * t ^ 4 * β ^ 4 / 12) * Real.cos x ^ 8 := by
    funext x
    unfold wave
    ring
  rw [h, mean_cos_poly]
  ring

end Wave

/-! ### The budget of a wave with its second harmonic -/

theorem profileBudget_wave_le {K v₁ v₂ α β β' G : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hα : 0 < α) (hG : 1 + |β| ≤ G) (hs : (v₁ + v₂) * α * G ≤ 1 / 2) :
    profileBudget K v₁ v₂ (fun x => α * wave β x) (fun x => α * wave β' x)
      ≤ α ^ 2 / 4 * (K * (1 + 4 * β' ^ 2) + (1 + β' ^ 2) - 2 * (v₁ * v₂) * (1 + β * β'))
        + (α ^ 2 * (1 + β ^ 2) / 4 * (v₁ * v₂) - α ^ 3 * β / 8 * (v₁ * v₂ * (v₂ - v₁))
          + α ^ 4 * (3 / 8 + 3 / 2 * β ^ 2 + 3 / 8 * β ^ 4) / 12 * (v₁ * v₂ * ((v₂ - v₁) ^ 2 + v₁ * v₂)) + 4 * ((v₁ + v₂) * α * G) ^ 5) := by
  have hG0 : 0 < G := by linarith [abs_nonneg β]
  have hS : v₁ + v₂ ≠ 0 := by positivity
  obtain ⟨p₁, hp₁⟩ : ∃ p : ℝ, p = v₂ / (v₁ + v₂) := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p : ℝ, p = v₁ / (v₁ + v₂) := ⟨_, rfl⟩
  have hp₁0 : 0 ≤ p₁ := by rw [hp₁]; positivity
  have hp₂0 : 0 ≤ p₂ := by rw [hp₂]; positivity
  have m0 : p₁ + p₂ = 1 := by rw [hp₁, hp₂, ← add_div, add_comm v₂, div_self hS]
  have m2 : p₁ * v₁ ^ 2 + p₂ * v₂ ^ 2 = v₁ * v₂ := by rw [hp₁, hp₂]; field_simp
  have m3 : -(p₁ * v₁ ^ 3) + p₂ * v₂ ^ 3 = v₁ * v₂ * (v₂ - v₁) := by rw [hp₁, hp₂]; field_simp; ring
  have m4 : p₁ * v₁ ^ 4 + p₂ * v₂ ^ 4 = v₁ * v₂ * ((v₂ - v₁) ^ 2 + v₁ * v₂) := by rw [hp₁, hp₂]; field_simp; ring
  have a₁ : |-(v₁ * α)| = v₁ * α := by rw [abs_neg, abs_of_pos (by positivity)]
  have a₂ : |v₂ * α| = v₂ * α := abs_of_pos (by positivity)
  have b₁ : v₁ * α * G ≤ (v₁ + v₂) * α * G := by gcongr; linarith
  have b₂ : v₂ * α * G ≤ (v₁ + v₂) * α * G := by gcongr; linarith
  have e₁ := mean_ent_wave (t := -(v₁ * α)) hG (by rw [a₁]; linarith)
  have e₂ := mean_ent_wave (t := v₂ * α) hG (by rw [a₂]; linarith)
  rw [a₁] at e₁
  rw [a₂] at e₂
  have c₁ : (v₁ * α * G) ^ 5 ≤ ((v₁ + v₂) * α * G) ^ 5 := pow_le_pow_left₀ (by positivity) b₁ 5
  have c₂ : (v₂ * α * G) ^ 5 ≤ ((v₁ + v₂) * α * G) ^ 5 := pow_le_pow_left₀ (by positivity) b₂ 5
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((v₁ + v₂) * α * G) ^ 5 := ⟨_, rfl⟩
  rw [← hE] at c₁ c₂ ⊢
  have f₁ : (fun x => ent (-v₁ * (α * wave β x))) = fun x => ent (-(v₁ * α) * wave β x) := by
    funext x
    congr 1
    ring
  have f₂ : (fun x => ent (v₂ * (α * wave β x))) = fun x => ent (v₂ * α * wave β x) := by
    funext x
    congr 1
    ring
  have f₃ : (fun x => (α * wave β' x) ^ 2) = fun x => α ^ 2 * (wave β' x * wave β' x) := by
    funext x
    ring
  have f₄ : (fun x => α * wave β x * (α * wave β' x)) = fun x => α ^ 2 * (wave β x * wave β' x) := by
    funext x
    ring
  unfold profileBudget
  rw [f₁, f₂, f₃, f₄, mean_deriv_wave, mean_const_mul, mean_const_mul, mean_wave_mul, mean_wave_mul, ← hp₁, ← hp₂]
  have g₁ := mul_le_mul_of_nonneg_left (e₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left c₁ (by norm_num : (0 : ℝ) ≤ 4)) _)) hp₁0
  have g₂ := mul_le_mul_of_nonneg_left (e₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left c₂ (by norm_num : (0 : ℝ) ≤ 4)) _)) hp₂0
  refine (add_le_add_right (add_le_add g₁ g₂) _).trans (le_of_eq ?_)
  linear_combination (4 * E) * m0 + α ^ 2 * (1 + β ^ 2) / 4 * m2 - α ^ 3 * β / 8 * m3 + α ^ 4 * (3 / 8 + 3 / 2 * β ^ 2 + 3 / 8 * β ^ 4) / 12 * m4

/-! ### The fourth order -/

/-- The coefficient of `α⁴`: with the best amplitude `γ` of the second harmonic it is `-s ((3-2s) d² - 6 s (s-1)) / (192 (s-1))`. -/
theorem fourth_order {s d γ γ' : ℝ} (hs : 1 < s) (hγ : γ = d * (4 * s - 3) / (12 * (s - 1))) (hγ' : γ' = d * s / (12 * (s - 1))) :
    ((s - 1) * (4 * γ' ^ 2) + γ' ^ 2 - 2 * s * (γ * γ') + s * γ ^ 2) / 4 - γ / 8 * (s * d) + 1 / 32 * (s * (d ^ 2 + s))
      = -(s * ((3 - 2 * s) * d ^ 2 - 6 * s * (s - 1)) / (192 * (s - 1))) := by
  have h1 : s - 1 ≠ 0 := by linarith
  rw [hγ, hγ']
  field_simp
  ring

/-- Two positive numbers with a given product and a given difference. -/
theorem exists_drifts {s d : ℝ} (hs : 0 < s) : ∃ v₁ v₂ : ℝ, 0 < v₁ ∧ 0 < v₂ ∧ v₁ * v₂ = s ∧ v₂ - v₁ = d := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(d ^ 2 + 4 * s) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = d ^ 2 + 4 * s := by rw [hr, Real.sq_sqrt (by positivity)]
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have h1 := abs_lt_of_sq_lt_sq (show d ^ 2 < r ^ 2 by linarith) hr0
  have h2 := abs_lt.1 h1
  exact ⟨(r - d) / 2, (r + d) / 2, by linarith, by linarith, by linear_combination hr2 / 4, by ring⟩

/-- The densities stay positive if the amplitude is small. -/
theorem density_wave_nonneg {v w α β G : ℝ} (hv : |v| ≤ w) (hα : 0 < α) (hβ : 1 + |β| ≤ G) (h : w * α * G ≤ 1 / 2) (x : ℝ) :
    0 ≤ 1 + v * (α * wave β x) := by
  have h1 : |v * (α * wave β x)| ≤ w * (α * G) := by
    rw [abs_mul, abs_mul, abs_of_pos hα]
    exact mul_le_mul hv (mul_le_mul_of_nonneg_left ((abs_wave_le _ _).trans hβ) hα.le) (by positivity) ((abs_nonneg v).trans hv)
  have h2 := (abs_le.1 h1).1
  linarith

theorem exists_amplitude {η C S : ℝ} (hη : 0 < η) (hC : 0 < C) (hS : 0 < S) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α * (2 * S) ≤ 1 ∧ α * (2 * C) ≤ η := by
  refine ⟨min 1 (min (1 / (2 * S)) (η / (2 * C))), lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- The fourth order wins over the terms of higher order. -/
theorem upper_bound_neg {s d α γ γ' η S C : ℝ} (hs : 0 < s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : 0 < η)
    (hC : C = (3 / 2 * γ ^ 2 + 3 / 8 * γ ^ 4) / 12 * (s * (d ^ 2 + s)) + 4 * S ^ 5) (hαC : α * (2 * C) ≤ η)
    (h4 : ((s - 1) * (4 * γ' ^ 2) + γ' ^ 2 - 2 * s * (γ * γ') + s * γ ^ 2) / 4 - γ / 8 * (s * d) + 1 / 32 * (s * (d ^ 2 + s)) = -η) :
    α ^ 2 / 4 * ((s - 1) * (1 + 4 * (α * γ') ^ 2) + (1 + (α * γ') ^ 2) - 2 * s * (1 + α * γ * (α * γ')))
        + (α ^ 2 * (1 + (α * γ) ^ 2) / 4 * s - α ^ 3 * (α * γ) / 8 * (s * d)
          + α ^ 4 * (3 / 8 + 3 / 2 * (α * γ) ^ 2 + 3 / 8 * (α * γ) ^ 4) / 12 * (s * (d ^ 2 + s)) + 4 * (α * S) ^ 5) < 0 := by
  have h6 : α ^ 2 / 4 * ((s - 1) * (1 + 4 * (α * γ') ^ 2) + (1 + (α * γ') ^ 2) - 2 * s * (1 + α * γ * (α * γ')))
        + (α ^ 2 * (1 + (α * γ) ^ 2) / 4 * s - α ^ 3 * (α * γ) / 8 * (s * d)
          + α ^ 4 * (3 / 8 + 3 / 2 * (α * γ) ^ 2 + 3 / 8 * (α * γ) ^ 4) / 12 * (s * (d ^ 2 + s)) + 4 * (α * S) ^ 5)
      = α ^ 4 * -η + α ^ 5 * (α * (3 / 2 * γ ^ 2 + 3 / 8 * (α ^ 2 * γ ^ 4)) / 12 * (s * (d ^ 2 + s)) + 4 * S ^ 5) := by
    linear_combination α ^ 4 * h4
  have h7 : α * (3 / 2 * γ ^ 2 + 3 / 8 * (α ^ 2 * γ ^ 4)) / 12 * (s * (d ^ 2 + s)) + 4 * S ^ 5 ≤ C := by
    rw [hC]
    have h8 : α ^ 2 * γ ^ 4 ≤ γ ^ 4 := mul_le_of_le_one_left (by positivity) (pow_le_one₀ hα0.le hα1)
    have h9 : α * (3 / 2 * γ ^ 2 + 3 / 8 * (α ^ 2 * γ ^ 4)) ≤ 3 / 2 * γ ^ 2 + 3 / 8 * γ ^ 4 :=
      (mul_le_of_le_one_left (by positivity) hα1).trans (by linarith)
    gcongr
  have h10 : α ^ 5 * (α * (3 / 2 * γ ^ 2 + 3 / 8 * (α ^ 2 * γ ^ 4)) / 12 * (s * (d ^ 2 + s)) + 4 * S ^ 5) ≤ α ^ 5 * C :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have h11 : α ^ 5 * C ≤ α ^ 4 * (η / 2) := by
    have : α ^ 5 * C = α ^ 4 * (α * (2 * C) / 2) := by ring
    rw [this]
    gcongr
  have h12 : 0 < α ^ 4 * η := by positivity
  rw [h6]
  linarith

/-- **States just above the linear threshold.** For `1 < s < 3/2` there are two beams with `v₁ v₂ = s` and a profile whose budget is negative at
`(kλ)² = s - 1`. -/
theorem hasProfile_sub_one {s : ℝ} (hs : 1 < s) (hs' : s < 3 / 2) : HasProfile (s - 1) s := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, 6 * s * (s - 1) < (3 - 2 * s) * d ^ 2 := by
    refine ⟨√((6 * s * (s - 1) + 1) / (3 - 2 * s)), ?_⟩
    have h3 : 0 < 3 - 2 * s := by linarith
    have h4 : 0 < 6 * s * (s - 1) := mul_pos (by linarith) (by linarith)
    rw [Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_div_cancel_left₀ _ h3.ne']
    linarith
  obtain ⟨v₁, v₂, hv₁, hv₂, hv, hvd⟩ := exists_drifts (s := s) (d := d) (by linarith)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = d * (4 * s - 3) / (12 * (s - 1)) := ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ, γ' = d * s / (12 * (s - 1)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = s * ((3 - 2 * s) * d ^ 2 - 6 * s * (s - 1)) / (192 * (s - 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (mul_pos hs0 (by linarith)) (by linarith)
  have h4 := fourth_order hs hγ hγ'
  rw [← hη] at h4
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 + |γ| := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (v₁ + v₂) * G := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (3 / 2 * γ ^ 2 + 3 / 8 * γ ^ 4) / 12 * (s * (d ^ 2 + s)) + 4 * S ^ 5 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨α, hα0, hα1, hαS, hαC⟩ := exists_amplitude hη0 hC0 hS0
  have hβ : 1 + |α * γ| ≤ G := by
    rw [hG, abs_mul, abs_of_pos hα0]
    linarith [mul_le_of_le_one_left (abs_nonneg γ) hα1]
  have hS' : (v₁ + v₂) * α * G = α * S := by rw [hS]; ring
  have hsmall : (v₁ + v₂) * α * G ≤ 1 / 2 := by linarith
  have hle := profileBudget_wave_le (K := s - 1) (β' := α * γ') hv₁ hv₂ hα0 hβ hsmall
  rw [hv, hvd, hS'] at hle
  have hneg := hle.trans_lt (upper_bound_neg hs0 hα0 hα1 hη0 hC hαC h4)
  refine ⟨v₁, v₂, hv₁, hv₂, hv, fun x => α * wave (α * γ) x, fun x => α * wave (α * γ') x, contDiff_const.mul (contDiff_wave _),
    contDiff_const.mul (contDiff_wave _), fun x => ?_, fun x => ?_, ?_, density_wave_nonneg ?_ hα0 hβ hsmall, density_wave_nonneg ?_ hα0 hβ hsmall, hneg⟩
  · simp only [periodic_wave _ x]
  · simp only [periodic_wave _ x]
  · rw [mean_const_mul, mean_wave, mul_zero]
  · rw [abs_neg, abs_of_pos hv₁]
    linarith
  · rw [abs_of_pos hv₂]
    linarith

end WeibelThreshold.Pinch
