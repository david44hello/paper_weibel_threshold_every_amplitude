-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Descent.lean - the functional of the theorem "every momentum distribution" is nonnegative: from an almost-minimizer one explicit step lowers its value
-/
-- version 1.4, December 2026
module

public import WeibelThreshold.Direction

@[expose] public section

open MeasureTheory Finset Filter
open scoped Real Topology

namespace WeibelThreshold

/-- `ln⟨W⟩ + (κ/2) ⟨W⟩⟨x'²/W⟩ - (s/2) ⟨x 𝒜 x⟩ + δ ⟨exp (x²) - 1⟩` with `W = exp (x²/2)`. -/
noncomputable def functional (s κ δ : ℝ) (N : ℕ) (x x' : ℝ → ℝ) : ℝ :=
  Real.log (wbar x) + κ / 2 * bigD x x' - s / 2 * mean (2 * π) (fun t => x t * opA N x t) + δ * mean (2 * π) (fun t => Real.exp (x t ^ 2) - 1)

/-! ### Linearity and symmetry of `𝒜` -/

theorem cosC_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) : cosC (fun x => c * f x) n = c * cosC f n := by
  unfold cosC
  rw [← mean_const_mul]
  simp only [mul_assoc]

theorem sinC_const_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) : sinC (fun x => c * f x) n = c * sinC f n := by
  unfold sinC
  rw [← mean_const_mul]
  simp only [mul_assoc]

theorem opA_add_mul (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h t : ℝ) :
    opA N (fun t => f t + h * g t) t = opA N f t + h * opA N g t := by
  have hhg : Continuous fun t => h * g t := by fun_prop
  unfold opA
  rw [mean_add hf hhg, mean_const_mul]
  simp only [cosC_add hf hhg, sinC_add hf hhg, cosC_const_mul, sinC_const_mul]
  have h1 : ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * ((cosC f (n + 1) + h * cosC g (n + 1)) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
      + (sinC f (n + 1) + h * sinC g (n + 1)) * Real.sin (((n + 1 : ℕ) : ℝ) * t))
      = ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) + sinC f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t))
        + h * ∑ n ∈ range N, 2 * ((N : ℝ) - (n + 1)) * (cosC g (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) + sinC g (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [h1]
  ring

theorem mean_mul_opA_comm (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (2 * π) (fun t => f t * opA N g t) = mean (2 * π) (fun t => g t * opA N f t) := by
  rw [mean_mul_opA N hg hf, mean_mul_opA N hf hg]
  have h1 : (fun x => g x * f x) = fun x => f x * g x := by
    ext x
    ring
  rw [h1, mul_comm (mean (2 * π) g)]
  congr 2
  exact sum_congr rfl fun n _ => by ring

/-! ### Pointwise bounds -/

section Pointwise

variable {R B h a p : ℝ}

theorem u_bound (ha : |a| ≤ R) (hp : |p| ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |h * (a * p) + h ^ 2 * p ^ 2 / 2| ≤ h * (R * B + B ^ 2) ∧ |a * p| ≤ R * B + B ^ 2 ∧ p ^ 2 ≤ B ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hp
  have h2 : |a * p| ≤ R * B := by
    rw [abs_mul]
    exact mul_le_mul ha hp (abs_nonneg _) hR
  have h3 : p ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  refine ⟨?_, by nlinarith [sq_nonneg B], h3⟩
  have h4 : h ^ 2 ≤ h := by nlinarith
  have h5 : h ^ 2 * p ^ 2 ≤ h * B ^ 2 := mul_le_mul h4 h3 (sq_nonneg _) h0
  have h6 : 0 ≤ h ^ 2 * p ^ 2 := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 * p ^ 2 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h0]

theorem exp_step (ha : |a| ≤ R) (hp : |p| ≤ B) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hc : 2 * h * (R * B + B ^ 2) ≤ 1) :
    Real.exp ((a + h * p) ^ 2 / 2) ≤ Real.exp (a ^ 2 / 2) * (1 + h * (a * p) + h ^ 2 * (B ^ 2 + (R * B + B ^ 2) ^ 2)) ∧
    Real.exp (-((a + h * p) ^ 2 / 2)) ≤ Real.exp (-(a ^ 2 / 2)) * (1 - h * (a * p) + h ^ 2 * (R * B + B ^ 2) ^ 2) ∧
    Real.exp ((a + h * p) ^ 2) ≤ Real.exp (a ^ 2) * (1 + 2 * h * (a * p) + h ^ 2 * (B ^ 2 + 4 * (R * B + B ^ 2) ^ 2)) := by
  obtain ⟨hu, -, hp2⟩ := u_bound ha hp h0 h1
  set c := R * B + B ^ 2 with hcdef
  set u := h * (a * p) + h ^ 2 * p ^ 2 / 2 with hudef
  have hu2 : u ^ 2 ≤ h ^ 2 * c ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hhc : 0 ≤ h * c := (abs_nonneg _).trans hu
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have hhp : h ^ 2 * p ^ 2 ≤ h ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hp2 hh
  have hhp0 : 0 ≤ h ^ 2 * p ^ 2 := by positivity
  have e1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by linarith))).2
  have e2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -u) (by rw [abs_neg]; linarith))).2
  have e3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 2 * u) (by rw [abs_mul, abs_two]; linarith))).2
  refine ⟨?_, ?_, ?_⟩
  · rw [show (a + h * p) ^ 2 / 2 = a ^ 2 / 2 + u by rw [hudef]; ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith
  · rw [show -((a + h * p) ^ 2 / 2) = -(a ^ 2 / 2) + -u by rw [hudef]; ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith
  · rw [show (a + h * p) ^ 2 = a ^ 2 + 2 * u by rw [hudef]; ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    nlinarith

theorem square_step {z c r f : ℝ} (hz : |z| ≤ c) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (r + h * f) ^ 2 * (1 - h * z + h ^ 2 * c ^ 2) ≤ r ^ 2 + h * (2 * r * f - r ^ 2 * z) + h ^ 2 * ((1 + 2 * c + 2 * c ^ 2) * (r ^ 2 + f ^ 2)) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans hz
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  set S := r ^ 2 + f ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have k1 : |2 * r * f| ≤ S := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r - f), sq_nonneg (r + f)]
  have k2 : -(2 * r * f * z) ≤ c * S := by
    have h2 : |2 * r * f * z| ≤ S * c := by
      rw [abs_mul]
      exact mul_le_mul k1 hz (abs_nonneg _) hS0
    linarith [neg_abs_le (2 * r * f * z)]
  have k3 : -(f ^ 2 * z) + c ^ 2 * (2 * r * f) ≤ c * S + c ^ 2 * S := by
    have h2 : -(f ^ 2 * z) ≤ c * S := by nlinarith [mul_nonneg (sq_nonneg f) (by linarith : 0 ≤ c + z), mul_nonneg hc (sq_nonneg r)]
    have h3 : c ^ 2 * (2 * r * f) ≤ c ^ 2 * S := mul_le_mul_of_nonneg_left (abs_le.1 k1).2 (sq_nonneg c)
    linarith
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith
  have hh30 : 0 ≤ h ^ 3 := by positivity
  have hh4 : h ^ 4 ≤ h ^ 2 := by nlinarith [mul_nonneg hh2 hh2]
  have e1 : (r + h * f) ^ 2 * (1 - h * z + h ^ 2 * c ^ 2) = r ^ 2 + h * (2 * r * f - r ^ 2 * z) + h ^ 2 * (f ^ 2 + -(2 * r * f * z) + c ^ 2 * r ^ 2)
      + h ^ 3 * (-(f ^ 2 * z) + c ^ 2 * (2 * r * f)) + h ^ 4 * (c ^ 2 * f ^ 2) := by ring
  have m1 : h ^ 2 * (f ^ 2 + -(2 * r * f * z) + c ^ 2 * r ^ 2) ≤ h ^ 2 * (f ^ 2 + c * S + c ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hh2
  have m2 : h ^ 3 * (-(f ^ 2 * z) + c ^ 2 * (2 * r * f)) ≤ h ^ 2 * (c * S + c ^ 2 * S) :=
    (mul_le_mul_of_nonneg_left k3 hh30).trans (mul_le_mul_of_nonneg_right hh3 (by positivity))
  have m3 : h ^ 4 * (c ^ 2 * f ^ 2) ≤ h ^ 2 * (c ^ 2 * f ^ 2) := mul_le_mul_of_nonneg_right hh4 (by positivity)
  have m4 : 0 ≤ h ^ 2 * r ^ 2 := by positivity
  rw [e1]
  have m5 : h ^ 2 * (f ^ 2 + c * S + c ^ 2 * r ^ 2) + h ^ 2 * (c * S + c ^ 2 * S) + h ^ 2 * (c ^ 2 * f ^ 2) + h ^ 2 * r ^ 2 = h ^ 2 * ((1 + 2 * c + 2 * c ^ 2) * S) := by
    rw [hS]
    ring
  linarith

end Pointwise

/-! ### One step -/

/-- The constant of the second-order term. -/
noncomputable def stepC (κ δ R B K : ℝ) : ℝ :=
  let c := R * B + B ^ 2
  let C1 := B ^ 2 + c ^ 2
  let C2 := 1 + 2 * c + 2 * c ^ 2
  let E := Real.exp (R ^ 2 / 2)
  C1 + κ / 2 * (E * c * (2 * (1 + c) * K) + C1 * E * K + 2 * E * C2 * K + 2 * (E * c) * C2 * K + C1 * E * (2 * (1 + c) * K) + 2 * C1 * C2 * K * E)
    + δ * ((B ^ 2 + 4 * c ^ 2) * Real.exp (R ^ 2))

theorem abs_mean_le {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ t, |f t| ≤ g t) : |mean (2 * π) f| ≤ mean (2 * π) g := by
  refine abs_le.2 ⟨?_, mean_mono Real.two_pi_pos hf hg fun t => (abs_le.1 (h t)).2⟩
  have h1 := mean_mono Real.two_pi_pos (f := fun t => -1 * g t) (by fun_prop) hf fun t => by linarith [(abs_le.1 (h t)).1]
  rw [mean_const_mul] at h1
  linarith

set_option maxHeartbeats 1600000 in
theorem functional_step {s κ δ R B K : ℝ} {N : ℕ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) {x x' φ φ' : ℝ → ℝ} (hx : Adm x x') (hφ : Adm φ φ')
    (hR : ∀ t, |x t| ≤ R) (hB : ∀ t, |φ t| ≤ B) (hK : mean (2 * π) (fun t => x' t ^ 2) ≤ K) (hK' : mean (2 * π) (fun t => φ' t ^ 2) ≤ K)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hc : 2 * h * (R * B + B ^ 2) ≤ 1) :
    functional s κ δ N (fun t => x t + h * φ t) (fun t => x' t + h * φ' t) ≤ functional s κ δ N x x' + h * dirDeriv s κ δ N x x' φ φ' + stepC κ δ R B K * h ^ 2 := by
  have h2π := Real.two_pi_pos
  have hxc := hx.continuous
  have hx'c := hx.cont
  have hφc := hφ.continuous
  have hφ'c := hφ.cont
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ K := (mean_nonneg h2π fun t => sq_nonneg (x' t)).trans hK
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  set c := R * B + B ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set C1 := B ^ 2 + c ^ 2 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set C2 := 1 + 2 * c + 2 * c ^ 2 with hC2
  have hC20 : 0 ≤ C2 := by positivity
  set E := Real.exp (R ^ 2 / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hz : ∀ t, |x t * φ t| ≤ c := fun t => (u_bound (hR t) (hB t) h0 h1).2.1
  have hxR : ∀ t, x t ^ 2 ≤ R ^ 2 := fun t => sq_le_sq' (by linarith [(abs_le.1 (hR t)).1]) (abs_le.1 (hR t)).2
  have hWE : ∀ t, Real.exp (x t ^ 2 / 2) ≤ E := fun t => Real.exp_le_exp.2 (by linarith [hxR t])
  set w := wbar x with hw
  have hw1 : 1 ≤ w := one_le_wbar hxc
  have hw0 : 0 < w := by linarith
  have hwE : w ≤ E := by
    have := mean_mono h2π (by fun_prop : Continuous fun t => Real.exp (x t ^ 2 / 2)) (continuous_const (y := E)) hWE
    rwa [mean_const h2π] at this
  set A := mean (2 * π) (fun t => Real.exp (x t ^ 2 / 2) * (x t * φ t)) with hA
  set Q0 := mean (2 * π) (fun t => x' t ^ 2 * Real.exp (-(x t ^ 2 / 2))) with hQ0
  set b := mean (2 * π) (fun t => (2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2))) with hb
  have hexp1 : ∀ t, Real.exp (-(x t ^ 2 / 2)) ≤ 1 := fun t => Real.exp_le_one_iff.2 (by linarith [sq_nonneg (x t)])
  have hSm : mean (2 * π) (fun t => x' t ^ 2 + φ' t ^ 2) ≤ 2 * K := by
    rw [mean_add (by fun_prop) (by fun_prop)]
    linarith
  -- sizes of the coefficients
  have hAb : |A| ≤ E * c := by
    have := abs_mean_le (f := fun t => Real.exp (x t ^ 2 / 2) * (x t * φ t)) (by fun_prop) (g := fun _ => E * c) continuous_const fun t => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hWE t) (hz t) (abs_nonneg _) hE0.le
    rwa [mean_const h2π] at this
  have hQ00 : 0 ≤ Q0 := mean_nonneg h2π fun t => by positivity
  have hQ0K : Q0 ≤ K := (mean_mono h2π (by fun_prop) (by fun_prop) fun t => mul_le_of_le_one_right (sq_nonneg _) (hexp1 t)).trans hK
  have hbb : |b| ≤ 2 * (1 + c) * K := by
    have h2 := abs_mean_le (f := fun t => (2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2))) (by fun_prop)
      (g := fun t => (1 + c) * (x' t ^ 2 + φ' t ^ 2)) (by fun_prop) fun t => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (hexp1 t)).trans ?_
        refine (abs_sub _ _).trans ?_
        have h3 : |2 * x' t * φ' t| ≤ x' t ^ 2 + φ' t ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (x' t - φ' t), sq_nonneg (x' t + φ' t)]
        have h4 : |x' t ^ 2 * (x t * φ t)| ≤ x' t ^ 2 * c := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hz t) (sq_nonneg _)
        nlinarith [mul_nonneg hc0 (sq_nonneg (φ' t))]
    rw [mean_const_mul] at h2
    nlinarith
  -- the first factor
  have hw' : wbar (fun t => x t + h * φ t) ≤ w + h * A + h ^ 2 * (C1 * w) := by
    have h2 : ∀ t, Real.exp ((x t + h * φ t) ^ 2 / 2) ≤ Real.exp (x t ^ 2 / 2) + (h * (Real.exp (x t ^ 2 / 2) * (x t * φ t)) + h ^ 2 * C1 * Real.exp (x t ^ 2 / 2)) :=
      fun t => ((exp_step (hR t) (hB t) h0 h1 hc).1).trans (le_of_eq (by ring))
    have h3 := mean_mono h2π (by fun_prop) (by fun_prop) h2
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul] at h3
    refine h3.trans (le_of_eq ?_)
    change w + (h * A + h ^ 2 * C1 * w) = _
    ring
  have hw'0 : 0 < wbar (fun t => x t + h * φ t) := lt_of_lt_of_le one_pos (one_le_wbar (by fun_prop))
  have hlog : Real.log (wbar fun t => x t + h * φ t) ≤ Real.log w + h * (A / w) + C1 * h ^ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hw'0 hw0)
    rw [Real.log_div hw'0.ne' hw0.ne'] at h2
    have h3 : wbar (fun t => x t + h * φ t) / w ≤ 1 + h * (A / w) + C1 * h ^ 2 := by
      rw [div_le_iff₀ hw0]
      refine hw'.trans (le_of_eq ?_)
      field_simp
    linarith
  -- the second factor
  have hQ' : mean (2 * π) (fun t => (x' t + h * φ' t) ^ 2 * Real.exp (-((x t + h * φ t) ^ 2 / 2))) ≤ Q0 + h * b + h ^ 2 * (2 * C2 * K) := by
    have h2 : ∀ t, (x' t + h * φ' t) ^ 2 * Real.exp (-((x t + h * φ t) ^ 2 / 2)) ≤ x' t ^ 2 * Real.exp (-(x t ^ 2 / 2))
        + (h * ((2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2))) + h ^ 2 * C2 * (x' t ^ 2 + φ' t ^ 2)) := by
      intro t
      have h3 := mul_le_mul_of_nonneg_left (exp_step (hR t) (hB t) h0 h1 hc).2.1 (sq_nonneg (x' t + h * φ' t))
      have h4 := mul_le_mul_of_nonneg_left (square_step (r := x' t) (f := φ' t) (hz t) h0 h1) (Real.exp_pos (-(x t ^ 2 / 2))).le
      have h5 : Real.exp (-(x t ^ 2 / 2)) * (h ^ 2 * (C2 * (x' t ^ 2 + φ' t ^ 2))) ≤ h ^ 2 * (C2 * (x' t ^ 2 + φ' t ^ 2)) :=
        mul_le_of_le_one_left (by positivity) (hexp1 t)
      calc _ ≤ _ := h3
        _ = Real.exp (-(x t ^ 2 / 2)) * ((x' t + h * φ' t) ^ 2 * (1 - h * (x t * φ t) + h ^ 2 * c ^ 2)) := by ring
        _ ≤ _ := h4
        _ = x' t ^ 2 * Real.exp (-(x t ^ 2 / 2)) + h * ((2 * x' t * φ' t - x' t ^ 2 * (x t * φ t)) * Real.exp (-(x t ^ 2 / 2)))
            + Real.exp (-(x t ^ 2 / 2)) * (h ^ 2 * (C2 * (x' t ^ 2 + φ' t ^ 2))) := by ring
        _ ≤ _ := by linarith
    have h3 := mean_mono h2π (by fun_prop) (by fun_prop) h2
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left hSm (by positivity : 0 ≤ h ^ 2 * C2)
    change _ ≤ Q0 + (h * b + _) at h3
    linarith
  have hQ'0 : 0 ≤ mean (2 * π) (fun t => (x' t + h * φ' t) ^ 2 * Real.exp (-((x t + h * φ t) ^ 2 / 2))) := mean_nonneg h2π fun t => by positivity
  have hD : bigD (fun t => x t + h * φ t) (fun t => x' t + h * φ' t) ≤ w * Q0 + h * (A * Q0 + w * b)
      + h ^ 2 * (E * c * (2 * (1 + c) * K) + C1 * E * K + 2 * E * C2 * K + 2 * (E * c) * C2 * K + C1 * E * (2 * (1 + c) * K) + 2 * C1 * C2 * K * E) := by
    have h2 := mul_le_mul hw' hQ' hQ'0 (hw'0.le.trans hw')
    refine h2.trans ?_
    have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith
    have hh30 : 0 ≤ h ^ 3 := by positivity
    have hh4 : h ^ 4 ≤ h ^ 2 := by nlinarith [mul_nonneg hh hh]
    have hEc : 0 ≤ E * c := by positivity
    have hKc : 0 ≤ 2 * (1 + c) * K := by positivity
    have t1 : A * b ≤ E * c * (2 * (1 + c) * K) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hAb hbb (abs_nonneg _) hEc)
    have t2 : C1 * w * Q0 ≤ C1 * E * K := mul_le_mul (mul_le_mul_of_nonneg_left hwE hC10) hQ0K hQ00 (by positivity)
    have t3 : w * (2 * C2 * K) ≤ 2 * E * C2 * K := by
      calc _ ≤ E * (2 * C2 * K) := mul_le_mul_of_nonneg_right hwE (by positivity)
        _ = _ := by ring
    have t4 : A * (2 * C2 * K) ≤ 2 * (E * c) * C2 * K := by
      calc _ ≤ E * c * (2 * C2 * K) := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hAb) (by positivity)
        _ = _ := by ring
    have t5 : C1 * w * b ≤ C1 * E * (2 * (1 + c) * K) := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbb) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwE hC10) hKc)
    have t6 : C1 * w * (2 * C2 * K) ≤ 2 * C1 * C2 * K * E := by
      calc _ ≤ C1 * E * (2 * C2 * K) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwE hC10) (by positivity)
        _ = _ := by ring
    have e1 : (w + h * A + h ^ 2 * (C1 * w)) * (Q0 + h * b + h ^ 2 * (2 * C2 * K)) = w * Q0 + h * (A * Q0 + w * b)
        + h ^ 2 * (A * b + C1 * w * Q0 + w * (2 * C2 * K)) + h ^ 3 * (A * (2 * C2 * K) + C1 * w * b) + h ^ 4 * (C1 * w * (2 * C2 * K)) := by ring
    have m1 : h ^ 2 * (A * b + C1 * w * Q0 + w * (2 * C2 * K)) ≤ h ^ 2 * (E * c * (2 * (1 + c) * K) + C1 * E * K + 2 * E * C2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) hh
    have m2 : h ^ 3 * (A * (2 * C2 * K) + C1 * w * b) ≤ h ^ 2 * (2 * (E * c) * C2 * K + C1 * E * (2 * (1 + c) * K)) :=
      (mul_le_mul_of_nonneg_left (by linarith) hh30).trans (mul_le_mul_of_nonneg_right hh3 (by positivity))
    have m3 : h ^ 4 * (C1 * w * (2 * C2 * K)) ≤ h ^ 2 * (2 * C1 * C2 * K * E) :=
      (mul_le_mul_of_nonneg_left t6 (by positivity)).trans (mul_le_mul_of_nonneg_right hh4 (by positivity))
    rw [e1]
    linarith
  -- the quadratic form
  have hH : mean (2 * π) (fun t => x t * opA N x t) + 2 * h * mean (2 * π) (fun t => φ t * opA N x t)
      ≤ mean (2 * π) (fun t => (x t + h * φ t) * opA N (fun t => x t + h * φ t) t) := by
    have hAx := continuous_opA N hxc
    have hAφ := continuous_opA N hφc
    have h2 : (fun t => (x t + h * φ t) * opA N (fun t => x t + h * φ t) t)
        = fun t => x t * opA N x t + (h * (x t * opA N φ t) + (h * (φ t * opA N x t) + h ^ 2 * (φ t * opA N φ t))) := by
      ext t
      rw [opA_add_mul N hxc hφc]
      ring
    rw [h2, mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul,
      mean_const_mul, mean_mul_opA_comm N hxc hφc]
    have h3 := mean_mul_opA_nonneg N hφc hφc fun a b => mul_self_nonneg _
    nlinarith [mul_nonneg hh h3]
  -- the penalty
  have hP : mean (2 * π) (fun t => Real.exp ((x t + h * φ t) ^ 2) - 1) ≤ mean (2 * π) (fun t => Real.exp (x t ^ 2) - 1)
      + h * mean (2 * π) (fun t => 2 * (x t * φ t) * Real.exp (x t ^ 2)) + h ^ 2 * ((B ^ 2 + 4 * c ^ 2) * Real.exp (R ^ 2)) := by
    have h2 : ∀ t, Real.exp ((x t + h * φ t) ^ 2) - 1 ≤ (Real.exp (x t ^ 2) - 1) + (h * (2 * (x t * φ t) * Real.exp (x t ^ 2))
        + h ^ 2 * ((B ^ 2 + 4 * c ^ 2) * Real.exp (R ^ 2))) := by
      intro t
      have h3 := (exp_step (hR t) (hB t) h0 h1 hc).2.2
      have h4 : Real.exp (x t ^ 2) * (h ^ 2 * (B ^ 2 + 4 * c ^ 2)) ≤ Real.exp (R ^ 2) * (h ^ 2 * (B ^ 2 + 4 * c ^ 2)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hxR t)) (by positivity)
      linarith
    have h3 := mean_mono h2π (by fun_prop) (by fun_prop) h2
    rw [mean_add (by fun_prop) (by fun_prop), mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const h2π] at h3
    linarith
  -- sum
  have s1 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ κ / 2)
  have s2 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ s / 2)
  have s3 := mul_le_mul_of_nonneg_left hP hδ
  have hDw : bigD x x' = w * Q0 := rfl
  have e2 : (1 + κ / 2 * (w * Q0)) * (A / w) = A / w + κ / 2 * (A * Q0) := by
    field_simp
  unfold functional dirDeriv stepC
  simp only
  rw [hDw, ← hw, ← hA, ← hb, e2, ← hcdef, ← hC1, ← hC2, ← hE]
  linarith

end WeibelThreshold
