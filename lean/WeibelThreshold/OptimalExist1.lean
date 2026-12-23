-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist1.lean - ordinary differential equations: global solutions, stability, differentiability in the initial data
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Defs

@[expose] public section

open Set Filter
open scoped Topology NNReal BoundedContinuousFunction

namespace WeibelThreshold.OptExist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Gronwall inequalities -/

/-- Gronwall's inequality with a variable source `I'`. -/
theorem gron {f f' : ℝ → E} {I I' : ℝ → ℝ} {Λ τ : ℝ} (hΛ : 0 ≤ Λ) (hf : ∀ s ∈ Icc 0 τ, HasDerivAt f (f' s) s) (hI : ∀ s ∈ Icc 0 τ, HasDerivAt I (I' s) s)
    (hI0 : ∀ s ∈ Icc 0 τ, 0 ≤ I' s) (h0 : ‖f 0‖ ≤ I 0) (hb : ∀ s ∈ Icc 0 τ, ‖f' s‖ ≤ Λ * ‖f s‖ + I' s) (hτ : 0 ≤ τ) :
    ‖f τ‖ ≤ Real.exp (Λ * τ) * I τ := by
  have key : ∀ δ : ℝ, 0 < δ → ‖f τ‖ ≤ Real.exp (Λ * τ) * (I τ + δ * (1 + τ)) := fun δ hδ => by
    have hB : ∀ s ∈ Icc 0 τ, HasDerivAt (fun s => Real.exp (Λ * s) * (I s + δ * (1 + s)))
        (Real.exp (Λ * s) * Λ * (I s + δ * (1 + s)) + Real.exp (Λ * s) * (I' s + δ)) s := fun s hs => by
      have h1 : HasDerivAt (fun s => Real.exp (Λ * s)) (Real.exp (Λ * s) * Λ) s := by
        simpa using ((hasDerivAt_id s).const_mul Λ).exp
      have h2 : HasDerivAt (fun s => I s + δ * (1 + s)) (I' s + δ) s := by
        exact ((hI s hs).add (((hasDerivAt_id s).const_add 1).const_mul δ)).congr_deriv (by simp)
      exact h1.mul h2
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := 0) (b := τ) (f' := f') (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (B := fun s => Real.exp (Λ * s) * (I s + δ * (1 + s))) ?_
      (fun s hs => (hB s hs).continuousAt.continuousWithinAt) (fun s hs => (hB s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun s hs he => ?_)
      ⟨hτ, le_rfl⟩
    · simp only [mul_zero, Real.exp_zero, one_mul, add_zero, mul_one]
      linarith
    · have hs' := Ico_subset_Icc_self hs
      have h1 := hb s hs'
      have h2 : 1 ≤ Real.exp (Λ * s) := Real.one_le_exp (mul_nonneg hΛ hs.1)
      rw [he] at h1
      have h3 : I' s + δ ≤ Real.exp (Λ * s) * (I' s + δ) := le_mul_of_one_le_left (by linarith [hI0 s hs']) h2
      nlinarith
  have hc : Tendsto (fun δ : ℝ => Real.exp (Λ * τ) * (I τ + δ * (1 + τ))) (𝓝[>] 0) (𝓝 (Real.exp (Λ * τ) * (I τ + 0 * (1 + τ)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun δ hδ => key δ hδ)
  simpa using this

/-- Gronwall's inequality backward in time, from `t` to `0`. -/
theorem gron_back {f f' : ℝ → E} {I I' : ℝ → ℝ} {Λ t : ℝ} (hΛ : 0 ≤ Λ) (hf : ∀ s, HasDerivAt f (f' s) s) (hI : ∀ s, HasDerivAt I (I' s) s)
    (hI0 : ∀ s, 0 ≤ I' s) (hb : ∀ s ∈ Icc 0 t, ‖f' s‖ ≤ Λ * ‖f s‖ + I' s) (ht : 0 ≤ t) :
    ‖f 0‖ ≤ Real.exp (Λ * t) * (‖f t‖ + (I t - I 0)) := by
  have hs : ∀ s : ℝ, HasDerivAt (fun s => t - s) (-1) s := fun s => by simpa using (hasDerivAt_id s).const_sub t
  have h1 : ∀ s, HasDerivAt (fun s => f (t - s)) (-f' (t - s)) s := fun s => by
    exact ((hf (t - s)).scomp s (hs s)).congr_deriv (by simp)
  have h2 : ∀ s, HasDerivAt (fun s => ‖f t‖ + (I t - I (t - s))) (I' (t - s)) s := fun s => by
    have := (((hI (t - s)).comp s (hs s)).const_sub (I t)).const_add ‖f t‖
    simpa using this
  have h := gron (f := fun s => f (t - s)) hΛ (fun s _ => h1 s) (fun s _ => h2 s) (fun s _ => hI0 _) (by simp)
    (fun s hs => by simpa using hb (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) ht
  simpa using h

/-- Gronwall's inequality in both directions of time, with a constant source. -/
theorem gron_abs {f f' : ℝ → E} {Λ c : ℝ} {t s : ℝ} (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ r ∈ uIcc t s, ‖f' r‖ ≤ Λ * ‖f r‖ + c) : ‖f s‖ ≤ Real.exp (Λ * |s - t|) * (‖f t‖ + c * |s - t|) := by
  have hI : ∀ r : ℝ, HasDerivAt (fun r => ‖f t‖ + c * r) c r := fun r => by simpa using ((hasDerivAt_id r).const_mul c).const_add ‖f t‖
  rcases le_total t s with h | h
  · have h1 : ∀ r, HasDerivAt (fun r => f (t + r)) (f' (t + r)) r := fun r => by
      exact ((hf (t + r)).scomp r ((hasDerivAt_id r).const_add t)).congr_deriv (by simp)
    have := gron (f := fun r => f (t + r)) hΛ (fun r _ => h1 r) (fun r _ => hI r) (fun _ _ => hc) (by simp)
      (fun r hr => hb (t + r) (by rw [uIcc_of_le h]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)) (sub_nonneg.2 h)
    simpa [abs_of_nonneg (sub_nonneg.2 h)] using this
  · have h1 : ∀ r, HasDerivAt (fun r => f (t - r)) (-f' (t - r)) r := fun r => by
      have h2 : HasDerivAt (fun s => t - s) (-1) r := by simpa using (hasDerivAt_id r).const_sub t
      exact ((hf (t - r)).scomp r h2).congr_deriv (by simp)
    have := gron (f := fun r => f (t - r)) hΛ (fun r _ => h1 r) (fun r _ => hI r) (fun _ _ => hc) (by simp)
      (fun r hr => by simpa using hb (t - r) (by rw [uIcc_of_ge h]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩)) (sub_nonneg.2 h)
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    simpa using this

/-! ### Global solutions -/

/-- A vector field, continuous in time and space, with the Lipschitz constant `K` in space, and bounded at the origin. -/
structure GoodField (f : ℝ → E → E) (K : ℝ≥0) (M : ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  lip : ∀ s, LipschitzWith K (f s)
  bdd : ∀ s, ‖f s 0‖ ≤ M

variable {f : ℝ → E → E} {K : ℝ≥0} {M : ℝ}

theorem GoodField.norm_sub_le (h : GoodField f K M) (s : ℝ) (x y : E) : ‖f s x - f s y‖ ≤ K * ‖x - y‖ := by
  simpa [dist_eq_norm] using (h.lip s).dist_le_mul x y

theorem GoodField.norm_le (h : GoodField f K M) (s : ℝ) (x : E) : ‖f s x‖ ≤ M + K * ‖x‖ := by
  have h1 := h.norm_sub_le s x 0
  have h2 := norm_le_norm_add_norm_sub' (f s x) (f s 0)
  rw [sub_zero] at h1
  linarith [h.bdd s]

theorem abs_integral_cosh_le {g : ℝ → E} {c μ : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (hg : ∀ τ, ‖g τ‖ ≤ c * Real.cosh (μ * τ)) (s : ℝ) :
    ‖∫ τ in (0 : ℝ)..s, g τ‖ ≤ c * Real.cosh (μ * s) / μ := by
  have h1 : ∀ x ∈ uIcc 0 s, HasDerivAt (fun x => c * Real.sinh (μ * x) / μ) (c * Real.cosh (μ * x)) x := fun x _ => by
    have h2 : HasDerivAt (fun x => Real.sinh (μ * x)) (Real.cosh (μ * x) * μ) x := by simpa using ((hasDerivAt_id x).const_mul μ).sinh
    exact ((h2.const_mul c).div_const μ).congr_deriv (by field_simp)
  have hi : IntervalIntegrable (fun x => c * Real.cosh (μ * x)) MeasureTheory.volume 0 s := Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 := intervalIntegral.norm_integral_le_abs_of_norm_le (f := g) (Eventually.of_forall fun τ => hg τ) hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hi] at h2
  refine h2.trans ?_
  have h3 : |Real.sinh (μ * s)| ≤ Real.cosh (μ * s) :=
    abs_le.2 ⟨by linarith [Real.cosh_add_sinh (μ * s), Real.exp_pos (μ * s)], (Real.sinh_lt_cosh _).le⟩
  simp only [mul_zero, Real.sinh_zero, zero_div, sub_zero]
  rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hμ]
  gcongr

variable [CompleteSpace E]

theorem GoodField.exists_solution_zero (h : GoodField f K M) (z : E) : ∃ γ : ℝ → E, γ 0 = z ∧ ∀ s, HasDerivAt γ (f s (γ s)) s := by
  set μ : ℝ := 2 * K + 1 with hμd
  have hK : (0 : ℝ) ≤ K := K.2
  have hμ : 0 < μ := by positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.bdd 0)
  have hch : ∀ s, 1 ≤ Real.cosh (μ * s) := fun s => Real.one_le_cosh _
  have hch0 : ∀ s, 0 < Real.cosh (μ * s) := fun s => Real.cosh_pos _
  -- the integrand
  have hgc : ∀ u : ℝ →ᵇ E, Continuous fun τ => f τ (Real.cosh (μ * τ) • u τ) := fun u =>
    h.cont.comp (continuous_id.prodMk (Continuous.smul (by fun_prop) u.continuous))
  have hgb : ∀ (u : ℝ →ᵇ E) (τ : ℝ), ‖f τ (Real.cosh (μ * τ) • u τ)‖ ≤ (M + K * ‖u‖) * Real.cosh (μ * τ) := fun u τ => by
    have h1 := h.norm_le τ (Real.cosh (μ * τ) • u τ)
    rw [norm_smul, Real.norm_of_nonneg (hch0 τ).le] at h1
    have h2 := u.norm_coe_le_norm τ
    have h3 : K * (Real.cosh (μ * τ) * ‖u τ‖) ≤ K * (Real.cosh (μ * τ) * ‖u‖) := by gcongr
    nlinarith [hch τ]
  have hint : ∀ u : ℝ →ᵇ E, Continuous fun s => ∫ τ in (0 : ℝ)..s, f τ (Real.cosh (μ * τ) • u τ) := fun u =>
    intervalIntegral.continuous_primitive (fun a b => (hgc u).intervalIntegrable a b) 0
  let Ψ : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => (Real.cosh (μ * s))⁻¹ • (z + ∫ τ in (0 : ℝ)..s, f τ (Real.cosh (μ * τ) • u τ)))
    (Continuous.smul (Continuous.inv₀ (by fun_prop) fun s => (hch0 s).ne') (continuous_const.add (hint u))) (‖z‖ + (M + K * ‖u‖) / μ) (fun s => by
      have h1 := abs_integral_cosh_le hμ (by positivity) (hgb u) s
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hch0 s).le, inv_mul_le_iff₀ (hch0 s)]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖z‖ ≤ Real.cosh (μ * s) * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) (hch s)
      calc _ ≤ Real.cosh (μ * s) * ‖z‖ + (M + K * ‖u‖) * Real.cosh (μ * s) / μ := add_le_add h2 h1
        _ = _ := by ring)
  have hΨ : ∀ u s, Ψ u s = (Real.cosh (μ * s))⁻¹ • (z + ∫ τ in (0 : ℝ)..s, f τ (Real.cosh (μ * τ) • u τ)) := fun u s => rfl
  have hcon : ContractingWith (1 / 2) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro s
    rw [hΨ, hΨ, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((hgc u).intervalIntegrable _ _) ((hgc v).intervalIntegrable _ _),
      norm_smul, norm_inv, Real.norm_of_nonneg (hch0 s).le, inv_mul_le_iff₀ (hch0 s)]
    have h1 := abs_integral_cosh_le (g := fun τ => f τ (Real.cosh (μ * τ) • u τ) - f τ (Real.cosh (μ * τ) • v τ)) (c := K * dist u v) hμ (by positivity) (fun τ => by
      refine (h.norm_sub_le τ _ _).trans ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hch0 τ).le, ← dist_eq_norm, mul_assoc, mul_comm (dist u v)]
      gcongr
      exact u.dist_coe_le_dist τ) s
    refine h1.trans ?_
    rw [div_le_iff₀ hμ]
    have h2 : 0 ≤ Real.cosh (μ * s) * dist u v := mul_nonneg (hch0 s).le dist_nonneg
    push_cast
    have h3 : Real.cosh (μ * s) * (1 / 2 * dist u v) * μ = Real.cosh (μ * s) * dist u v * (K + 1 / 2) := by rw [hμd]; ring
    rw [h3]
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, Ψ u = u := ⟨_, hcon.fixedPoint_isFixedPt⟩
  have hγ : ∀ s, Real.cosh (μ * s) • u s = z + ∫ τ in (0 : ℝ)..s, f τ (Real.cosh (μ * τ) • u τ) := fun s => by
    conv_lhs => rw [← hu, hΨ]
    rw [smul_smul, mul_inv_cancel₀ (hch0 s).ne', one_smul]
  refine ⟨fun s => Real.cosh (μ * s) • u s, ?_, fun s => ?_⟩
  · change Real.cosh (μ * 0) • u 0 = z
    rw [hγ 0]; simp
  · have h1 := (intervalIntegral.integral_hasDerivAt_right ((hgc u).intervalIntegrable 0 s) ((hgc u).stronglyMeasurableAtFilter _ _) (hgc u).continuousAt).const_add z
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ)

theorem GoodField.exists_solution (h : GoodField f K M) (t : ℝ) (z : E) : ∃ γ : ℝ → E, γ t = z ∧ ∀ s, HasDerivAt γ (f s (γ s)) s := by
  have h' : GoodField (fun s => f (t + s)) K M := ⟨h.cont.comp (by fun_prop : Continuous fun q : ℝ × E => (t + q.1, q.2)), fun s => h.lip _, fun s => h.bdd _⟩
  obtain ⟨γ, h0, h1⟩ := h'.exists_solution_zero z
  refine ⟨fun s => γ (s - t), by simpa using h0, fun s => ?_⟩
  have h2 := (h1 (s - t)).scomp s ((hasDerivAt_id s).sub_const t)
  exact h2.congr_deriv (by simp)

open Classical in
/-- The solution of `γ' = f(s, γ)` with `γ t = z`. -/
noncomputable def traj (f : ℝ → E → E) (t : ℝ) (z : E) : ℝ → E :=
  if h : ∃ γ : ℝ → E, γ t = z ∧ ∀ s, HasDerivAt γ (f s (γ s)) s then h.choose else fun _ => z

namespace GoodField

variable (h : GoodField f K M)
include h

theorem traj_self (t : ℝ) (z : E) : traj f t z t = z := by
  have h1 := h.exists_solution t z
  rw [traj, dif_pos h1]
  exact h1.choose_spec.1

theorem hasDerivAt_traj (t : ℝ) (z : E) (s : ℝ) : HasDerivAt (traj f t z) (f s (traj f t z s)) s := by
  have h1 := h.exists_solution t z
  rw [traj, dif_pos h1]
  exact h1.choose_spec.2 s

omit [CompleteSpace E] in
/-- Two solutions of nearby equations. -/
theorem stab {γ₁ γ₂ γ₂' : ℝ → E} {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ s, HasDerivAt γ₁ (f s (γ₁ s)) s) (h2 : ∀ s, HasDerivAt γ₂ (γ₂' s) s)
    (h3 : ∀ s, ‖f s (γ₂ s) - γ₂' s‖ ≤ c) (t s : ℝ) : ‖γ₁ s - γ₂ s‖ ≤ Real.exp (K * |s - t|) * (‖γ₁ t - γ₂ t‖ + c * |s - t|) := by
  refine gron_abs (f := fun s => γ₁ s - γ₂ s) K.2 hc (fun s => (h1 s).sub (h2 s)) (fun s _ => ?_)
  calc _ = ‖(f s (γ₁ s) - f s (γ₂ s)) + (f s (γ₂ s) - γ₂' s)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h.norm_sub_le s _ _) (h3 s))

omit [CompleteSpace E] in
/-- Two solutions of nearby equations, backward in time, with a source that depends on time. -/
theorem stab_back {γ₁ γ₂ γ₂' : ℝ → E} {I I' : ℝ → ℝ} (hI : ∀ s, HasDerivAt I (I' s) s) (hI0 : ∀ s, 0 ≤ I' s) (h1 : ∀ s, HasDerivAt γ₁ (f s (γ₁ s)) s)
    (h2 : ∀ s, HasDerivAt γ₂ (γ₂' s) s) {t : ℝ} (ht : 0 ≤ t) (h3 : ∀ s ∈ Icc 0 t, ‖f s (γ₂ s) - γ₂' s‖ ≤ I' s) :
    ‖γ₁ 0 - γ₂ 0‖ ≤ Real.exp (K * t) * (‖γ₁ t - γ₂ t‖ + (I t - I 0)) := by
  refine gron_back (f := fun s => γ₁ s - γ₂ s) K.2 (fun s => (h1 s).sub (h2 s)) hI hI0 (fun s hs => ?_) ht
  calc _ = ‖(f s (γ₁ s) - f s (γ₂ s)) + (f s (γ₂ s) - γ₂' s)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h.norm_sub_le s _ _) (h3 s hs))

theorem traj_unique {γ : ℝ → E} (h1 : ∀ s, HasDerivAt γ (f s (γ s)) s) (t : ℝ) : traj f t (γ t) = γ := by
  funext s
  have h2 := h.stab le_rfl (h.hasDerivAt_traj t (γ t)) h1 (fun s => by simp) t s
  rw [h.traj_self] at h2
  simpa [sub_eq_zero] using h2

theorem traj_traj (t s : ℝ) (z : E) : traj f s (traj f t z s) = traj f t z := h.traj_unique (h.hasDerivAt_traj t z) s

theorem norm_traj_sub_le (t s : ℝ) (z z' : E) : ‖traj f t z s - traj f t z' s‖ ≤ Real.exp (K * |s - t|) * ‖z - z'‖ := by
  have h2 := h.stab le_rfl (h.hasDerivAt_traj t z) (h.hasDerivAt_traj t z') (fun s => by simp) t s
  simpa [h.traj_self] using h2

theorem norm_traj_sub_self_le (t s : ℝ) (z : E) : ‖traj f t z s - z‖ ≤ Real.exp (K * |s - t|) * ((M + K * ‖z‖) * |s - t|) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.bdd 0)
  have h2 := h.stab (γ₂ := fun _ => z) (γ₂' := fun _ => 0) (c := M + K * ‖z‖) (by positivity) (h.hasDerivAt_traj t z) (fun s => hasDerivAt_const s z)
    (fun s => by simpa using h.norm_le s z) t s
  simpa [h.traj_self] using h2

/-- The backward flow is continuous. -/
theorem continuous_traj (s : ℝ) : Continuous fun q : ℝ × E => traj f q.1 q.2 s := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  have h1 : ∀ q : ℝ × E, ‖traj f q.1 q.2 s - traj f t₀ z₀ s‖ ≤ Real.exp (K * |s - t₀|) *
      (Real.exp (K * |t₀ - q.1|) * ‖q.2 - z₀‖ + Real.exp (K * |t₀ - q.1|) * ((M + K * ‖z₀‖) * |t₀ - q.1|)) := fun ⟨t, z⟩ => by
    have h2 := h.norm_traj_sub_le t₀ s (traj f t z t₀) z₀
    rw [h.traj_traj] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    calc _ = ‖(traj f t z t₀ - traj f t z₀ t₀) + (traj f t z₀ t₀ - z₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h.norm_traj_sub_le _ _ _ _) (h.norm_traj_sub_self_le _ _ _))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun q => norm_nonneg _) h1 ?_)
  have h3 : Continuous fun q : ℝ × E => Real.exp (K * |s - t₀|) *
      (Real.exp (K * |t₀ - q.1|) * ‖q.2 - z₀‖ + Real.exp (K * |t₀ - q.1|) * ((M + K * ‖z₀‖) * |t₀ - q.1|)) := by fun_prop
  simpa using h3.tendsto (t₀, z₀)

end GoodField

/-- The backward flow is continuous, also in a parameter `p`. -/
theorem continuous_traj_param {f : ℝ → ℝ → E → E} {K : ℝ → ℝ≥0} {M : ℝ → ℝ} (h : ∀ p, GoodField (f p) (K p) (M p)) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ p p' s z, ‖f p s z - f p' s z‖ ≤ C * |p - p'|) (s : ℝ) : Continuous fun q : ℝ × ℝ × E => traj (f q.1) q.2.1 q.2.2 s := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, t₀, z₀⟩
  have h1 : ∀ q : ℝ × ℝ × E, ‖traj (f q.1) q.2.1 q.2.2 s - traj (f p₀) t₀ z₀ s‖ ≤
      Real.exp (K p₀ * |s - q.2.1|) * (C * |p₀ - q.1| * |s - q.2.1|) + ‖traj (f p₀) q.2.1 q.2.2 s - traj (f p₀) t₀ z₀ s‖ := fun ⟨p, t, z⟩ => by
    have h2 := (h p₀).stab (γ₂ := traj (f p) t z) (c := C * |p₀ - p|) (by positivity) ((h p₀).hasDerivAt_traj t z) ((h p).hasDerivAt_traj t z)
      (fun s => hp _ _ _ _) t s
    rw [(h p₀).traj_self, (h p).traj_self, sub_self, norm_zero, zero_add, norm_sub_rev] at h2
    calc _ = ‖(traj (f p) t z s - traj (f p₀) t z s) + (traj (f p₀) t z s - traj (f p₀) t₀ z₀ s)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 le_rfl)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun q => norm_nonneg _) h1 ?_)
  have h3 : Continuous fun q : ℝ × ℝ × E => Real.exp (K p₀ * |s - q.2.1|) * (C * |p₀ - q.1| * |s - q.2.1|) := by fun_prop
  have h4 : Continuous fun q : ℝ × ℝ × E => ‖traj (f p₀) q.2.1 q.2.2 s - traj (f p₀) t₀ z₀ s‖ :=
    ((((h p₀).continuous_traj s).comp continuous_snd).sub continuous_const).norm
  have h5 := (h3.add h4).tendsto (p₀, t₀, z₀)
  simpa [Pi.add_def] using h5

end WeibelThreshold.OptExist
