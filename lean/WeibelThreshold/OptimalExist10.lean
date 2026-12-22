-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist10.lean - the fields of the fixed point are continuously differentiable and solve the wave equation
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist9

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Transport along straight lines -/

/-- Continuous partial derivatives give a `C¹` function. -/
theorem contDiff_of_partials {f f₁ f₂ : ℝ → ℝ → ℝ} (h1 : ∀ t x, HasDerivAt (fun s => f s x) (f₁ t x) t) (h2 : ∀ t x, HasDerivAt (f t) (f₂ t x) x)
    (c1 : Continuous (Function.uncurry f₁)) (c2 : Continuous (Function.uncurry f₂)) : ContDiff ℝ 1 (Function.uncurry f) := by
  have e1 : Continuous fun q : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (f₁ q.1 q.2) := by
    refine continuous_clm_apply.2 fun r => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    exact c1.const_smul r
  have e2 : Continuous fun q : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (f₂ q.1 q.2) := by
    refine continuous_clm_apply.2 fun r => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    exact c2.const_smul r
  refine contDiff_one_iff_hasFDerivAt.2 ⟨fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (f₁ q.1 q.2)).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight (f₂ q.1 q.2)), ?_, fun q => ?_⟩
  · refine continuous_clm_apply.2 fun ⟨r, s⟩ => ?_
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    exact (c1.const_smul r).add (c2.const_smul s)
  · exact (hasStrictFDerivAt_uncurry_coprod (u := q) (f := f) (f₁ := fun t x => (1 : ℝ →L[ℝ] ℝ).smulRight (f₁ t x)) (f₂ := fun t x => (1 : ℝ →L[ℝ] ℝ).smulRight (f₂ t x))
      (Eventually.of_forall fun v => (h1 v.1 v.2).hasFDerivAt) (Eventually.of_forall fun v => (h2 v.1 v.2).hasFDerivAt) e1.continuousAt e2.continuousAt).hasFDerivAt

/-- The derivative from a quadratic remainder, in one dimension. -/
theorem hasDerivAt_of_quad {f : ℝ → ℝ} {m B x : ℝ} (h : ∀ k : ℝ, |f (x + k) - f x - k * m| ≤ B * k ^ 2) : HasDerivAt f m x := by
  have h1 : HasFDerivAt f ((1 : ℝ →L[ℝ] ℝ).smulRight m) x := hasFDerivAt_of_quad (B := B) fun k => by
    simpa [sq_abs] using h k
  exact h1.hasDerivAt.congr_deriv (by simp)

/-- A source with a derivative in space and a uniform quadratic remainder. -/
structure Srce (S Sx : ℝ → ℝ → ℝ) (q : ℝ) : Prop where
  cont : Continuous (Function.uncurry S)
  contx : Continuous (Function.uncurry Sx)
  quad : ∀ s y h, |S s (y + h) - S s y - h * Sx s y| ≤ q * h ^ 2

/-- The solution of `∂ₜu = σ ∂ₓu + S` with `u(0, x) = e x`. -/
noncomputable def tr (σ : ℝ) (e : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := e (x + σ * t) + ∫ s in (0 : ℝ)..t, S s (x + σ * (t - s))

section
variable {S Sx : ℝ → ℝ → ℝ} {q σ : ℝ} (hS : Srce S Sx q) {e e' : ℝ → ℝ} (he : ∀ x, HasDerivAt e (e' x) x) (he' : Continuous e')
include hS

theorem Srce.continuous_tr {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Function.uncurry (tr σ f S)) ∧ Continuous (Function.uncurry (tr σ f Sx)) := by
  have h : ∀ R : ℝ → ℝ → ℝ, Continuous (Function.uncurry R) → Continuous (Function.uncurry (tr σ f R)) := fun R hR => by
    refine Continuous.add (hf.comp (by fun_prop)) ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × ℝ) s => R s (q.2 + σ * (q.1 - s)))
      (hR.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2 + σ * (p.1.1 - p.2)))) continuous_fst
  exact ⟨h S hS.cont, h Sx hS.contx⟩

include he

/-- The derivative in space. -/
theorem Srce.hasDerivAt_x (t x : ℝ) : HasDerivAt (tr σ e S t) (tr σ e' Sx t x) x := by
  have hi : ∀ (R : ℝ → ℝ → ℝ), Continuous (Function.uncurry R) → ∀ y, IntervalIntegrable (fun s => R s (y + σ * (t - s))) volume 0 t := fun R hR y =>
    (hR.comp (by fun_prop : Continuous fun s : ℝ => (s, y + σ * (t - s)))).intervalIntegrable _ _
  have h1 : HasDerivAt (fun y => ∫ s in (0 : ℝ)..t, S s (y + σ * (t - s))) (∫ s in (0 : ℝ)..t, Sx s (x + σ * (t - s))) x := by
    refine hasDerivAt_of_quad (B := q * |t|) fun k => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi S hS.cont _) (hi S hS.cont _),
      ← intervalIntegral.integral_sub ((hi S hS.cont _).sub (hi S hS.cont _)) ((hi Sx hS.contx _).const_mul k)]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := q * k ^ 2)
      (f := fun s => S s (x + k + σ * (t - s)) - S s (x + σ * (t - s)) - k * Sx s (x + σ * (t - s))) (fun s _ => by
        have h3 := hS.quad s (x + σ * (t - s)) k
        rw [show x + σ * (t - s) + k = x + k + σ * (t - s) by ring] at h3
        exact h3)
    rw [sub_zero] at h2
    exact h2.trans (le_of_eq (by ring))
  exact ((he _).comp_add_const x (σ * t)).add h1

include he'

/-- The derivative in time. -/
theorem Srce.hasDerivAt_t (t x : ℝ) : HasDerivAt (fun s => tr σ e S s x) (σ * tr σ e' Sx t x + S t x) t := by
  -- in the variables `(t, ξ)` with `ξ = x + σ t`
  let U : ℝ → ℝ → ℝ := fun t ξ => e ξ + ∫ s in (0 : ℝ)..t, S s (ξ - σ * s)
  let Ux : ℝ → ℝ → ℝ := fun t ξ => e' ξ + ∫ s in (0 : ℝ)..t, Sx s (ξ - σ * s)
  have hc : ∀ (R : ℝ → ℝ → ℝ), Continuous (Function.uncurry R) → Continuous fun p : ℝ × ℝ => R p.1 (p.2 - σ * p.1) := fun R hR =>
    hR.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 - σ * p.1))
  have hU : ∀ t x, tr σ e S t x = U t (x + σ * t) := fun t x => by
    simp only [tr, U]
    congr 2
    funext s
    congr 1
    ring
  have hUx : ∀ t x, tr σ e' Sx t x = Ux t (x + σ * t) := fun t x => by
    simp only [tr, Ux]
    congr 2
    funext s
    congr 1
    ring
  have d1 : ∀ t ξ, HasDerivAt (fun s => U s ξ) (S t (ξ - σ * t)) t := fun t ξ => by
    have h1 : Continuous fun s => S s (ξ - σ * s) := (hc S hS.cont).comp (by fun_prop : Continuous fun s : ℝ => (s, ξ))
    exact (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _) (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).const_add _
  have d2 : ∀ t ξ, HasDerivAt (U t) (Ux t ξ) ξ := fun t ξ => by
    have h1 := hS.hasDerivAt_x (σ := σ) he t (ξ - σ * t)
    have h2 := h1.comp_sub_const ξ (σ * t)
    rw [hUx, sub_add_cancel] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun ξ' => ?_)
    simp only [hU, sub_add_cancel]
  have c2 : Continuous (Function.uncurry Ux) := by
    have h1 := (hS.continuous_tr (σ := σ) he').2.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 - σ * p.1))
    refine h1.congr fun p => ?_
    simp only [Function.comp, Function.uncurry, hUx, sub_add_cancel]
  have hU1 : ContDiff ℝ 1 (Function.uncurry U) := contDiff_of_partials d1 d2 (hc S hS.cont) c2
  have h3 : HasFDerivAt (Function.uncurry U) (fderiv ℝ (Function.uncurry U) (t, x + σ * t)) (t, x + σ * t) :=
    (hU1.differentiable (by norm_num) _).hasFDerivAt
  have p1 : fderiv ℝ (Function.uncurry U) (t, x + σ * t) (1, 0) = S t x := by
    have h4 := h3.comp_hasDerivAt (f := fun s => (s, x + σ * t)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x + σ * t)))
    have h5 := h4.unique (d1 t (x + σ * t))
    rwa [add_sub_cancel_right] at h5
  have p2 : fderiv ℝ (Function.uncurry U) (t, x + σ * t) (0, 1) = Ux t (x + σ * t) := by
    have h4 := h3.comp_hasDerivAt (f := fun ξ => (t, ξ)) (x + σ * t) ((hasDerivAt_const (x + σ * t) t).prodMk (hasDerivAt_id (x + σ * t)))
    exact h4.unique (d2 t (x + σ * t))
  have h6 : HasDerivAt (fun s : ℝ => (s, x + σ * s)) (1, σ) t := by
    have h7 : HasDerivAt (fun s : ℝ => x + σ * s) σ t := by simpa using ((hasDerivAt_id t).const_mul σ).const_add x
    exact (hasDerivAt_id t).prodMk h7
  have h8 := h3.comp_hasDerivAt (f := fun s => (s, x + σ * s)) t h6
  have h9 : ((1, σ) : ℝ × ℝ) = (1, 0) + σ • (0, 1) := by simp
  rw [h9, map_add, map_smul, p1, p2, ← hUx, smul_eq_mul, add_comm] at h8
  refine h8.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [hU, Function.comp, Function.uncurry]

theorem Srce.contDiff_tr : ContDiff ℝ 1 (Function.uncurry (tr σ e S)) := by
  have h1 := (hS.continuous_tr (σ := σ) he').2
  exact contDiff_of_partials (fun t x => hS.hasDerivAt_t he he' t x) (fun t x => hS.hasDerivAt_x he t x) ((continuous_const.mul h1).add hS.cont) h1

end

/-- The derivative of a function with a quadratic remainder at every point. -/
theorem exists_deriv_of_qq {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} {q : ℝ} (hf : Continuous (Function.uncurry f)) (h : ∀ p, QQ (f p) q) :
    ∃ f' : X → ℝ → ℝ, Continuous (Function.uncurry f') ∧ ∀ p y k, |f p (y + k) - f p y - k * f' p y| ≤ q * k ^ 2 := by
  choose f' hf' using fun p => (h p).qd
  refine ⟨f', ?_, fun p y k => hf' p y k⟩
  have h1 : Continuous (Function.uncurry fun p y => (1 : ℝ →L[ℝ] ℝ).smulRight (f' p y)) :=
    continuous_of_quad (f := f) (B := fun _ => q) hf continuous_const fun p y k => by simpa [sq_abs] using hf' p y k
  have h2 := h1.clm_apply (continuous_const (y := (1 : ℝ)))
  exact h2.congr fun q => by simp [Function.uncurry]

/-! ### The fields of the fixed point -/

/-- The fields `F` of the class are given by `C¹` functions `V`, with space derivatives `Vx`, and solve the field equations with the sources `S`. -/
structure Reg (T : ℝ) (F S V Vx : ℝ → ℝ → FV) : Prop where
  eq : ∀ t ∈ Icc 0 T, ∀ x, V t x = F t x
  c1 : ∀ j, ContDiff ℝ 1 (Function.uncurry fun t x => V t x j)
  contx : ∀ j, Continuous (Function.uncurry fun t x => Vx t x j)
  dx : ∀ t x j, HasDerivAt (fun y => V t y j) (Vx t x j) x
  dt : ∀ t x j, HasDerivAt (fun s => V s x j) (sig j * Vx t x j + S (cl T t) x j) t
  /-- the space derivative of `A` -/
  dA : ∀ t ∈ Icc 0 T, ∀ x, Vx t x 0 = (F t x 1 - F t x 2) / 2
  /-- the time derivative of `∂ₓE_x` -/
  dE : ∃ Jx : ℝ → ℝ → ℝ, Continuous (Function.uncurry Jx) ∧ (∀ t x, HasDerivAt (fun y => S (cl T t) y 3) (Jx t x) x) ∧ ∀ t x, HasDerivAt (fun s => Vx s x 3) (Jx t x) t

theorem ini_eq (ez ex : ℝ → ℝ) (t x : ℝ) (j : Fin 4) : ini ez ex t x j = (![fun _ => 0, ez, ez, ex] : Fin 4 → ℝ → ℝ) j (x + sig j * t) := by
  fin_cases j <;> simp [ini, sig, sub_eq_add_neg]

section
variable {C T θ β κ₀ μ K₂ η K₀ c₀ : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ}
  (hc : Cfg C T θ (κ₀ * Real.exp (μ * T)) β G v vz g) (ht : Tun C T θ β G g n c₀ κ₀ μ K₂ η K₀)
  {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {ez ex : ℝ → ℝ} (hz : Ini η K₀ ez) (hx : Ini η K₀ ex) {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (hfix : fmap v vz g c₀ T ez ex ρ F = F)
include hc ht hρ hz hx hF hfix

theorem Tun.regular : ∃ V Vx : ℝ → ℝ → FV, Reg T F (src v vz g c₀ F ρ) V Vx := by
  have hT := hc.par.T_nonneg
  have hμ : 0 < μ := by linarith [ht.μ1]
  have hK := ht.K2_nonneg hT
  have hA := ht.adm hc hF
  have hc4 := ht.c4_nonneg
  -- the sources
  have hSc : ∀ j, Continuous (Function.uncurry fun s y => src v vz g c₀ F ρ (cl T s) y j) := fun j =>
    (continuous_apply j).comp (hc.continuous_src hA hρ ((continuous_cl T).comp continuous_fst) continuous_snd fun q => cl_mem hT _)
  have hSq : ∀ j s, QQ (fun y => src v vz g c₀ F ρ (cl T s) y j) (c4 C T θ β G g n c₀ * (1 + K₂ * Real.exp (μ * T))) := fun j s x h k => by
    have hs := cl_mem hT s
    have h1 := hc.src_qq ht.c0 hA hρ (k := K₂ * Real.exp (μ * T)) (by positivity) (hF.qd hT hμ.le hK) hK ht.μ1 hs (fun r hr => hF.qd_t ⟨hr.1, hr.2.trans hs.2⟩) x h k
    refine ((abs_apply_le _ j).trans h1).trans ?_
    have := hs.2
    gcongr
  choose Sx hSx1 hSx2 using fun j => exists_deriv_of_qq (hSc j) (hSq j)
  have hS : ∀ j, Srce (fun s y => src v vz g c₀ F ρ (cl T s) y j) (Sx j) (c4 C T θ β G g n c₀ * (1 + K₂ * Real.exp (μ * T))) := fun j => ⟨hSc j, hSx1 j, hSx2 j⟩
  -- the initial fields
  have hini : ∀ f : ℝ → ℝ, Ini η K₀ f → ∃ f', Continuous f' ∧ ∀ x, HasDerivAt f (f' x) x := fun f hf => by
    obtain ⟨f', h1, h2⟩ := exists_deriv_of_qq (X := Unit) (f := fun _ => f) (hf.cont.comp continuous_snd) fun _ => hf.qq
    exact ⟨f' (), h1.comp (by fun_prop : Continuous fun y : ℝ => ((), y)), fun x => hasDerivAt_of_quad (h2 () x)⟩
  obtain ⟨ez', hz1, hz2⟩ := hini ez hz
  obtain ⟨ex', hx1, hx2⟩ := hini ex hx
  let e : Fin 4 → ℝ → ℝ := ![fun _ => 0, ez, ez, ex]
  let e' : Fin 4 → ℝ → ℝ := ![fun _ => 0, ez', ez', ex']
  have he' : ∀ j, Continuous (e' j) := fun j => by
    fin_cases j
    exacts [continuous_const, hz1, hz1, hx1]
  have he : ∀ j x, HasDerivAt (e j) (e' j x) x := fun j x => by
    fin_cases j
    exacts [hasDerivAt_const x (0 : ℝ), hz2 x, hz2 x, hx2 x]
  let V : ℝ → ℝ → FV := fun t x j => tr (sig j) (e j) (fun s y => src v vz g c₀ F ρ (cl T s) y j) t x
  let Vx : ℝ → ℝ → FV := fun t x j => tr (sig j) (e' j) (Sx j) t x
  have hV : ∀ t ∈ Icc 0 T, ∀ x, V t x = F t x := fun t ht' x => by
    funext j
    conv_rhs => rw [← hfix]
    simp only [V, tr, fmap, cl_eq ht', ini_eq]
    rfl
  have dx : ∀ t x j, HasDerivAt (fun y => V t y j) (Vx t x j) x := fun t x j => (hS j).hasDerivAt_x (he j) t x
  have dt : ∀ t x j, HasDerivAt (fun s => V s x j) (sig j * Vx t x j + src v vz g c₀ F ρ (cl T t) x j) t := fun t x j => (hS j).hasDerivAt_t (he j) (he' j) t x
  have cx : ∀ j, Continuous (Function.uncurry fun t x => Vx t x j) := fun j => ((hS j).continuous_tr (he' j)).2
  -- the derivative of the first source
  have hS0 : ∀ s ∈ Icc 0 T, ∀ x, Sx 0 s x = (Vx s x 1 + Vx s x 2) / 2 := fun s hs x => by
    have h1 : HasDerivAt (fun y => src v vz g c₀ F ρ (cl T s) y 0) (Sx 0 s x) x := hasDerivAt_of_quad (hSx2 0 s x)
    have h2 : HasDerivAt (fun y => (V s y 1 + V s y 2) / 2) ((Vx s x 1 + Vx s x 2) / 2) x := ((dx s x 1).add (dx s x 2)).div_const 2
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    simp only [cl_eq hs, hV s hs]
    rfl
  refine ⟨V, Vx, hV, fun j => (hS j).contDiff_tr (he j) (he' j), cx, dx, dt, fun t ht' x => ?_, Sx 3, hSx1 3, fun t x => hasDerivAt_of_quad (hSx2 3 t x), fun t x => ?_⟩
  · -- both sides are the integral of `(∂ₓr + ∂ₓl)/2`
    have h1 : Vx t x 0 = ∫ s in (0 : ℝ)..t, (Vx s x 1 + Vx s x 2) / 2 := by
      simp only [Vx, tr, e', sig, Matrix.cons_val_zero, zero_mul, add_zero, zero_add]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht'.1] at hs
      exact hS0 s ⟨hs.1, hs.2.trans ht'.2⟩ x
    have h2 : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => (V s x 1 - V s x 2) / 2) ((Vx s x 1 + Vx s x 2) / 2) s := fun s _ => by
      refine (((dt s x 1).sub (dt s x 2)).div_const 2).congr_deriv ?_
      have h3 : src v vz g c₀ F ρ (cl T s) x 1 = src v vz g c₀ F ρ (cl T s) x 2 := rfl
      rw [h3]
      simp only [sig, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      ring
    have hi : Continuous fun s => (Vx s x 1 + Vx s x 2) / 2 :=
      (((cx 1).comp (by fun_prop : Continuous fun s : ℝ => (s, x))).add ((cx 2).comp (by fun_prop : Continuous fun s : ℝ => (s, x)))).div_const 2
    rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (hi.intervalIntegrable _ _), ← hV t ht' x]
    have h4 : V 0 x 1 = V 0 x 2 := by simp [V, tr, e]
    rw [h4]
    ring
  · have h1 : Continuous fun s => Sx 3 s x := (hSx1 3).comp (by fun_prop : Continuous fun s : ℝ => (s, x))
    have h2 := (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t) (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).const_add (ex' x)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [Vx, tr, sig, e']

end

end WeibelThreshold.OptExist
