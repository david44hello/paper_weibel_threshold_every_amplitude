-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist8.lean - the fields from the charge and the current
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist7

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### The field map -/

/-- The integral over time of a source that grows exponentially. -/
theorem int_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {a b μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (h : ∀ s ∈ Icc 0 t, ‖u s‖ ≤ a + b * Real.exp (μ * s)) : ‖∫ s in (0 : ℝ)..t, u s‖ ≤ a * t + b * Real.exp (μ * t) / μ := by
  have h1 : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => a * s + b * (Real.exp (μ * s) / μ)) (a + b * Real.exp (μ * s)) s := fun s _ => by
    have h3 : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * s) * μ) s := by simpa using ((hasDerivAt_id s).const_mul μ).exp
    exact (((hasDerivAt_id s).const_mul a).add ((h3.div_const μ).const_mul b)).congr_deriv (by field_simp)
  have hi : IntervalIntegrable (fun s => a + b * Real.exp (μ * s)) volume 0 t := Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 := intervalIntegral.norm_integral_le_of_norm_le ht (f := u) (g := fun s => a + b * Real.exp (μ * s))
    (Eventually.of_forall fun s hs => h s (Ioc_subset_Icc_self hs)) hi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hi] at h2
  refine h2.trans ?_
  have h3 : 0 ≤ b * (Real.exp (μ * 0) / μ) := by positivity
  rw [mul_zero, zero_add, ← mul_div_assoc]
  linarith

/-- The speeds of the four field components. -/
noncomputable def sig : Fin 4 → ℝ := ![0, 1, -1, 0]

/-- The initial fields, transported with their speeds. -/
noncomputable def ini (ez ex : ℝ → ℝ) (t x : ℝ) : FV := ![0, ez (x + t), ez (x - t), ex x]

/-- The sources of the field equations. -/
noncomputable def src (v vz : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (c₀ : ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (t x : ℝ) : FV :=
  ![(F t x 1 + F t x 2) / 2, c₀ * mom v vz g F ρ vz t x, c₀ * mom v vz g F ρ vz t x, c₀ * mom v vz g F ρ v t x]

/-- The new fields. -/
noncomputable def fmap (v vz : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (c₀ T : ℝ) (ez ex : ℝ → ℝ) (ρ : ℝ → PS n → ℝ) (F : ℝ → ℝ → FV) (t x : ℝ) : FV :=
  fun j => ini ez ex (cl T t) x j + ∫ s in (0 : ℝ)..cl T t, src v vz g c₀ F ρ (cl T s) (x + sig j * (cl T t - s)) j

/-- Initial fields: small, with small Lipschitz constant, and with a quadratic remainder. -/
structure Ini (η K₀ : ℝ) (e : ℝ → ℝ) : Prop where
  cont : Continuous e
  le : ∀ x, |e x| ≤ η
  lip : ∀ x h, |e (x + h) - e x| ≤ η * |h|
  qq : QQ e K₀

/-- Initial densities close to a density `f₀` that does not depend on the position and carries no current. -/
structure Near (η β : ℝ) (G : ℝ → ℝ) (v vz : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (ρ : ℝ → PS n → ℝ) (f₀ : ℝ → Mom (n + 1) → ℝ) : Prop where
  dat : Dat β G ρ
  dat0 : Dat β G fun P (z : PS n) => f₀ P z.2
  near : ∀ P z, |ρ P z - f₀ P z.2| ≤ η * (G P * Real.exp (-β * ‖z.2‖))
  shift : ∀ h P z, |shR h ρ P z - ρ P z| ≤ η * |h| * (G P * Real.exp (-β * ‖z.2‖))
  zero_v : ∫ q : ℝ × Mom (n + 1), v q.2 q.1 * f₀ q.1 q.2 ∂g.prod volume = 0
  zero_vz : ∫ q : ℝ × Mom (n + 1), vz q.2 q.1 * f₀ q.1 q.2 ∂g.prod volume = 0

theorem abs_ini_le {ez ex : ℝ → ℝ} {t x a : ℝ} (ha : 0 ≤ a) (h1 : ∀ y, |ez y| ≤ a) (h2 : |ex x| ≤ a) (j : Fin 4) : |ini ez ex t x j| ≤ a := by
  fin_cases j
  · simpa [ini] using ha
  · simpa [ini] using h1 _
  · simpa [ini] using h1 _
  · simpa [ini] using h2

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ} (hc : Cfg C T θ κ β G v vz g) {c₀ : ℝ} (hc0 : 0 ≤ c₀)

/-- The constants of the source estimates. -/
noncomputable def c3 (C T θ β : ℝ) (G : ℝ → ℝ) (g : Measure ℝ) (n : ℕ) (c₀ : ℝ) : ℝ := 1 + c₀ * (cS C T θ * ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1))))

/-- The constants of the source estimates. -/
noncomputable def c4 (C T θ β : ℝ) (G : ℝ → ℝ) (g : Measure ℝ) (n : ℕ) (c₀ : ℝ) : ℝ := 1 + c₀ * (cQ C T θ * ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1))))

theorem pi4_le {f : FV} {a : ℝ} (h0 : |f 0| ≤ a) (h1 : |f 1| ≤ a) (h2 : |f 2| ≤ a) (h3 : |f 3| ≤ a) : ‖f‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h0)).2 fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3]

include hc hc0

omit hc hc0 in
theorem abs_half_le {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) : |(a + b) / 2| ≤ c := by
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  linarith [abs_add_le a b]

theorem Cfg.src_sub_le {ρ ρ₂ : ℝ → PS n → ℝ} (h₁ : Dat β G ρ) (h₂ : Dat β G ρ₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ₂ : ∀ P z, |ρ P z - ρ₂ P z| ≤ δ * (G P * Real.exp (-β * ‖z.2‖)))
    {F₁ F₂ : ℝ → ℝ → FV} (h1 : Adm κ F₁) (h2 : Adm κ F₂) {d μ t : ℝ} (hd : 0 ≤ d) (hμ : 1 ≤ μ) (ht : t ∈ Icc 0 T)
    (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖F₁ s x - F₂ s x‖ ≤ d * Real.exp (μ * s)) (x : ℝ) :
    ‖src v vz g c₀ F₁ ρ t x - src v vz g c₀ F₂ ρ₂ t x‖ ≤ c3 C T θ β G g n c₀ * (δ + d * Real.exp (μ * t)) := by
  set I := ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1)))
  set D := d * Real.exp (μ * t) with hD
  have hD0 : 0 ≤ D := by positivity
  have h3 := hs t ⟨ht.1, le_rfl⟩ x
  have hm : ∀ φ, Obs C φ → |c₀ * mom v vz g F₁ ρ φ t x - c₀ * mom v vz g F₂ ρ₂ φ t x| ≤ c₀ * (cS C T θ * I) * (δ + D) := fun φ hφ => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    calc _ ≤ c₀ * (cS C T θ * (δ + D) * I) := mul_le_mul_of_nonneg_left (hc.mom_sub_le h₁ hφ h₂ hδ hρ₂ h1 h2 hd hμ ht hs x) hc0
      _ = _ := by ring
  have hle : c₀ * (cS C T θ * I) * (δ + D) ≤ c3 C T θ β G g n c₀ * (δ + D) := by
    unfold c3
    gcongr
    linarith
  have hpos : 0 ≤ c₀ * (cS C T θ * I) * (δ + D) := (abs_nonneg _).trans (hm vz hc.vel.obs_vz)
  have hz := (hm vz hc.vel.obs_vz).trans hle
  refine pi4_le ?_ hz hz ((hm v hc.vel.obs_v).trans hle)
  change |(F₁ t x 1 + F₁ t x 2) / 2 - (F₂ t x 1 + F₂ t x 2) / 2| ≤ _
  rw [show (F₁ t x 1 + F₁ t x 2) / 2 - (F₂ t x 1 + F₂ t x 2) / 2 = ((F₁ t x 1 - F₂ t x 1) + (F₁ t x 2 - F₂ t x 2)) / 2 by ring]
  refine (abs_half_le ((abs_apply_le (F₁ t x - F₂ t x) 1).trans h3) ((abs_apply_le (F₁ t x - F₂ t x) 2).trans h3)).trans ?_
  unfold c3
  linarith

omit hc0 in
theorem Cfg.src_shift {F : ℝ → ℝ → FV} (hF : Adm κ F) {ρ : ℝ → PS n → ℝ} (h t x : ℝ) :
    src v vz g c₀ (shF h F) (shR h ρ) t x = src v vz g c₀ F ρ t (x + h) := by
  unfold src
  rw [hc.mom_shift hF, hc.mom_shift hF]
  rfl

omit hc0 in
theorem Cfg.continuous_src {F : ℝ → ℝ → FV} (hF : Adm κ F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {τ ξ : X → ℝ} (hτ : Continuous τ) (hξ : Continuous ξ) (h01 : ∀ a, τ a ∈ Icc 0 T) : Continuous fun a => src v vz g c₀ F ρ (τ a) (ξ a) := by
  have h1 := hc.continuous_mom hF hρ hc.vel.obs_vz hτ hξ h01
  have h2 := hc.continuous_mom hF hρ hc.vel.obs_v hτ hξ h01
  have h3 : ∀ i, Continuous fun a => F (τ a) (ξ a) i := fun i => (continuous_apply i).comp (hF.cont.comp (hτ.prodMk hξ))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((h3 1).add (h3 2)).div_const 2
  · exact h1.const_mul c₀
  · exact h1.const_mul c₀
  · exact h2.const_mul c₀

theorem Cfg.src_qq {F : ℝ → ℝ → FV} (hF : Adm κ F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {k K₂ μ : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) (hK : 0 ≤ K₂) (hμ : 1 ≤ μ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hQt : ∀ s ∈ Icc 0 t, QD (F s) (K₂ * Real.exp (μ * s))) :
    QQ (src v vz g c₀ F ρ t) (c4 C T θ β G g n c₀ * (1 + K₂ * Real.exp (μ * t))) := by
  intro x h k'
  set I := ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1)))
  set Q := K₂ * Real.exp (μ * t)
  have hQ0 : 0 ≤ Q := by positivity
  set N := |h| * |k'| * (|h| + |k'|)
  have hN : 0 ≤ N := by positivity
  have hm : ∀ φ, Obs C φ → |k' * (c₀ * mom v vz g F ρ φ t (x + h) - c₀ * mom v vz g F ρ φ t x) - h * (c₀ * mom v vz g F ρ φ t (x + k') - c₀ * mom v vz g F ρ φ t x)|
      ≤ c₀ * (cQ C T θ * I) * (1 + Q) * N := fun φ hφ => by
    have h1 := hc.mom_qq hF hρ hφ hk hQ hK hμ ht hQt x h k'
    rw [show k' * (c₀ * mom v vz g F ρ φ t (x + h) - c₀ * mom v vz g F ρ φ t x) - h * (c₀ * mom v vz g F ρ φ t (x + k') - c₀ * mom v vz g F ρ φ t x)
      = c₀ * (k' * (mom v vz g F ρ φ t (x + h) - mom v vz g F ρ φ t x) - h * (mom v vz g F ρ φ t (x + k') - mom v vz g F ρ φ t x)) by ring, abs_mul, abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left h1 hc0).trans (le_of_eq (by ring))
  have hle : c₀ * (cQ C T θ * I) * (1 + Q) * N ≤ c4 C T θ β G g n c₀ * (1 + Q) * N := by
    unfold c4
    gcongr
    linarith
  have hpos : 0 ≤ c₀ * (cQ C T θ * I) * (1 + Q) * N := (abs_nonneg _).trans (hm vz hc.vel.obs_vz)
  have hz := (hm vz hc.vel.obs_vz).trans hle
  refine pi4_le ?_ hz hz ((hm v hc.vel.obs_v).trans hle)
  have h1 := (hQt t ⟨ht.1, le_rfl⟩).qq x h k'
  have h2 : ∀ i, |k' * (F t (x + h) i - F t x i) - h * (F t (x + k') i - F t x i)| ≤ Q * N := fun i =>
    (abs_apply_le (k' • (F t (x + h) - F t x) - h • (F t (x + k') - F t x)) i).trans h1
  change |k' * ((F t (x + h) 1 + F t (x + h) 2) / 2 - (F t x 1 + F t x 2) / 2) - h * ((F t (x + k') 1 + F t (x + k') 2) / 2 - (F t x 1 + F t x 2) / 2)| ≤ _
  rw [show k' * ((F t (x + h) 1 + F t (x + h) 2) / 2 - (F t x 1 + F t x 2) / 2) - h * ((F t (x + k') 1 + F t (x + k') 2) / 2 - (F t x 1 + F t x 2) / 2)
    = ((k' * (F t (x + h) 1 - F t x 1) - h * (F t (x + k') 1 - F t x 1)) + (k' * (F t (x + h) 2 - F t x 2) - h * (F t (x + k') 2 - F t x 2))) / 2 by ring]
  refine (abs_half_le (h2 1) (h2 2)).trans ?_
  unfold c4
  nlinarith [mul_nonneg hQ0 hN]

end

end WeibelThreshold.OptExist
