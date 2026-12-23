-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist6.lean - charge and current for given fields: stability, regularity, symmetries
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist5

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Quadratic remainders without the derivative -/

/-- The condition of a quadratic remainder, written without the derivative. It is linear in `f` and stable under limits. -/
def QQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (q : ℝ) : Prop :=
  ∀ x h k : ℝ, ‖k • (f (x + h) - f x) - h • (f (x + k) - f x)‖ ≤ q * (|h| * |k| * (|h| + |k|))

theorem QD.qq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {q : ℝ} (hf : QD f q) : QQ f q := fun x h k => by
  obtain ⟨m, hm⟩ := hf x
  calc _ = ‖k • (f (x + h) - f x - h • m) - h • (f (x + k) - f x - k • m)‖ := by
        congr 1
        rw [smul_sub k (f (x + h) - f x), smul_sub h (f (x + k) - f x), smul_smul, smul_smul, mul_comm k h]
        abel
    _ ≤ |k| * (q * h ^ 2) + |h| * (q * k ^ 2) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hm h) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hm k) (abs_nonneg _))
    _ = _ := by rw [← sq_abs h, ← sq_abs k]; ring

theorem QQ.qd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {q : ℝ} (hf : QQ f q) : QD f q := by
  intro x
  -- difference quotients
  let Q : ℝ → E := fun k => k⁻¹ • (f (x + k) - f x)
  have hQ : ∀ h k : ℝ, k ≠ 0 → ‖f (x + h) - f x - h • Q k‖ ≤ q * (|h| * (|h| + |k|)) := fun h k hk => by
    have h1 := hf x h k
    have h2 : f (x + h) - f x - h • Q k = k⁻¹ • (k • (f (x + h) - f x) - h • (f (x + k) - f x)) := by
      change _ - h • (k⁻¹ • (f (x + k) - f x)) = _
      rw [smul_sub k⁻¹ (k • _), smul_smul k⁻¹ k, inv_mul_cancel₀ hk, one_smul, smul_smul, smul_smul, mul_comm h]
    rw [h2, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hk)]
    exact h1.trans (le_of_eq (by ring))
  have hq : 0 ≤ q := by
    have h1 := (norm_nonneg _).trans (hf x 1 1)
    norm_num at h1
    linarith
  let u : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hu : ∀ j, 0 < u j := fun j => Nat.one_div_pos_of_nat
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq fun j => Q (u j) := by
    refine cauchySeq_of_le_tendsto_0 (fun j => q * (u j + u j)) (fun i j N hi hj => ?_) ?_
    · have h1 := hQ (u i) (u j) (hu j).ne'
      have h2 : Q (u i) - Q (u j) = (u i)⁻¹ • (f (x + u i) - f x - u i • Q (u j)) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ (hu i).ne', one_smul]
      rw [dist_eq_norm, h2, norm_smul, norm_inv, Real.norm_of_nonneg (hu i).le, inv_mul_le_iff₀ (hu i)]
      refine h1.trans ?_
      rw [abs_of_pos (hu i), abs_of_pos (hu j)]
      have h3 : u i ≤ u N := Nat.one_div_le_one_div hi
      have h4 : u j ≤ u N := Nat.one_div_le_one_div hj
      have h5 := (hu i).le
      calc q * (u i * (u i + u j)) = u i * (q * (u i + u j)) := by ring
        _ ≤ _ := by gcongr
    · simpa using (hu0.add hu0).const_mul q
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨m, fun h => ?_⟩
  have h1 : Tendsto (fun j => ‖f (x + h) - f x - h • Q (u j)‖) atTop (𝓝 ‖f (x + h) - f x - h • m‖) := (tendsto_const_nhds.sub (hm.const_smul h)).norm
  have h2 : Tendsto (fun j => q * (|h| * (|h| + |u j|))) atTop (𝓝 (q * (|h| * (|h| + |0|)))) :=
    (((hu0.abs).const_add |h|).const_mul |h|).const_mul q
  refine (le_of_tendsto_of_tendsto' h1 h2 fun j => hQ h (u j) (hu j).ne').trans (le_of_eq ?_)
  rw [abs_zero, add_zero, ← sq, sq_abs]

/-! ### Symmetries of the flow -/

theorem traj_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E → E} {K K' : ℝ≥0} {M M' : ℝ}
    (h : GoodField f K M) (h' : GoodField f' K' M') (R : E →L[ℝ] E) (c : E) (hR : ∀ s z, f' s (R z + c) = R (f s z)) (t s : ℝ) (z : E) :
    traj f' t (R z + c) s = R (traj f t z s) + c := by
  have h1 : ∀ s, HasDerivAt (fun s => R (traj f t z s) + c) (f' s (R (traj f t z s) + c)) s := fun s => by
    rw [hR]
    exact ((R.hasFDerivAt).comp_hasDerivAt s (h.hasDerivAt_traj t z s)).add_const c
  have h2 := h'.traj_unique h1 t
  simp only [h.traj_self] at h2
  rw [h2]

/-- Translation of the fields. -/
def shF (h : ℝ) (F : ℝ → ℝ → FV) : ℝ → ℝ → FV := fun t x => F t (x + h)

/-- Translation of the density. -/
def shR (h : ℝ) (ρ : ℝ → PS n → ℝ) : ℝ → PS n → ℝ := fun P z => ρ P (z + (h, 0))

theorem Adm.shift {κ : ℝ} {F : ℝ → ℝ → FV} (hF : Adm κ F) (h : ℝ) : Adm κ (shF h F) where
  cont := hF.cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.2 + h))
  le t x := hF.le _ _
  lip t x y := by simpa [shF] using hF.lip t (x + h) (y + h)

theorem snd_shift (z : PS n) (h : ℝ) : (z + ((h, 0) : PS n)).2 = z.2 := add_zero z.2

theorem Dat.shift {β : ℝ} {G : ℝ → ℝ} {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) (h : ℝ) : Dat β G (shR h ρ) where
  cont := hρ.cont.comp (by fun_prop : Continuous fun q : ℝ × PS n => (q.1, q.2 + (h, 0)))
  smooth P := (hρ.smooth P).comp (contDiff_id.add contDiff_const)
  le0 P z := by
    have h1 := hρ.le0 P (z + (h, 0))
    rw [snd_shift] at h1
    exact h1
  le1 P z := by
    have h1 : fderiv ℝ (shR h ρ P) z = fderiv ℝ (ρ P) (z + (h, 0)) := fderiv_comp_add_right (𝕜 := ℝ) (f := ρ P) (x := z) (h, 0)
    have h2 := hρ.le1 P (z + (h, 0))
    rw [snd_shift] at h2
    rw [h1]
    exact h2
  le2 P z := by
    have h1 : fderiv ℝ (shR h ρ P) = fun z => fderiv ℝ (ρ P) (z + (h, 0)) := funext fun z => fderiv_comp_add_right (𝕜 := ℝ) (f := ρ P) (x := z) (h, 0)
    have h2 : fderiv ℝ (fun z => fderiv ℝ (ρ P) (z + (h, 0))) z = fderiv ℝ (fderiv ℝ (ρ P)) (z + (h, 0)) :=
      fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (ρ P)) (x := z) (h, 0)
    have h3 := hρ.le2 P (z + (h, 0))
    rw [snd_shift] at h3
    rw [h1, h2]
    exact h3

/-- The moment of `φ` for given fields. -/
noncomputable def mom (v vz : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) (F : ℝ → ℝ → FV) (ρ : ℝ → PS n → ℝ) (φ : Mom (n + 1) → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ q, psi v vz F ρ φ t x q ∂g.prod volume

/-- The assumptions on the constants and on the distribution of the canonical momentum. -/
structure Cfg (C T θ κ β : ℝ) (G : ℝ → ℝ) (v vz : Mom (n + 1) → ℝ → ℝ) (g : Measure ℝ) : Prop where
  vel : Vel C v vz
  par : Par C T θ κ
  β0 : 0 ≤ β
  β1 : β ≤ 1
  int : Integrable (wt β θ G) (g.prod (volume : Measure (Mom (n + 1))))

/-- A quantity with a tame dependence on the momenta and with linear growth. -/
structure Obs (C : ℝ) (φ : Mom (n + 1) → ℝ → ℝ) : Prop where
  tame : Tame C φ
  le : ∀ w p, |φ w p| ≤ C * (1 + |p| + ‖w‖)

section
variable {C T θ κ β : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ}

theorem Vel.obs_v (hv : Vel C v vz) : Obs C v := ⟨hv.tame_v, fun w p => (hv.v_le w p).trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg p]) (zero_le_one.trans hv.one_le))⟩

theorem Vel.obs_vz (hv : Vel C v vz) : Obs C vz := ⟨hv.tame_vz, fun w p => (hv.vz_le w p).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) (zero_le_one.trans hv.one_le))⟩

theorem Vel.obs_one (hv : Vel C v vz) : Obs C (fun (_ : Mom (n + 1)) (_ : ℝ) => (1 : ℝ)) := by
  have hC := hv.one_le
  have hC0 := zero_le_one.trans hC
  refine ⟨⟨fun w p w' p' => ?_, fun w p => ⟨0, fun ω π => ?_, fun ω π => ?_⟩⟩, fun w p => ?_⟩
  · rw [sub_self, abs_zero]; positivity
  · simp only [ContinuousLinearMap.zero_apply, abs_zero]; positivity
  · simp only [ContinuousLinearMap.zero_apply, sub_self, abs_zero]; positivity
  · rw [abs_one]; nlinarith [abs_nonneg p, norm_nonneg w, mul_nonneg hC0 (abs_nonneg p), mul_nonneg hC0 (norm_nonneg w)]

variable (hc : Cfg C T θ κ β G v vz g) {F : ℝ → ℝ → FV} (hF : Adm κ F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {φ : Mom (n + 1) → ℝ → ℝ} (hφ : Obs C φ)
include hc hF

theorem Cfg.good (P : ℝ) : GoodField (pField v vz F P) (lipK C κ P).toNNReal (C * (1 + ‖(0 : Mom (n + 1))‖) + 2 * C * (2 + |P|) * κ) := hc.vel.good hc.par hF P

theorem Cfg.bk_shift (h P t : ℝ) (z : PS n) : bk v vz (shF h F) P t z + (h, 0) = bk v vz F P t (z + (h, 0)) := by
  have h1 := traj_conj (hc.good (hF.shift h) P) (hc.good hF P) (ContinuousLinearMap.id ℝ (PS n)) (h, 0) (fun s z => by simp [pField, shF]) t 0 z
  exact h1.symm

theorem Cfg.psi_shift (h t x : ℝ) (q : ℝ × Mom (n + 1)) : psi v vz (shF h F) (shR h ρ) φ t x q = psi v vz F ρ φ t (x + h) q := by
  unfold psi shR
  rw [hc.bk_shift hF]
  simp [shF]

theorem Cfg.mom_shift (h t x : ℝ) : mom v vz g (shF h F) (shR h ρ) φ t x = mom v vz g F ρ φ t (x + h) := by
  unfold mom
  simp only [hc.psi_shift hF]

include hρ hφ

theorem Cfg.continuous_psi : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => psi v vz F ρ φ q.1 q.2.1 q.2.2 := by
  have h1 : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => F q.1 q.2.1 0 :=
    (continuous_apply 0).comp (hF.cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => (q.1, q.2.1)))
  have h2 : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => φ q.2.2.2 (q.2.2.1 - F q.1 q.2.1 0) :=
    hφ.tame.continuous.comp ((by fun_prop : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => q.2.2.2).prodMk ((by fun_prop : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => q.2.2.1).sub h1))
  have h3 : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => bk v vz F q.2.2.1 q.1 (q.2.1, q.2.2.2) :=
    (hc.vel.continuous_bk hc.par hF).comp (by fun_prop : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => (q.2.2.1, q.1, (q.2.1, q.2.2.2)))
  exact h2.mul (hρ.cont.comp ((by fun_prop : Continuous fun q : ℝ × ℝ × (ℝ × Mom (n + 1)) => q.2.2.1).prodMk h3))

theorem Cfg.integrable_psi {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : Integrable (psi v vz F ρ φ t x) (g.prod volume) := by
  refine (hc.int.const_mul (C / θ)).mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact ((hc.continuous_psi hF hρ hφ).comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (t, x, q))).aestronglyMeasurable
  · exact hc.vel.psi_le hc.par hF hφ.le hc.β0 hc.β1 hρ ht.1 ht.2 x q

/-- The moment is continuous in time and space. -/
theorem Cfg.continuous_mom {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {τ ξ : X → ℝ} (hτ : Continuous τ) (hξ : Continuous ξ) (h01 : ∀ a, τ a ∈ Icc 0 T) :
    Continuous fun a => mom v vz g F ρ φ (τ a) (ξ a) := by
  refine continuous_of_dominated (bound := fun q => C / θ * wt β θ G q) (fun a => (hc.integrable_psi hF hρ hφ (h01 a) _).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun q => hc.vel.psi_le hc.par hF hφ.le hc.β0 hc.β1 hρ (h01 a).1 (h01 a).2 _ q) (hc.int.const_mul _)
    (Eventually.of_forall fun q => ?_)
  exact (hc.continuous_psi hF hρ hφ).comp (hτ.prodMk (hξ.prodMk continuous_const))

/-- Quadratic remainder of the moment. -/
theorem Cfg.mom_qq {k K₂ μ : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) (hK : 0 ≤ K₂) (hμ : 1 ≤ μ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hQt : ∀ s ∈ Icc 0 t, QD (F s) (K₂ * Real.exp (μ * s))) :
    QQ (mom v vz g F ρ φ t) (cQ C T θ * (1 + K₂ * Real.exp (μ * t)) * ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1)))) := by
  intro x h k'
  have hi := hc.integrable_psi hF hρ hφ ht
  have h1 : k' • (mom v vz g F ρ φ t (x + h) - mom v vz g F ρ φ t x) - h • (mom v vz g F ρ φ t (x + k') - mom v vz g F ρ φ t x)
      = ∫ q, k' • (psi v vz F ρ φ t (x + h) q - psi v vz F ρ φ t x q) - h • (psi v vz F ρ φ t (x + k') q - psi v vz F ρ φ t x q) ∂g.prod volume := by
    unfold mom
    rw [integral_sub, integral_smul, integral_smul, integral_sub (hi _) (hi _), integral_sub (hi _) (hi _)]
    · exact ((hi _).sub (hi _)).smul k'
    · exact ((hi _).sub (hi _)).smul h
  rw [h1]
  calc _ ≤ ∫ q, cQ C T θ * (1 + K₂ * Real.exp (μ * t)) * wt β θ G q * (|h| * |k'| * (|h| + |k'|)) ∂g.prod volume :=
        norm_integral_le_of_norm_le ((hc.int.const_mul _).mul_const _)
          (Eventually.of_forall fun q => (hc.vel.psi_quad hc.par hF hφ.le hφ.tame hc.β0 hc.β1 hρ hk hQ hK hμ ht.1 ht.2 hQt q).qq x h k')
    _ = _ := by rw [integral_mul_const, integral_const_mul]

omit hF in
/-- Stability of the moment. -/
theorem Cfg.mom_sub_le {ρ₂ : ℝ → PS n → ℝ} (h₂ : Dat β G ρ₂) {δ : ℝ} (hδ : 0 ≤ δ) (hρ₂ : ∀ P z, |ρ P z - ρ₂ P z| ≤ δ * (G P * Real.exp (-β * ‖z.2‖)))
    {F₁ F₂ : ℝ → ℝ → FV} (h1 : Adm κ F₁) (h2 : Adm κ F₂) {d μ t : ℝ} (hd : 0 ≤ d) (hμ : 1 ≤ μ) (ht : t ∈ Icc 0 T)
    (hs : ∀ s ∈ Icc 0 t, ∀ x, ‖F₁ s x - F₂ s x‖ ≤ d * Real.exp (μ * s)) (x : ℝ) :
    |mom v vz g F₁ ρ φ t x - mom v vz g F₂ ρ₂ φ t x| ≤ cS C T θ * (δ + d * Real.exp (μ * t)) * ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1))) := by
  unfold mom
  rw [← integral_sub (hc.integrable_psi h1 hρ hφ ht x) (hc.integrable_psi h2 h₂ hφ ht x), ← integral_const_mul]
  have h3 : ∀ q, ‖psi v vz F₁ ρ φ t x q - psi v vz F₂ ρ₂ φ t x q‖ ≤ cS C T θ * (δ + d * Real.exp (μ * t)) * wt β θ G q := fun q =>
    hc.vel.psi_sub_le hc.par hφ.le hφ.tame hc.β0 hc.β1 hρ hδ hρ₂ h1 h2 hd hμ ht.1 ht.2 hs x q
  exact norm_integral_le_of_norm_le (hc.int.const_mul _) (Eventually.of_forall h3)

omit hF hρ hφ in
/-- Without fields a density that does not depend on the position stays as it is. -/
theorem Cfg.mom_zero {f₀ : ℝ → Mom (n + 1) → ℝ} (h0 : Adm κ (fun _ _ => 0)) (t x : ℝ) :
    mom v vz g (fun _ _ => 0) (fun P z => f₀ P z.2) φ t x = ∫ q : ℝ × Mom (n + 1), φ q.2 q.1 * f₀ q.1 q.2 ∂g.prod volume := by
  unfold mom
  congr 1
  funext ⟨P, w⟩
  have h1 : ∀ s, HasDerivAt (fun s => ((x + (s - t) * v w P, w) : PS n)) (pField v vz (fun _ _ => 0) P s (x + (s - t) * v w P, w)) s := fun s => by
    have h2 : pField v vz (fun _ _ => 0) P s (x + (s - t) * v w P, w) = (v w P, 0) := by simp [pField, rhs, gam]
    rw [h2]
    have h3 : HasDerivAt (fun s => x + (s - t) * v w P) (v w P) s := by simpa using (((hasDerivAt_id s).sub_const t).mul_const (v w P)).const_add x
    exact h3.prodMk (hasDerivAt_const s w)
  have h4 := (hc.good h0 P).traj_unique h1 t
  simp only [sub_self, zero_mul, add_zero] at h4
  simp only [psi, bk, h4, Pi.zero_apply, sub_zero]

end

end WeibelThreshold.OptExist
