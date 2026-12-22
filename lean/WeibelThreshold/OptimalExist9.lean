-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist9.lean - the field map keeps the class of fields and is a contraction
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist8

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- The choice of the constants: small amplitude `κ₀`, fast weight `μ`, smaller start `η`. -/
structure Tun (C T θ β : ℝ) (G : ℝ → ℝ) (g : Measure ℝ) (n : ℕ) (c₀ κ₀ μ K₂ η K₀ : ℝ) : Prop where
  c0 : 0 ≤ c₀
  κ0 : 0 ≤ κ₀
  μ1 : 1 ≤ μ
  μ3 : 2 * c3 C T θ β G g n c₀ ≤ μ
  μ4 : 2 * c4 C T θ β G g n c₀ ≤ μ
  c3_nonneg : 0 ≤ c3 C T θ β G g n c₀
  c4_nonneg : 0 ≤ c4 C T θ β G g n c₀
  η0 : 0 ≤ η
  K0 : 0 ≤ K₀
  small : 2 * (η + c3 C T θ β G g n c₀ * η * T) ≤ κ₀
  K2 : 2 * (K₀ + c4 C T θ β G g n c₀ * T) ≤ K₂

section
variable {C T θ β κ₀ μ K₂ η K₀ c₀ : ℝ} {G : ℝ → ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} {g : Measure ℝ}
  (hc : Cfg C T θ (κ₀ * Real.exp (μ * T)) β G v vz g) (ht : Tun C T θ β G g n c₀ κ₀ μ K₂ η K₀)
include hc ht

theorem Tun.adm {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) : Adm (κ₀ * Real.exp (μ * T)) F := hF.adm hc.par.T_nonneg (by linarith [ht.μ1]) ht.κ0

omit hc in
theorem Tun.K2_nonneg (hT : 0 ≤ T) : 0 ≤ K₂ := by
  have h1 := ht.K0
  have h2 := ht.c4_nonneg
  exact le_trans (by positivity) ht.K2

theorem Tun.continuous_integrand {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) (j : Fin 4) :
    Continuous fun q : (ℝ × ℝ) × ℝ => src v vz g c₀ F ρ (cl T q.2) (q.1.2 + sig j * (cl T q.1.1 - q.2)) j := by
  have h1 := continuous_cl T
  refine (continuous_apply j).comp (hc.continuous_src (ht.adm hc hF) hρ (h1.comp continuous_snd) ?_ fun q => cl_mem hc.par.T_nonneg _)
  exact (continuous_snd.comp continuous_fst).add (continuous_const.mul ((h1.comp (continuous_fst.comp continuous_fst)).sub continuous_snd))

theorem Tun.intervalIntegrable {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) (j : Fin 4) (t x a b : ℝ) :
    IntervalIntegrable (fun s => src v vz g c₀ F ρ (cl T s) (x + sig j * (cl T t - s)) j) volume a b :=
  ((ht.continuous_integrand hc hF hρ j).comp (by fun_prop : Continuous fun s : ℝ => ((t, x), s))).intervalIntegrable a b

theorem Tun.continuous_fmap {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {ez ex : ℝ → ℝ} (h1 : Continuous ez) (h2 : Continuous ex) :
    Continuous (Function.uncurry (fmap v vz g c₀ T ez ex ρ F)) := by
  have hcl := continuous_cl T
  refine continuous_pi fun j => ?_
  refine Continuous.add ?_ ?_
  · have h3 : Continuous fun q : ℝ × ℝ => cl T q.1 := hcl.comp continuous_fst
    fin_cases j
    · exact continuous_const
    · exact h1.comp (continuous_snd.add h3)
    · exact h1.comp (continuous_snd.sub h3)
    · exact h2.comp continuous_snd
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × ℝ) s => src v vz g c₀ F ρ (cl T s) (q.2 + sig j * (cl T q.1 - s)) j)
      (ht.continuous_integrand hc hF hρ j) (hcl.comp continuous_fst)

/-- The estimate of the time integral, with the choice of the constants. -/
theorem Tun.int_le {c : ℝ} (hc3 : 0 ≤ c) (hcμ : 2 * c ≤ μ) {u : ℝ → ℝ} {a b τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : τ ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 τ, |u s| ≤ c * (a + b * Real.exp (μ * s))) : |∫ s in (0 : ℝ)..τ, u s| ≤ c * a * T + b / 2 * Real.exp (μ * τ) := by
  have hμ : 0 < μ := by linarith [ht.μ1]
  have h1 := int_exp_le (u := u) (a := c * a) (b := c * b) hμ hτ.1 (by positivity) (fun s hs => (h s hs).trans (le_of_eq (by ring)))
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) ?_)
  rw [div_le_iff₀ hμ]
  have h2 := Real.exp_pos (μ * τ)
  have h3 : 0 ≤ b * Real.exp (μ * τ) := by positivity
  nlinarith

/-- The field map is a contraction in the weighted norm. -/
theorem Tun.contraction {ρ : ℝ → PS n → ℝ} (hρ : Dat β G ρ) {ez ex : ℝ → ℝ} (F₁ F₂ : ℝ → ℝ → FV) (d : ℝ) (h1 : Cls κ₀ μ K₂ T F₁) (h2 : Cls κ₀ μ K₂ T F₂)
    (hd : 0 ≤ d) (h : ∀ t x, ‖F₁ t x - F₂ t x‖ ≤ d * Real.exp (μ * cl T t)) (t x : ℝ) :
    ‖fmap v vz g c₀ T ez ex ρ F₁ t x - fmap v vz g c₀ T ez ex ρ F₂ t x‖ ≤ d / 2 * Real.exp (μ * cl T t) := by
  have hT := hc.par.T_nonneg
  have hτ := cl_mem hT t
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have e1 : (fmap v vz g c₀ T ez ex ρ F₁ t x - fmap v vz g c₀ T ez ex ρ F₂ t x) j
      = ∫ s in (0 : ℝ)..cl T t, (src v vz g c₀ F₁ ρ (cl T s) (x + sig j * (cl T t - s)) j - src v vz g c₀ F₂ ρ (cl T s) (x + sig j * (cl T t - s)) j) := by
    rw [intervalIntegral.integral_sub (ht.intervalIntegrable hc h1 hρ j t x _ _) (ht.intervalIntegrable hc h2 hρ j t x _ _)]
    simp only [fmap, Pi.sub_apply]
    ring
  rw [e1]
  have h3 := ht.int_le hc ht.c3_nonneg ht.μ3 (a := 0) (b := d) le_rfl hd hτ (u := fun s => src v vz g c₀ F₁ ρ (cl T s) (x + sig j * (cl T t - s)) j
    - src v vz g c₀ F₂ ρ (cl T s) (x + sig j * (cl T t - s)) j) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have h4 := hc.src_sub_le ht.c0 hρ hρ (δ := 0) le_rfl (fun P z => by simp) (ht.adm hc h1) (ht.adm hc h2) hd ht.μ1 hs' (fun r hr y => by
        have h5 := h r y
        rwa [cl_eq ⟨hr.1, hr.2.trans hs'.2⟩] at h5) (x + sig j * (cl T t - s))
      rw [cl_eq hs']
      exact (abs_apply_le (src v vz g c₀ F₁ ρ s _ - src v vz g c₀ F₂ ρ s _) j).trans h4)
  exact h3.trans (le_of_eq (by ring))

variable {ρ : ℝ → PS n → ℝ} {f₀ : ℝ → Mom (n + 1) → ℝ} {ez ex : ℝ → ℝ} (hn : Near η β G v vz g ρ f₀) (hz : Ini η K₀ ez) (hx : Ini η K₀ ex)

include hn hz hx

/-- The new fields are small. -/
theorem Tun.fmap_le {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (t x : ℝ) : ‖fmap v vz g c₀ T ez ex ρ F t x‖ ≤ κ₀ * Real.exp (μ * cl T t) := by
  have hT := hc.par.T_nonneg
  have hτ := cl_mem hT t
  have hμ : 0 < μ := by linarith [ht.μ1]
  have hκ := ht.κ0
  have hA := ht.adm hc hF
  have h00 : Adm (κ₀ * Real.exp (μ * T)) (fun _ _ => (0 : FV)) := ht.adm hc (cls_zero hκ (ht.K2_nonneg hT))
  have hsz : ∀ s y, src v vz g c₀ (fun _ _ => 0) (fun P z => f₀ P z.2) s y = 0 := fun s y => by
    unfold src
    rw [hc.mom_zero h00, hc.mom_zero h00, hn.zero_v, hn.zero_vz]
    ext i
    fin_cases i <;> simp
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h3 := ht.int_le hc ht.c3_nonneg ht.μ3 (a := η) (b := κ₀) ht.η0 hκ hτ (u := fun s => src v vz g c₀ F ρ (cl T s) (x + sig j * (cl T t - s)) j) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have h4 := hc.src_sub_le ht.c0 hn.dat hn.dat0 ht.η0 hn.near hA h00 hκ ht.μ1 hs' (fun r hr y => by
        have h5 := hF.le r y
        rw [cl_eq ⟨hr.1, hr.2.trans hs'.2⟩] at h5
        simpa using h5) (x + sig j * (cl T t - s))
      rw [hsz, sub_zero] at h4
      rw [cl_eq hs']
      exact (abs_apply_le _ j).trans h4)
  have h4 : |ini ez ex (cl T t) x j| ≤ η := abs_ini_le ht.η0 hz.le (hx.le x) j
  have h5 : 1 ≤ Real.exp (μ * cl T t) := Real.one_le_exp (mul_nonneg hμ.le hτ.1)
  have h6 := ht.small
  change |ini ez ex (cl T t) x j + ∫ s in (0 : ℝ)..cl T t, _| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans ?_)
  nlinarith

/-- The new fields have a small Lipschitz constant. -/
theorem Tun.fmap_lip {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (t x h : ℝ) :
    ‖fmap v vz g c₀ T ez ex ρ F t (x + h) - fmap v vz g c₀ T ez ex ρ F t x‖ ≤ κ₀ * Real.exp (μ * cl T t) * |h| := by
  have hT := hc.par.T_nonneg
  have hτ := cl_mem hT t
  have hμ : 0 < μ := by linarith [ht.μ1]
  have hκ := ht.κ0
  have hη := ht.η0
  have hA := ht.adm hc hF
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have e1 : (fmap v vz g c₀ T ez ex ρ F t (x + h) - fmap v vz g c₀ T ez ex ρ F t x) j = (ini ez ex (cl T t) (x + h) j - ini ez ex (cl T t) x j)
      + ∫ s in (0 : ℝ)..cl T t, (src v vz g c₀ F ρ (cl T s) (x + h + sig j * (cl T t - s)) j - src v vz g c₀ F ρ (cl T s) (x + sig j * (cl T t - s)) j) := by
    rw [intervalIntegral.integral_sub (ht.intervalIntegrable hc hF hn.dat j t (x + h) _ _) (ht.intervalIntegrable hc hF hn.dat j t x _ _)]
    simp only [fmap, Pi.sub_apply]
    ring
  rw [e1]
  have h3 := ht.int_le hc ht.c3_nonneg ht.μ3 (a := η * |h|) (b := κ₀ * |h|) (by positivity) (by positivity) hτ
    (u := fun s => src v vz g c₀ F ρ (cl T s) (x + h + sig j * (cl T t - s)) j - src v vz g c₀ F ρ (cl T s) (x + sig j * (cl T t - s)) j) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have h4 := hc.src_sub_le ht.c0 (hn.dat.shift h) hn.dat (δ := η * |h|) (by positivity) (hn.shift h) (hA.shift h) hA (d := κ₀ * |h|) (by positivity) ht.μ1 hs' (fun r hr y => by
        have h5 := hF.lip r y h
        rw [cl_eq ⟨hr.1, hr.2.trans hs'.2⟩] at h5
        exact h5.trans (le_of_eq (by ring))) (x + sig j * (cl T t - s))
      rw [hc.src_shift hA, show x + sig j * (cl T t - s) + h = x + h + sig j * (cl T t - s) by ring] at h4
      rw [cl_eq hs']
      exact (abs_apply_le (src v vz g c₀ F ρ s _ - src v vz g c₀ F ρ s _) j).trans h4)
  have h4 : |ini ez ex (cl T t) (x + h) j - ini ez ex (cl T t) x j| ≤ η * |h| := by
    fin_cases j
    · simp only [ini, Fin.zero_eta, Matrix.cons_val_zero, sub_self, abs_zero]; positivity
    · have := hz.lip (x + cl T t) h
      rw [show x + cl T t + h = x + h + cl T t by ring] at this
      exact this
    · have := hz.lip (x - cl T t) h
      rw [show x - cl T t + h = x + h - cl T t by ring] at this
      exact this
    · exact hx.lip x h
  have h5 : 1 ≤ Real.exp (μ * cl T t) := Real.one_le_exp (mul_nonneg hμ.le hτ.1)
  have h6 := ht.small
  refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans ?_)
  have h7 : (η + c3 C T θ β G g n c₀ * η * T) + κ₀ / 2 * Real.exp (μ * cl T t) ≤ κ₀ * Real.exp (μ * cl T t) := by nlinarith
  calc _ = ((η + c3 C T θ β G g n c₀ * η * T) + κ₀ / 2 * Real.exp (μ * cl T t)) * |h| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (abs_nonneg h)

/-- The new fields have a quadratic remainder. -/
theorem Tun.fmap_qq {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) (t : ℝ) : QQ (fmap v vz g c₀ T ez ex ρ F t) (K₂ * Real.exp (μ * cl T t)) := by
  intro x h k
  have hT := hc.par.T_nonneg
  have hτ := cl_mem hT t
  have hμ : 0 < μ := by linarith [ht.μ1]
  have hK := ht.K2_nonneg hT
  have hK0 := ht.K0
  have hA := ht.adm hc hF
  set N := |h| * |k| * (|h| + |k|) with hN
  have hN0 : 0 ≤ N := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  let S : ℝ → ℝ → ℝ := fun y s => src v vz g c₀ F ρ (cl T s) (y + sig j * (cl T t - s)) j
  have hS : ∀ y, IntervalIntegrable (S y) volume 0 (cl T t) := fun y => ht.intervalIntegrable hc hF hn.dat j t y _ _
  have e1 : (k • (fmap v vz g c₀ T ez ex ρ F t (x + h) - fmap v vz g c₀ T ez ex ρ F t x) - h • (fmap v vz g c₀ T ez ex ρ F t (x + k) - fmap v vz g c₀ T ez ex ρ F t x)) j
      = (k * (ini ez ex (cl T t) (x + h) j - ini ez ex (cl T t) x j) - h * (ini ez ex (cl T t) (x + k) j - ini ez ex (cl T t) x j))
      + ∫ s in (0 : ℝ)..cl T t, (k * (S (x + h) s - S x s) - h * (S (x + k) s - S x s)) := by
    rw [intervalIntegral.integral_sub (((hS _).sub (hS _)).const_mul k) (((hS _).sub (hS _)).const_mul h), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hS _) (hS _), intervalIntegral.integral_sub (hS _) (hS _)]
    simp only [fmap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, S]
    ring
  rw [e1]
  have h3 := ht.int_le hc ht.c4_nonneg ht.μ4 (a := N) (b := K₂ * N) hN0 (by positivity) hτ (u := fun s => k * (S (x + h) s - S x s) - h * (S (x + k) s - S x s)) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have h4 := hc.src_qq ht.c0 hA hn.dat (k := K₂ * Real.exp (μ * T)) (by positivity) (hF.qd hT hμ.le hK) hK ht.μ1 hs'
        (fun r hr => hF.qd_t ⟨hr.1, hr.2.trans hs'.2⟩) (x + sig j * (cl T t - s)) h k
      have h5 := (abs_apply_le _ j).trans h4
      simp only [S, cl_eq hs']
      rw [show x + h + sig j * (cl T t - s) = x + sig j * (cl T t - s) + h by ring, show x + k + sig j * (cl T t - s) = x + sig j * (cl T t - s) + k by ring]
      exact h5.trans (le_of_eq (by rw [← hN]; ring)))
  have h4 : |k * (ini ez ex (cl T t) (x + h) j - ini ez ex (cl T t) x j) - h * (ini ez ex (cl T t) (x + k) j - ini ez ex (cl T t) x j)| ≤ K₀ * N := by
    fin_cases j
    · simp only [ini, Fin.zero_eta, Matrix.cons_val_zero, sub_self, mul_zero, abs_zero]; positivity
    · have := hz.qq (x + cl T t) h k
      rw [show x + cl T t + h = x + h + cl T t by ring, show x + cl T t + k = x + k + cl T t by ring] at this
      exact this
    · have := hz.qq (x - cl T t) h k
      rw [show x - cl T t + h = x + h - cl T t by ring, show x - cl T t + k = x + k - cl T t by ring] at this
      exact this
    · exact hx.qq x h k
  have h5 : 1 ≤ Real.exp (μ * cl T t) := Real.one_le_exp (mul_nonneg hμ.le hτ.1)
  have h6 := ht.K2
  refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans ?_)
  have h7 : (K₀ + c4 C T θ β G g n c₀ * T) + K₂ / 2 * Real.exp (μ * cl T t) ≤ K₂ * Real.exp (μ * cl T t) := by nlinarith
  calc _ = ((K₀ + c4 C T θ β G g n c₀ * T) + K₂ / 2 * Real.exp (μ * cl T t)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 hN0

/-- **The field map keeps the class of fields.** -/
theorem Tun.fmap_cls {F : ℝ → ℝ → FV} (hF : Cls κ₀ μ K₂ T F) : Cls κ₀ μ K₂ T (fmap v vz g c₀ T ez ex ρ F) where
  cont := ht.continuous_fmap hc hF hn.dat hz.cont hx.cont
  stop t x := by unfold fmap; rw [cl_cl hc.par.T_nonneg]
  le := ht.fmap_le hc hn hz hx hF
  lip := ht.fmap_lip hc hn hz hx hF
  qq := ht.fmap_qq hc hn hz hx hF

/-- **The fields exist:** a fixed point of the field map in the class. -/
theorem Tun.exists_fields : ∃ F, Cls κ₀ μ K₂ T F ∧ fmap v vz g c₀ T ez ex ρ F = F :=
  exists_fixed ht.κ0 (ht.K2_nonneg hc.par.T_nonneg) (fun _ hF => ht.fmap_cls hc hn hz hx hF) (ht.contraction hc hn.dat)

omit hz hx in
theorem Tun.unique {F₁ F₂ : ℝ → ℝ → FV} (h1 : Cls κ₀ μ K₂ T F₁) (h2 : Cls κ₀ μ K₂ T F₂) (e1 : fmap v vz g c₀ T ez ex ρ F₁ = F₁) (e2 : fmap v vz g c₀ T ez ex ρ F₂ = F₂) :
    F₁ = F₂ := fixed_unique ht.κ0 (ht.contraction hc hn.dat) h1 h2 e1 e2

end

end WeibelThreshold.OptExist
