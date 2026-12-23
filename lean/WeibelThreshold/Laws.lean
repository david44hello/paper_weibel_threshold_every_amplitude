-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Laws.lean - entropy law and energy law for a density that is transported by a divergence-free field
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Transport

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace WeibelThreshold

variable {d : ℕ} {L₁ L₂ t₀ t₁ : ℝ}

/-- A function `e` on phase space together with its derivatives and its rate of change `R` along the field of `D`:
`∂ₜe + a₁ ∂₁e + a₂ ∂₂e + ∑ᵢ Fᵢ ∂e/∂wᵢ = R`. -/
structure Weight (D : TransportData d L₁ L₂ t₀ t₁) where
  (e et e1 e2 R : ℝ → (ℝ × ℝ) × Mom d → ℝ)
  (ew : Fin d → ℝ → (ℝ × ℝ) × Mom d → ℝ)
  cont_e : ContinuousOn (Function.uncurry e) (Icc t₀ t₁ ×ˢ univ)
  cont_et : ContinuousOn (Function.uncurry et) (Icc t₀ t₁ ×ˢ univ)
  cont_e1 : ContinuousOn (Function.uncurry e1) (Icc t₀ t₁ ×ˢ univ)
  cont_e2 : ContinuousOn (Function.uncurry e2) (Icc t₀ t₁ ×ˢ univ)
  cont_ew : ∀ i, ContinuousOn (Function.uncurry (ew i)) (Icc t₀ t₁ ×ˢ univ)
  cont_R : ContinuousOn (Function.uncurry R) (Icc t₀ t₁ ×ˢ univ)
  deriv_t : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => e s y) (et t y) t
  deriv_1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => e t ((r, x₂), w)) (e1 t ((x₁, x₂), w)) x₁
  deriv_2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, HasDerivAt (fun r => e t ((x₁, r), w)) (e2 t ((x₁, x₂), w)) x₂
  deriv_w : ∀ i, ∀ t ∈ Icc t₀ t₁, ∀ x w, HasLineDerivAt ℝ (fun w' => e t (x, w')) (ew i t (x, w)) w (EuclideanSpace.single i 1)
  per_1 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, e t ((x₁ + L₁, x₂), w) = e t ((x₁, x₂), w)
  per_2 : ∀ t ∈ Icc t₀ t₁, ∀ x₁ x₂ w, e t ((x₁, x₂ + L₂), w) = e t ((x₁, x₂), w)
  equation : ∀ t ∈ Icc t₀ t₁, ∀ y, et t y + D.a1 t y * e1 t y + D.a2 t y * e2 t y + ∑ i, D.F i t y * ew i t y = R t y

/-- A density: nonnegative, transported without source, with mass one at every time. -/
structure TransportData.IsDensity (D : TransportData d L₁ L₂ t₀ t₁) : Prop where
  source : ∀ t ∈ Icc t₀ t₁, ∀ y, D.S t y = 0
  nonneg : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ D.U t y
  mass : ∀ t ∈ Icc t₀ t₁, ∫ y, D.U t y ∂rectPhase d L₁ L₂ = 1

/-! ### New weights and new transport data from old ones -/

/-- The transported function is a weight of its own problem. -/
def TransportData.self (D : TransportData d L₁ L₂ t₀ t₁) : Weight D where
  e := D.U
  et := D.Ut
  e1 := D.U1
  e2 := D.U2
  R := D.S
  ew := D.Uw
  cont_e := D.cont_U
  cont_et := D.cont_Ut
  cont_e1 := D.cont_U1
  cont_e2 := D.cont_U2
  cont_ew := D.cont_Uw
  cont_R := D.cont_S
  deriv_t := D.deriv_t
  deriv_1 := D.deriv_1
  deriv_2 := D.deriv_2
  deriv_w := D.deriv_w
  per_1 := D.per_U1
  per_2 := D.per_U2
  equation := D.equation

/-- A weight solves a transport problem along the same field. -/
def Weight.data {D : TransportData d L₁ L₂ t₀ t₁} (V : Weight D) : TransportData d L₁ L₂ t₀ t₁ :=
  { D with
    U := V.e
    Ut := V.et
    U1 := V.e1
    U2 := V.e2
    S := V.R
    Uw := V.ew
    cont_U := V.cont_e
    cont_Ut := V.cont_et
    cont_U1 := V.cont_e1
    cont_U2 := V.cont_e2
    cont_Uw := V.cont_ew
    cont_S := V.cont_R
    deriv_t := V.deriv_t
    deriv_1 := V.deriv_1
    deriv_2 := V.deriv_2
    deriv_w := V.deriv_w
    per_U1 := V.per_1
    per_U2 := V.per_2
    equation := V.equation }

/-- The product of two weights, with the product rule for the rate of change. -/
def Weight.mul {D : TransportData d L₁ L₂ t₀ t₁} (V W : Weight D) : Weight D where
  e := fun t y => V.e t y * W.e t y
  et := fun t y => V.et t y * W.e t y + V.e t y * W.et t y
  e1 := fun t y => V.e1 t y * W.e t y + V.e t y * W.e1 t y
  e2 := fun t y => V.e2 t y * W.e t y + V.e t y * W.e2 t y
  R := fun t y => V.R t y * W.e t y + V.e t y * W.R t y
  ew := fun i t y => V.ew i t y * W.e t y + V.e t y * W.ew i t y
  cont_e := V.cont_e.mul W.cont_e
  cont_et := (V.cont_et.mul W.cont_e).add (V.cont_e.mul W.cont_et)
  cont_e1 := (V.cont_e1.mul W.cont_e).add (V.cont_e.mul W.cont_e1)
  cont_e2 := (V.cont_e2.mul W.cont_e).add (V.cont_e.mul W.cont_e2)
  cont_ew := fun i => ((V.cont_ew i).mul W.cont_e).add (V.cont_e.mul (W.cont_ew i))
  cont_R := (V.cont_R.mul W.cont_e).add (V.cont_e.mul W.cont_R)
  deriv_t := fun t ht y => (V.deriv_t t ht y).mul (W.deriv_t t ht y)
  deriv_1 := fun t ht x₁ x₂ w => (V.deriv_1 t ht x₁ x₂ w).mul (W.deriv_1 t ht x₁ x₂ w)
  deriv_2 := fun t ht x₁ x₂ w => (V.deriv_2 t ht x₁ x₂ w).mul (W.deriv_2 t ht x₁ x₂ w)
  deriv_w := fun i t ht x w => by
    have h := HasDerivAt.mul (V.deriv_w i t ht x w) (W.deriv_w i t ht x w)
    have h0 : w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = w := by simp
    simp only [h0] at h
    exact h
  per_1 := fun t ht x₁ x₂ w => by rw [V.per_1 t ht, W.per_1 t ht]
  per_2 := fun t ht x₁ x₂ w => by rw [V.per_2 t ht, W.per_2 t ht]
  equation := fun t ht y => by
    have hsum : ∑ i, D.F i t y * (V.ew i t y * W.e t y + V.e t y * W.ew i t y)
        = (∑ i, D.F i t y * V.ew i t y) * W.e t y + V.e t y * ∑ i, D.F i t y * W.ew i t y := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, ← V.equation t ht y, ← W.equation t ht y]
    ring

/-- A `C¹` function of a nonnegative weight is a weight, by the chain rule. -/
def Weight.comp {D : TransportData d L₁ L₂ t₀ t₁} (V : Weight D) (β β' : ℝ → ℝ) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y)
    (hd : ∀ r : ℝ, 0 ≤ r → HasDerivAt β (β' r) r) (hc : ContinuousOn β' (Ici 0)) : Weight D :=
  have hmaps : MapsTo (Function.uncurry V.e) (Icc t₀ t₁ ×ˢ univ) (Ici 0) := fun z hz => he z.1 hz.1 z.2
  have hb' : ContinuousOn (fun z : ℝ × ((ℝ × ℝ) × Mom d) => β' (V.e z.1 z.2)) (Icc t₀ t₁ ×ˢ univ) := hc.comp V.cont_e hmaps
  { e := fun t y => β (V.e t y)
    et := fun t y => β' (V.e t y) * V.et t y
    e1 := fun t y => β' (V.e t y) * V.e1 t y
    e2 := fun t y => β' (V.e t y) * V.e2 t y
    R := fun t y => β' (V.e t y) * V.R t y
    ew := fun i t y => β' (V.e t y) * V.ew i t y
    cont_e := ContinuousOn.comp (fun r hr => (hd r hr).continuousAt.continuousWithinAt) V.cont_e hmaps
    cont_et := hb'.mul V.cont_et
    cont_e1 := hb'.mul V.cont_e1
    cont_e2 := hb'.mul V.cont_e2
    cont_ew := fun i => hb'.mul (V.cont_ew i)
    cont_R := hb'.mul V.cont_R
    deriv_t := fun t ht y => (hd _ (he t (Ioo_subset_Icc_self ht) y)).comp t (V.deriv_t t ht y)
    deriv_1 := fun t ht x₁ x₂ w =>
      HasDerivAt.comp (h₂ := β) (h := fun r => V.e t ((r, x₂), w)) x₁ (hd _ (he t ht _)) (V.deriv_1 t ht x₁ x₂ w)
    deriv_2 := fun t ht x₁ x₂ w =>
      HasDerivAt.comp (h₂ := β) (h := fun r => V.e t ((x₁, r), w)) x₂ (hd _ (he t ht _)) (V.deriv_2 t ht x₁ x₂ w)
    deriv_w := fun i t ht x w => by
      have h0 : V.e t (x, w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = V.e t (x, w) := by simp
      have hβ : HasDerivAt β (β' (V.e t (x, w))) (V.e t (x, w + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
        rw [h0]
        exact hd _ (he t ht _)
      exact HasDerivAt.comp (h₂ := β) (h := fun r : ℝ => V.e t (x, w + r • EuclideanSpace.single i (1 : ℝ))) 0 hβ
        (V.deriv_w i t ht x w)
    per_1 := fun t ht x₁ x₂ w => by rw [V.per_1 t ht]
    per_2 := fun t ht x₁ x₂ w => by rw [V.per_2 t ht]
    equation := fun t ht y => by
      have hsum : ∑ i, D.F i t y * (β' (V.e t y) * V.ew i t y) = β' (V.e t y) * ∑ i, D.F i t y * V.ew i t y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ← V.equation t ht y]
      ring }

/-- A `C¹` function of time alone is a weight. -/
def Weight.ofTime (D : TransportData d L₁ L₂ t₀ t₁) (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') : Weight D where
  e := fun t _ => g t
  et := fun t _ => g' t
  e1 := fun _ _ => 0
  e2 := fun _ _ => 0
  R := fun t _ => g' t
  ew := fun _ _ _ => 0
  cont_e := ((continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).comp continuous_fst).continuousOn
  cont_et := (hc.comp continuous_fst).continuousOn
  cont_e1 := continuousOn_const
  cont_e2 := continuousOn_const
  cont_ew := fun _ => continuousOn_const
  cont_R := (hc.comp continuous_fst).continuousOn
  deriv_t := fun t _ _ => hg t
  deriv_1 := fun t _ x₁ _ _ => hasDerivAt_const x₁ (g t)
  deriv_2 := fun t _ _ x₂ _ => hasDerivAt_const x₂ (g t)
  deriv_w := fun _ t _ _ _ => hasDerivAt_const (0 : ℝ) (g t)
  per_1 := fun _ _ _ _ _ => rfl
  per_2 := fun _ _ _ _ _ => rfl
  equation := fun t _ y => by simp

/-- Restriction of a transport problem to a shorter time interval. -/
def TransportData.restrict (D : TransportData d L₁ L₂ t₀ t₁) {a b : ℝ} (ha : t₀ ≤ a) (hb : b ≤ t₁) : TransportData d L₁ L₂ a b :=
  have hI : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha hb
  have hP : Icc a b ×ˢ (univ : Set ((ℝ × ℝ) × Mom d)) ⊆ Icc t₀ t₁ ×ˢ univ := prod_mono hI subset_rfl
  { U := D.U, Ut := D.Ut, U1 := D.U1, U2 := D.U2, S := D.S, a1 := D.a1, a2 := D.a2, Da1 := D.Da1, Da2 := D.Da2
    Uw := D.Uw, F := D.F, DF := D.DF, C := D.C
    cont_U := D.cont_U.mono hP
    cont_Ut := D.cont_Ut.mono hP
    cont_U1 := D.cont_U1.mono hP
    cont_U2 := D.cont_U2.mono hP
    cont_Uw := fun i => (D.cont_Uw i).mono hP
    cont_S := D.cont_S.mono hP
    cont_a1 := D.cont_a1.mono hP
    cont_a2 := D.cont_a2.mono hP
    cont_Da1 := D.cont_Da1.mono hP
    cont_Da2 := D.cont_Da2.mono hP
    cont_F := fun i => (D.cont_F i).mono hP
    cont_DF := fun i => (D.cont_DF i).mono hP
    deriv_t := fun t ht => D.deriv_t t (Ioo_subset_Ioo ha hb ht)
    deriv_1 := fun t ht => D.deriv_1 t (hI ht)
    deriv_2 := fun t ht => D.deriv_2 t (hI ht)
    deriv_w := fun i t ht => D.deriv_w i t (hI ht)
    deriv_a1 := fun t ht => D.deriv_a1 t (hI ht)
    deriv_a2 := fun t ht => D.deriv_a2 t (hI ht)
    deriv_F := fun i t ht => D.deriv_F i t (hI ht)
    per_U1 := fun t ht => D.per_U1 t (hI ht)
    per_U2 := fun t ht => D.per_U2 t (hI ht)
    per_a1 := fun t ht => D.per_a1 t (hI ht)
    per_a2 := fun t ht => D.per_a2 t (hI ht)
    div_free := fun t ht => D.div_free t (hI ht)
    growth := fun i t ht => D.growth i t (hI ht)
    equation := fun t ht => D.equation t (hI ht) }

/-! ### Integrability -/

theorem rectPhase_sfinite (h₁ : 0 < L₁) (h₂ : 0 < L₂) : SFinite (rectPhase d L₁ L₂) := by
  have := rectMeasure_isProbability h₁ h₂
  unfold rectPhase
  infer_instance

/-- A function that is continuous on `[t₀, t₁]` times phase space is continuous at each fixed time. -/
theorem continuous_slice {f : ℝ → (ℝ × ℝ) × Mom d → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) : Continuous (f t) :=
  hf.comp_continuous (f := fun y : (ℝ × ℝ) × Mom d => (t, y)) (by fun_prop) fun _ => ⟨ht, mem_univ _⟩

/-- Joint integrability from a uniform bound of the integrals at fixed time. -/
theorem integrable_uncurry_of_slices (h₁ : 0 < L₁) (h₂ : 0 < L₂) {a b C : ℝ} {f : ℝ → (ℝ × ℝ) × Mom d → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) (hi : ∀ t ∈ Icc a b, Integrable (f t) (rectPhase d L₁ L₂))
    (hC : ∀ t ∈ Icc a b, ∫ y, ‖f t y‖ ∂rectPhase d L₁ L₂ ≤ C) :
    Integrable (Function.uncurry f) ((volume.restrict (Icc a b)).prod (rectPhase d L₁ L₂)) := by
  have := rectPhase_sfinite (d := d) h₁ h₂
  have hmeas : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Icc a b)).prod (rectPhase d L₁ L₂)) := by
    have hm : (volume.restrict (Icc a b)).prod (rectPhase d L₁ L₂)
        = ((volume : Measure ℝ).prod (rectPhase d L₁ L₂)).restrict (Icc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hm]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  rw [integrable_prod_iff hmeas]
  refine ⟨(ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => hi t ht), ?_⟩
  refine Integrable.of_bound (C := C) hmeas.norm.integral_prod_right' ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hC t ht

/-- Limit of nonnegative integrable functions with bounded integrals (Fatou). -/
theorem integrable_of_tendsto_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} {M : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (h0 : ∀ n x, 0 ≤ f n x) (hM : ∀ n, ∫ x, f n x ∂μ ≤ M)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ M := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (hlim x) fun n => h0 n x
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := f) (fun n => (hi n).aestronglyMeasurable) (Eventually.of_forall hlim)
  have hM0 : 0 ≤ M := (integral_nonneg (h0 0)).trans (hM 0)
  have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M := by
    have hF := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter ℕ)) (f := fun n x => ENNReal.ofReal (f n x))
      (fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    have hpt : ∀ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop = ENNReal.ofReal (g x) := fun x =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq
    simp only [hpt] at hF
    refine hF.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hM n)
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hM0).1 hle

namespace TransportData.IsDensity

variable {D : TransportData d L₁ L₂ t₀ t₁}

theorem integrable (hD : D.IsDensity) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : Integrable (D.U t) (rectPhase d L₁ L₂) := by
  by_contra h
  have := hD.mass t ht
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- A bounded continuous factor keeps the density integrable, and the integral is at most the bound. -/
theorem integrable_mul (hD : D.IsDensity) {f : ℝ → (ℝ × ℝ) × Mom d → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc t₀ t₁ ×ˢ univ)) {C : ℝ} (hC : ∀ t ∈ Icc t₀ t₁, ∀ y, |f t y| ≤ C) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) :
    Integrable (fun y => f t y * D.U t y) (rectPhase d L₁ L₂) ∧ ∫ y, ‖f t y * D.U t y‖ ∂rectPhase d L₁ L₂ ≤ C := by
  have hi : Integrable (fun y => f t y * D.U t y) (rectPhase d L₁ L₂) :=
    (hD.integrable ht).bdd_mul (c := C) (continuous_slice hf ht).aestronglyMeasurable (Eventually.of_forall fun y => hC t ht y)
  refine ⟨hi, ?_⟩
  calc ∫ y, ‖f t y * D.U t y‖ ∂rectPhase d L₁ L₂ ≤ ∫ y, C * D.U t y ∂rectPhase d L₁ L₂ := by
        refine integral_mono hi.norm ((hD.integrable ht).const_mul C) fun y => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hD.nonneg t ht y)]
        exact mul_le_mul_of_nonneg_right (hC t ht y) (hD.nonneg t ht y)
    _ = C := by rw [integral_const_mul, hD.mass t ht, mul_one]

/-- **Transport identity for a weight**, if the integrals at fixed time are bounded. -/
theorem weight_identity (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (W : Weight D) {a b : ℝ} (ha : a ∈ Icc t₀ t₁)
    (hb : b ∈ Icc t₀ t₁) (hab : a ≤ b) {C C' : ℝ}
    (he : ∀ t ∈ Icc t₀ t₁, Integrable (fun y => W.e t y * D.U t y) (rectPhase d L₁ L₂) ∧ ∫ y, ‖W.e t y * D.U t y‖ ∂rectPhase d L₁ L₂ ≤ C)
    (hR : ∀ t ∈ Icc t₀ t₁, Integrable (fun y => W.R t y * D.U t y) (rectPhase d L₁ L₂) ∧ ∫ y, ‖W.R t y * D.U t y‖ ∂rectPhase d L₁ L₂ ≤ C') :
    ∫ y, W.e b y * D.U b y ∂rectPhase d L₁ L₂ - ∫ y, W.e a y * D.U a y ∂rectPhase d L₁ L₂
      = ∫ t in a..b, ∫ y, W.R t y * D.U t y ∂rectPhase d L₁ L₂ := by
  have hI : Icc a b ⊆ Icc t₀ t₁ := Icc_subset_Icc ha.1 hb.2
  set D' : TransportData d L₁ L₂ a b := (W.mul D.self).data.restrict ha.1 hb.2 with hD'
  have hS : ∀ t ∈ Icc a b, D'.S t = fun y => W.R t y * D.U t y := fun t ht => by
    funext y
    change W.R t y * D.U t y + W.e t y * D.S t y = _
    rw [hD.source t (hI ht) y, mul_zero, add_zero]
  have h := D'.integral_sub h₁ h₂ hab
    (integrable_uncurry_of_slices (C := C) h₁ h₂ D'.cont_U (fun t ht => (he t (hI ht)).1) fun t ht => (he t (hI ht)).2)
    (integrable_uncurry_of_slices (C := C') h₁ h₂ D'.cont_S (fun t ht => by rw [hS t ht]; exact (hR t (hI ht)).1)
      fun t ht => by rw [hS t ht]; exact (hR t (hI ht)).2)
    (he a ha).1 (he b hb).1
  refine h.trans (intervalIntegral.integral_congr fun t ht => ?_)
  rw [uIcc_of_le hab] at ht
  simp only [hS t ht]

/-- The transport identity for a bounded weight with a bounded rate of change. -/
theorem weight_identity_of_bounded (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (W : Weight D) {a b : ℝ} (ha : a ∈ Icc t₀ t₁)
    (hb : b ∈ Icc t₀ t₁) (hab : a ≤ b) {C C' : ℝ} (he : ∀ t ∈ Icc t₀ t₁, ∀ y, |W.e t y| ≤ C)
    (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |W.R t y| ≤ C') :
    ∫ y, W.e b y * D.U b y ∂rectPhase d L₁ L₂ - ∫ y, W.e a y * D.U a y ∂rectPhase d L₁ L₂
      = ∫ t in a..b, ∫ y, W.R t y * D.U t y ∂rectPhase d L₁ L₂ :=
  hD.weight_identity h₁ h₂ W ha hb hab (fun _ ht => hD.integrable_mul W.cont_e he ht) fun _ ht => hD.integrable_mul W.cont_R hR ht

end TransportData.IsDensity

/-! ### Entropy -/

/-- A bounded version of the logarithm on `[0, ∞)`. -/
noncomputable def softLog (δ r : ℝ) : ℝ := Real.log ((r + δ) / (1 + δ * r))

/-- The derivative of `softLog`. -/
noncomputable def softLogDeriv (δ r : ℝ) : ℝ := (1 - δ ^ 2) / ((r + δ) * (1 + δ * r))

theorem hasDerivAt_softLog {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) : HasDerivAt (softLog δ) (softLogDeriv δ r) r := by
  have h1 : 0 < r + δ := by positivity
  have h2 : 0 < 1 + δ * r := by positivity
  have h := (((hasDerivAt_id r).add_const δ).div (((hasDerivAt_id r).const_mul δ).const_add 1) h2.ne').log (div_pos h1 h2).ne'
  have he : softLogDeriv δ r = (1 * (1 + δ * r) - (r + δ) * (δ * 1)) / (1 + δ * r) ^ 2 / ((r + δ) / (1 + δ * r)) := by
    unfold softLogDeriv
    field_simp
    ring
  rw [he]
  exact h

theorem continuousOn_softLog {δ : ℝ} (hδ : 0 < δ) : ContinuousOn (softLog δ) (Ici 0) := fun _ hr =>
  (hasDerivAt_softLog hδ hr).continuousAt.continuousWithinAt

theorem continuousOn_softLogDeriv {δ : ℝ} (hδ : 0 < δ) : ContinuousOn (softLogDeriv δ) (Ici 0) := by
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun r (hr : 0 ≤ r) => ?_
  positivity

theorem abs_softLog_le_abs_log {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) : |softLog δ r| ≤ |Real.log r| := by
  have h2 : 0 < 1 + δ * r := by positivity
  have hq : 0 < (r + δ) / (1 + δ * r) := by positivity
  unfold softLog
  rcases le_total 1 r with h | h
  · have hlow : 1 ≤ (r + δ) / (1 + δ * r) := by
      rw [le_div_iff₀ h2]
      nlinarith
    have hup : (r + δ) / (1 + δ * r) ≤ r := by
      rw [div_le_iff₀ h2]
      nlinarith [mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ r + 1))]
    rw [abs_of_nonneg (Real.log_nonneg hlow), abs_of_nonneg (Real.log_nonneg h)]
    exact Real.log_le_log hq hup
  · have hup : (r + δ) / (1 + δ * r) ≤ 1 := by
      rw [div_le_iff₀ h2]
      nlinarith
    have hlow : r ≤ (r + δ) / (1 + δ * r) := by
      rw [le_div_iff₀ h2]
      nlinarith [mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ r + 1))]
    rw [abs_of_nonpos (Real.log_nonpos hq.le hup), abs_of_nonpos (Real.log_nonpos hr.le h)]
    exact neg_le_neg (Real.log_le_log hr hlow)

theorem abs_softLog_le {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hr : 0 ≤ r) : |softLog δ r| ≤ -Real.log δ := by
  have h2 : 0 < 1 + δ * r := by positivity
  have hq : 0 < (r + δ) / (1 + δ * r) := by positivity
  have hsq : δ ^ 2 ≤ 1 := by nlinarith
  unfold softLog
  rw [abs_le, neg_neg]
  constructor
  · refine Real.log_le_log hδ ?_
    rw [le_div_iff₀ h2]
    nlinarith [mul_le_mul_of_nonneg_right hsq hr]
  · rw [← Real.log_inv]
    refine Real.log_le_log hq ?_
    rw [div_le_iff₀ h2, inv_mul_eq_div, le_div_iff₀ hδ]
    nlinarith

/-- The parameters `δ = 1 / (n + 2)`. -/
noncomputable def softPar (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem softPar_pos (n : ℕ) : 0 < softPar n := by unfold softPar; positivity

theorem softPar_lt_one (n : ℕ) : softPar n < 1 := by
  unfold softPar
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_softPar : Tendsto softPar atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun n => ?_
  simp [softPar]

theorem tendsto_softLog {r : ℝ} (hr : 0 < r) : Tendsto (fun n => softLog (softPar n) r) atTop (𝓝 (Real.log r)) := by
  have h1 : Tendsto (fun n => (r + softPar n) / (1 + softPar n * r)) atTop (𝓝 ((r + 0) / (1 + 0 * r))) :=
    (tendsto_softPar.const_add r).div ((tendsto_softPar.mul_const r).const_add 1) (by simp)
  have h2 : (r + 0) / (1 + 0 * r) = r := by simp
  rw [h2] at h1
  exact h1.log hr.ne'

theorem abs_softLog_mul_le {r : ℝ} (n : ℕ) (hr : 0 ≤ r) : |softLog (softPar n) r| * r ≤ |r * Real.log r| := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · rw [abs_mul, abs_of_pos h, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_softLog_le_abs_log (softPar_pos n) (softPar_lt_one n) h) hr

/-- The convex majorant `√(1 + softLog²)`. -/
noncomputable def softRoot (δ r : ℝ) : ℝ := √(1 + softLog δ r ^ 2)

theorem hasDerivAt_softRoot {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    HasDerivAt (softRoot δ) (softLog δ r * softLogDeriv δ r / √(1 + softLog δ r ^ 2)) r := by
  have hpos : 0 < 1 + softLog δ r ^ 2 := by positivity
  have h := (((hasDerivAt_softLog hδ hr).pow 2).const_add 1).sqrt hpos.ne'
  have he : softLog δ r * softLogDeriv δ r / √(1 + softLog δ r ^ 2)
      = ((2 : ℕ) : ℝ) * softLog δ r ^ (2 - 1) * softLogDeriv δ r / (2 * √(1 + softLog δ r ^ 2)) := by
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [mul_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [he]
  exact h

theorem sqrt_one_add_sq_le (x : ℝ) : √(1 + x ^ 2) ≤ 1 + |x| :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg x, sq_abs x]⟩

theorem tendsto_softRoot_mul {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => softRoot (softPar n) r * r) atTop (𝓝 (√(1 + Real.log r ^ 2) * r)) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · exact ((((tendsto_softLog h).pow 2).const_add 1).sqrt).mul_const r

theorem tendsto_softLog_mul {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun n => softLog (softPar n) r * r) atTop (𝓝 (r * Real.log r)) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  · rw [mul_comm r]
    exact (tendsto_softLog h).mul_const r

namespace TransportData.IsDensity

variable {D : TransportData d L₁ L₂ t₀ t₁}

/-- The integral of `h(U) U` does not depend on time, for a bounded `C¹` function `h`. -/
theorem integral_comp_eq (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁) {h h' : ℝ → ℝ}
    (hd : ∀ r : ℝ, 0 ≤ r → HasDerivAt h (h' r) r) (hc : ContinuousOn h' (Ici 0)) {C : ℝ} (hb : ∀ r : ℝ, 0 ≤ r → |h r| ≤ C)
    {s s' : ℝ} (hs : s = t₀ ∧ s' = t₁ ∨ s = t₁ ∧ s' = t₀) :
    ∫ y, h (D.U s' y) * D.U s' y ∂rectPhase d L₁ L₂ = ∫ y, h (D.U s y) * D.U s y ∂rectPhase d L₁ L₂ := by
  have hR : ∀ t ∈ Icc t₀ t₁, ∀ y, (D.self.comp h h' hD.nonneg hd hc).R t y = 0 := fun t ht y => by
    change h' (D.U t y) * D.S t y = 0
    rw [hD.source t ht y, mul_zero]
  have key := hD.weight_identity_of_bounded h₁ h₂ (D.self.comp h h' hD.nonneg hd hc) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    (C := C) (C' := 0) (fun t ht y => hb _ (hD.nonneg t ht y)) fun t ht y => by rw [hR t ht y, abs_zero]
  have h0 : ∫ t in t₀..t₁, ∫ y, (D.self.comp h h' hD.nonneg hd hc).R t y * D.U t y ∂rectPhase d L₁ L₂ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t htt
    rw [uIcc_of_le ht] at htt
    simp [hR t htt]
  rw [h0] at key
  have key' : ∫ y, h (D.U t₁ y) * D.U t₁ y ∂rectPhase d L₁ L₂ = ∫ y, h (D.U t₀ y) * D.U t₀ y ∂rectPhase d L₁ L₂ := sub_eq_zero.1 key
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key'
  · exact key'.symm

/-- The entropy integral converges at the other end of the time interval, with a bound for `∫ |U log U|`. -/
theorem entropy_integrable_bound (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁) {s s' : ℝ}
    (hs : s = t₀ ∧ s' = t₁ ∨ s = t₁ ∧ s' = t₀)
    (hfin : Integrable (fun y => D.U s y * Real.log (D.U s y)) (rectPhase d L₁ L₂)) :
    Integrable (fun y => D.U s' y * Real.log (D.U s' y)) (rectPhase d L₁ L₂) ∧
      ∫ y, |D.U s' y * Real.log (D.U s' y)| ∂rectPhase d L₁ L₂ ≤ 1 + ∫ y, |D.U s y * Real.log (D.U s y)| ∂rectPhase d L₁ L₂ := by
  have hsm : s ∈ Icc t₀ t₁ := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [ht]
  have hsm' : s' ∈ Icc t₀ t₁ := by rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ht]
  have hbound : ∀ n (r : ℝ), 0 ≤ r → |softRoot (softPar n) r| ≤ 1 + -Real.log (softPar n) := fun n r hr => by
    rw [softRoot, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (sqrt_one_add_sq_le _).trans (add_le_add_right (abs_softLog_le (softPar_pos n) (softPar_lt_one n) hr) 1)
  have hcont : ∀ n, ContinuousOn (softRoot (softPar n)) (Ici 0) := fun n r hr =>
    (hasDerivAt_softRoot (softPar_pos n) hr).continuousAt.continuousWithinAt
  have hcont' : ∀ n, ContinuousOn (fun r => softLog (softPar n) r * softLogDeriv (softPar n) r / √(1 + softLog (softPar n) r ^ 2)) (Ici 0) :=
    fun n => ((continuousOn_softLog (softPar_pos n)).mul (continuousOn_softLogDeriv (softPar_pos n))).div
      ((((continuousOn_softLog (softPar_pos n)).pow 2).const_add 1).sqrt) fun r _ => (Real.sqrt_pos.2 (by positivity)).ne'
  have hint : ∀ n, ∀ t ∈ Icc t₀ t₁, Integrable (fun y => softRoot (softPar n) (D.U t y) * D.U t y) (rectPhase d L₁ L₂) := fun n t htt =>
    (hD.integrable_mul (f := fun t y => softRoot (softPar n) (D.U t y))
      ((hcont n).comp D.cont_U fun z hz => hD.nonneg z.1 hz.1 z.2) (fun t ht y => hbound n _ (hD.nonneg t ht y)) htt).1
  have hle : ∀ n, ∫ y, softRoot (softPar n) (D.U s' y) * D.U s' y ∂rectPhase d L₁ L₂
      ≤ ∫ y, (D.U s y + |D.U s y * Real.log (D.U s y)|) ∂rectPhase d L₁ L₂ := fun n => by
    rw [hD.integral_comp_eq h₁ h₂ ht (fun r hr => hasDerivAt_softRoot (softPar_pos n) hr) (hcont' n) (hbound n) hs]
    refine integral_mono (hint n s hsm) ((hD.integrable hsm).add hfin.abs) fun y => ?_
    have hU := hD.nonneg s hsm y
    calc softRoot (softPar n) (D.U s y) * D.U s y ≤ (1 + |softLog (softPar n) (D.U s y)|) * D.U s y :=
          mul_le_mul_of_nonneg_right (sqrt_one_add_sq_le _) hU
      _ = D.U s y + |softLog (softPar n) (D.U s y)| * D.U s y := by ring
      _ ≤ D.U s y + |D.U s y * Real.log (D.U s y)| := add_le_add_right (abs_softLog_mul_le n hU) _
  obtain ⟨hroot, hrootle⟩ := integrable_of_tendsto_of_integral_le (hint · s' hsm')
    (fun n y => mul_nonneg (Real.sqrt_nonneg _) (hD.nonneg s' hsm' y)) hle fun y => tendsto_softRoot_mul (hD.nonneg s' hsm' y)
  have hpt : ∀ y, |D.U s' y * Real.log (D.U s' y)| ≤ √(1 + Real.log (D.U s' y) ^ 2) * D.U s' y := fun y => by
    have hU := hD.nonneg s' hsm' y
    rw [abs_mul, abs_of_nonneg hU, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.abs_le_sqrt (by linarith)) hU
  have hfin' : Integrable (fun y => D.U s' y * Real.log (D.U s' y)) (rectPhase d L₁ L₂) :=
    hroot.mono' (Real.continuous_mul_log.comp (continuous_slice D.cont_U hsm')).aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hfin', (integral_mono hfin'.abs hroot hpt).trans (hrootle.trans_eq ?_)⟩
  rw [MeasureTheory.integral_add (hD.integrable hsm) hfin.abs, hD.mass s hsm]

/-- The integrals with the bounded logarithm converge to the entropy integral. -/
theorem tendsto_integral_softLog (hD : D.IsDensity) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hfin : Integrable (fun y => D.U t y * Real.log (D.U t y)) (rectPhase d L₁ L₂)) :
    Tendsto (fun n => ∫ y, softLog (softPar n) (D.U t y) * D.U t y ∂rectPhase d L₁ L₂) atTop
      (𝓝 (∫ y, D.U t y * Real.log (D.U t y) ∂rectPhase d L₁ L₂)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => |D.U t y * Real.log (D.U t y)|) (fun n => ?_) hfin.abs (fun n => ?_) ?_
  · exact (((continuousOn_softLog (softPar_pos n)).comp_continuous (continuous_slice D.cont_U ht) fun y => hD.nonneg t ht y).mul
      (continuous_slice D.cont_U ht)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hD.nonneg t ht y)]
    exact abs_softLog_mul_le n (hD.nonneg t ht y)
  · exact Eventually.of_forall fun y => tendsto_softLog_mul (hD.nonneg t ht y)

end TransportData.IsDensity

/-- **Entropy law.** If the entropy integral converges at one end of the time interval, it converges at the other end and has the same value. -/
theorem TransportData.IsDensity.entropy {D : TransportData d L₁ L₂ t₀ t₁} (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁)
    {s s' : ℝ} (hs : s = t₀ ∧ s' = t₁ ∨ s = t₁ ∧ s' = t₀)
    (hfin : Integrable (fun y => D.U s y * Real.log (D.U s y)) (rectPhase d L₁ L₂)) :
    Integrable (fun y => D.U s' y * Real.log (D.U s' y)) (rectPhase d L₁ L₂) ∧
      ∫ y, D.U s' y * Real.log (D.U s' y) ∂rectPhase d L₁ L₂ = ∫ y, D.U s y * Real.log (D.U s y) ∂rectPhase d L₁ L₂ := by
  have hsm : s ∈ Icc t₀ t₁ := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [ht]
  have hsm' : s' ∈ Icc t₀ t₁ := by rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ht]
  have hfin' := (hD.entropy_integrable_bound h₁ h₂ ht hs hfin).1
  refine ⟨hfin', tendsto_nhds_unique (hD.tendsto_integral_softLog hsm' hfin') ?_⟩
  refine (hD.tendsto_integral_softLog hsm hfin).congr fun n => ?_
  exact (hD.integral_comp_eq h₁ h₂ ht (fun r hr => hasDerivAt_softLog (softPar_pos n) hr) (continuousOn_softLogDeriv (softPar_pos n))
    (fun r hr => abs_softLog_le (softPar_pos n) (softPar_lt_one n) hr) hs).symm

/-! ### Growth of a weight -/

/-- The bounded increasing function `1 + r / (1 + η r)`. -/
noncomputable def capOne (η r : ℝ) : ℝ := 1 + r / (1 + η * r)

/-- The derivative of `capOne`. -/
noncomputable def capOneDeriv (η r : ℝ) : ℝ := 1 / (1 + η * r) ^ 2

theorem hasDerivAt_capOne {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : HasDerivAt (capOne η) (capOneDeriv η r) r := by
  have h2 : 0 < 1 + η * r := by positivity
  have h := ((hasDerivAt_id r).div (((hasDerivAt_id r).const_mul η).const_add 1) h2.ne').const_add 1
  have he : capOneDeriv η r = (1 * (1 + η * r) - r * (η * 1)) / (1 + η * r) ^ 2 := by
    unfold capOneDeriv
    congr 1
    ring
  rw [he]
  exact h

theorem continuousOn_capOneDeriv {η : ℝ} (hη : 0 < η) : ContinuousOn (capOneDeriv η) (Ici 0) := by
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun r (hr : 0 ≤ r) => ?_
  positivity

theorem capOne_nonneg {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : 0 ≤ capOne η r := by
  unfold capOne
  positivity

theorem capOne_le {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : capOne η r ≤ 1 + 1 / η := by
  have h2 : 0 < 1 + η * r := by positivity
  have : r / (1 + η * r) ≤ 1 / η := by
    rw [div_le_div_iff₀ h2 hη]
    linarith
  unfold capOne
  linarith

theorem capOne_le_one_add {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : capOne η r ≤ 1 + r := by
  have : r / (1 + η * r) ≤ r := div_le_self hr (by nlinarith [mul_nonneg hη.le hr])
  unfold capOne
  linarith

theorem capOneDeriv_mul_le {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : capOneDeriv η r * (1 + r) ≤ capOne η r := by
  have h2 : 0 < 1 + η * r := by positivity
  have he : capOne η r = ((1 + η * r) ^ 2 + r * (1 + η * r)) / (1 + η * r) ^ 2 := by
    unfold capOne
    field_simp
  rw [he, capOneDeriv, div_mul_eq_mul_div, one_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg hη.le hr, mul_nonneg hr (mul_nonneg hη.le hr), sq_nonneg (η * r)]

theorem tendsto_capOne (r : ℝ) : Tendsto (fun n : ℕ => capOne (1 / ((n : ℝ) + 1)) r) atTop (𝓝 (1 + r)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := r)).div ((h0.mul_const r).const_add 1) (by simp : (1 : ℝ) + 0 * r ≠ 0)
  have h2 : r / (1 + 0 * r) = r := by simp
  rw [h2] at h1
  exact h1.const_add 1

/-- The weight `exp (κ (t - s)) (1 + e / (1 + η e))`. -/
noncomputable def Weight.capped {D : TransportData d L₁ L₂ t₀ t₁} (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) (κ s : ℝ) {η : ℝ}
    (hη : 0 < η) : Weight D :=
  (Weight.ofTime D (fun t => Real.exp (κ * (t - s))) (fun t => Real.exp (κ * (t - s)) * κ)
    (fun t => by simpa using (((hasDerivAt_id t).sub_const s).const_mul κ).exp) (by fun_prop)).mul
    (V.comp (capOne η) (capOneDeriv η) he (fun _ hr => hasDerivAt_capOne hη hr) (continuousOn_capOneDeriv hη))

namespace TransportData.IsDensity

variable {D : TransportData d L₁ L₂ t₀ t₁}

/-- The rate of change of the capped weight, compared with the weight itself. -/
theorem abs_capped_rate_le (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {K : ℝ}
    (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |V.R t y| ≤ K * (1 + V.e t y)) (κ s : ℝ) {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (y : (ℝ × ℝ) × Mom d) :
    |(V.capped he κ s hη).R t y - κ * (V.capped he κ s hη).e t y| ≤ K * (V.capped he κ s hη).e t y := by
  have hexp := Real.exp_pos (κ * (t - s))
  have hr := he t ht y
  have hd : 0 ≤ capOneDeriv η (V.e t y) := by unfold capOneDeriv; positivity
  have heq : (V.capped he κ s hη).R t y - κ * (V.capped he κ s hη).e t y
      = Real.exp (κ * (t - s)) * (capOneDeriv η (V.e t y) * V.R t y) := by
    change Real.exp (κ * (t - s)) * κ * capOne η (V.e t y) + Real.exp (κ * (t - s)) * (capOneDeriv η (V.e t y) * V.R t y)
      - κ * (Real.exp (κ * (t - s)) * capOne η (V.e t y)) = _
    ring
  have hK : 0 ≤ K := by
    have h := (abs_nonneg _).trans (hR t ht y)
    exact nonneg_of_mul_nonneg_left h (by linarith)
  rw [heq, abs_mul, abs_of_pos hexp, abs_mul, abs_of_nonneg hd]
  change _ ≤ K * (Real.exp (κ * (t - s)) * capOne η (V.e t y))
  calc Real.exp (κ * (t - s)) * (capOneDeriv η (V.e t y) * |V.R t y|)
      ≤ Real.exp (κ * (t - s)) * (capOneDeriv η (V.e t y) * (K * (1 + V.e t y))) := by
        gcongr
        exact hR t ht y
    _ = K * (Real.exp (κ * (t - s)) * (capOneDeriv η (V.e t y) * (1 + V.e t y))) := by ring
    _ ≤ K * (Real.exp (κ * (t - s)) * capOne η (V.e t y)) := by
        gcongr
        exact capOneDeriv_mul_le hη hr

theorem capped_nonneg (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) (κ s : ℝ) {η : ℝ} (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) (y : (ℝ × ℝ) × Mom d) : 0 ≤ (V.capped he κ s hη).e t y :=
  mul_nonneg (Real.exp_pos _).le (capOne_nonneg hη (he t ht y))

theorem abs_capped_le (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) (κ : ℝ) {s : ℝ} (hs : s ∈ Icc t₀ t₁) {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (y : (ℝ × ℝ) × Mom d) :
    |(V.capped he κ s hη).e t y| ≤ Real.exp (|κ| * (t₁ - t₀)) * (1 + 1 / η) := by
  rw [abs_of_nonneg (capped_nonneg V he κ s hη ht y)]
  change Real.exp (κ * (t - s)) * capOne η (V.e t y) ≤ _
  have h1 : κ * (t - s) ≤ |κ| * (t₁ - t₀) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  exact mul_le_mul (Real.exp_le_exp.2 h1) (capOne_le hη (he t ht y)) (capOne_nonneg hη (he t ht y)) (Real.exp_pos _).le

/-- The transport identity for the capped weight. -/
theorem capped_identity (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {K : ℝ}
    (hK : 0 ≤ K) (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |V.R t y| ≤ K * (1 + V.e t y)) (κ : ℝ) {s : ℝ} (hs : s ∈ Icc t₀ t₁) {η : ℝ} (hη : 0 < η)
    {a b : ℝ} (ha : a ∈ Icc t₀ t₁) (hb : b ∈ Icc t₀ t₁) (hab : a ≤ b) :
    ∫ y, (V.capped he κ s hη).e b y * D.U b y ∂rectPhase d L₁ L₂ - ∫ y, (V.capped he κ s hη).e a y * D.U a y ∂rectPhase d L₁ L₂
      = ∫ t in a..b, ∫ y, (V.capped he κ s hη).R t y * D.U t y ∂rectPhase d L₁ L₂ := by
  refine hD.weight_identity_of_bounded h₁ h₂ (V.capped he κ s hη) ha hb hab
    (C := Real.exp (|κ| * (t₁ - t₀)) * (1 + 1 / η)) (C' := (K + |κ|) * (Real.exp (|κ| * (t₁ - t₀)) * (1 + 1 / η)))
    (fun t ht y => abs_capped_le V he κ hs hη ht y) fun t ht y => ?_
  have h1 := abs_capped_rate_le V he hR κ s hη ht y
  have h2 := abs_capped_le V he κ hs hη ht y
  have h3 := capped_nonneg V he κ s hη ht y
  rw [abs_of_nonneg h3] at h2
  calc |(V.capped he κ s hη).R t y|
      = |((V.capped he κ s hη).R t y - κ * (V.capped he κ s hη).e t y) + κ * (V.capped he κ s hη).e t y| := by rw [sub_add_cancel]
    _ ≤ K * (V.capped he κ s hη).e t y + |κ| * (V.capped he κ s hη).e t y := by
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_mul, abs_of_nonneg h3]
    _ = (K + |κ|) * (V.capped he κ s hη).e t y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (add_nonneg hK (abs_nonneg κ))

theorem integral_capped (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) (κ s : ℝ) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ∫ y, (V.capped he κ s hη).e t y * D.U t y ∂rectPhase d L₁ L₂
      = Real.exp (κ * (t - s)) * ∫ y, capOne η (V.e t y) * D.U t y ∂rectPhase d L₁ L₂ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change Real.exp (κ * (t - s)) * capOne η (V.e t y) * D.U t y = _
  ring

/-- Growth of the capped weight, starting from one end of the time interval. -/
theorem capped_growth (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁) (V : Weight D)
    (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {K : ℝ} (hK : 0 ≤ K) (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |V.R t y| ≤ K * (1 + V.e t y))
    {s : ℝ} (hs : s = t₀ ∨ s = t₁) {t : ℝ} (htt : t ∈ Icc t₀ t₁) {η : ℝ} (hη : 0 < η) :
    Real.exp (-(K * |t - s|)) * ∫ y, capOne η (V.e t y) * D.U t y ∂rectPhase d L₁ L₂
      ≤ ∫ y, capOne η (V.e s y) * D.U s y ∂rectPhase d L₁ L₂ := by
  rcases hs with rfl | rfl
  · have hsm : s ∈ Icc s t₁ := left_mem_Icc.2 ht
    have key := hD.capped_identity h₁ h₂ V he hK hR (-K) hsm hη hsm htt htt.1
    have hsign : 0 ≤ ∫ r in s..t, -∫ y, (V.capped he (-K) s hη).R r y * D.U r y ∂rectPhase d L₁ L₂ := by
      refine intervalIntegral.integral_nonneg htt.1 fun r hr => ?_
      have hr' : r ∈ Icc s t₁ := ⟨hr.1, hr.2.trans htt.2⟩
      refine neg_nonneg.2 (integral_nonpos fun y => mul_nonpos_of_nonpos_of_nonneg ?_ (hD.nonneg r hr' y))
      have := (abs_le.1 (abs_capped_rate_le V he hR (-K) s hη hr' y)).2
      beta_reduce
      linarith
    rw [intervalIntegral.integral_neg, ← key, integral_capped, integral_capped] at hsign
    have e1 : Real.exp (-K * (s - s)) = 1 := by simp
    have e2 : -K * (t - s) = -(K * |t - s|) := by rw [abs_of_nonneg (sub_nonneg.2 htt.1)]; ring
    rw [e1, e2] at hsign
    linarith
  · have hsm : s ∈ Icc t₀ s := right_mem_Icc.2 ht
    have key := hD.capped_identity h₁ h₂ V he hK hR K hsm hη htt hsm htt.2
    have hsign : 0 ≤ ∫ r in t..s, ∫ y, (V.capped he K s hη).R r y * D.U r y ∂rectPhase d L₁ L₂ := by
      refine intervalIntegral.integral_nonneg htt.2 fun r hr => ?_
      have hr' : r ∈ Icc t₀ s := ⟨htt.1.trans hr.1, hr.2⟩
      refine integral_nonneg fun y => mul_nonneg ?_ (hD.nonneg r hr' y)
      have := (abs_le.1 (abs_capped_rate_le V he hR K s hη hr' y)).1
      beta_reduce
      linarith
    rw [← key, integral_capped, integral_capped] at hsign
    have e1 : Real.exp (K * (s - s)) = 1 := by simp
    have e2 : K * (t - s) = -(K * |t - s|) := by rw [abs_of_nonpos (sub_nonpos.2 htt.2)]; ring
    rw [e1, e2] at hsign
    linarith

theorem integrable_capOne_mul (hD : D.IsDensity) (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {η : ℝ} (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) : Integrable (fun y => capOne η (V.e t y) * D.U t y) (rectPhase d L₁ L₂) :=
  (hD.integrable_mul (f := fun t y => capOne η (V.e t y))
    (ContinuousOn.comp (g := capOne η) (t := Ici 0) (fun r hr => (hasDerivAt_capOne hη hr).continuousAt.continuousWithinAt) V.cont_e
      fun z hz => he z.1 hz.1 z.2)
    (C := 1 + 1 / η) (fun t ht y => by rw [abs_of_nonneg (capOne_nonneg hη (he t ht y))]; exact capOne_le hη (he t ht y)) ht).1

end TransportData.IsDensity

/-- **Growth of a weight.** If `|R| ≤ K (1 + e)` and the mean of `e ≥ 0` is finite at one end of the time interval, then at every time
`∫ (1 + e) U ≤ exp (K |t - s|) ∫ (1 + e) U` at the end `s`. -/
theorem TransportData.IsDensity.weight_bound {D : TransportData d L₁ L₂ t₀ t₁} (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁)
    (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {K : ℝ} (hK : 0 ≤ K) (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |V.R t y| ≤ K * (1 + V.e t y))
    {s : ℝ} (hs : s = t₀ ∨ s = t₁) (hfin : Integrable (fun y => V.e s y * D.U s y) (rectPhase d L₁ L₂)) {t : ℝ} (htt : t ∈ Icc t₀ t₁) :
    Integrable (fun y => V.e t y * D.U t y) (rectPhase d L₁ L₂) ∧
      ∫ y, (1 + V.e t y) * D.U t y ∂rectPhase d L₁ L₂ ≤ Real.exp (K * |t - s|) * ∫ y, (1 + V.e s y) * D.U s y ∂rectPhase d L₁ L₂ := by
  have hsm : s ∈ Icc t₀ t₁ := by rcases hs with rfl | rfl <;> simp [ht]
  have hadd : Integrable (fun y => (1 + V.e s y) * D.U s y) (rectPhase d L₁ L₂) :=
    ((hD.integrable hsm).add hfin).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hM : ∀ n : ℕ, ∫ y, capOne (1 / ((n : ℝ) + 1)) (V.e t y) * D.U t y ∂rectPhase d L₁ L₂
      ≤ Real.exp (K * |t - s|) * ∫ y, (1 + V.e s y) * D.U s y ∂rectPhase d L₁ L₂ := fun n => by
    have h1 := hD.capped_growth h₁ h₂ ht V he hK hR hs htt (hη n)
    have h2 : ∫ y, capOne (1 / ((n : ℝ) + 1)) (V.e s y) * D.U s y ∂rectPhase d L₁ L₂
        ≤ ∫ y, (1 + V.e s y) * D.U s y ∂rectPhase d L₁ L₂ :=
      integral_mono (hD.integrable_capOne_mul V he (hη n) hsm) hadd fun y =>
        mul_le_mul_of_nonneg_right (capOne_le_one_add (hη n) (he s hsm y)) (hD.nonneg s hsm y)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  obtain ⟨hi, hle⟩ := integrable_of_tendsto_of_integral_le (fun n => hD.integrable_capOne_mul V he (hη n) htt)
    (fun n y => mul_nonneg (capOne_nonneg (hη n) (he t htt y)) (hD.nonneg t htt y)) hM
    fun y => (tendsto_capOne (V.e t y)).mul_const (D.U t y)
  exact ⟨(hi.sub (hD.integrable htt)).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring), hle⟩

/-- **Balance of a weight.** Under the same conditions the mean of `e` changes by the time integral of the mean of `R`. -/
theorem TransportData.IsDensity.weight_balance {D : TransportData d L₁ L₂ t₀ t₁} (hD : D.IsDensity) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ht : t₀ ≤ t₁)
    (V : Weight D) (he : ∀ t ∈ Icc t₀ t₁, ∀ y, 0 ≤ V.e t y) {K : ℝ} (hK : 0 ≤ K) (hR : ∀ t ∈ Icc t₀ t₁, ∀ y, |V.R t y| ≤ K * (1 + V.e t y))
    {s : ℝ} (hs : s = t₀ ∨ s = t₁) (hfin : Integrable (fun y => V.e s y * D.U s y) (rectPhase d L₁ L₂)) :
    ∫ y, V.e t₁ y * D.U t₁ y ∂rectPhase d L₁ L₂ - ∫ y, V.e t₀ y * D.U t₀ y ∂rectPhase d L₁ L₂
      = ∫ t in t₀..t₁, ∫ y, V.R t y * D.U t y ∂rectPhase d L₁ L₂ := by
  set M : ℝ := Real.exp (K * (t₁ - t₀)) * ∫ y, (1 + V.e s y) * D.U s y ∂rectPhase d L₁ L₂ with hMdef
  have hsm : s ∈ Icc t₀ t₁ := by rcases hs with rfl | rfl <;> simp [ht]
  have hM0 : 0 ≤ ∫ y, (1 + V.e s y) * D.U s y ∂rectPhase d L₁ L₂ :=
    integral_nonneg fun y => mul_nonneg (add_nonneg zero_le_one (he s hsm y)) (hD.nonneg s hsm y)
  have hslice : ∀ t ∈ Icc t₀ t₁, Integrable (fun y => (1 + V.e t y) * D.U t y) (rectPhase d L₁ L₂) ∧
      ∫ y, (1 + V.e t y) * D.U t y ∂rectPhase d L₁ L₂ ≤ M := fun t htt => by
    obtain ⟨hi, hle⟩ := hD.weight_bound h₁ h₂ ht V he hK hR hs hfin htt
    refine ⟨((hD.integrable htt).add hi).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring), hle.trans ?_⟩
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)) hM0
    rw [abs_le]
    constructor <;> linarith [hsm.1, hsm.2, htt.1, htt.2]
  refine hD.weight_identity h₁ h₂ V (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht (C := M) (C' := K * M) (fun t htt => ?_) fun t htt => ?_
  · have hi := (hD.weight_bound h₁ h₂ ht V he hK hR hs hfin htt).1
    refine ⟨hi, (integral_mono hi.norm (hslice t htt).1 fun y => ?_).trans (hslice t htt).2⟩
    have hU := hD.nonneg t htt y
    simp only [norm_mul, Real.norm_of_nonneg hU, Real.norm_of_nonneg (he t htt y)]
    exact mul_le_mul_of_nonneg_right (by linarith) hU
  · have hpt : ∀ y, ‖V.R t y * D.U t y‖ ≤ K * ((1 + V.e t y) * D.U t y) := fun y => by
      have hU := hD.nonneg t htt y
      rw [norm_mul, Real.norm_of_nonneg hU, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR t htt y) hU
    have hi : Integrable (fun y => V.R t y * D.U t y) (rectPhase d L₁ L₂) :=
      ((hslice t htt).1.const_mul K).mono' ((continuous_slice V.cont_R htt).mul (continuous_slice D.cont_U htt)).aestronglyMeasurable
        (Eventually.of_forall hpt)
    refine ⟨hi, (integral_mono hi.norm ((hslice t htt).1.const_mul K) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hslice t htt).2 hK

end WeibelThreshold
