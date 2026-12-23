-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Rectangle.lean - the entropy inequality applied to a potential on a rectangle
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Torus
public import WeibelThreshold.FreeEnergy

@[expose] public section

open MeasureTheory Finset Filter
open scoped ComplexConjugate Real

namespace WeibelThreshold

theorem rectMeasure_isProbability {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) : IsProbabilityMeasure (rectMeasure L₁ L₂) := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  unfold rectMeasure
  infer_instance

section Parseval

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- **Parseval's identity** on the torus for bounded measurable real functions. -/
theorem hasSum_coeff2_mul {f g : Circ × Circ → ℝ} (hf : Measurable f) (hg : Measurable g) {K : ℝ}
    (hfK : ∀ z, |f z| ≤ K) (hgK : ∀ z, |g z| ≤ K) :
    HasSum (fun k : ℤ × ℤ => conj (coeff2 f k.1 k.2) * coeff2 g k.1 k.2) ((∫ z, f z * g z ∂torM : ℝ) : ℂ) := by
  set e : UnitAddTorus (Fin 2) ≃ᵐ Circ × Circ := MeasurableEquiv.finTwoArrow with he
  have hpres : MeasurePreserving e (volume : Measure (UnitAddTorus (Fin 2))) torM :=
    volume_preserving_finTwoArrow UnitAddCircle
  have hmem : ∀ {h : Circ × Circ → ℝ}, Measurable h → (∀ z, |h z| ≤ K) →
      MemLp (fun t : UnitAddTorus (Fin 2) => (h (e t) : ℂ)) 2 volume := by
    intro h hh hhK
    refine MemLp.of_bound (Complex.measurable_ofReal.comp (hh.comp e.measurable)).aestronglyMeasurable K
      (Eventually.of_forall fun t => ?_)
    rw [Complex.norm_real]
    exact hhK _
  have hco : ∀ {h : Circ × Circ → ℝ} (hh : Measurable h) (hhK : ∀ z, |h z| ≤ K) (n : Fin 2 → ℤ),
      UnitAddTorus.mFourierCoeff ((hmem hh hhK).toLp _) n = coeff2 h (n 0) (n 1) := by
    intro h hh hhK n
    rw [UnitAddTorus.mFourierCoeff, coeff2, ← hpres.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [(hmem hh hhK).coeFn_toLp] with t ht
    rw [ht, smul_eq_mul]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply]
    rw [mul_assoc]
    rfl
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff ((hmem hf hfK).toLp _) ((hmem hg hgK).toLp _)
  have h2 : ∫ t, conj (((hmem hf hfK).toLp _ : UnitAddTorus (Fin 2) → ℂ) t) * ((hmem hg hgK).toLp _ : UnitAddTorus (Fin 2) → ℂ) t
      = ((∫ z, f z * g z ∂torM : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← hpres.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [(hmem hf hfK).coeFn_toLp, (hmem hg hgK).coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, Complex.conj_ofReal]
    push_cast
    rfl
  rw [h2] at h
  simp only [hco hf hfK, hco hg hgK] at h
  exact ((finTwoArrowEquiv ℤ).symm.hasSum_iff).2 h |>.congr_fun fun k => by simp

end Parseval

theorem hasSum_sq_coeff2 {f : Circ × Circ → ℝ} (hf : Measurable f) {K : ℝ} (hfK : ∀ z, |f z| ≤ K) :
    HasSum (fun k : ℤ × ℤ => ‖coeff2 f k.1 k.2‖ ^ 2) (∫ z, f z ^ 2 ∂torM) := by
  have h := Complex.hasSum_re (hasSum_coeff2_mul hf hf hfK hfK)
  simp only [Complex.ofReal_re] at h
  have h2 : ∫ z, f z * f z ∂torM = ∫ z, f z ^ 2 ∂torM :=
    integral_congr_ae (Eventually.of_forall fun z => (pow_two (f z)).symm)
  rw [h2] at h
  refine h.congr_fun fun k => ?_
  rw [Complex.conj_mul']
  norm_cast

/-- The point of `(0, L]` that belongs to a point of the unit circle. -/
noncomputable def toBox (L : ℝ) (z : Circ) : ℝ := L * (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)

theorem measurable_toBox (L : ℝ) : Measurable (toBox L) :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable).const_mul L

theorem toBox_mem {L : ℝ} (hL : 0 < L) (z : Circ) : toBox L z ∈ Set.Icc 0 L := by
  have h := (AddCircle.equivIoc (1 : ℝ) 0 z).2
  have h2 := h.2.trans_eq (zero_add 1)
  exact ⟨mul_nonneg hL.le h.1.le, by unfold toBox; nlinarith⟩

theorem coe_toBox_div {L : ℝ} (hL : 0 < L) (z : Circ) : ((toBox L z / L : ℝ) : Circ) = z := by
  rw [toBox, mul_div_cancel_left₀ _ hL.ne']
  exact AddCircle.coe_equivIoc

theorem measurePreserving_toBox {L : ℝ} (hL : 0 < L) : MeasurePreserving (toBox L) circM (boxMeasure L) := by
  refine ⟨measurable_toBox L, ?_⟩
  have hvol : (volume : Measure Circ) = circM := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have h1 := (AddCircle.measurePreserving_mk (1 : ℝ) 0).map_eq
  rw [hvol, zero_add] at h1
  have hm : Measurable ((↑) : ℝ → Circ) := AddCircle.measurable_mk'
  rw [← h1, Measure.map_map (measurable_toBox L) hm]
  have h2 : (toBox L ∘ ((↑) : ℝ → Circ)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun x => L * x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := by rwa [zero_add]
    simp only [Function.comp, toBox]
    rw [AddCircle.equivIoc_coe_eq this]
  rw [Measure.map_congr h2]
  have hpre : Set.Ioc (0 : ℝ) 1 = (fun x => L * x) ⁻¹' Set.Ioc 0 L := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_preimage]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h3, h4⟩
      exact ⟨by by_contra hcon; nlinarith [mul_nonneg hL.le (sub_nonneg.2 (not_lt.1 hcon))], by nlinarith⟩
  rw [hpre, ← Measure.restrict_map (measurable_const_mul L) measurableSet_Ioc, Real.map_volume_mul_left hL.ne',
    Measure.restrict_smul, abs_of_pos (inv_pos.2 hL)]
  rfl

/-- Fourier coefficients of a derivative: `L ∫ e_{-m} f' = 2 π i m ∫ e_{-m} f`. -/
theorem coeff_deriv {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (hper : f L = f 0) {m : ℤ} (hm : m ≠ 0) :
    (L : ℂ) * ∫ z, (fourier (-m) z : ℂ) * (f' (toBox L z) : ℂ) ∂circM
      = 2 * π * Complex.I * m * ∫ z, (fourier (-m) z : ℂ) * (f (toBox L z) : ℂ) ∂circM := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have key : ∀ {h : ℝ → ℝ}, Continuous h →
      ∫ z, (fourier (-m) z : ℂ) * (h (toBox L z) : ℂ) ∂circM = fourierCoeffOn hL (fun x => (h x : ℂ)) m := by
    intro h hh
    have h1 : ∀ z : Circ, (fourier (-m) z : ℂ) * (h (toBox L z) : ℂ)
        = (fun x : ℝ => (fourier (-m) ((x / L : ℝ) : Circ) : ℂ) * (h x : ℂ)) (toBox L z) := by
      intro z
      simp only [coe_toBox_div hL]
    simp_rw [h1]
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (fourier (-m) ((x / L : ℝ) : Circ) : ℂ) * (h x : ℂ))
        ((circM).map (toBox L)) := by
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul ?_ (Complex.continuous_ofReal.comp hh)
      exact (map_continuous (fourier (T := 1) (-m))).comp ((AddCircle.continuous_mk' 1).comp (continuous_id.div_const L))
    rw [← integral_map (measurable_toBox L).aemeasurable hmeas, (measurePreserving_toBox hL).map_eq, boxMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hL.le), fourierCoeffOn_eq_integral,
      ← intervalIntegral.integral_of_le hL.le, sub_zero, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  rw [key hc, key hcf, fourierCoeffOn_of_hasDerivAt hL hm (fun x _ => (hd x).ofReal_comp)
    ((Complex.continuous_ofReal.comp hc).intervalIntegrable _ _)]
  have h0 : (f L : ℂ) - (f 0 : ℂ) = 0 := by rw [hper, sub_self]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h0]
  push_cast
  field_simp
  ring

/-- The map from the torus to the rectangle. -/
noncomputable def toRect (L₁ L₂ : ℝ) : Circ × Circ → ℝ × ℝ := Prod.map (toBox L₁) (toBox L₂)

theorem measurePreserving_toRect {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    MeasurePreserving (toRect L₁ L₂) torM (rectMeasure L₁ L₂) := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  exact (measurePreserving_toBox h₁).prod (measurePreserving_toBox h₂)

/-- A potential on the rectangle: `C¹`, periodic with periods `L₁`, `L₂`; `Ax`, `Ay` are its partial derivatives. -/
structure IsPotential (L₁ L₂ : ℝ) (A Ax Ay : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous A
  cont_x : Continuous Ax
  cont_y : Continuous Ay
  deriv_x : ∀ x y, HasDerivAt (fun s => A (s, y)) (Ax (x, y)) x
  deriv_y : ∀ x y, HasDerivAt (fun s => A (x, s)) (Ay (x, y)) y
  per_x : ∀ x y, A (x + L₁, y) = A (x, y)
  per_y : ∀ x y, A (x, y + L₂) = A (x, y)

theorem bounded_toRect {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃ K, ∀ z, |f (toRect L₁ L₂ z)| ≤ K := by
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L₂))).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨K, fun z => hK _ ⟨toBox_mem h₁ z.1, toBox_mem h₂ z.2⟩⟩

theorem fourier_integrable {f : Circ × Circ → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ z, |f z| ≤ K) (m n : ℤ) :
    Integrable (fun z : Circ × Circ => (fourier (-m) z.1 : ℂ) * ((fourier (-n) z.2 : ℂ) * (f z : ℂ))) torM := by
  refine Integrable.of_bound (C := K) ?_ (Eventually.of_forall fun z => ?_)
  · exact (((map_continuous (fourier (T := 1) (-m))).measurable.comp measurable_fst).mul
      (((map_continuous (fourier (T := 1) (-n))).measurable.comp measurable_snd).mul
        (Complex.measurable_ofReal.comp hf))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real]
    simpa using hK z

section Pairing

variable {L₁ L₂ : ℝ} {A Ax Ay : ℝ × ℝ → ℝ}

theorem coeff2_deriv_x (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    (L₁ : ℂ) * coeff2 (fun z => Ax (toRect L₁ L₂ z)) m n = 2 * π * Complex.I * m * coeff2 (fun z => A (toRect L₁ L₂ z)) m n := by
  obtain ⟨K, hK⟩ := bounded_toRect h₁ h₂ hA.cont
  obtain ⟨K', hK'⟩ := bounded_toRect h₁ h₂ hA.cont_x
  have hr := (measurePreserving_toRect h₁ h₂).measurable
  rw [coeff2, coeff2, integral_prod_symm _ (fourier_integrable (f := fun z => Ax (toRect L₁ L₂ z)) (hA.cont_x.measurable.comp hr) hK' m n),
    integral_prod_symm _ (fourier_integrable (f := fun z => A (toRect L₁ L₂ z)) (hA.cont.measurable.comp hr) hK m n), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have h := coeff_deriv h₁ (f := fun s => A (s, toBox L₂ y)) (f' := fun s => Ax (s, toBox L₂ y)) (fun x => hA.deriv_x x _)
    (hA.cont_x.comp (continuous_id.prodMk continuous_const)) (by simpa using hA.per_x 0 (toBox L₂ y)) hm
  have hsw : ∀ f : ℝ × ℝ → ℝ, ∫ x, (fourier (-m) x : ℂ) * ((fourier (-n) y : ℂ) * (f (toRect L₁ L₂ (x, y)) : ℂ)) ∂circM
      = (fourier (-n) y : ℂ) * ∫ x, (fourier (-m) x : ℂ) * (f (toBox L₁ x, toBox L₂ y) : ℂ) ∂circM := by
    intro f
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [toRect, Prod.map]
    ring
  rw [hsw, hsw]
  linear_combination (fourier (-n) y : ℂ) * h

theorem coeff2_deriv_y (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    (L₂ : ℂ) * coeff2 (fun z => Ay (toRect L₁ L₂ z)) m n = 2 * π * Complex.I * n * coeff2 (fun z => A (toRect L₁ L₂ z)) m n := by
  obtain ⟨K, hK⟩ := bounded_toRect h₁ h₂ hA.cont
  obtain ⟨K', hK'⟩ := bounded_toRect h₁ h₂ hA.cont_y
  have hr := (measurePreserving_toRect h₁ h₂).measurable
  rw [coeff2, coeff2, integral_prod _ (fourier_integrable (f := fun z => Ay (toRect L₁ L₂ z)) (hA.cont_y.measurable.comp hr) hK' m n),
    integral_prod _ (fourier_integrable (f := fun z => A (toRect L₁ L₂ z)) (hA.cont.measurable.comp hr) hK m n), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have h := coeff_deriv h₂ (f := fun s => A (toBox L₁ x, s)) (f' := fun s => Ay (toBox L₁ x, s)) (fun y => hA.deriv_y _ y)
    (hA.cont_y.comp (continuous_const.prodMk continuous_id)) (by simpa using hA.per_y (toBox L₁ x) 0) hn
  simp only [toRect, Prod.map]
  rw [integral_const_mul, integral_const_mul]
  linear_combination (fourier (-m) x : ℂ) * h

/-- `(2π)² ∑ (m² + n²) |Â_{mn}|² ≤ ℓ² ⟨|∇A|²⟩` if both sides of the rectangle are at most `ℓ`. -/
theorem sum_weight_le (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) {ℓ : ℝ} (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ)
    (F : Finset (ℤ × ℤ)) :
    ∑ k ∈ F, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖coeff2 (fun z => A (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2
      ≤ (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂ := by
  obtain ⟨K₁, hK₁⟩ := bounded_toRect h₁ h₂ hA.cont_x
  obtain ⟨K₂, hK₂⟩ := bounded_toRect h₁ h₂ hA.cont_y
  have hr := measurePreserving_toRect h₁ h₂
  have hsx := hasSum_sq_coeff2 (f := fun z => Ax (toRect L₁ L₂ z)) (hA.cont_x.measurable.comp hr.measurable) hK₁
  have hsy := hasSum_sq_coeff2 (f := fun z => Ay (toRect L₁ L₂ z)) (hA.cont_y.measurable.comp hr.measurable) hK₂
  have hℓ : 0 < ℓ := h₁.trans_le hℓ₁
  have hpi := Real.pi_pos
  have hint : ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂
      = ∫ z, Ax (toRect L₁ L₂ z) ^ 2 ∂torM + ∫ z, Ay (toRect L₁ L₂ z) ^ 2 ∂torM := by
    have hb : ∀ {f : ℝ × ℝ → ℝ} {K : ℝ}, Continuous f → (∀ z, |f (toRect L₁ L₂ z)| ≤ K) →
        Integrable (fun z => f (toRect L₁ L₂ z) ^ 2) torM := by
      intro f K hf hK
      refine Integrable.of_bound (C := K ^ 2) ((hf.measurable.comp hr.measurable).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have := hK z
      gcongr
    rw [← integral_add (hb hA.cont_x hK₁) (hb hA.cont_y hK₂), ← hr.map_eq,
      integral_map hr.measurable.aemeasurable (by have := hA.cont_x; have := hA.cont_y; fun_prop)]
  have hpt : ∀ k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖coeff2 (fun z => A (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2
      ≤ (ℓ / (2 * π)) ^ 2 * (‖coeff2 (fun z => Ax (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2 + ‖coeff2 (fun z => Ay (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2) := by
    intro k
    have hone : ∀ {j : ℤ} {L : ℝ} {c d : ℂ}, 0 < L → L ≤ ℓ → (j ≠ 0 → (L : ℂ) * d = 2 * π * Complex.I * j * c) →
        (j : ℝ) ^ 2 * ‖c‖ ^ 2 ≤ (ℓ / (2 * π)) ^ 2 * ‖d‖ ^ 2 := by
      intro j L c d hL hLℓ h
      rcases eq_or_ne j 0 with rfl | hj
      · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
      · have h3 := congrArg (fun w : ℂ => ‖w‖ ^ 2) (h hj)
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast, Complex.norm_two, Real.norm_eq_abs,
          abs_of_pos hL, abs_of_pos hpi, mul_one, mul_pow, sq_abs] at h3
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h4 : L ^ 2 * ‖d‖ ^ 2 ≤ ℓ ^ 2 * ‖d‖ ^ 2 := by gcongr
        nlinarith
    have hx := hone (j := k.1) (c := coeff2 (fun z => A (toRect L₁ L₂ z)) k.1 k.2) (d := coeff2 (fun z => Ax (toRect L₁ L₂ z)) k.1 k.2) h₁ hℓ₁ fun h => coeff2_deriv_x h₁ h₂ hA h k.2
    have hy := hone (j := k.2) (c := coeff2 (fun z => A (toRect L₁ L₂ z)) k.1 k.2) (d := coeff2 (fun z => Ay (toRect L₁ L₂ z)) k.1 k.2) h₂ hℓ₂ fun h => coeff2_deriv_y h₁ h₂ hA k.1 h
    linarith
  calc _ ≤ ∑ k ∈ F, (ℓ / (2 * π)) ^ 2 * (‖coeff2 (fun z => Ax (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2
        + ‖coeff2 (fun z => Ay (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2) := sum_le_sum fun k _ => hpt k
    _ = (ℓ / (2 * π)) ^ 2 * ∑ k ∈ F, (‖coeff2 (fun z => Ax (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2
        + ‖coeff2 (fun z => Ay (toRect L₁ L₂ z)) k.1 k.2‖ ^ 2) := by rw [mul_sum]
    _ ≤ _ := by
        rw [hint]
        gcongr
        exact sum_le_hasSum F (fun k _ => by positivity) (hsx.add hsy)

/-- **Pairing of a density with a potential.** For a bounded density `q` on the rectangle with entropy `D` and a potential of zero mean,
`(∫ q A)² ≤ (2 D + D²) ⟨|∇A|²⟩ / k₁²`, `k₁ = 2π/ℓ`, with `ℓ` at least as long as both sides. -/
theorem pairing_le (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hA : IsPotential L₁ L₂ A Ax Ay) (hA0 : ∫ x, A x ∂rectMeasure L₁ L₂ = 0)
    {ℓ : ℝ} (hℓ₁ : L₁ ≤ ℓ) (hℓ₂ : L₂ ≤ ℓ) {q : ℝ × ℝ → ℝ} (hq : IsDensity (rectMeasure L₁ L₂) q) {K : ℝ} (hqK : ∀ x, |q x| ≤ K) :
    (∫ x, q x * A x ∂rectMeasure L₁ L₂) ^ 2
      ≤ (2 * entropy (rectMeasure L₁ L₂) q + entropy (rectMeasure L₁ L₂) q ^ 2)
        * ((ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂) := by
  have hr := measurePreserving_toRect h₁ h₂
  set Φ := toRect L₁ L₂ with hΦ
  obtain ⟨K', hK'⟩ := bounded_toRect h₁ h₂ hA.cont
  have hcomp : ∀ {f : ℝ × ℝ → ℝ}, Measurable f → ∫ x, f x ∂rectMeasure L₁ L₂ = ∫ z, f (Φ z) ∂torM := by
    intro f hf
    rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  have hqT : IsDensity torM fun z => q (Φ z) := by
    refine ⟨hq.measurable.comp hr.measurable, fun z => hq.nonneg _, ?_, ?_⟩
    · rw [← hcomp hq.measurable, hq.mass]
    · exact (hr.integrable_comp (hq.measurable.mul hq.measurable.log).aestronglyMeasurable).2 hq.finite_entropy
  have hD : entropy torM (fun z => q (Φ z)) = entropy (rectMeasure L₁ L₂) q :=
    (hcomp (f := fun x => q x * Real.log (q x)) (hq.measurable.mul hq.measurable.log)).symm
  obtain ⟨hsum, hle⟩ := torus_entropy_inequality hqT
  rw [hD] at hle
  set D := entropy (rectMeasure L₁ L₂) q
  set S := (ℓ / (2 * π)) ^ 2 * ∫ x, (Ax x ^ 2 + Ay x ^ 2) ∂rectMeasure L₁ L₂ with hS
  set u : ℤ × ℤ → ℂ := fun k => coeff2 (fun z => q (Φ z)) k.1 k.2 with hu
  set a : ℤ × ℤ → ℂ := fun k => coeff2 (fun z => A (Φ z)) k.1 k.2 with ha
  set w : ℤ × ℤ → ℝ := fun k => (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by simp only [hw]; positivity
  have ha0 : a (0, 0) = 0 := by
    simp only [ha, coeff2, neg_zero, fourier_zero, one_mul]
    rw [integral_complex_ofReal, ← hcomp hA.cont.measurable, hA0, Complex.ofReal_zero]
  have hterm : ∀ k, ‖u k‖ * ‖a k‖ = (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖) := by
    intro k
    rcases eq_or_ne k (0, 0) with rfl | hk
    · rw [ha0]
      simp
    · have hwk : 0 < w k := by
        refine (hw0 k).lt_of_ne fun h => hk ?_
        simp only [hw] at h
        have h3 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        have h4 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        exact Prod.ext (by exact_mod_cast h3) (by exact_mod_cast h4)
      have := (Real.sqrt_pos.2 hwk).ne'
      field_simp
  have hfin : ∀ F : Finset (ℤ × ℤ), ‖∑ k ∈ F, conj (u k) * a k‖ ^ 2 ≤ (2 * D + D ^ 2) * S := by
    intro F
    have h1 : ‖∑ k ∈ F, conj (u k) * a k‖ ≤ ∑ k ∈ F, (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      rw [norm_mul, RCLike.norm_conj, hterm]
    have h2 := sum_mul_sq_le_sq_mul_sq F (fun k => ‖u k‖ / √(w k)) fun k => √(w k) * ‖a k‖
    have h3 : ∑ k ∈ F, (‖u k‖ / √(w k)) ^ 2 ≤ 2 * D + D ^ 2 := by
      have h5 : ∑ k ∈ F, (‖u k‖ / √(w k)) ^ 2 ≤ ∑' k : ℤ × ℤ, ‖u k‖ ^ 2 / w k := by
        refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (hsum.sum_le_tsum F fun k _ => div_nonneg (sq_nonneg _) (hw0 k))
        rw [div_pow, Real.sq_sqrt (hw0 k)]
      simp only [hu, hw] at h5 ⊢
      linarith
    have h4 : ∑ k ∈ F, (√(w k) * ‖a k‖) ^ 2 ≤ S := by
      refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (sum_weight_le h₁ h₂ hA hℓ₁ hℓ₂ F)
      rw [mul_pow, Real.sq_sqrt (hw0 k)]
    calc _ ≤ (∑ k ∈ F, (‖u k‖ / √(w k)) * (√(w k) * ‖a k‖)) ^ 2 := by gcongr
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul h3 h4 (sum_nonneg fun k _ => sq_nonneg _) (le_trans (sum_nonneg fun k _ => sq_nonneg _) h3)
  have hpars := hasSum_coeff2_mul (g := fun z => A (Φ z)) hqT.measurable (hA.cont.measurable.comp hr.measurable) (K := max K K')
    (fun z => (hqK _).trans (le_max_left _ _)) fun z => (hK' z).trans (le_max_right _ _)
  have hlim := ((continuous_norm.pow 2).tendsto _).comp hpars
  have h := le_of_tendsto' hlim hfin
  simp only [Pi.pow_apply] at h
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [hcomp (f := fun x => q x * A x) (hq.measurable.mul hA.cont.measurable)]
  exact h

end Pairing

end WeibelThreshold
