-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Seeds.lean - magnetic seeds: the budget of a start with uniform kinetic momentum distribution is at most the initial field energy
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Definitions
public import WeibelThreshold.Bridge
public import WeibelThreshold.Elementary
public import WeibelThreshold.SquareConsistency
public import WeibelThreshold.TwoDimNonrel

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-! ### Definitions of the seeded start -/

/-! ### Gaussian mixtures -/

/-- The Gaussian density of mean zero and variance `1/b`. -/
noncomputable def gaussD (b y : ℝ) : ℝ := √(b / (2 * π)) * Real.exp (-(b / 2) * y ^ 2)

/-- The density `f₁` of the kinetic momentum along `z`: a mixture of Gaussians with means distributed by `ν`. -/
noncomputable def mixD (b : ℝ) (ν : Measure ℝ) (p : ℝ) : ℝ := ∫ u, gaussD b (p - u) ∂ν

section Gauss

variable {b : ℝ}

theorem gaussD_pos (hb : 0 < b) (y : ℝ) : 0 < gaussD b y := by
  have := Real.pi_pos
  unfold gaussD
  positivity

theorem gaussD_le (hb : 0 < b) (y : ℝ) : gaussD b y ≤ √(b / (2 * π)) := by
  have h : Real.exp (-(b / 2) * y ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hb.le (sq_nonneg y)])
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h

theorem norm_gaussD_le (hb : 0 < b) (y : ℝ) : ‖gaussD b y‖ ≤ √(b / (2 * π)) := by
  rw [Real.norm_of_nonneg (gaussD_pos hb y).le]
  exact gaussD_le hb y

theorem continuous_gaussD (b : ℝ) : Continuous (gaussD b) := by
  unfold gaussD
  fun_prop

theorem beamDensity_eq_gaussD (d : ℕ) (hb : 0 < b) (u P : ℝ) : beamDensity (volume : Measure (Mom d)) energyNR b u P = gaussD b (P - u) :=
  beamDensity_NR d hb u P

theorem integrable_gaussD (hb : 0 < b) : Integrable (gaussD b) := (integrable_exp_neg_mul_sq (half_pos hb)).const_mul _

theorem integral_gaussD (hb : 0 < b) : ∫ y, gaussD b y = 1 := by
  have h := integral_beamDensity (energyLaw_NR 0 hb) (beamFinite_NR 0 hb 0)
  simpa only [beamDensity_eq_gaussD 0 hb, sub_zero] using h

/-- Shifted Gaussians averaged with any weight: the integral over the line is the integral of the weight. -/
theorem shift_average (hb : 0 < b) {Z : Type*} [MeasurableSpace Z] {q : Measure Z} [SFinite q] {s c : Z → ℝ} (hs : Measurable s) (hc : Integrable c q) :
    Integrable (fun P => ∫ z, gaussD b (P - s z) * c z ∂q) ∧ ∫ P, ∫ z, gaussD b (P - s z) * c z ∂q = ∫ z, c z ∂q := by
  have hmeas : AEStronglyMeasurable (fun y : Z × ℝ => gaussD b (y.2 - s y.1) * c y.1) (q.prod volume) :=
    ((continuous_gaussD b).measurable.comp (measurable_snd.sub (hs.comp measurable_fst))).aestronglyMeasurable.mul hc.aestronglyMeasurable.comp_fst
  have hint : Integrable (fun y : Z × ℝ => gaussD b (y.2 - s y.1) * c y.1) (q.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun z => ((integrable_gaussD hb).comp_sub_right (s z)).mul_const (c z), ?_⟩
    refine hc.norm.congr (Eventually.of_forall fun z => ?_)
    simp only [norm_mul]
    rw [integral_mul_const]
    simp_rw [Real.norm_of_nonneg (gaussD_pos hb _).le]
    rw [integral_sub_right_eq_self (gaussD b) (s z), integral_gaussD hb, one_mul]
  refine ⟨hint.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_mul_const, integral_sub_right_eq_self (gaussD b) (s z), integral_gaussD hb, one_mul]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem integrable_gaussD_shift (hb : 0 < b) (p : ℝ) : Integrable (fun u => gaussD b (p - u)) ν :=
  Integrable.of_bound (C := √(b / (2 * π))) ((continuous_gaussD b).comp (by fun_prop : Continuous fun u : ℝ => p - u)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_gaussD_le hb _)

theorem mixD_pos (hb : 0 < b) (p : ℝ) : 0 < mixD b ν p := by
  refine (integral_pos_iff_support_of_nonneg (fun u => (gaussD_pos hb _).le) (integrable_gaussD_shift hb p)).2 ?_
  have : Function.support (fun u => gaussD b (p - u)) = Set.univ := by
    ext u
    simp [(gaussD_pos hb (p - u)).ne']
  rw [this]
  simp

theorem mixD_le (hb : 0 < b) (p : ℝ) : mixD b ν p ≤ √(b / (2 * π)) := by
  have h := integral_mono (integrable_gaussD_shift (ν := ν) hb p) (integrable_const _) fun u => gaussD_le hb (p - u)
  simpa [mixD] using h

theorem continuous_mixD (hb : 0 < b) : Continuous (mixD b ν) :=
  continuous_of_dominated (bound := fun _ => √(b / (2 * π)))
    (fun p => (integrable_gaussD_shift hb p).aestronglyMeasurable) (fun p => Eventually.of_forall fun u => norm_gaussD_le hb _) (integrable_const _)
    (Eventually.of_forall fun u => (continuous_gaussD b).comp (by fun_prop))

omit [IsProbabilityMeasure ν] in
theorem integral_beamDensity_eq (d : ℕ) (hb : 0 < b) (p : ℝ) : ∫ u, beamDensity (volume : Measure (Mom d)) energyNR b u p ∂ν = mixD b ν p := by
  simp_rw [beamDensity_eq_gaussD d hb]
  rfl

omit [IsProbabilityMeasure ν] in
/-- The uniform beams are a product: a Gaussian in `w` times the density `f₁` of `p`. -/
theorem uniformBeams_eq (d : ℕ) (hb : 0 < b) (w : Mom d) (p : ℝ) :
    uniformBeams energyNR b ν w p = Real.exp (-(b / 2) * ‖w‖ ^ 2) / partitionFn (volume : Measure (Mom d)) energyNR b 0 * mixD b ν p := by
  have hZ := (energyLaw_NR d hb).partitionFn_pos
  unfold uniformBeams mixD
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  have hN := (beamNorm_pos (energyLaw_NR d hb) (beamFinite_NR d hb u)).ne'
  have h1 : Real.exp (-b * energyNR w p + b * u * p) = Real.exp (-(b / 2) * ‖w‖ ^ 2) * (Real.exp (-(b / 2) * p ^ 2) * Real.exp (b * u * p)) := by
    rw [← Real.exp_add, ← Real.exp_add, energyNR]
    congr 1
    ring
  have h2 := (hZ 0).ne'
  rw [← beamDensity_eq_gaussD d hb, beamDensity, partitionFn_NR d b p, h1]
  field_simp

/-! ### The convexity of relative entropy over the beams -/

/-- The log-sum inequality for the beams, with the value of the relative entropy of two shifted Gaussians inserted. -/
theorem mixD_log_sum (hb : 0 < b) (hν1 : Integrable (fun u : ℝ => u) ν) (P a : ℝ) :
    mixD b ν (P - a) * (Real.log (mixD b ν (P - a) / mixD b ν P) + b / 2 * ((P - a) ^ 2 - P ^ 2)) ≤ ∫ u, gaussD b (P - a - u) * (-(b * a) * u) ∂ν := by
  have hα := mixD_pos (ν := ν) hb (P - a)
  have hβ := mixD_pos (ν := ν) hb P
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = mixD b ν (P - a) / mixD b ν P := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log s + b / 2 * ((P - a) ^ 2 - P ^ 2) := ⟨_, rfl⟩
  have hpt : ∀ u : ℝ, gaussD b (P - a - u) * (l + 1) - s * gaussD b (P - u) ≤ gaussD b (P - a - u) * (-(b * a) * u) := by
    intro u
    have h1 : s * gaussD b (P - u) = gaussD b (P - a - u) * Real.exp (l + b * a * u) := by
      rw [hl, Real.exp_add, Real.exp_add, Real.exp_log hs0, gaussD, gaussD]
      have : Real.exp (-(b / 2) * (P - u) ^ 2)
          = Real.exp (-(b / 2) * (P - a - u) ^ 2) * (Real.exp (b / 2 * ((P - a) ^ 2 - P ^ 2)) * Real.exp (b * a * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      ring
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l + b * a * u)) (gaussD_pos hb (P - a - u)).le
    rw [h1]
    linarith
  have hi1 : Integrable (fun u => gaussD b (P - a - u) * (-(b * a) * u)) ν :=
    (hν1.const_mul (-(b * a))).bdd_mul (c := √(b / (2 * π))) (integrable_gaussD_shift hb _).aestronglyMeasurable (Eventually.of_forall fun _ => norm_gaussD_le hb _)
  have hi2 := (integrable_gaussD_shift (ν := ν) hb (P - a)).mul_const (l + 1)
  have hi3 := (integrable_gaussD_shift (ν := ν) hb P).const_mul s
  have h := integral_mono (hi2.sub hi3) hi1 hpt
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi2 hi3, integral_mul_const, integral_const_mul] at h
  have h3 : s * mixD b ν P = mixD b ν (P - a) := by rw [hs]; field_simp
  change mixD b ν (P - a) * (l + 1) - s * mixD b ν P ≤ _ at h
  rw [h3] at h
  rw [← hs, ← hl]
  linarith

end Gauss

/-! ### The canonical momentum of a seeded start -/

section Seed

variable {b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {A₀ : X → ℝ} {M : ℝ}

/-- The distribution of `u + A₀(x)`, with `u` distributed by `ν` and `x` uniform in the box. -/
noncomputable def seedDrift (ν : Measure ℝ) (m : Measure X) (A₀ : X → ℝ) : Measure ℝ := (ν.prod m).map fun z => z.1 + A₀ z.2

theorem measurable_seedShift (hA : Measurable A₀) : Measurable fun z : ℝ × X => z.1 + A₀ z.2 := measurable_fst.add (hA.comp measurable_snd)

theorem seedDrift_isProbability (hA : Measurable A₀) : IsProbabilityMeasure (seedDrift ν m A₀) := by
  unfold seedDrift
  exact (Measure.isProbabilityMeasure_map_iff (measurable_seedShift hA).aemeasurable).2 inferInstance

/-- A continuous function of a bounded potential is integrable over the box. -/
theorem integrable_comp_bounded {k : ℝ → ℝ} (hk : Continuous k) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) : Integrable (fun x => k (A₀ x)) m := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hk.continuousOn
  exact Integrable.of_bound (C := C) (hk.measurable.comp hA).aestronglyMeasurable (Eventually.of_forall fun x => hC _ (abs_le.1 (hM x)))

theorem integrable_id_of_sq (hν2 : Integrable (fun u : ℝ => u ^ 2) ν) : Integrable (fun u : ℝ => u) ν := by
  refine ((integrable_const (1 : ℝ)).add hν2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]

theorem seedShift_sq (hν2 : Integrable (fun u : ℝ => u ^ 2) ν) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) :
    Integrable (fun z : ℝ × X => z.1 ^ 2 + 2 * (z.1 * A₀ z.2)) (ν.prod m) ∧ Integrable (fun z : ℝ × X => A₀ z.2 ^ 2) (ν.prod m) ∧
      (fun z : ℝ × X => (z.1 + A₀ z.2) ^ 2) = fun z => z.1 ^ 2 + 2 * (z.1 * A₀ z.2) + A₀ z.2 ^ 2 := by
  have hA1 : Integrable A₀ m := integrable_comp_bounded (k := fun a => a) continuous_id hA hM
  have hA2 : Integrable (fun x => A₀ x ^ 2) m := integrable_comp_bounded (k := fun a => a ^ 2) (by fun_prop) hA hM
  refine ⟨(hν2.comp_fst m).add (((integrable_id_of_sq hν2).mul_prod hA1).const_mul 2), hA2.comp_snd ν, ?_⟩
  ext z
  ring

theorem integrable_sq_seedDrift (hν2 : Integrable (fun u : ℝ => u ^ 2) ν) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) :
    Integrable (fun u : ℝ => u ^ 2) (seedDrift ν m A₀) := by
  obtain ⟨i12, i3, hsq⟩ := seedShift_sq (m := m) hν2 hA hM
  rw [seedDrift, integrable_map_measure (by fun_prop) (measurable_seedShift hA).aemeasurable]
  change Integrable (fun z : ℝ × X => (z.1 + A₀ z.2) ^ 2) _
  rw [hsq]
  exact i12.add i3

/-- Integrability, mean and mean square of `u + A₀(x)`. -/
theorem seedDrift_moments (hν2 : Integrable (fun u : ℝ => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M)
    (hA0 : ∫ x, A₀ x ∂m = 0) :
    Integrable (fun u : ℝ => u ^ 2) (seedDrift ν m A₀) ∧ ∫ u, u ∂seedDrift ν m A₀ = 0 ∧
      ∫ u, u ^ 2 ∂seedDrift ν m A₀ = ∫ u, u ^ 2 ∂ν + ∫ x, A₀ x ^ 2 ∂m := by
  have hs := measurable_seedShift (X := X) hA
  have hν1 := integrable_id_of_sq hν2
  have hA1 : Integrable A₀ m := integrable_comp_bounded (k := fun a => a) continuous_id hA hM
  have i1 : Integrable (fun z : ℝ × X => z.1 ^ 2) (ν.prod m) := hν2.comp_fst m
  have i2 : Integrable (fun z : ℝ × X => 2 * (z.1 * A₀ z.2)) (ν.prod m) := (hν1.mul_prod hA1).const_mul 2
  obtain ⟨i12, i3, hsq⟩ := seedShift_sq (m := m) hν2 hA hM
  refine ⟨integrable_sq_seedDrift hν2 hA hM, ?_, ?_⟩
  · rw [seedDrift, integral_map hs.aemeasurable (by fun_prop), integral_add (hν1.comp_fst m) (hA1.comp_snd ν), integral_fun_fst (fun u : ℝ => u), integral_fun_snd A₀]
    simp [hν0, hA0]
  · rw [seedDrift, integral_map hs.aemeasurable (by fun_prop), hsq, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_prod_mul (fun u : ℝ => u) A₀, hν0, integral_fun_fst (fun u : ℝ => u ^ 2), integral_fun_snd (fun x => A₀ x ^ 2)]
    simp

omit [IsProbabilityMeasure m] in
theorem seedDensity_eq (d : ℕ) (hb : 0 < b) (P : ℝ) : seedDensity d energyNR b ν m A₀ P = ∫ x, mixD b ν (P - A₀ x) ∂m := by
  unfold seedDensity
  simp_rw [integral_beamDensity_eq d hb]

theorem integrable_gaussD_seed (hb : 0 < b) (hA : Measurable A₀) (P : ℝ) : Integrable (fun z : ℝ × X => gaussD b (P - (z.1 + A₀ z.2))) (ν.prod m) :=
  Integrable.of_bound (C := √(b / (2 * π))) ((continuous_gaussD b).measurable.comp (measurable_const.sub (measurable_seedShift hA))).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_gaussD_le hb _)

theorem seedDensity_eq_prod (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (P : ℝ) :
    seedDensity d energyNR b ν m A₀ P = ∫ z, gaussD b (P - (z.1 + A₀ z.2)) ∂ν.prod m := by
  rw [seedDensity_eq d hb, integral_prod_symm _ (integrable_gaussD_seed hb hA P)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  ring

/-- With a magnetic seed the canonical momentum has again the distribution of beams, with drifts distributed as `u + A₀(x)`. -/
theorem seedMomentum_eq (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) :
    seedMomentum d energyNR b ν m A₀ = beamMomentum (volume : Measure (Mom d)) energyNR b (seedDrift ν m A₀) := by
  unfold seedMomentum beamMomentum
  congr 1
  funext P
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (gaussD b (P - u)) := ((continuous_gaussD b).measurable.comp (by fun_prop)).ennreal_ofReal
  simp_rw [beamDensity_eq_gaussD d hb]
  rw [seedDrift, lintegral_map hm (measurable_seedShift hA), seedDensity_eq_prod d hb hA,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussD_seed hb hA P) (Eventually.of_forall fun _ => (gaussD_pos hb _).le)]

theorem measurable_seedDensity (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) : Measurable (seedDensity d energyNR b ν m A₀) := by
  have h : Measurable (Function.uncurry fun (P : ℝ) (x : X) => mixD b ν (P - A₀ x)) :=
    (continuous_mixD hb).measurable.comp (measurable_fst.sub (hA.comp measurable_snd))
  have h2 := h.stronglyMeasurable.integral_prod_right (ν := m)
  have h3 : seedDensity d energyNR b ν m A₀ = fun P => ∫ x, mixD b ν (P - A₀ x) ∂m := funext fun P => seedDensity_eq d hb P
  rw [h3]
  exact h2.measurable

theorem integrable_mixD_seed (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) : Integrable (fun x => mixD b ν (P - A₀ x)) m :=
  integrable_comp_bounded (k := fun a => mixD b ν (P - a)) ((continuous_mixD hb).comp (by fun_prop)) hA hM

theorem seedDensity_pos (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) : 0 < seedDensity d energyNR b ν m A₀ P := by
  rw [seedDensity_eq d hb]
  refine (integral_pos_iff_support_of_nonneg (fun x => (mixD_pos hb _).le) (integrable_mixD_seed hb hA hM P)).2 ?_
  have : Function.support (fun x => mixD b ν (P - A₀ x)) = Set.univ := by
    ext x
    simp [(mixD_pos (ν := ν) hb (P - A₀ x)).ne']
  rw [this]
  simp

/-! ### The free energy of the seeded start at one canonical momentum -/

/-- The inequality at one `P`. After integration over `P` the right side is zero. -/
theorem seed_fibre_le (hb : 0 < b) (hν1 : Integrable (fun u : ℝ => u) ν) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) {G : ℝ} (hG0 : 0 < G)
    (hG : G = ∫ x, mixD b ν (P - A₀ x) ∂m) :
    ∫ x, mixD b ν (P - A₀ x) * (Real.log (mixD b ν (P - A₀ x) / G) + b / 2 * ((P - A₀ x) ^ 2 - P ^ 2)) ∂m
      ≤ ∫ z, gaussD b (P - (z.1 + A₀ z.2)) * (-b * (z.1 * A₀ z.2)) ∂ν.prod m + (mixD b ν P - G) := by
  have hf := fun q => mixD_pos (ν := ν) hb q
  have hcf := continuous_mixD (ν := ν) hb
  have hA1 : Integrable A₀ m := integrable_comp_bounded (k := fun a => a) continuous_id hA hM
  have hprod : Integrable (fun z : ℝ × X => gaussD b (P - (z.1 + A₀ z.2)) * (-b * (z.1 * A₀ z.2))) (ν.prod m) :=
    ((hν1.mul_prod hA1).const_mul (-b)).bdd_mul (c := √(b / (2 * π))) (integrable_gaussD_seed hb hA P).aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_gaussD_le hb _)
  have hi := integrable_mixD_seed (ν := ν) (m := m) hb hA hM P
  have hleft : Integrable (fun x => mixD b ν (P - A₀ x) * (Real.log (mixD b ν (P - A₀ x) / G) + b / 2 * ((P - A₀ x) ^ 2 - P ^ 2))) m := by
    refine integrable_comp_bounded (k := fun a => mixD b ν (P - a) * (Real.log (mixD b ν (P - a) / G) + b / 2 * ((P - a) ^ 2 - P ^ 2))) ?_ hA hM
    have h1 : Continuous fun a : ℝ => mixD b ν (P - a) := hcf.comp (by fun_prop)
    exact h1.mul (((h1.div_const G).log fun a => (div_pos (hf _) hG0).ne').add (by fun_prop))
  have hpt : ∀ x, mixD b ν (P - A₀ x) * (Real.log (mixD b ν (P - A₀ x) / G) + b / 2 * ((P - A₀ x) ^ 2 - P ^ 2))
      ≤ (∫ u, gaussD b (P - (u + A₀ x)) * (-b * (u * A₀ x)) ∂ν) + mixD b ν (P - A₀ x) * (mixD b ν P / G - 1) := by
    intro x
    have h1 := mixD_log_sum hb hν1 P (A₀ x)
    have h2 : ∫ u, gaussD b (P - (u + A₀ x)) * (-b * (u * A₀ x)) ∂ν = ∫ u, gaussD b (P - A₀ x - u) * (-(b * A₀ x) * u) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [show P - (u + A₀ x) = P - A₀ x - u by ring]
      ring
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hf P) hG0)) (hf (P - A₀ x)).le
    have h4 : Real.log (mixD b ν (P - A₀ x) / G) = Real.log (mixD b ν (P - A₀ x) / mixD b ν P) + Real.log (mixD b ν P / G) := by
      rw [Real.log_div (hf _).ne' hG0.ne', Real.log_div (hf _).ne' (hf _).ne', Real.log_div (hf _).ne' hG0.ne']
      ring
    rw [h2, h4]
    linarith
  have h := integral_mono hleft (hprod.integral_prod_right.add (hi.mul_const _)) hpt
  refine h.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hprod.integral_prod_right (hi.mul_const _), integral_mul_const, ← hG, integral_prod_symm _ hprod]
  congr 1
  field_simp

/-- The Gaussian density of the momenta `w`. -/
noncomputable def gaussW (d : ℕ) (b : ℝ) (w : Mom d) : ℝ := Real.exp (-(b / 2) * ‖w‖ ^ 2) / partitionFn (volume : Measure (Mom d)) energyNR b 0

omit [IsProbabilityMeasure ν] in
theorem gaussW_facts (d : ℕ) (hb : 0 < b) :
    (∀ w, 0 < gaussW d b w) ∧ Integrable (gaussW d b) ∧ ∫ w, gaussW d b w = 1 ∧ Integrable (fun w => ‖w‖ ^ 2 / 2 * gaussW d b w) ∧
      Integrable (fun w => gaussW d b w * Real.log (gaussW d b w)) ∧
      ∫ w, gaussW d b w * Real.log (gaussW d b w) = -(b * ∫ w, ‖w‖ ^ 2 / 2 * gaussW d b w) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
  have hZ := (energyLaw_NR d hb).partitionFn_pos 0
  have hpos : ∀ w, 0 < gaussW d b w := fun w => div_pos (Real.exp_pos _) hZ
  have h1 : Integrable (gaussW d b) := (integrable_gauss d (half_pos hb)).div_const _
  have h2 : ∫ w, gaussW d b w = 1 := by
    unfold gaussW
    rw [integral_div, div_eq_one_iff_eq hZ.ne']
    unfold partitionFn
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [energyNR]
    congr 1
    ring
  have h3 : Integrable (fun w => ‖w‖ ^ 2 / 2 * gaussW d b w) := by
    refine ((integrable_sq_gauss d (half_pos hb)).div_const (2 * partitionFn (volume : Measure (Mom d)) energyNR b 0)).congr (Eventually.of_forall fun w => ?_)
    simp only [gaussW]
    field_simp
  have h4 : (fun w => gaussW d b w * Real.log (gaussW d b w))
      = fun w => -b * (‖w‖ ^ 2 / 2 * gaussW d b w) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) * gaussW d b w := by
    funext w
    have : Real.log (gaussW d b w) = -(b / 2) * ‖w‖ ^ 2 - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
      unfold gaussW
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rw [this]
    ring
  refine ⟨hpos, h1, h2, h3, ?_, ?_⟩
  · rw [h4]
    exact (h3.const_mul (-b)).sub (h1.const_mul _)
  · rw [h4, integral_sub (h3.const_mul (-b)) (h1.const_mul _), integral_const_mul, integral_const_mul, h2]
    ring

/-- The density in the box at given `P`, `p_P(x) = f₁(P - A₀(x)) / g(P)`. -/
noncomputable def seedP (d : ℕ) (b : ℝ) (ν : Measure ℝ) (m : Measure X) (A₀ : X → ℝ) (P : ℝ) (x : X) : ℝ :=
  mixD b ν (P - A₀ x) / seedDensity d energyNR b ν m A₀ P

theorem seedP_facts (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) :
    (∀ x, 0 < seedP d b ν m A₀ P x) ∧ Integrable (seedP d b ν m A₀ P) m ∧ ∫ x, seedP d b ν m A₀ P x ∂m = 1 ∧
      Integrable (fun x => seedP d b ν m A₀ P x * Real.log (seedP d b ν m A₀ P x)) m ∧
      Integrable (fun x => (P - A₀ x) ^ 2 / 2 * seedP d b ν m A₀ P x) m := by
  have hG := seedDensity_pos (ν := ν) (m := m) d hb hA hM P
  have hc : Continuous fun a : ℝ => mixD b ν (P - a) / seedDensity d energyNR b ν m A₀ P := ((continuous_mixD hb).comp (by fun_prop)).div_const _
  refine ⟨fun x => div_pos (mixD_pos hb _) hG, integrable_comp_bounded hc hA hM, ?_, ?_, ?_⟩
  · unfold seedP
    rw [integral_div, ← seedDensity_eq d hb, div_self hG.ne']
  · exact integrable_comp_bounded (Real.continuous_mul_log.comp hc) hA hM
  · exact integrable_comp_bounded (k := fun a => (P - a) ^ 2 / 2 * (mixD b ν (P - a) / seedDensity d energyNR b ν m A₀ P)) ((by fun_prop : Continuous fun a : ℝ => (P - a) ^ 2 / 2).mul hc) hA hM

/-- At given `P` the seeded start is a product. Its entropy and its kinetic energy are sums. -/
theorem seed_entropy_kinetic (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) {ρ₀ : ℝ × X × Mom d → ℝ} {P : ℝ}
    (h : ∀ x w, ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity d energyNR b ν m A₀ P) :
    entropyAt volume m ρ₀ P = ∫ x, seedP d b ν m A₀ P x * Real.log (seedP d b ν m A₀ P x) ∂m + ∫ w, gaussW d b w * Real.log (gaussW d b w) ∧
      kineticAt volume energyNR m A₀ ρ₀ P = (∫ w, ‖w‖ ^ 2 / 2 * gaussW d b w) + ∫ x, (P - A₀ x) ^ 2 / 2 * seedP d b ν m A₀ P x ∂m := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := seedP_facts (ν := ν) (m := m) d hb hA hM P
  obtain ⟨r0, r1, r2, r3, r4, -⟩ := gaussW_facts d hb
  set p := seedP d b ν m A₀ P with hp
  set r := gaussW d b with hr
  have hform : ∀ y : X × Mom d, ρ₀ (P, y) = p y.1 * r y.2 := by
    rintro ⟨x, w⟩
    rw [h x w, uniformBeams_eq d hb, hp, hr, seedP, gaussW]
    ring
  constructor
  · have h1 : ∀ y : X × Mom d, ρ₀ (P, y) * Real.log (ρ₀ (P, y)) = (p y.1 * Real.log (p y.1)) * r y.2 + p y.1 * (r y.2 * Real.log (r y.2)) := by
      intro y
      rw [hform, Real.log_mul (p0 _).ne' (r0 _).ne']
      ring
    unfold entropyAt
    simp_rw [h1]
    rw [integral_add (p3.mul_prod r1) (p1.mul_prod r4), integral_prod_mul (fun x => p x * Real.log (p x)) r, integral_prod_mul p (fun w => r w * Real.log (r w)),
      r2, p2, mul_one, one_mul]
  · have h1 : ∀ y : X × Mom d, energyNR y.2 (P - A₀ y.1) * ρ₀ (P, y) = p y.1 * (‖y.2‖ ^ 2 / 2 * r y.2) + ((P - A₀ y.1) ^ 2 / 2 * p y.1) * r y.2 := by
      intro y
      rw [hform, energyNR]
      ring
    unfold kineticAt
    simp_rw [h1]
    rw [integral_add (p1.mul_prod r3) (p4.mul_prod r1), integral_prod_mul p (fun w : Mom d => ‖w‖ ^ 2 / 2 * r w),
      integral_prod_mul (fun x => (P - A₀ x) ^ 2 / 2 * p x) r, r2, p2, mul_one, one_mul]

/-- The free energy at one `P`, multiplied by the density of `P`. The momenta `w` drop out. -/
theorem seed_free_energy (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) {ρ₀ : ℝ × X × Mom d → ℝ} {P : ℝ}
    (h : ∀ x w, ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity d energyNR b ν m A₀ P) :
    seedDensity d energyNR b ν m A₀ P
        * (b * kineticAt volume energyNR m A₀ ρ₀ P + (entropyAt volume m ρ₀ P + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)))
      = ∫ x, mixD b ν (P - A₀ x) * (Real.log (mixD b ν (P - A₀ x) / seedDensity d energyNR b ν m A₀ P) + b / 2 * ((P - A₀ x) ^ 2 - P ^ 2)) ∂m := by
  obtain ⟨-, p1, p2, p3, p4⟩ := seedP_facts (ν := ν) (m := m) d hb hA hM P
  obtain ⟨-, -, -, -, -, r5⟩ := gaussW_facts d hb
  obtain ⟨e1, e2⟩ := seed_entropy_kinetic d hb hA hM h
  have hG := seedDensity_pos (ν := ν) (m := m) d hb hA hM P
  have hZ : Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P) = -(b / 2) * P ^ 2 + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) := by
    rw [partitionFn_NR d b P, Real.log_mul (Real.exp_pos _).ne' ((energyLaw_NR d hb).partitionFn_pos 0).ne', Real.log_exp]
  have hsplit : (fun x => mixD b ν (P - A₀ x) * (Real.log (mixD b ν (P - A₀ x) / seedDensity d energyNR b ν m A₀ P) + b / 2 * ((P - A₀ x) ^ 2 - P ^ 2)))
      = fun x => seedDensity d energyNR b ν m A₀ P * (seedP d b ν m A₀ P x * Real.log (seedP d b ν m A₀ P x)
          + b * ((P - A₀ x) ^ 2 / 2 * seedP d b ν m A₀ P x) - b / 2 * P ^ 2 * seedP d b ν m A₀ P x) := by
    funext x
    simp only [seedP]
    field_simp
    ring
  have p34 : Integrable (fun x => seedP d b ν m A₀ P x * Real.log (seedP d b ν m A₀ P x) + b * ((P - A₀ x) ^ 2 / 2 * seedP d b ν m A₀ P x)) m :=
    p3.add (p4.const_mul b)
  rw [hsplit, integral_const_mul, integral_sub p34 (p1.const_mul _), integral_add p3 (p4.const_mul b), integral_const_mul,
    integral_const_mul, p2, e1, e2, r5, hZ]
  ring

end Seed

section Budget

variable {b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {A₀ : X → ℝ} {M : ℝ}

/-- The bound of `seed_fibre_le` is integrable in `P`, and its integral is zero because `A₀` has mean zero. -/
theorem seed_bound_integral (d : ℕ) (hb : 0 < b) (hν1 : Integrable (fun u : ℝ => u) ν) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (hA0 : ∫ x, A₀ x ∂m = 0) :
    Integrable (fun P => ∫ z, gaussD b (P - (z.1 + A₀ z.2)) * (-b * (z.1 * A₀ z.2)) ∂ν.prod m + (mixD b ν P - seedDensity d energyNR b ν m A₀ P)) ∧
      ∫ P, (∫ z, gaussD b (P - (z.1 + A₀ z.2)) * (-b * (z.1 * A₀ z.2)) ∂ν.prod m + (mixD b ν P - seedDensity d energyNR b ν m A₀ P)) = 0 := by
  have hs := measurable_seedShift (X := X) hA
  have hA1 : Integrable A₀ m := integrable_comp_bounded (k := fun a => a) continuous_id hA hM
  obtain ⟨i1, e1⟩ := shift_average hb hs ((hν1.mul_prod hA1).const_mul (-b))
  obtain ⟨i2, e2⟩ := shift_average (q := ν) (s := fun u => u) (c := fun _ => 1) hb measurable_id (integrable_const _)
  obtain ⟨i3, e3⟩ := shift_average (q := ν.prod m) (c := fun _ => 1) hb hs (integrable_const _)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at i2 e2 i3 e3
  have h3 : (fun P => ∫ z, gaussD b (P - (z.1 + A₀ z.2)) ∂ν.prod m) = seedDensity d energyNR b ν m A₀ := funext fun P => (seedDensity_eq_prod d hb hA P).symm
  rw [h3] at i3 e3
  change Integrable (mixD b ν) at i2
  change ∫ P, mixD b ν P = 1 at e2
  refine ⟨i1.add (i2.sub i3), ?_⟩
  have i23 : Integrable (fun P => mixD b ν P - seedDensity d energyNR b ν m A₀ P) := i2.sub i3
  rw [integral_add i1 i23, integral_sub i2 i3, e1, e2, e3, integral_const_mul, integral_prod_mul (fun u : ℝ => u) A₀, hA0]
  simp

/-- An integral over the canonical momentum of the seeded start. -/
theorem integral_seedMomentum (d : ℕ) (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) {φ : ℝ → ℝ} (hφ : Integrable φ (seedMomentum d energyNR b ν m A₀)) :
    Integrable (fun P => seedDensity d energyNR b ν m A₀ P * φ P) ∧ ∫ P, φ P ∂seedMomentum d energyNR b ν m A₀ = ∫ P, seedDensity d energyNR b ν m A₀ P * φ P := by
  have hm : Measurable fun P => ENNReal.ofReal (seedDensity d energyNR b ν m A₀ P) := (measurable_seedDensity d hb hA).ennreal_ofReal
  have hfin : ∀ᵐ P : ℝ, ENNReal.ofReal (seedDensity d energyNR b ν m A₀ P) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hsm : ∀ P : ℝ, (ENNReal.ofReal (seedDensity d energyNR b ν m A₀ P)).toReal • φ P = seedDensity d energyNR b ν m A₀ P * φ P := fun P => by
    rw [ENNReal.toReal_ofReal (seedDensity_pos d hb hA hM P).le, smul_eq_mul]
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul' hm hfin).1 hφ
    simpa only [hsm] using h
  · rw [seedMomentum, integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [hsm]

omit [IsProbabilityMeasure ν] in
theorem integrable_log_partitionFn_NR (d : ℕ) (hb : 0 < b) {g : Measure ℝ} [IsFiniteMeasure g] (hP2 : Integrable (fun P : ℝ => P ^ 2) g) :
    Integrable (fun P => Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)) g := by
  refine ((hP2.const_mul (-(b / 2))).add (integrable_const (Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0)))).congr
    (Eventually.of_forall fun P => ?_)
  change -(b / 2) * P ^ 2 + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b 0) = Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)
  rw [partitionFn_NR d b P, Real.log_mul (Real.exp_pos _).ne' ((energyLaw_NR d hb).partitionFn_pos 0).ne', Real.log_exp]

/-- **The budget of a magnetic seed.** In a box of any dimension the free energy of the start is at most the initial field energy. -/
theorem seed_budget_le (d : ℕ) (hb : 0 < b) (hν2 : Integrable (fun u : ℝ => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M)
    (hA0 : ∫ x, A₀ x ∂m = 0) {ρ₀ : ℝ × X × Mom d → ℝ} (hs : IsBoxState volume energyNR (seedMomentum d energyNR b ν m A₀) m A₀ ρ₀)
    (hstart : ∀ᵐ P ∂seedMomentum d energyNR b ν m A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity d energyNR b ν m A₀ P) (Em0 : ℝ) :
    boxBudget volume energyNR b (seedMomentum d energyNR b ν m A₀) m Em0 A₀ ρ₀ ≤ Em0 := by
  have hν' := seedDrift_isProbability (ν := ν) (m := m) hA
  have hfin : ∀ᵐ u ∂seedDrift ν m A₀, BeamFinite (volume : Measure (Mom d)) energyNR b u := Eventually.of_forall (beamFinite_NR d hb)
  have hg := seedMomentum_eq (ν := ν) (m := m) d hb hA
  have hgp : IsProbabilityMeasure (seedMomentum d energyNR b ν m A₀) := hg ▸ beamMomentum_isProbability (energyLaw_NR d hb) hfin
  have hP2 : Integrable (fun P : ℝ => P ^ 2) (seedMomentum d energyNR b ν m A₀) := by
    rw [hg]
    exact integrable_sq_beamMomentum_NR d hb (seedDrift_moments hν2 hν0 hA hM hA0).1
  have hZi := integrable_log_partitionFn_NR d hb hP2
  have hSZ : Integrable (fun P => entropyAt volume m ρ₀ P + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)) (seedMomentum d energyNR b ν m A₀) :=
    hs.integrable_entropyAt.add hZi
  have hF : Integrable (fun P => b * kineticAt volume energyNR m A₀ ρ₀ P + (entropyAt volume m ρ₀ P + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)))
      (seedMomentum d energyNR b ν m A₀) := (hs.integrable_kineticAt.const_mul b).add hSZ
  obtain ⟨hFi, hFe⟩ := integral_seedMomentum d hb hA hM hF
  obtain ⟨hRi, hRe⟩ := seed_bound_integral (ν := ν) (m := m) d hb (integrable_id_of_sq hν2) hA hM hA0
  have hstart' : ∀ᵐ P : ℝ, ∀ x w, ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity d energyNR b ν m A₀ P := by
    rw [hg] at hstart
    exact ae_of_ae_beamMomentum (energyLaw_NR d hb) hfin hstart
  have hle := integral_mono_ae hFi hRi (hstart'.mono fun P hP => by
    simp only
    rw [seed_free_energy d hb hA hM hP]
    exact seed_fibre_le hb (integrable_id_of_sq hν2) hA hM P (seedDensity_pos d hb hA hM P) (seedDensity_eq d hb P))
  rw [hRe, ← hFe, integral_add (hs.integrable_kineticAt.const_mul b) hSZ, integral_const_mul] at hle
  unfold boxBudget
  have h1 : (∫ P, (entropyAt volume m ρ₀ P + Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)) ∂seedMomentum d energyNR b ν m A₀) / b
      ≤ -∫ P, kineticAt volume energyNR m A₀ ρ₀ P ∂seedMomentum d energyNR b ν m A₀ := by
    rw [div_le_iff₀ hb]
    linarith
  linarith

end Budget

/-! ### Theorem 2(b) -/

/-- **Theorem 2(b), magnetic seed.** The electrons start with the kinetic momentum distribution of the uniform beams, `g(P) ρ_P(x,w) = f₀(w, P - A₀(x))`. -/
theorem threshold_1_seed {n : ℕ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}
    (hb : 0 < b) (hL : 0 < L) (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution1 energyNR (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) L lam I Φ ρ)
    (hstart : ∀ᵐ P ∂seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0), ∀ x w,
      ρ 0 (P, x, w) = uniformBeams energyNR b ν w (P - Φ.A 0 x) / seedDensity (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0) P)
    (hA0 : mean L (Φ.A 0) = 0)
    (hthr : b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L lam t ≤ Φ.energy I L lam 0 / (1 - b * (∫ u, u ^ 2 ∂ν + mean L fun x => Φ.A 0 x ^ 2) / (2 * π / L * lam) ^ 2) := by
  have hm := boxMeasure_isProbability hL
  have hAc : Continuous (Φ.A 0) := hsol.smooth_A.cont hsol.zero_mem
  have hA := hAc.measurable
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic_A 0 hsol.zero_mem) hAc
  rw [← integral_boxMeasure hL] at hA0 hthr ⊢
  obtain ⟨m2, m0, me⟩ := seedDrift_moments hν2 hν0 hA hM hA0
  have hν' := seedDrift_isProbability (ν := ν) (m := boxMeasure L) hA
  have hg := seedMomentum_eq (ν := ν) (m := boxMeasure L) (n + 1) hb hA
  have hgp : IsProbabilityMeasure (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) :=
    hg ▸ beamMomentum_isProbability (energyLaw_NR (n + 1) hb) (Eventually.of_forall (beamFinite_NR (n + 1) hb))
  have hev := hsol.isEvolution (Or.inl rfl) hL
  have hst := hev.state 0 hsol.zero_mem
  have hbox : IsBoxState volume energyNR (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) (boxMeasure L) (Φ.A 0) (ρ 0) :=
    ⟨hst.measurable, hst.nonneg, hst.mass, hst.finite_energy, hst.finite_entropy⟩
  have hbud := seed_budget_le (n + 1) hb hν2 hν0 hA hM hA0 hbox hstart (Φ.energy I L lam 0)
  have hP2 : Integrable (fun P : ℝ => P ^ 2) (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) := by
    rw [hg]
    exact integrable_sq_beamMomentum_NR (n + 1) hb m2
  have hZi := integrable_log_partitionFn_NR (n + 1) hb hP2
  have hbe : budget volume energyNR b (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) L (Φ.energy I L lam 0) (Φ.A 0) (ρ 0)
      = boxBudget volume energyNR b (seedMomentum (n + 1) energyNR b ν (boxMeasure L) (Φ.A 0)) (boxMeasure L) (Φ.energy I L lam 0) (Φ.A 0) (ρ 0) := by
    unfold budget boxBudget
    rw [integral_add hbox.integrable_entropyAt hZi, entropyIntegral_eq hL hst.finite_entropy]
    congr 2
    exact integral_prod _ hst.finite_energy
  rw [← hbe] at hbud
  rw [hg] at hev hbud
  rw [← me] at hthr ⊢
  have h := weibel_threshold_nonrelativistic (n + 1) hb hL m2 m0 hev hthr ht
  refine h.trans (div_le_div_of_nonneg_right hbud ?_)
  have hpos : 0 ≤ b * ∫ u, u ^ 2 ∂seedDrift ν (boxMeasure L) (Φ.A 0) := mul_nonneg hb.le (integral_nonneg fun u => sq_nonneg u)
  rw [sub_nonneg, div_le_one (hpos.trans_lt hthr)]
  exact hthr.le

/-! ### Theorem 10: the relative entropy `h_P` of a seed in two dimensions -/

section SeedColdness

variable {b R M : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Theorem 10, magnetic seed:** `|(ln f₁)'(p)| ≤ b (|p| + sup |u|)` for the density `f₁` of the kinetic momentum. -/
theorem seed_log_deriv (hb : 0 < b) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) (p : ℝ) :
    ∃ f' : ℝ, HasDerivAt (fun q => Real.log (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u q ∂ν)) f' p ∧ |f'| ≤ b * (|p| + R) := by
  have hfun : (fun q => Real.log (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u q ∂ν)) = fun q => Real.log (mixD b ν q) :=
    funext fun q => by rw [integral_beamDensity_eq 2 hb]
  have hderiv : ∀ u q : ℝ, HasDerivAt (fun q => gaussD b (q - u)) (gaussD b (q - u) * (-b * (q - u))) q := by
    intro u q
    have h1 : HasDerivAt (fun q : ℝ => -(b / 2) * (q - u) ^ 2) (-b * (q - u)) q := by
      refine ((((hasDerivAt_id q).sub_const u).pow 2).const_mul (-(b / 2))).congr_deriv ?_
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    refine (h1.exp.const_mul (√(b / (2 * π)))).congr_deriv ?_
    unfold gaussD
    ring
  have hcont : ∀ q : ℝ, Continuous fun u : ℝ => gaussD b (q - u) := fun q => (continuous_gaussD b).comp (by fun_prop)
  obtain ⟨hF'i, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := p) (s := Metric.ball p 1) (F := fun q u => gaussD b (q - u))
    (F' := fun q u => gaussD b (q - u) * (-b * (q - u))) (bound := fun _ => √(b / (2 * π)) * (b * (|p| + 1 + R))) (Metric.ball_mem_nhds p one_pos)
    (Eventually.of_forall fun q => (hcont q).aestronglyMeasurable) (integrable_gaussD_shift hb p)
    ((hcont p).mul (by fun_prop)).aestronglyMeasurable
    (hν.mono fun u hu q hq => by
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hb.le, Real.norm_eq_abs (q - u)]
      refine mul_le_mul (norm_gaussD_le hb _) (mul_le_mul_of_nonneg_left ?_ hb.le) (by positivity) (Real.sqrt_nonneg _)
      have h1 : |q - p| < 1 := by simpa [Real.dist_eq] using hq
      have h2 : |q| ≤ |p| + |q - p| := by simpa using abs_add_le p (q - p)
      linarith [abs_sub q u])
    (integrable_const _) (Eventually.of_forall fun u q _ => hderiv u q)
  have hpos := mixD_pos (ν := ν) hb p
  change HasDerivAt (mixD b ν) _ p at hD
  refine ⟨_, hfun ▸ hD.log hpos.ne', ?_⟩
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Real.norm_eq_abs]
  have h3 : b * (|p| + R) * mixD b ν p = ∫ u, b * (|p| + R) * gaussD b (p - u) ∂ν := (integral_const_mul _ _).symm
  rw [h3]
  refine norm_integral_le_of_norm_le ((integrable_gaussD_shift hb p).const_mul _) (hν.mono fun u hu => ?_)
  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg (gaussD_pos hb _).le, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hb.le) (gaussD_pos hb _).le
  linarith [abs_sub p u]

/-- Two values of `f₁` at given `P`, for two values of the potential. -/
theorem mixD_ratio_le (hb : 0 < b) (hν : ∀ᵐ u ∂ν, |u| ≤ R) (P : ℝ) {a a' : ℝ} (ha : |a| ≤ M) (ha' : |a'| ≤ M) :
    mixD b ν (P - a) ≤ Real.exp (2 * b * M * (|P| + M + R)) * mixD b ν (P - a') := by
  unfold mixD
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_gaussD_shift hb _) ((integrable_gaussD_shift hb _).const_mul _) (hν.mono fun u hu => ?_)
  simp only
  have h1 : (a - a') * (2 * P - 2 * u - a - a') ≤ 2 * M * (2 * (|P| + M + R)) := by
    have h2 : |a - a'| ≤ 2 * M := by linarith [abs_sub a a']
    have h3 : |2 * P - 2 * u - a - a'| ≤ 2 * (|P| + M + R) := by
      obtain ⟨u1, u2⟩ := abs_le.1 hu
      obtain ⟨a1, a2⟩ := abs_le.1 ha
      obtain ⟨b1, b2⟩ := abs_le.1 ha'
      have := neg_abs_le P
      have := le_abs_self P
      rw [abs_le]
      constructor <;> linarith
    calc (a - a') * (2 * P - 2 * u - a - a') ≤ |(a - a') * (2 * P - 2 * u - a - a')| := le_abs_self _
      _ = |a - a'| * |2 * P - 2 * u - a - a'| := abs_mul _ _
      _ ≤ _ := mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
  have h4 : gaussD b (P - a - u) = Real.exp (b / 2 * ((a - a') * (2 * P - 2 * u - a - a'))) * gaussD b (P - a' - u) := by
    unfold gaussD
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h4]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (gaussD_pos hb _).le
  nlinarith [mul_le_mul_of_nonneg_left h1 (half_pos hb).le]

theorem entropy_gaussW_two (hb : 0 < b) : ∫ w, gaussW 2 b w * Real.log (gaussW 2 b w) = -Real.log (2 * π * Real.exp 1 / b) := by
  have hpi := Real.pi_pos
  have hZ : partitionFn (volume : Measure (Mom 2)) energyNR b 0 = 2 * π / b := by simpa using partitionFn_NR_two hb 0
  obtain ⟨-, -, -, -, -, h⟩ := gaussW_facts 2 hb
  have h1 : b * ∫ w : Mom 2, ‖w‖ ^ 2 / 2 * gaussW 2 b w = 1 := by
    rw [← integral_const_mul]
    have h2 : (fun w : Mom 2 => b * (‖w‖ ^ 2 / 2 * gaussW 2 b w)) = fun w => b / 2 * ‖w‖ ^ 2 * Real.exp (-(b / 2) * ‖w‖ ^ 2) / (2 * π / b) := by
      funext w
      rw [gaussW, hZ]
      ring
    rw [h2, integral_div, integral_sq_gauss_two hb, div_self (by positivity)]
  rw [h, h1, hZ, show 2 * π * Real.exp 1 / b = 2 * π / b * Real.exp 1 by ring, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

variable {m : Measure (ℝ × ℝ)} [IsProbabilityMeasure m] {A₀ : ℝ × ℝ → ℝ} {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {P : ℝ}

/-- `h_P` is the relative entropy of the density `p_P` in the box. -/
theorem coldness_eq_entropy (hb : 0 < b) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M)
    (h : ∀ x w, ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν m A₀ P) :
    coldnessNR b m ρ₀ P = ∫ x, seedP 2 b ν m A₀ P x * Real.log (seedP 2 b ν m A₀ P x) ∂m := by
  rw [coldnessNR, (seed_entropy_kinetic 2 hb hA hM h).1, entropy_gaussW_two hb, neg_add_cancel_right]

theorem seed_entropy_bounds (hb : 0 < b) (hν : ∀ᵐ u ∂ν, |u| ≤ R) (hA : Measurable A₀) (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) :
    0 ≤ ∫ x, seedP 2 b ν m A₀ P x * Real.log (seedP 2 b ν m A₀ P x) ∂m ∧
      ∫ x, seedP 2 b ν m A₀ P x * Real.log (seedP 2 b ν m A₀ P x) ∂m ≤ 2 * b * M * (|P| + M + R) := by
  obtain ⟨p0, p1, p2, p3, -⟩ := seedP_facts (ν := ν) (m := m) 2 hb hA hM P
  have hG := seedDensity_pos (ν := ν) (m := m) 2 hb hA hM P
  constructor
  · have h := integral_mono (p1.sub (integrable_const (1 : ℝ))) p3 fun x => by
      have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (p0 x)) (p0 x).le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ (p0 x).ne'] at h1
    simp only [Pi.sub_apply] at h
    rw [integral_sub p1 (integrable_const _), p2] at h
    simpa using h
  · have hle : ∀ x, seedP 2 b ν m A₀ P x ≤ Real.exp (2 * b * M * (|P| + M + R)) := by
      intro x
      rw [seedP, div_le_iff₀ hG, seedDensity_eq 2 hb, ← integral_const_mul]
      have h := integral_mono (integrable_const _) ((integrable_mixD_seed (ν := ν) (m := m) hb hA hM P).const_mul _)
        fun x' => mixD_ratio_le hb hν P (hM x) (hM x')
      simpa using h
    have h := integral_mono p3 (p1.mul_const (2 * b * M * (|P| + M + R))) fun x =>
      mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (p0 x)).2 (hle x)) (p0 x).le
    rwa [integral_mul_const, p2, one_mul] at h

theorem measurable_seed_entropy (hb : 0 < b) (hA : Measurable A₀) :
    Measurable fun P => ∫ x, seedP 2 b ν m A₀ P x * Real.log (seedP 2 b ν m A₀ P x) ∂m := by
  have h1 : Measurable (Function.uncurry fun (P : ℝ) (x : ℝ × ℝ) => seedP 2 b ν m A₀ P x) :=
    ((continuous_mixD hb).measurable.comp (measurable_fst.sub (hA.comp measurable_snd))).div ((measurable_seedDensity 2 hb hA).comp measurable_fst)
  have h2 : Measurable (Function.uncurry fun (P : ℝ) (x : ℝ × ℝ) => seedP 2 b ν m A₀ P x * Real.log (seedP 2 b ν m A₀ P x)) := h1.mul h1.log
  exact (h2.stronglyMeasurable.integral_prod_right (ν := m)).measurable

end SeedColdness

theorem integrable_quadratic {g : Measure ℝ} [IsFiniteMeasure g] (hP2 : Integrable (fun P : ℝ => P ^ 2) g) (c k : ℝ) :
    Integrable (fun P : ℝ => 3 * (1 + c * (P ^ 2 + k))) g :=
  ((integrable_const (1 : ℝ)).add ((hP2.add (integrable_const k)).const_mul c)).const_mul 3

/-- A continuous function with periods `L₁` and `L₂` is bounded. -/
theorem periodic2_bounded {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) :
    ∃ M, ∀ x, |A₀ x| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L₂))).exists_bound_of_continuousOn hA₀.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨x', hx', hxx⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => A₀ (s, x.2)) (fun s => hper.1 s x.2) h₁ x.1
  obtain ⟨y', hy', hyy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => A₀ (x', s)) (fun s => hper.2 x' s) h₂ x.2
  have h : A₀ x = A₀ (x', y') := hxx.trans hyy
  rw [h]
  exact hM (x', y') ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩

section Two

variable {b L₁ L₂ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- A continuous function with periods `L₁` and `L₂` has a largest value. -/
theorem periodic2_exists_max {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hper : Periodic2 L₁ L₂ f) :
    ∃ x, ∀ z, f z ≤ f x := by
  obtain ⟨x, _, hx⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L₂))).exists_isMaxOn
    ⟨(0, 0), ⟨left_mem_Icc.2 h₁.le, left_mem_Icc.2 h₂.le⟩⟩ hf.continuousOn
  refine ⟨x, fun z => ?_⟩
  obtain ⟨x', hx', hxx⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => f (s, z.2)) (fun s => hper.1 s z.2) h₁ z.1
  obtain ⟨y', hy', hyy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => f (x', s)) (fun s => hper.2 x' s) h₂ z.2
  have h : f z = f (x', y') := hxx.trans hyy
  rw [h]
  exact hx (show (x', y') ∈ Icc (0 : ℝ) L₁ ×ˢ Icc (0 : ℝ) L₂ from ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩)

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` and almost every `P`, `h_P` is the entropy `D(p_P)` of the density `p_P(x) = f₁(P - A₀(x)) / g(P)` in the box, and it is at most the largest value of
`ln (f₁(P - A₀(x)) / f₁(P - A₀(x')))`. -/
theorem seed_coldness_eq (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hν2 : Integrable (fun u => u ^ 2) ν)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀,
      coldnessNR b (rectMeasure L₁ L₂) ρ₀ P
          = ∫ x, (∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P
              * Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P)
              ∂rectMeasure L₁ L₂ ∧
        ∃ x x' : ℝ × ℝ, coldnessNR b (rectMeasure L₁ L₂) ρ₀ P
          ≤ Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν)
              / ∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x') ∂ν) := by
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨M, hM⟩ := periodic2_bounded h₁ h₂ hA₀ hper
  filter_upwards [hstart] with P hP
  have hA := hA₀.measurable
  simp_rw [integral_beamDensity_eq 2 hb]
  have heq := coldness_eq_entropy hb hA hM hP
  refine ⟨heq, ?_⟩
  have hF : Continuous fun x => mixD b ν (P - A₀ x) := (continuous_mixD hb).comp (continuous_const.sub hA₀)
  have hFper : Periodic2 L₁ L₂ fun x => mixD b ν (P - A₀ x) := ⟨fun s t => by simp only [hper.1], fun s t => by simp only [hper.2]⟩
  obtain ⟨x, hx⟩ := periodic2_exists_max h₁ h₂ hF hFper
  obtain ⟨x', hx'⟩ := periodic2_exists_max (f := fun x => -mixD b ν (P - A₀ x)) h₁ h₂ hF.neg ⟨fun s t => by simp only [hper.1], fun s t => by simp only [hper.2]⟩
  refine ⟨x, x', heq.trans_le ?_⟩
  obtain ⟨p0, p1, p2, p3, -⟩ := seedP_facts (ν := ν) (m := rectMeasure L₁ L₂) 2 hb hA hM P
  have hG := seedDensity_pos (ν := ν) (m := rectMeasure L₁ L₂) 2 hb hA hM P
  have hmin := mixD_pos (ν := ν) hb (P - A₀ x')
  have hle : ∀ z, seedP 2 b ν (rectMeasure L₁ L₂) A₀ P z ≤ mixD b ν (P - A₀ x) / mixD b ν (P - A₀ x') := fun z => by
    have h3 : mixD b ν (P - A₀ x') ≤ seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P := by
      rw [seedDensity_eq 2 hb]
      have h4 := integral_mono (integrable_const _) (integrable_mixD_seed (ν := ν) (m := rectMeasure L₁ L₂) hb hA hM P) fun z => neg_le_neg_iff.1 (hx' z)
      simpa using h4
    exact div_le_div₀ (mixD_pos hb _).le (hx z) hmin h3
  have h := integral_mono p3 (p1.mul_const (Real.log (mixD b ν (P - A₀ x) / mixD b ν (P - A₀ x')))) fun z =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (p0 z) (hle z)) (p0 z).le
  rwa [integral_mul_const, p2, one_mul] at h

/-- **Theorem 10, magnetic seed:** the logarithm of the ratio is at most `C (1 + |P|)` for a bounded potential and bounded drifts. -/
theorem seed_ratio_le (hb : 0 < b) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R) {A₀ : ℝ × ℝ → ℝ} (hM : ∀ x, |A₀ x| ≤ M) (P : ℝ) (x x' : ℝ × ℝ) :
    Real.log ((∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x) ∂ν) / ∫ u, beamDensity (volume : Measure (Mom 2)) energyNR b u (P - A₀ x') ∂ν)
      ≤ 2 * b * M * (|P| + M + R) := by
  simp_rw [integral_beamDensity_eq 2 hb]
  have h1 := mixD_pos (ν := ν) hb (P - A₀ x)
  have h2 := mixD_pos (ν := ν) hb (P - A₀ x')
  rw [Real.log_le_iff_le_exp (div_pos h1 h2), div_le_iff₀ h2]
  exact mixD_ratio_le hb hν P (hM x) (hM x')

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a bounded continuous potential and bounded drifts, `0 ≤ h_P ≤ C (1 + |P|)` for almost every `P`. -/
theorem seed_coldness (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R M : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hM : ∀ x, |A₀ x| ≤ M) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, 0 ≤ coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ∧
      coldnessNR b (rectMeasure L₁ L₂) ρ₀ P ≤ 2 * b * M * (|P| + M + R) := by
  have := rectMeasure_isProbability h₁ h₂
  filter_upwards [hstart] with P hP
  rw [coldness_eq_entropy hb hA₀.measurable hM hP]
  exact seed_entropy_bounds hb hν hA₀.measurable hM P

/-- **Theorem 10, magnetic seed:** for the start of `threshold_2_seed` with a continuous periodic potential and bounded drifts, the mean of `κ(h_P)` is finite. -/
theorem seed_kappa_finite (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {R : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ R)
    {A₀ : ℝ × ℝ → ℝ} (hA₀ : Continuous A₀) (hper : Periodic2 L₁ L₂ A₀) {ρ₀ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ}
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀, ∀ x w,
      ρ₀ (P, x, w) = uniformBeams energyNR b ν w (P - A₀ x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) A₀ P) :
    Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) ρ₀ P)) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) := by
  have hm := rectMeasure_isProbability h₁ h₂
  have hA := hA₀.measurable
  obtain ⟨M, hM⟩ := periodic2_bounded h₁ h₂ hA₀ hper
  have hν2 : Integrable (fun u : ℝ => u ^ 2) ν := by
    refine Integrable.of_bound (C := R ^ 2) (by fun_prop) (hν.mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg u), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hν' := seedDrift_isProbability (ν := ν) (m := rectMeasure L₁ L₂) hA
  have hg := seedMomentum_eq (ν := ν) (m := rectMeasure L₁ L₂) 2 hb hA
  have hgp : IsProbabilityMeasure (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) :=
    hg ▸ beamMomentum_isProbability (energyLaw_NR 2 hb) (Eventually.of_forall (beamFinite_NR 2 hb))
  have hP2 : Integrable (fun P : ℝ => P ^ 2) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) := by
    rw [hg]
    exact integrable_sq_beamMomentum_NR 2 hb (integrable_sq_seedDrift hν2 hA hM)
  have hint : Integrable (fun P => kappaNR (∫ x, seedP 2 b ν (rectMeasure L₁ L₂) A₀ P x * Real.log (seedP 2 b ν (rectMeasure L₁ L₂) A₀ P x) ∂rectMeasure L₁ L₂))
      (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) A₀) := by
    refine Integrable.mono' (g := fun P => 3 * (1 + 2 * (2 * b * M) ^ 2 * (P ^ 2 + (M + R) ^ 2)))
      (integrable_quadratic hP2 _ _)
      (monotone_kappaNR.measurable.comp (measurable_seed_entropy hb hA)).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    obtain ⟨e0, e1⟩ := seed_entropy_bounds (m := rectMeasure L₁ L₂) hb hν hA hM P
    rw [Real.norm_of_nonneg (kappaNR_nonneg _)]
    refine (kappaNR_le _).trans ?_
    have h2 := pow_le_pow_left₀ e0 e1 2
    have h3 : (2 * b * M * (|P| + M + R)) ^ 2 ≤ 2 * (2 * b * M) ^ 2 * (P ^ 2 + (M + R) ^ 2) := by
      have h4 : (|P| + M + R) ^ 2 ≤ 2 * (P ^ 2 + (M + R) ^ 2) := by nlinarith [sq_nonneg (|P| - (M + R)), sq_abs P]
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (2 * b * M))]
    linarith
  refine hint.congr (hstart.mono fun P hP => ?_)
  simp only
  rw [coldness_eq_entropy hb hA hM hP]

end Two

section ThresholdTwo

variable {b L₁ L₂ ℓ lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {I : Set ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ}

/-- **Theorem 10, magnetic seed.** The electrons start with the kinetic momentum distribution of the uniform beams in a field with potential `A₀ = Φ.A 0`. -/
theorem threshold_2_seed (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂)
    (hν2 : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0)
    (hsol : IsSolution2 energyNR (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) L₁ L₂ lam I Φ ρ)
    (hstart : ∀ᵐ P ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0), ∀ x w,
      ρ 0 (P, x, w) = uniformBeams energyNR b ν w (P - Φ.A 0 x) / seedDensity 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0) P)
    (hA0 : ∫ x, Φ.A 0 x ∂rectMeasure L₁ L₂ = 0)
    (hκ : Integrable (fun P => kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P)) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)))
    (hthr : b * (∫ u, u ^ 2 ∂ν + ∫ x, Φ.A 0 x ^ 2 ∂rectMeasure L₁ L₂) < (2 * π / ℓ * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Φ.energy I L₁ L₂ lam t
        ≤ numeratorNR b (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
          / (1 - b * (∫ u, u ^ 2 ∂ν + ∫ x, Φ.A 0 x ^ 2 ∂rectMeasure L₁ L₂) / (2 * π / ℓ * lam) ^ 2) ∧
      numeratorNR b (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) (rectMeasure L₁ L₂) (Φ.energy I L₁ L₂ lam 0) (Φ.A 0) (ρ 0)
        ≤ Φ.energy I L₁ L₂ lam 0
          + 1 / b * ∫ P, kappaNR (coldnessNR b (rectMeasure L₁ L₂) (ρ 0) P) ∂seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0) := by
  have hm := rectMeasure_isProbability h₁ h₂
  have hAc : Continuous (Φ.A 0) := hsol.smooth_A.cont hsol.zero_mem
  have hper := hsol.periodic_A 0 hsol.zero_mem
  have hA := hAc.measurable
  obtain ⟨M, hM⟩ := periodic2_bounded h₁ h₂ hAc hper
  obtain ⟨m2, m0, me⟩ := seedDrift_moments hν2 hν0 hA hM hA0
  have hν' := seedDrift_isProbability (ν := ν) (m := rectMeasure L₁ L₂) hA
  have hg := seedMomentum_eq (ν := ν) (m := rectMeasure L₁ L₂) 2 hb hA
  have hgp : IsProbabilityMeasure (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) :=
    hg ▸ beamMomentum_isProbability (energyLaw_NR 2 hb) (Eventually.of_forall (beamFinite_NR 2 hb))
  have hP2 : Integrable (fun P : ℝ => P ^ 2) (seedMomentum 2 energyNR b ν (rectMeasure L₁ L₂) (Φ.A 0)) := by
    rw [hg]
    exact integrable_sq_beamMomentum_NR 2 hb m2
  have hbox := (hsol.isBoxEvolution (Or.inl rfl) h₁ h₂).state 0 hsol.zero_mem
  constructor
  · rw [hg] at hsol hκ ⊢
    rw [← me] at hthr ⊢
    exact threshold_2_nonrelativistic hb h₁ h₂ hℓ m2 m0 hsol hκ hthr ht
  · have h1 := numerator_le hb h₁ h₂ hP2 hAc hper hbox hκ (Φ.energy I L₁ L₂ lam 0)
    have h2 := seed_budget_le 2 hb hν2 hν0 hA hM hA0 hbox hstart (Φ.energy I L₁ L₂ lam 0)
    linarith

end ThresholdTwo

end WeibelThreshold
