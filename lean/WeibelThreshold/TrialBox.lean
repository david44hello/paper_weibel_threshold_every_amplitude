-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialBox.lean - the trial state in a box of any dimension: it is an admissible neutral state, and its budget
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.TrialGibbs

@[expose] public section

open MeasureTheory Filter Set
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}
variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- The weight `r_P(x) = 1 + (ϱ(P) - 1)(χ(x) - c)`, where `c` is the mean of `χ`. -/
noncomputable def trialWeight (ϱ : ℝ → ℝ) (χ : X → ℝ) (c P : ℝ) (x : X) : ℝ := 1 + (ϱ P - 1) * (χ x - c)

/-- The trial state `r_P(x) exp (-b ε(w, P - aχ(x))) / Z(P - aχ(x))`. -/
noncomputable def trialState (μ : Measure W) (ε : W → ℝ → ℝ) (b a : ℝ) (ϱ : ℝ → ℝ) (χ : X → ℝ) (c : ℝ) (z : ℝ × X × W) : ℝ :=
  trialWeight ϱ χ c z.1 z.2.1 * gibbsAt μ ε b (z.1 - a * χ z.2.1) z.2.2

/-- The function `χ` in the box: values in `[0,1]`, one on `J₁`, zero outside `J₀`, with mean `c` so small that the trial state is not negative. -/
structure TrialBump (m : Measure X) (χ : X → ℝ) (J₀ J₁ : Set X) (K c : ℝ) : Prop where
  measurable : Measurable χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  meas₀ : MeasurableSet J₀
  meas₁ : MeasurableSet J₁
  subset : J₁ ⊆ J₀
  eq_one : ∀ᵐ x ∂m, x ∈ J₁ → χ x = 1
  eq_zero : ∀ᵐ x ∂m, x ∉ J₀ → χ x = 0
  mean : ∫ x, χ x ∂m = c
  small : K * c ≤ 1

/-! ### The weight -/

section Weight

variable {g : Measure ℝ} {a K gain c : ℝ} {ϱ : ℝ → ℝ} {χ : X → ℝ} {J₀ J₁ : Set X}

theorem TrialBump.integrable [IsProbabilityMeasure m] (hχ : TrialBump m χ J₀ J₁ K c) : Integrable χ m :=
  Integrable.of_bound (C := 1) hχ.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hχ.nonneg x)]; exact hχ.le_one x)

theorem TrialBump.mean_nonneg (hχ : TrialBump m χ J₀ J₁ K c) : 0 ≤ c := by
  rw [← hχ.mean]
  exact integral_nonneg hχ.nonneg

theorem TrialBump.mean_le_one [IsProbabilityMeasure m] (hχ : TrialBump m χ J₀ J₁ K c) : c ≤ 1 := by
  rw [← hχ.mean]
  refine (integral_mono hχ.integrable (integrable_const 1) hχ.le_one).trans_eq ?_
  simp

theorem TrialBump.mean_le [IsProbabilityMeasure m] (hχ : TrialBump m χ J₀ J₁ K c) : c ≤ m.real J₀ := by
  rw [← hχ.mean, ← integral_indicator_one hχ.meas₀]
  refine integral_mono_ae hχ.integrable ((integrable_const (1 : ℝ)).indicator hχ.meas₀) ?_
  filter_upwards [hχ.eq_zero] with x hx
  by_cases h : x ∈ J₀
  · rw [indicator_of_mem h]
    exact hχ.le_one x
  · rw [indicator_of_notMem h, hx h]

theorem TrialProfile.K_nonneg (hϱ : TrialProfile μ ε b g a ϱ K gain) : 0 ≤ K := (hϱ.nonneg 0).trans (hϱ.le 0)

theorem abs_profile_sub_one_le (hϱ : TrialProfile μ ε b g a ϱ K gain) (P : ℝ) : |ϱ P - 1| ≤ K + 1 := by
  have h1 := hϱ.nonneg P
  have h2 := hϱ.le P
  rw [abs_le]
  constructor <;> linarith

theorem abs_bump_sub_le [IsProbabilityMeasure m] (hχ : TrialBump m χ J₀ J₁ K c) (x : X) : |χ x - c| ≤ 1 := by
  have h1 := hχ.nonneg x
  have h2 := hχ.le_one x
  have h3 := hχ.mean_nonneg
  have h4 := hχ.mean_le_one
  rw [abs_le]
  constructor <;> linarith

variable [IsProbabilityMeasure m] (hϱ : TrialProfile μ ε b g a ϱ K gain) (hχ : TrialBump m χ J₀ J₁ K c)
include hϱ hχ

theorem abs_weight_sub_one_le (P : ℝ) (x : X) : |trialWeight ϱ χ c P x - 1| ≤ K + 1 := by
  have h : trialWeight ϱ χ c P x - 1 = (ϱ P - 1) * (χ x - c) := by unfold trialWeight; ring
  have hK := hϱ.K_nonneg
  rw [h, abs_mul]
  calc _ ≤ (K + 1) * 1 := mul_le_mul (abs_profile_sub_one_le hϱ P) (abs_bump_sub_le hχ x) (abs_nonneg _) (by linarith)
    _ = _ := mul_one _

theorem trialWeight_nonneg (P : ℝ) (x : X) : 0 ≤ trialWeight ϱ χ c P x := by
  have h1 := hϱ.nonneg P
  have h2 := hϱ.le P
  have h3 := hχ.nonneg x
  have h4 := hχ.le_one x
  have h5 := hχ.mean_nonneg
  have h6 := hχ.small
  unfold trialWeight
  rcases le_total c (χ x) with h | h
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 h)]
  · have h7 : ϱ P * (c - χ x) ≤ K * c := mul_le_mul h2 (by linarith) (by linarith) hϱ.K_nonneg
    nlinarith

theorem trialWeight_le (P : ℝ) (x : X) : trialWeight ϱ χ c P x ≤ K + 2 := by
  have := (abs_le.1 (abs_weight_sub_one_le hϱ hχ P x)).2
  linarith

omit [IsProbabilityMeasure m] in
theorem measurable_trialWeight : Measurable fun q : ℝ × X => trialWeight ϱ χ c q.1 q.2 := by
  have h1 := hϱ.measurable
  have h2 := hχ.measurable
  unfold trialWeight
  fun_prop

/-- Every `P` has total mass one. -/
theorem integral_trialWeight_box (P : ℝ) : ∫ x, trialWeight ϱ χ c P x ∂m = 1 := by
  have h1 : Integrable (fun x => χ x - c) m := hχ.integrable.sub (integrable_const c)
  unfold trialWeight
  rw [integral_add (integrable_const _) (h1.const_mul _), integral_const_mul, integral_sub hχ.integrable (integrable_const c), hχ.mean]
  simp

omit hχ [IsProbabilityMeasure m] in
theorem integrable_profile [IsProbabilityMeasure g] : Integrable ϱ g :=
  Integrable.of_bound (C := K) hϱ.measurable.aestronglyMeasurable
    (Eventually.of_forall fun P => by rw [Real.norm_of_nonneg (hϱ.nonneg P)]; exact hϱ.le P)

omit hχ [IsProbabilityMeasure m] in
theorem integral_profile_sub_one [IsProbabilityMeasure g] : ∫ P, (ϱ P - 1) ∂g = 0 := by
  rw [integral_sub (integrable_profile hϱ) (integrable_const 1), hϱ.mean_one]
  simp

omit hχ [IsProbabilityMeasure m] in
/-- The plasma is neutral at every point. -/
theorem integral_trialWeight_momentum [IsProbabilityMeasure g] (x : X) : ∫ P, trialWeight ϱ χ c P x ∂g = 1 := by
  have h1 : Integrable (fun P => ϱ P - 1) g := (integrable_profile hϱ).sub (integrable_const 1)
  unfold trialWeight
  rw [integral_add (integrable_const _) (h1.mul_const _), integral_mul_const, integral_profile_sub_one hϱ]
  simp

end Weight

/-! ### Two elementary bounds for `t ln t` -/

theorem mul_log_le {t : ℝ} (ht : 0 ≤ t) : t * Real.log t ≤ (t - 1) + (t - 1) ^ 2 := by
  rcases ht.eq_or_lt with rfl | h
  · simp
  · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) ht
    nlinarith

theorem le_mul_log {t : ℝ} (ht : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  rcases ht.eq_or_lt with rfl | h
  · simp
  · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h)) ht
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h.ne'] at h1
    linarith

theorem abs_mul_log_le {t M : ℝ} (ht : 0 ≤ t) (hM : t ≤ M) : |t * Real.log t| ≤ 1 + M ^ 2 := by
  have h1 := mul_log_le ht
  have h2 := le_mul_log ht
  rw [abs_le]
  constructor <;> nlinarith

/-- Energy and entropy of a state of the form `t e^{-bE}/Z` at one point of phase space. -/
theorem trial_pointwise (hE : EnergyLaw μ ε b) [NeZero μ] {t : ℝ} (ht : 0 ≤ t) (p : ℝ) (w : W) :
    t * gibbsAt μ ε b p w * Real.log (t * gibbsAt μ ε b p w)
      = (t * Real.log t - t * Real.log (partitionFn μ ε b p)) * gibbsAt μ ε b p w - b * (ε w p * (t * gibbsAt μ ε b p w)) := by
  rcases ht.eq_or_lt with rfl | h
  · simp
  · have hG := gibbsAt_pos hE p w
    have hl : Real.log (gibbsAt μ ε b p w) = -b * ε w p - Real.log (partitionFn μ ε b p) := by
      rw [gibbsAt, Real.log_div (Real.exp_pos _).ne' (hE.partitionFn_pos p).ne', Real.log_exp]
    rw [Real.log_mul h.ne' hG.ne', hl]
    ring

/-! ### The trial state is admissible -/

section State

variable {g : Measure ℝ} [IsProbabilityMeasure g] {a K gain c : ℝ} {ϱ ψ : ℝ → ℝ} {χ : X → ℝ} {J₀ J₁ : Set X}
variable [SFinite μ] [NeZero μ] [IsProbabilityMeasure m]

/-- Integrals over phase space, with the momentum `w` integrated first. -/
theorem integrable_assoc {F : ℝ × X × W → ℝ} :
    Integrable F (g.prod (m.prod μ)) ↔ Integrable (fun y : (ℝ × X) × W => F (y.1.1, y.1.2, y.2)) ((g.prod m).prod μ) :=
  ((measurePreserving_prodAssoc g m μ).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).symm

theorem integral_assoc (F : ℝ × X × W → ℝ) :
    ∫ z, F z ∂g.prod (m.prod μ) = ∫ y : (ℝ × X) × W, F (y.1.1, y.1.2, y.2) ∂(g.prod m).prod μ :=
  ((measurePreserving_prodAssoc g m μ).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding F).symm

variable (hE : EnergyLaw μ ε b) (hE2 : EnergyLaw μ ε (b / 2)) (hb : 0 < b) (hψ : EnergyGrowth ε g a ψ)
  (hϱ : TrialProfile μ ε b g a ϱ K gain) (hχ : TrialBump m χ J₀ J₁ K c)

omit [IsProbabilityMeasure m] in
include hχ in
theorem TrialBump.abs_potential_le (x : X) : |a * χ x| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
  exact mul_le_of_le_one_right (abs_nonneg a) (hχ.le_one x)

omit [IsProbabilityMeasure m] in
include hχ in
theorem measurable_kinetic : Measurable fun q : ℝ × X => q.1 - a * χ q.2 := by
  have := hχ.measurable
  fun_prop

include hE hϱ hχ in
omit [IsProbabilityMeasure g] [IsProbabilityMeasure m] in
theorem measurable_trialState : Measurable (trialState μ ε b a ϱ χ c) := by
  have h1 := (measurable_trialWeight hϱ hχ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) : Measurable fun z : ℝ × X × W => (z.1, z.2.1))
  have h2 := (measurable_gibbsAt hE (measurable_kinetic (a := a) hχ)).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd) : Measurable fun z : ℝ × X × W => ((z.1, z.2.1), z.2.2))
  exact h1.mul h2

include hE hϱ hχ in
omit [IsProbabilityMeasure g] [SFinite μ] in
theorem trialState_nonneg (z : ℝ × X × W) : 0 ≤ trialState μ ε b a ϱ χ c z :=
  mul_nonneg (trialWeight_nonneg hϱ hχ _ _) (gibbsAt_pos hE _ _).le

/-- `r ln r - r ln Z(P - aχ)`, the free energy density of the trial state. -/
noncomputable def trialFree (μ : Measure W) (ε : W → ℝ → ℝ) (b a : ℝ) (ϱ : ℝ → ℝ) (χ : X → ℝ) (c : ℝ) (q : ℝ × X) : ℝ :=
  trialWeight ϱ χ c q.1 q.2 * Real.log (trialWeight ϱ χ c q.1 q.2)
    - trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b (q.1 - a * χ q.2))

include hE hb hψ hϱ hχ in
theorem integrable_trialFree : Integrable (trialFree μ ε b a ϱ χ c) (g.prod m) := by
  have hr := measurable_trialWeight hϱ hχ
  have hZ := (hE.measurable_partitionFn.comp (measurable_kinetic (a := a) hχ)).log
  have hK := hϱ.K_nonneg
  set l0 := |Real.log (partitionFn μ ε b 0)|
  have hbd : Integrable (fun q : ℝ × X => (1 + (K + 2) ^ 2 + (K + 2) * l0) + (K + 2) * b * ψ q.1) (g.prod m) :=
    (integrable_const _).add ((hψ.integrable.comp_fst m).const_mul _)
  refine hbd.mono' ((hr.mul hr.log).sub (hr.mul hZ)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h0 := trialWeight_nonneg hϱ hχ q.1 q.2
  have h1 := trialWeight_le hϱ hχ q.1 q.2
  have h2 := abs_mul_log_le h0 h1
  have h3 : |Real.log (partitionFn μ ε b (q.1 - a * χ q.2))| ≤ l0 + b * ψ q.1 := by
    have h4 := hψ.log_le hE hb (hχ.abs_potential_le (a := a) q.2) q.1
    have h5 := abs_add_le (Real.log (partitionFn μ ε b (q.1 - a * χ q.2)) - Real.log (partitionFn μ ε b 0)) (Real.log (partitionFn μ ε b 0))
    rw [sub_add_cancel] at h5
    linarith
  have h6 : |trialWeight ϱ χ c q.1 q.2 * Real.log (partitionFn μ ε b (q.1 - a * χ q.2))| ≤ (K + 2) * (l0 + b * ψ q.1) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 h3 (abs_nonneg _) (by linarith)
  calc ‖trialFree μ ε b a ϱ χ c q‖ ≤ _ := norm_sub_le _ _
    _ ≤ (1 + (K + 2) ^ 2) + (K + 2) * (l0 + b * ψ q.1) := add_le_add h2 h6
    _ = _ := by ring

include hE hE2 hb hψ hϱ hχ in
theorem integrable_trial_energy :
    Integrable (fun z : ℝ × X × W => ε z.2.2 (z.1 - a * χ z.2.1) * trialState μ ε b a ϱ χ c z) (g.prod (m.prod μ)) := by
  rw [integrable_assoc]
  have hK := hϱ.K_nonneg
  have hm : Measurable fun y : (ℝ × X) × W => ε y.2 (y.1.1 - a * χ y.1.2) :=
    hE.measurable.comp (measurable_snd.prodMk ((measurable_kinetic (a := a) hχ).comp measurable_fst))
  have hs : Measurable fun y : (ℝ × X) × W => trialState μ ε b a ϱ χ c (y.1.1, y.1.2, y.2) :=
    (measurable_trialState hE hϱ hχ).comp MeasurableEquiv.prodAssoc.measurable
  set C0 := 2 / b * |Real.log (partitionFn μ ε (b / 2) 0) - Real.log (partitionFn μ ε b 0)|
  have hC0 : 0 ≤ C0 := by positivity
  have hbd : Integrable (fun q : ℝ × X => (K + 2) * (C0 + 3 * ψ q.1)) (g.prod m) :=
    ((integrable_const _).add ((hψ.integrable.comp_fst m).const_mul _)).const_mul _
  have hform : ∀ (q : ℝ × X) (w : W), ε w (q.1 - a * χ q.2) * trialState μ ε b a ϱ χ c (q.1, q.2, w)
      = trialWeight ϱ χ c q.1 q.2 * (ε w (q.1 - a * χ q.2) * gibbsAt μ ε b (q.1 - a * χ q.2) w) := fun q w => by
    simp only [trialState]
    ring
  refine integrable_of_fibre (hm.mul hs) (fun y => mul_nonneg (hE.nonneg _ _) (trialState_nonneg hE hϱ hχ _)) (fun q => ?_) hbd fun q => ?_
  · simp_rw [hform q]
    exact (integrable_energy_gibbsAt hE hb hE2 _).const_mul _
  · simp_rw [hform q]
    rw [integral_const_mul]
    have h1 := hψ.mean_energy_le hE hE2 hb (hχ.abs_potential_le (a := a) q.2) q.1
    refine mul_le_mul (trialWeight_le hϱ hχ _ _) h1 (integral_nonneg fun w => mul_nonneg (hE.nonneg _ _) (gibbsAt_pos hE _ _).le) (by linarith)

include hE hE2 hb hψ hϱ hχ in
/-- Kinetic energy and entropy together, reduced to an integral over `P` and `x`. -/
theorem trial_entropy :
    Integrable (fun z : ℝ × X × W => trialState μ ε b a ϱ χ c z * Real.log (trialState μ ε b a ϱ χ c z)) (g.prod (m.prod μ)) ∧
      ∫ z, trialState μ ε b a ϱ χ c z * Real.log (trialState μ ε b a ϱ χ c z) ∂g.prod (m.prod μ)
        = ∫ q, trialFree μ ε b a ϱ χ c q ∂g.prod m
          - b * ∫ z : ℝ × X × W, ε z.2.2 (z.1 - a * χ z.2.1) * trialState μ ε b a ϱ χ c z ∂g.prod (m.prod μ) := by
  have he := integrable_trial_energy hE hE2 hb hψ hϱ hχ
  have hF := integrable_trialFree hE hb hψ hϱ hχ
  have hG := measurable_gibbsAt (μ := μ) hE (measurable_kinetic (a := a) hχ)
  have hG0 : ∀ y : (ℝ × X) × W, 0 ≤ gibbsAt μ ε b (y.1.1 - a * χ y.1.2) y.2 := fun y => (gibbsAt_pos hE _ _).le
  have hG1 : ∀ q : ℝ × X, ∫ w, gibbsAt μ ε b (q.1 - a * χ q.2) w ∂μ = 1 := fun q => integral_gibbsAt hE _
  have hGi : ∀ q : ℝ × X, Integrable (fun w => gibbsAt μ ε b (q.1 - a * χ q.2) w) μ := fun q => integrable_gibbsAt hE _
  have h1 := integrable_mul_fibre hG hG0 hG1 hGi hF
  have h2 := integral_mul_fibre hG hG0 hG1 hGi hF
  have h3 : Integrable (fun z : ℝ × X × W => trialFree μ ε b a ϱ χ c (z.1, z.2.1) * gibbsAt μ ε b (z.1 - a * χ z.2.1) z.2.2) (g.prod (m.prod μ)) :=
    integrable_assoc.2 h1
  have h4 : ∫ z : ℝ × X × W, trialFree μ ε b a ϱ χ c (z.1, z.2.1) * gibbsAt μ ε b (z.1 - a * χ z.2.1) z.2.2 ∂g.prod (m.prod μ)
      = ∫ q, trialFree μ ε b a ϱ χ c q ∂g.prod m := by rw [integral_assoc, ← h2]
  have hpt : (fun z : ℝ × X × W => trialState μ ε b a ϱ χ c z * Real.log (trialState μ ε b a ϱ χ c z))
      = fun z => trialFree μ ε b a ϱ χ c (z.1, z.2.1) * gibbsAt μ ε b (z.1 - a * χ z.2.1) z.2.2
        - b * (ε z.2.2 (z.1 - a * χ z.2.1) * trialState μ ε b a ϱ χ c z) :=
    funext fun z => trial_pointwise hE (trialWeight_nonneg hϱ hχ z.1 z.2.1) (z.1 - a * χ z.2.1) z.2.2
  rw [hpt]
  refine ⟨h3.sub (he.const_mul b), ?_⟩
  rw [integral_sub h3 (he.const_mul b), h4, integral_const_mul]

include hE hϱ hχ in
omit [IsProbabilityMeasure g] in
theorem trialState_mass (P : ℝ) : ∫ y, trialState μ ε b a ϱ χ c (P, y) ∂m.prod μ = 1 := by
  have hp : Measurable fun x : X => P - a * χ x := (hχ.measurable.const_mul a).const_sub P
  have hr : Integrable (fun x => trialWeight ϱ χ c P x) m := by
    by_contra h
    have h1 := integral_trialWeight_box hϱ hχ P
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  exact (integral_mul_fibre (measurable_gibbsAt hE hp) (fun y => (gibbsAt_pos hE _ _).le) (fun x => integral_gibbsAt hE (P - a * χ x))
    (fun x => integrable_gibbsAt hE (P - a * χ x)) hr).trans (integral_trialWeight_box hϱ hχ P)

include hE hE2 hb hψ hϱ hχ in
/-- The trial state is a state of finite energy and entropy. -/
theorem trialState_isBoxState : IsBoxState μ ε g m (fun x => a * χ x) (trialState μ ε b a ϱ χ c) where
  measurable := measurable_trialState hE hϱ hχ
  nonneg := trialState_nonneg hE hϱ hχ
  mass := Eventually.of_forall (trialState_mass hE hϱ hχ)
  finite_energy := integrable_trial_energy hE hE2 hb hψ hϱ hχ
  finite_entropy := (trial_entropy hE hE2 hb hψ hϱ hχ).1

include hE hϱ hχ in
/-- The number density of the trial state is one at every point. -/
theorem trialState_density (x : X) : Integrable (fun q : ℝ × W => trialState μ ε b a ϱ χ c (q.1, x, q.2)) (g.prod μ) ∧
    ∫ q : ℝ × W, trialState μ ε b a ϱ χ c (q.1, x, q.2) ∂g.prod μ = 1 := by
  have hp : Measurable fun P : ℝ => P - a * χ x := measurable_id.sub_const _
  have h1 := integral_trialWeight_momentum (c := c) (χ := χ) hϱ x
  have hr : Integrable (fun P => trialWeight ϱ χ c P x) g := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hG := measurable_gibbsAt (μ := μ) hE hp
  exact ⟨integrable_mul_fibre hG (fun y => (gibbsAt_pos hE _ _).le) (fun P => integral_gibbsAt hE (P - a * χ x))
      (fun P => integrable_gibbsAt hE (P - a * χ x)) hr,
    (integral_mul_fibre hG (fun y => (gibbsAt_pos hE _ _).le) (fun P => integral_gibbsAt hE (P - a * χ x))
      (fun P => integrable_gibbsAt hE (P - a * χ x)) hr).trans h1⟩

end State

end WeibelThreshold
