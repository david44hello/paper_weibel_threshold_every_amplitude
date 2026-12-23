-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalStart.lean - starts of the form `ρ⁰ e^y / mass` are admissible: smooth, finite energy and entropy, Gauss's law, symmetries
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalSmooth
public import WeibelThreshold.Linear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ContDiff

namespace WeibelThreshold.OptStart

/-! ### The mean of `|P|` for relativistic beams -/

/-- The mean of `|P|` over relativistic beams is finite, for any number of momentum components, if the drift speeds stay away from one. -/
theorem integrable_abs_beams (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ) (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) :
    Integrable (fun P : ℝ => |P|) (beamMomentum (volume : Measure (Mom d)) energyRel b ν) := by
  have hε := energyLaw_Rel d hb
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (beamDensity (volume : Measure (Mom d)) energyRel b z.1 z.2) := (measurable_beamDensity hε).ennreal_ofReal
  have hδ1 : δ ≤ 1 := by
    obtain ⟨u, hu⟩ := hν.exists
    linarith [abs_nonneg u]
  set v := 1 - δ / 2 with hv
  have hv1 : |v| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hv2 : |-v| < 1 := by rwa [abs_neg]
  set Z := partitionFn (volume : Measure (Mom d)) energyRel b with hZ
  have hZpos : ∀ P, 0 < Z P := hε.partitionFn_pos
  set c := 2 * (Z 0 * Real.exp (-2 * b)) with hc
  have hc0 : 0 < c := by have := hZpos 0; positivity
  have hN : ∀ u, |u| ≤ 1 - δ → c ≤ beamNorm (volume : Measure (Mom d)) energyRel b u := fun u hu => by
    have hu1 : |u| < 1 := by linarith
    have hi := beamFinite_Rel d hb hu1
    have h1 : ∫ P in Icc (-1 : ℝ) 1, Z 0 * Real.exp (-2 * b) = c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      rw [hc]; ring
    rw [← h1]
    refine (setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc fun P hP => ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun P => mul_nonneg (hZpos P).le (Real.exp_pos _).le))
    have hP1 : |P| ≤ 1 := abs_le.2 hP
    have h2 : |Real.log (Z P) - Real.log (Z 0)| ≤ b * 1 := hε.abs_log_partitionFn_sub_le hb fun w => by
      have h3 := abs_sqrt_sub_le (c := 1 + ‖w‖ ^ 2) (x := P) (y := 0) (by positivity)
      have h4 : energyRel w P - energyRel w 0 = √(1 + ‖w‖ ^ 2 + P ^ 2) - √(1 + ‖w‖ ^ 2 + 0 ^ 2) := by unfold energyRel; ring
      rw [h4]
      rw [sub_zero] at h3
      linarith
    have h5 : Z 0 * Real.exp (-b) ≤ Z P := by
      rw [← Real.exp_log (hZpos 0), ← Real.exp_log (hZpos P), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h2).1])
    have h6 : Real.exp (-b) ≤ Real.exp (b * u * P) := by
      refine Real.exp_le_exp.2 ?_
      have h7 : |b * u * P| ≤ b := by
        rw [abs_mul, abs_mul, abs_of_pos hb]
        have h8 : |u| * |P| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg P]
        nlinarith
      linarith [(abs_le.1 h7).1]
    calc Z 0 * Real.exp (-2 * b) = Z 0 * Real.exp (-b) * Real.exp (-b) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Z P * Real.exp (b * u * P) := mul_le_mul h5 h6 (Real.exp_pos _).le (hZpos P).le
  have hdom : Integrable fun P => 2 / (b * δ) * (Z P * Real.exp (b * v * P) + Z P * Real.exp (b * -v * P)) / c :=
    (((beamFinite_Rel d hb hv1).add (beamFinite_Rel d hb hv2)).const_mul (2 / (b * δ))).div_const c
  have hpt : ∀ u, |u| ≤ 1 - δ → ∀ P, |P| * beamDensity (volume : Measure (Mom d)) energyRel b u P
      ≤ 2 / (b * δ) * (Z P * Real.exp (b * v * P) + Z P * Real.exp (b * -v * P)) / c := fun u hu P => by
    have hP := abs_nonneg P
    have h1 : |P| ≤ 2 / (b * δ) * Real.exp (b * δ / 2 * |P|) := by
      have h2 := Real.add_one_le_exp (b * δ / 2 * |P|)
      calc |P| = 2 / (b * δ) * (b * δ / 2 * |P|) := by field_simp
        _ ≤ _ := by gcongr; linarith
    have h3 : Real.exp (b * u * P) ≤ Real.exp (b * (1 - δ) * |P|) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : u * P ≤ (1 - δ) * |P| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu hP)
      nlinarith
    have h5 : Real.exp (b * v * |P|) ≤ Real.exp (b * v * P) + Real.exp (b * -v * P) := by
      rcases abs_cases P with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (b * -v * P)]
      · rw [show b * v * -P = b * -v * P by ring]; linarith [Real.exp_pos (b * v * P)]
    have h6 : |P| * Real.exp (b * u * P) ≤ 2 / (b * δ) * (Real.exp (b * v * P) + Real.exp (b * -v * P)) := by
      calc |P| * Real.exp (b * u * P) ≤ 2 / (b * δ) * Real.exp (b * δ / 2 * |P|) * Real.exp (b * (1 - δ) * |P|) :=
            mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
        _ = 2 / (b * δ) * Real.exp (b * v * |P|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hv]; ring
        _ ≤ _ := by gcongr
    have h7 : |P| * beamDensity (volume : Measure (Mom d)) energyRel b u P
        = Z P * (|P| * Real.exp (b * u * P)) / beamNorm (volume : Measure (Mom d)) energyRel b u := by rw [beamDensity]; ring
    rw [h7]
    have h8 := hZpos P
    refine div_le_div₀ (by positivity) ?_ hc0 (hN u hu)
    calc Z P * (|P| * Real.exp (b * u * P)) ≤ Z P * (2 / (b * δ) * (Real.exp (b * v * P) + Real.exp (b * -v * P))) := by gcongr
      _ = _ := by ring
  have hj : Integrable (fun z : ℝ × ℝ => beamDensity (volume : Measure (Mom d)) energyRel b z.1 z.2 * |z.2|) (ν.prod volume) := by
    refine (hdom.comp_snd ν).mono' ((measurable_beamDensity hε).mul measurable_snd.abs).aestronglyMeasurable ?_
    have h1 : ∀ᵐ z ∂ν.prod (volume : Measure ℝ), |z.1| ≤ 1 - δ := Measure.quasiMeasurePreserving_fst.ae hν
    filter_upwards [h1] with z hz
    rw [norm_mul, Real.norm_of_nonneg (beamDensity_nonneg hε _ _), Real.norm_eq_abs, abs_abs, mul_comm]
    exact hpt z.1 hz z.2
  have habs : Measurable fun P : ℝ => |P| := measurable_id.abs
  rw [beamMomentum_eq_map hε]
  refine (integrable_map_measure (g := fun P : ℝ => |P|) habs.aestronglyMeasurable measurable_snd.aemeasurable).2 ?_
  rw [beamJoint, integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hj.congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (beamDensity_nonneg hε _ _)]

/-! ### The perturbed density -/

/-- A smooth perturbation `y`, zero for `|P| > R` or `|w| > R`, bounded by `K`, with period `L` in `x`. -/
structure Pert {d : ℕ} (ε : Mom d → ℝ → ℝ) (b L R K : ℝ) (y : ℝ × ℝ × Mom d → ℝ) : Prop where
  energy : ε = energyNR ∨ ε = energyRel
  b_pos : 0 < b
  L_pos : 0 < L
  smooth : ContDiff ℝ ∞ y
  zero : ∀ P x w, R < |P| ∨ R < ‖w‖ → y (P, x, w) = 0
  periodic : ∀ P x w, y (P, x + L, w) = y (P, x, w)
  bound : ∀ z, |y z| ≤ K

/-- The mass at the canonical momentum `P` before normalization. -/
noncomputable def massOf {d : ℕ} (ε : Mom d → ℝ → ℝ) (b L : ℝ) (y : ℝ × ℝ × Mom d → ℝ) (P : ℝ) : ℝ :=
  ∫ q : ℝ × Mom d, Real.exp (-b * ε q.2 P + y (P, q)) ∂(boxMeasure L).prod volume

theorem perturbedDensity_eq {d : ℕ} (ε : Mom d → ℝ → ℝ) (b L : ℝ) (y : ℝ × ℝ × Mom d → ℝ) (z : ℝ × ℝ × Mom d) :
    perturbedDensity ε b L y z = Real.exp (-b * ε z.2.2 z.1 + y z) / massOf ε b L y z.1 := rfl

theorem exists_bound {d : ℕ} {L R : ℝ} (hL : 0 < L) {y : ℝ × ℝ × Mom d → ℝ} (hy : Continuous y) (h0 : ∀ P x w, R < |P| ∨ R < ‖w‖ → y (P, x, w) = 0)
    (hper : ∀ P x w, y (P, x + L, w) = y (P, x, w)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |y z| ≤ K := by
  have hS : IsCompact (Metric.closedBall (0 : ℝ) R ×ˢ (Icc (0 : ℝ) L ×ˢ Metric.closedBall (0 : Mom d) R)) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hy.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ⟨P, x, w⟩ => ?_⟩
  by_cases h : R < |P| ∨ R < ‖w‖
  · rw [h0 P x w h, abs_zero]
    exact le_max_right _ _
  · push Not at h
    obtain ⟨x', hx', hxx⟩ := (show Function.Periodic (fun x => y (P, x, w)) L from fun x => hper P x w).exists_mem_Ico₀ hL x
    have h1 := hC (P, x', w) ⟨by simpa using h.1, ⟨hx'.1, hx'.2.le⟩, by simpa using h.2⟩
    have hxx' : y (P, x, w) = y (P, x', w) := hxx
    rw [hxx', ← Real.norm_eq_abs]
    exact h1.trans (le_max_left _ _)

namespace Pert

variable {d : ℕ} {ε : Mom d → ℝ → ℝ} {b L R K : ℝ} {y : ℝ × ℝ × Mom d → ℝ} (h : Pert ε b L R K y)
include h

theorem law : EnergyLaw volume ε b := trial_energyLaw h.energy h.b_pos

theorem smooth_exp : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom d => Real.exp (-b * ε z.2.2 z.1 + y z) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom d => ε z.2.2 z.1 := (smooth_energy h.energy).comp ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)
  exact ((contDiff_const.mul h1).add h.smooth).exp

theorem smooth_exp0 : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom d => Real.exp (-b * ε z.2.2 z.1) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom d => ε z.2.2 z.1 := (smooth_energy h.energy).comp ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)
  exact (contDiff_const.mul h1).exp

theorem exp_le (z : ℝ × ℝ × Mom d) : Real.exp (-b * ε z.2.2 z.1 + y z) ≤ Real.exp K * Real.exp (-b * ε z.2.2 z.1) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h.bound z)).2])

theorem le_exp (z : ℝ × ℝ × Mom d) : Real.exp (-K) * Real.exp (-b * ε z.2.2 z.1) ≤ Real.exp (-b * ε z.2.2 z.1 + y z) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h.bound z)).1])

theorem integrable_exp0 (P : ℝ) : Integrable (fun q : ℝ × Mom d => Real.exp (-b * ε q.2 P)) ((boxMeasure L).prod volume) := by
  have := boxMeasure_isProbability h.L_pos
  exact (h.law.integrable_exp P).comp_snd _

theorem integral_exp0 (P : ℝ) : ∫ q : ℝ × Mom d, Real.exp (-b * ε q.2 P) ∂(boxMeasure L).prod volume = partitionFn volume ε b P := by
  have := boxMeasure_isProbability h.L_pos
  rw [integral_fun_snd (μ := boxMeasure L) (ν := (volume : Measure (Mom d))) (f := fun w => Real.exp (-b * ε w P))]
  simp [partitionFn]

theorem integrable_exp (P : ℝ) : Integrable (fun q : ℝ × Mom d => Real.exp (-b * ε q.2 P + y (P, q))) ((boxMeasure L).prod volume) := by
  refine ((h.integrable_exp0 P).const_mul (Real.exp K)).mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact (h.smooth_exp.continuous.comp (by fun_prop : Continuous fun q : ℝ × Mom d => (P, q))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h.exp_le (P, q)

theorem mass_le (P : ℝ) : massOf ε b L y P ≤ Real.exp K * partitionFn volume ε b P := by
  rw [← h.integral_exp0 P, ← integral_const_mul]
  exact integral_mono (h.integrable_exp P) ((h.integrable_exp0 P).const_mul _) fun q => h.exp_le (P, q)

theorem le_mass (P : ℝ) : Real.exp (-K) * partitionFn volume ε b P ≤ massOf ε b L y P := by
  rw [← h.integral_exp0 P, ← integral_const_mul]
  exact integral_mono ((h.integrable_exp0 P).const_mul _) (h.integrable_exp P) fun q => h.le_exp (P, q)

theorem mass_pos (P : ℝ) : 0 < massOf ε b L y P := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (h.law.partitionFn_pos P)) (h.le_mass P)

/-- The mass is smooth in `P`. -/
theorem smooth_mass : ContDiff ℝ ∞ (massOf ε b L y) := by
  have := boxMeasure_isProbability h.L_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨L, L + 1, h.L_pos, by linarith⟩
  let f : ℝ × (ℝ × Mom d) → ℝ := fun q => χ q.2.1 * (Real.exp (-b * ε q.2.2 q.1 + y q) - Real.exp (-b * ε q.2.2 q.1))
  have hf : ContDiff ℝ ∞ f := (χ.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul (h.smooth_exp.sub h.smooth_exp0)
  have hk : IsCompact (Metric.closedBall (0 : ℝ) (L + 1) ×ˢ Metric.closedBall (0 : Mom d) R) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf0 : ∀ P q, q ∉ Metric.closedBall (0 : ℝ) (L + 1) ×ˢ Metric.closedBall (0 : Mom d) R → f (P, q) = 0 := fun P q hq => by
    simp only [f]
    by_cases h1 : q.1 ∈ Metric.closedBall (0 : ℝ) (L + 1)
    · have h2 : R < ‖q.2‖ := by
        by_contra h3
        exact hq ⟨h1, by simpa using not_lt.1 h3⟩
      rw [show y (P, q) = 0 from h.zero P q.1 q.2 (Or.inr h2)]
      simp
    · have h2 : χ q.1 = 0 := χ.zero_of_le_dist (le_of_lt (by simpa using h1))
      rw [h2, zero_mul]
  have h1 := contDiff_integral_param (μ := (boxMeasure L).prod (volume : Measure (Mom d))) hk hf hf0
  have h2 : massOf ε b L y = fun P => partitionFn volume ε b P + ∫ q, f (P, q) ∂(boxMeasure L).prod volume := by
    funext P
    have h3 : ∫ q, f (P, q) ∂(boxMeasure L).prod (volume : Measure (Mom d))
        = ∫ q : ℝ × Mom d, (Real.exp (-b * ε q.2 P + y (P, q)) - Real.exp (-b * ε q.2 P)) ∂(boxMeasure L).prod volume := by
      refine integral_congr_ae ?_
      have h4 : ∀ᵐ q ∂(boxMeasure L).prod (volume : Measure (Mom d)), q.1 / L ∈ Ioc 0 1 := Measure.quasiMeasurePreserving_fst.ae (ae_box_mem h.L_pos)
      filter_upwards [h4] with q hq
      have h6 : 0 < q.1 := by have := hq.1; rwa [div_pos_iff_of_pos_right h.L_pos] at this
      have h7 : q.1 ≤ L := by have := hq.2; rwa [div_le_one h.L_pos] at this
      have h5 : χ q.1 = 1 := χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos h6]; exact h7)
      simp only [f, h5, one_mul]
    rw [h3, integral_sub (h.integrable_exp P) (h.integrable_exp0 P), h.integral_exp0 P]
    simp only [massOf]
    ring
  rw [h2]
  exact (smooth_partitionFn h.energy h.b_pos).add h1

/-- The density is smooth. -/
theorem smooth_density : ContDiff ℝ ∞ (perturbedDensity ε b L y) :=
  h.smooth_exp.div (h.smooth_mass.comp contDiff_fst) fun z => (h.mass_pos z.1).ne'

theorem density_pos (z : ℝ × ℝ × Mom d) : 0 < perturbedDensity ε b L y z := div_pos (Real.exp_pos _) (h.mass_pos _)

theorem density_le (z : ℝ × ℝ × Mom d) : perturbedDensity ε b L y z ≤ Real.exp (2 * K) * gibbsAt volume ε b z.1 z.2.2 := by
  have hZ := h.law.partitionFn_pos z.1
  rw [perturbedDensity_eq, gibbsAt]
  calc _ ≤ Real.exp K * Real.exp (-b * ε z.2.2 z.1) / (Real.exp (-K) * partitionFn volume ε b z.1) :=
        div_le_div₀ (by positivity) (h.exp_le z) (by positivity) (h.le_mass _)
    _ = _ := by
        rw [show 2 * K = K + K by ring, Real.exp_add, Real.exp_neg]
        field_simp

theorem density_periodic (P x : ℝ) (w : Mom d) : perturbedDensity ε b L y (P, x + L, w) = perturbedDensity ε b L y (P, x, w) := by
  rw [perturbedDensity_eq, perturbedDensity_eq, h.periodic]

theorem density_mass (P : ℝ) : ∫ q, perturbedDensity ε b L y (P, q) ∂(boxMeasure L).prod volume = 1 := by
  simp only [perturbedDensity_eq]
  rw [integral_div]
  exact div_self (h.mass_pos P).ne'

/-! ### Energy, entropy and charge -/

variable {g : Measure ℝ} [IsProbabilityMeasure g]

theorem integrable_gibbs : Integrable (fun q : ℝ × Mom d => gibbsAt volume ε b q.1 q.2) (g.prod volume) := by
  have h1 := integrable_mul_fibre (κ := g) (μ := (volume : Measure (Mom d))) (measurable_gibbsAt h.law measurable_id) (fun z => (gibbsAt_pos h.law _ _).le)
    (fun P => integral_gibbsAt h.law P) (fun P => integrable_gibbsAt h.law P) (integrable_const (1 : ℝ))
  simpa using h1

theorem integrable_density (x : ℝ) : Integrable (fun q : ℝ × Mom d => perturbedDensity ε b L y (q.1, x, q.2)) (g.prod volume) := by
  refine ((h.integrable_gibbs (g := g)).const_mul (Real.exp (2 * K))).mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact (h.smooth_density.continuous.comp (by fun_prop : Continuous fun q : ℝ × Mom d => (q.1, x, q.2))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (h.density_pos _).le]
    exact h.density_le (q.1, x, q.2)

/-- Kinetic energy against the equilibrium, over `(P, w)`. -/
theorem integrable_energy_gibbs2 {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) :
    Integrable (fun q : ℝ × Mom d => ε q.2 q.1 * gibbsAt volume ε b q.1 q.2) (g.prod volume) := by
  have hE2 : EnergyLaw volume ε (b / 2) := trial_energyLaw h.energy (half_pos h.b_pos)
  refine integrable_of_fibre (κ := g) (μ := (volume : Measure (Mom d))) ((h.law.measurable.comp measurable_swap).mul (measurable_gibbsAt h.law measurable_id))
    (fun z => mul_nonneg (h.law.nonneg _ _) (gibbsAt_pos h.law _ _).le) (fun P => integrable_energy_gibbsAt h.law h.b_pos hE2 P)
    (Ψ := fun P => 2 / b * |Real.log (partitionFn volume ε (b / 2) 0) - Real.log (partitionFn volume ε b 0)| + 3 * ψ P)
    ((integrable_const _).add (hψ.integrable.const_mul 3)) fun P => ?_
  simpa using hψ.mean_energy_le h.law hE2 h.b_pos (s := 0) (by simp) P

/-- A velocity that grows at most like the energy has a finite mean at every point. -/
theorem velocity_finite {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) {φ : Mom d → ℝ → ℝ} (hφ : Continuous fun q : ℝ × Mom d => φ q.2 q.1)
    (hle : ∀ w p, |φ w p| ≤ ε w p + 1) (x : ℝ) : MomentFinite g (fun _ => 0) (perturbedDensity ε b L y) φ x := by
  have h1 := ((h.integrable_energy_gibbs2 hψ).add (h.integrable_gibbs (g := g))).const_mul (Real.exp (2 * K))
  simp only [MomentFinite, sub_zero]
  refine h1.mono' ?_ (Eventually.of_forall fun q => ?_)
  · exact (hφ.mul (h.smooth_density.continuous.comp (by fun_prop : Continuous fun q : ℝ × Mom d => (q.1, x, q.2)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (h.density_pos _).le, Real.norm_eq_abs]
    have h2 := h.law.nonneg q.2 q.1
    calc _ ≤ (ε q.2 q.1 + 1) * (Real.exp (2 * K) * gibbsAt volume ε b q.1 q.2) :=
          mul_le_mul (hle _ _) (h.density_le (q.1, x, q.2)) (h.density_pos _).le (by linarith)
      _ = _ := by simp only [Pi.add_apply]; ring

theorem velZ_finite {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) (x : ℝ) : MomentFinite g (fun _ => 0) (perturbedDensity ε b L y) (velZ ε) x := by
  rcases h.energy with rfl | rfl
  · refine h.velocity_finite hψ kinetic_NR.continuous_velZ_prod (fun w p => ?_) x
    rw [kinetic_NR.velZ_eq, mul_one, energyNR]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg (|p| - 1), sq_abs p]
  · exact h.velocity_finite hψ kinetic_Rel.continuous_velZ_prod (fun w p => (abs_velZ_Rel_le w p).trans (by linarith [h.law.nonneg w p])) x

theorem velW_finite {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) (j : Fin d) (x : ℝ) : MomentFinite g (fun _ => 0) (perturbedDensity ε b L y) (velW ε j) x := by
  rcases h.energy with rfl | rfl
  · refine h.velocity_finite hψ (kinetic_NR.continuous_velW_prod j) (fun w p => ?_) x
    rw [kinetic_NR.velW_eq, mul_one, energyNR]
    nlinarith [abs_coord_le j w, sq_nonneg p, sq_nonneg (‖w‖ - 1)]
  · exact h.velocity_finite hψ (kinetic_Rel.continuous_velW_prod j) (fun w p => (abs_velW_Rel_le j w p).trans (by linarith [h.law.nonneg w p])) x

/-- Kinetic energy against the equilibrium, on the whole phase space. -/
theorem integrable_energy_gibbs {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) :
    Integrable (fun z : ℝ × ℝ × Mom d => ε z.2.2 z.1 * gibbsAt volume ε b z.1 z.2.2) (phaseMeasure volume g L) := by
  have := boxMeasure_isProbability h.L_pos
  have hE2 : EnergyLaw volume ε (b / 2) := trial_energyLaw h.energy (half_pos h.b_pos)
  have hm1 : Measurable fun z : ℝ × ℝ × Mom d => ε z.2.2 z.1 := h.law.measurable.comp (by fun_prop : Measurable fun z : ℝ × ℝ × Mom d => (z.2.2, z.1))
  have hm2 : Measurable fun z : ℝ × ℝ × Mom d => gibbsAt volume ε b z.1 z.2.2 :=
    (measurable_gibbsAt h.law measurable_id).comp (by fun_prop : Measurable fun z : ℝ × ℝ × Mom d => (z.1, z.2.2))
  refine integrable_of_fibre (κ := g) (μ := (boxMeasure L).prod (volume : Measure (Mom d))) (hm1.mul hm2)
    (fun z => mul_nonneg (h.law.nonneg _ _) (gibbsAt_pos h.law _ _).le)
    (fun P => (integrable_energy_gibbsAt h.law h.b_pos hE2 P).comp_snd (boxMeasure L))
    (Ψ := fun P => 2 / b * |Real.log (partitionFn volume ε (b / 2) 0) - Real.log (partitionFn volume ε b 0)| + 3 * ψ P)
    ((integrable_const _).add (hψ.integrable.const_mul 3)) fun P => ?_
  have h1 := hψ.mean_energy_le h.law hE2 h.b_pos (s := 0) (by simp) P
  rw [integral_fun_snd (μ := boxMeasure L) (ν := (volume : Measure (Mom d))) (f := fun w => ε w P * gibbsAt volume ε b P w)]
  simpa using h1

theorem abs_log_mass_le {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) (P : ℝ) :
    |Real.log (massOf ε b L y P)| ≤ K + |Real.log (partitionFn volume ε b 0)| + b * ψ P := by
  have hZ := h.law.partitionFn_pos P
  have h1 := Real.log_le_log (h.mass_pos P) (h.mass_le P)
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) (h.le_mass P)
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h1 h2
  have h3 := abs_le.1 (hψ.log_zero_le h.law h.b_pos P)
  have h4 := abs_le.1 (le_refl |Real.log (partitionFn volume ε b 0)|)
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The start is a state with finite energy and entropy. -/
theorem isState {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) : IsState volume ε g L (fun _ => 0) (perturbedDensity ε b L y) := by
  have := boxMeasure_isProbability h.L_pos
  have hm := h.smooth_density.continuous.measurable
  have hm1 : Measurable fun z : ℝ × ℝ × Mom d => ε z.2.2 z.1 := h.law.measurable.comp (by fun_prop : Measurable fun z : ℝ × ℝ × Mom d => (z.2.2, z.1))
  have hm2 : Measurable fun z : ℝ × ℝ × Mom d => gibbsAt volume ε b z.1 z.2.2 :=
    (measurable_gibbsAt h.law measurable_id).comp (by fun_prop : Measurable fun z : ℝ × ℝ × Mom d => (z.1, z.2.2))
  have hE := h.integrable_energy_gibbs hψ
  refine ⟨hm, fun z => (h.density_pos z).le, Eventually.of_forall h.density_mass, ?_, ?_⟩
  · simp only [sub_zero]
    refine (hE.const_mul (Real.exp (2 * K))).mono' (hm1.mul hm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h.law.nonneg _ _) (h.density_pos z).le)]
    calc _ ≤ ε z.2.2 z.1 * (Real.exp (2 * K) * gibbsAt volume ε b z.1 z.2.2) := mul_le_mul_of_nonneg_left (h.density_le z) (h.law.nonneg _ _)
      _ = _ := by ring
  · set C := 2 * K + |Real.log (partitionFn volume ε b 0)| with hC
    have h1 : Integrable (fun z : ℝ × ℝ × Mom d => (C + b * ψ z.1) * gibbsAt volume ε b z.1 z.2.2) (phaseMeasure volume g L) := by
      refine integrable_mul_fibre (κ := g) (μ := (boxMeasure L).prod (volume : Measure (Mom d))) (φ := fun P => C + b * ψ P) hm2 (fun z => (gibbsAt_pos h.law _ _).le)
        (fun P => ?_) (fun P => (integrable_gibbsAt h.law P).comp_snd (boxMeasure L)) ((integrable_const _).add (hψ.integrable.const_mul b))
      rw [integral_fun_snd (μ := boxMeasure L) (ν := (volume : Measure (Mom d))) (f := fun w => gibbsAt volume ε b P w), integral_gibbsAt h.law P]
      simp
    refine (((hE.const_mul b).add h1).const_mul (Real.exp (2 * K))).mono' (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h2 := h.density_pos z
    have h3 : Real.log (perturbedDensity ε b L y z) = -b * ε z.2.2 z.1 + y z - Real.log (massOf ε b L y z.1) := by
      rw [perturbedDensity_eq, Real.log_div (Real.exp_pos _).ne' (h.mass_pos _).ne', Real.log_exp]
    have h4 : |Real.log (perturbedDensity ε b L y z)| ≤ b * ε z.2.2 z.1 + (C + b * ψ z.1) := by
      have h5 := abs_le.1 (h.abs_log_mass_le hψ z.1)
      have h6 := abs_le.1 (h.bound z)
      have h7 := mul_nonneg h.b_pos.le (h.law.nonneg z.2.2 z.1)
      rw [h3, abs_le]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    rw [norm_mul, Real.norm_of_nonneg h2.le, Real.norm_eq_abs]
    calc _ ≤ (Real.exp (2 * K) * gibbsAt volume ε b z.1 z.2.2) * (b * ε z.2.2 z.1 + (C + b * ψ z.1)) :=
          mul_le_mul (h.density_le z) h4 (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (gibbsAt_pos h.law _ _).le)
      _ = _ := by simp only [Pi.add_apply]; ring

/-- Number density of the start. -/
theorem smooth_charge : ContDiff ℝ ∞ (moment g (fun _ => 0) (perturbedDensity ε b L y) fun _ _ => 1) := by
  let f : ℝ × (ℝ × Mom d) → ℝ := fun q => (Real.exp (-b * ε q.2.2 q.2.1 + y (q.2.1, q.1, q.2.2)) - Real.exp (-b * ε q.2.2 q.2.1)) / massOf ε b L y q.2.1
  have hT : ContDiff ℝ ∞ fun q : ℝ × (ℝ × Mom d) => (q.2.1, q.1, q.2.2) := by fun_prop
  have hf : ContDiff ℝ ∞ f := ((h.smooth_exp.comp hT).sub (h.smooth_exp0.comp hT)).div (h.smooth_mass.comp (contDiff_fst.comp contDiff_snd)) fun q => (h.mass_pos _).ne'
  have hk : IsCompact (Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : Mom d) R) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf0 : ∀ x q, q ∉ Metric.closedBall (0 : ℝ) R ×ˢ Metric.closedBall (0 : Mom d) R → f (x, q) = 0 := fun x q hq => by
    have h1 : R < |q.1| ∨ R < ‖q.2‖ := by
      by_contra h2
      push Not at h2
      exact hq ⟨by simpa using h2.1, by simpa using h2.2⟩
    simp only [f, h.zero q.1 x q.2 h1, add_zero, sub_self, zero_div]
  have h1 := contDiff_integral_param (μ := g.prod (volume : Measure (Mom d))) hk hf hf0
  have hi0 : Integrable (fun q : ℝ × Mom d => Real.exp (-b * ε q.2 q.1) / massOf ε b L y q.1) (g.prod volume) := by
    refine ((h.integrable_gibbs (g := g)).const_mul (Real.exp K)).mono' ?_ (Eventually.of_forall fun q => ?_)
    · have h2 : ContDiff ℝ ∞ fun q : ℝ × Mom d => Real.exp (-b * ε q.2 q.1) / massOf ε b L y q.1 :=
        (h.smooth_exp0.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × Mom d => (q.1, (0 : ℝ), q.2))).div (h.smooth_mass.comp contDiff_fst) fun q => (h.mass_pos _).ne'
      exact h2.continuous.aestronglyMeasurable
    · have hZ := h.law.partitionFn_pos q.1
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (h.mass_pos _).le), gibbsAt]
      calc _ ≤ Real.exp (-b * ε q.2 q.1) / (Real.exp (-K) * partitionFn volume ε b q.1) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (h.le_mass _)
        _ = _ := by rw [Real.exp_neg]; field_simp
  have h2 : moment g (fun _ => 0) (perturbedDensity ε b L y) (fun _ _ => 1)
      = fun x => (∫ q : ℝ × Mom d, Real.exp (-b * ε q.2 q.1) / massOf ε b L y q.1 ∂g.prod volume) + ∫ q, f (x, q) ∂g.prod volume := by
    funext x
    have h3 : ∀ q : ℝ × Mom d, f (x, q) = perturbedDensity ε b L y (q.1, x, q.2) - Real.exp (-b * ε q.2 q.1) / massOf ε b L y q.1 := fun q => by
      simp only [f, perturbedDensity_eq, sub_div]
    simp only [h3, moment, one_mul]
    rw [integral_sub (h.integrable_density x) hi0]
    ring
  rw [h2]
  exact contDiff_const.add h1

/-- The mean number density is one. -/
theorem integral_charge : ∫ x, moment g (fun _ => 0) (perturbedDensity ε b L y) (fun _ _ => 1) x ∂boxMeasure L = 1 := by
  have := boxMeasure_isProbability h.L_pos
  have hc := h.smooth_density.continuous
  have hfib : ∀ P x, Integrable (fun w : Mom d => perturbedDensity ε b L y (P, x, w)) := fun P x => by
    refine ((integrable_gibbsAt h.law P).const_mul (Real.exp (2 * K))).mono' (hc.comp (by fun_prop : Continuous fun w : Mom d => (P, x, w))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (h.density_pos _).le]
    exact h.density_le (P, x, w)
  have hle : ∀ P x, ∫ w : Mom d, perturbedDensity ε b L y (P, x, w) ≤ Real.exp (2 * K) := fun P x => by
    refine (integral_mono (hfib P x) ((integrable_gibbsAt h.law P).const_mul (Real.exp (2 * K))) fun w => h.density_le (P, x, w)).trans_eq ?_
    rw [integral_const_mul, integral_gibbsAt h.law P, mul_one]
  have hm : StronglyMeasurable fun q : ℝ × ℝ => ∫ w : Mom d, perturbedDensity ε b L y (q.1, q.2, w) := by
    have h1 : StronglyMeasurable fun q : (ℝ × ℝ) × Mom d => perturbedDensity ε b L y (q.1.1, q.1.2, q.2) :=
      (hc.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × Mom d => (q.1.1, q.1.2, q.2))).stronglyMeasurable
    exact h1.integral_prod_right'
  have hi : Integrable (fun q : ℝ × ℝ => ∫ w : Mom d, perturbedDensity ε b L y (q.1, q.2, w)) (g.prod (boxMeasure L)) :=
    Integrable.of_bound hm.aestronglyMeasurable (Real.exp (2 * K)) (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (integral_nonneg fun w => (h.density_pos _).le)]
      exact hle _ _)
  have h1 : ∀ x, moment g (fun _ => 0) (perturbedDensity ε b L y) (fun _ _ => 1) x = ∫ P, ∫ w : Mom d, perturbedDensity ε b L y (P, x, w) ∂volume ∂g := fun x => by
    simp only [moment, one_mul]
    exact integral_prod _ (h.integrable_density x)
  have h2 : ∀ P, ∫ x, ∫ w : Mom d, perturbedDensity ε b L y (P, x, w) ∂volume ∂boxMeasure L = 1 := fun P => by
    have h3 : Integrable (fun q : ℝ × Mom d => perturbedDensity ε b L y (P, q)) ((boxMeasure L).prod volume) := by
      simp only [perturbedDensity_eq]
      exact (h.integrable_exp P).div_const _
    rw [← h.density_mass P, integral_prod _ h3]
  simp only [h1]
  rw [← integral_integral_swap (f := fun P x => ∫ w : Mom d, perturbedDensity ε b L y (P, x, w)) hi]
  simp [h2]

end Pert

/-! ### Reflections -/

theorem norm_flipW {d : ℕ} (j : Fin d) (w : Mom d) : ‖flipW j w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    simp [flipW]
  · simp [flipW, hi]

theorem flipW_zero (n : ℕ) (w : Mom (n + 1)) : flipW 0 w = flipZero n w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [flipZero_zero]
    simp [flipW]
  · rw [flipZero_succ]
    simp [flipW, Fin.succ_ne_zero]

theorem energy_flipW {d : ℕ} {ε : Mom d → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (j : Fin d) (w : Mom d) (p : ℝ) : ε (flipW j w) p = ε w p := by
  rcases hε with rfl | rfl
  · exact isRadial_energyNR d _ _ p (norm_flipW j w)
  · exact isRadial_energyRel d _ _ p (norm_flipW j w)

/-- The integral over `(P, w)` does not change under the reflection of `w 0`. -/
theorem integral_flip {n : ℕ} {g : Measure ℝ} [SFinite g] {f : ℝ × Mom (n + 1) → ℝ} (hf : Continuous f) :
    ∫ q, f (q.1, flipW 0 q.2) ∂g.prod volume = ∫ q, f q ∂g.prod volume := by
  have h1 : MeasurePreserving (fun q : ℝ × Mom (n + 1) => (q.1, flipZero n q.2)) (g.prod volume) (g.prod volume) :=
    (MeasurePreserving.id g).prod (flipZero n).measurePreserving
  conv_rhs => rw [← h1.map_eq]
  rw [integral_map h1.measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [flipW_zero]

/-! ### The theorem -/

/-- An integral `∫₀ˣ f` of a smooth function is smooth. -/
theorem smooth_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => ∫ r in (0 : ℝ)..x, f r := by
  have h1 : ∀ x, HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, f r) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _) (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (h1 x).differentiableAt, ?_⟩
  rw [show deriv (fun x => ∫ r in (0 : ℝ)..x, f r) = f from funext fun x => (h1 x).deriv]
  exact hf

end OptStart

open OptStart

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Starts from a perturbation are admissible. -/
theorem startOf_admissible (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) {y : ℝ × ℝ × Mom (n + 1) → ℝ} {ez : ℝ → ℝ} (hy : IsPerturbation L y ez) :
    (startOf ε b (beamMomentum volume ε b ν) L lam y ez).Admissible ε (beamMomentum volume ε b ν) L lam := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨R, hR⟩ := hy.compact
  obtain ⟨K, -, hK⟩ := exists_bound hL hy.smooth_y.continuous hR hy.periodic_y
  have h : Pert ε b L R K y := ⟨hε', hb, hL, hy.smooth_y, hR, hy.periodic_y, hK⟩
  have hgp : IsProbabilityMeasure (beamMomentum volume ε b ν) := by
    rcases hε with ⟨rfl, -⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
    · exact beamMomentum_isProbability (energyLaw_NR _ hb) (Eventually.of_forall (beamFinite_NR _ hb))
    · exact beamMomentum_isProbability (energyLaw_Rel _ hb) (hu.mono fun u hu => beamFinite_Rel _ hb (by linarith))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, EnergyGrowth ε (beamMomentum volume ε b ν) 0 ψ := by
    refine exists_energyGrowth ?_ 0
    rcases hε with ⟨rfl, hu⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
    · exact Or.inl ⟨rfl, integrable_sq_beamMomentum_NR _ hb hu⟩
    · exact Or.inr ⟨rfl, integrable_abs_beams _ hb hδ₀ hu⟩
  set g := beamMomentum volume ε b ν
  set N := moment g (fun _ => 0) (perturbedDensity ε b L y) fun _ _ => 1 with hN
  have hNs : ContDiff ℝ ∞ N := h.smooth_charge
  have hsub : ContDiff ℝ ∞ fun r => 1 - N r := contDiff_const.sub hNs
  have hc := h.smooth_density.continuous
  -- symmetries of the density
  have heven : ∀ P x w, perturbedDensity ε b L y (P, -x, flipW 0 w) = perturbedDensity ε b L y (P, x, w) := fun P x w => by
    rw [perturbedDensity_eq, perturbedDensity_eq, hy.even_y]
    simp only [energy_flipW hε']
  have hevent : ∀ (i : Fin n) P x w, perturbedDensity ε b L y (P, x, flipW (Fin.succ i) w) = perturbedDensity ε b L y (P, x, w) := fun i P x w => by
    rw [perturbedDensity_eq, perturbedDensity_eq, hy.even_y_transverse]
    simp only [energy_flipW hε']
  -- the number density: periodic, even, with mean one
  have hNper : Function.Periodic N L := fun x => by
    simp only [hN, moment, h.density_periodic]
  have hNeven : ∀ x, N (-x) = N x := fun x => by
    have h1 := integral_flip (g := g) (f := fun q : ℝ × Mom (n + 1) => perturbedDensity ε b L y (q.1, -x, q.2)) (hc.comp (by fun_prop))
    simp only [heven] at h1
    simp only [hN, moment, one_mul]
    exact h1.symm
  have hNmean : ∫ r in (0 : ℝ)..L, (1 - N r) = 0 := by
    have h1 := h.integral_charge (g := g)
    rw [integral_boxMeasure hL, mean] at h1
    rw [intervalIntegral.integral_sub (by simp) (hNs.continuous.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have h2 : ∫ r in (0 : ℝ)..L, N r = L * (L⁻¹ * ∫ r in (0 : ℝ)..L, N r) := by rw [mul_inv_cancel_left₀ hL.ne']
    rw [h2, h1, mul_one, sub_self]
  have hsper : Function.Periodic (fun r => 1 - N r) L := fun r => by simp only [hNper r]
  exact
    { smooth_ρ := h.smooth_density
      smooth_ez := hy.smooth_ez
      smooth_ex := contDiff_const.mul (smooth_primitive hsub)
      periodic_ρ := h.density_periodic
      periodic_ez := hy.periodic_ez
      periodic_ex := fun x => by
        change 1 / lam ^ 2 * ∫ r in (0 : ℝ)..(x + L), (1 - N r) = 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - N r)
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub.continuous.intervalIntegrable (μ := volume) 0 x)
          (hsub.continuous.intervalIntegrable (μ := volume) x (x + L))
        have h2 := hsper.intervalIntegral_add_eq x 0
        rw [zero_add, hNmean] at h2
        rw [← h1, h2, add_zero]
      state := h.isState hψ
      charge_finite := fun x => by
        simp only [MomentFinite, one_mul]
        exact h.integrable_density x
      current_finite := fun x => ⟨h.velZ_finite hψ x, fun j => h.velW_finite hψ j x⟩
      gauss := fun x => by
        have h1 : HasDerivAt (fun x => 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - N r)) (1 / lam ^ 2 * (1 - N x)) x :=
          (intervalIntegral.integral_hasDerivAt_right (hsub.continuous.intervalIntegrable _ _) (hsub.continuous.stronglyMeasurableAtFilter _ _)
            hsub.continuous.continuousAt).const_mul _
        change lam ^ 2 * deriv (fun x => 1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - N r)) x = 1 - N x
        rw [h1.deriv]
        field_simp
      even_ρ := heven
      even_ρ_transverse := hevent
      even_ez := hy.even_ez
      odd_ex := fun x => by
        change 1 / lam ^ 2 * ∫ r in (0 : ℝ)..(-x), (1 - N r) = -(1 / lam ^ 2 * ∫ r in (0 : ℝ)..x, (1 - N r))
        have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun r => 1 - N r
        simp only [hNeven, neg_zero] at h1
        rw [h1, intervalIntegral.integral_symm]
        ring }

end WeibelThreshold
