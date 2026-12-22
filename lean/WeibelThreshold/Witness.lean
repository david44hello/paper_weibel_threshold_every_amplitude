-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Witness.lean - the definitions of a classical solution can be met: the uniform plasma at rest is a solution for all times
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalStart

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

namespace Rest

variable {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ} {X : Type*}

/-- The uniform plasma: density `exp (-b ε(w,P)) / Z(P)` at every position. -/
noncomputable def restState (ε : Mom d → ℝ → ℝ) (b : ℝ) (z : ℝ × X × Mom d) : ℝ := gibbsAt volume ε b z.1 z.2.2

theorem rest_pert (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) : OptStart.Pert ε b 1 0 0 (fun _ => 0) :=
  ⟨hε, hb, one_pos, contDiff_const, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩

variable {g : Measure ℝ} [IsProbabilityMeasure g]

/-- A moment of the uniform plasma is a mean over the uniform state. -/
theorem moment_rest (hE : EnergyLaw volume ε b) {φ : Mom d → ℝ → ℝ} (hi : Integrable (fun q : ℝ × Mom d => φ q.2 q.1) (uniformState ε b g)) (x : X) :
    MomentFinite g (fun _ => 0) (restState (X := X) ε b) φ x ∧
      moment g (fun _ => 0) (restState (X := X) ε b) φ x = ∫ q, φ q.2 q.1 ∂uniformState ε b g := by
  have h1 := (integrable_uniformState_iff hE).1 hi
  have h2 : ∀ q : ℝ × Mom d, uniformDensity ε b q * φ q.2 q.1 = φ q.2 (q.1 - 0) * restState ε b (q.1, x, q.2) := fun q => by
    rw [sub_zero, mul_comm]
    rfl
  constructor
  · exact h1.congr (Eventually.of_forall h2)
  · rw [integral_uniformState hE hi, moment, ← integral_prod _ h1]
    exact (integral_congr_ae (Eventually.of_forall h2)).symm

variable [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]

/-- A function of `(P, w)` that is integrable is integrable on the whole phase space. -/
theorem integrable_phase {f : ℝ × Mom d → ℝ} (hf : Integrable f (g.prod volume)) : Integrable (fun z : ℝ × X × Mom d => f (z.1, z.2.2)) (g.prod (m.prod volume)) := by
  have h1 : MeasurePreserving (fun z : ℝ × X × Mom d => (z.1, z.2.2)) (g.prod (m.prod volume)) (g.prod volume) := (MeasurePreserving.id g).prod measurePreserving_snd
  exact (h1.integrable_comp hf.aestronglyMeasurable).2 hf

theorem mass_rest (hE : EnergyLaw volume ε b) (P : ℝ) : ∫ y : X × Mom d, restState ε b (P, y) ∂m.prod volume = 1 := by
  simp only [restState]
  rw [integral_fun_snd (μ := m) (ν := (volume : Measure (Mom d))) (f := fun w => gibbsAt volume ε b P w), integral_gibbsAt hE P]
  simp

/-- Finite energy and entropy of the uniform plasma. -/
theorem finite_rest (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) {ψ : ℝ → ℝ} (hψ : EnergyGrowth ε g 0 ψ) :
    Integrable (fun z : ℝ × X × Mom d => ε z.2.2 (z.1 - 0) * restState ε b z) (g.prod (m.prod volume)) ∧
      Integrable (fun z : ℝ × X × Mom d => restState ε b z * Real.log (restState ε b z)) (g.prod (m.prod volume)) := by
  have h := rest_pert hε hb
  have hE := h.law
  have h1 := h.integrable_energy_gibbs2 hψ
  constructor
  · simp only [sub_zero]
    exact integrable_phase h1
  · have h2 : Integrable (fun q : ℝ × Mom d => (|Real.log (partitionFn volume ε b 0)| + b * ψ q.1) * gibbsAt volume ε b q.1 q.2) (g.prod volume) :=
      integrable_mul_fibre (κ := g) (μ := (volume : Measure (Mom d))) (φ := fun P => |Real.log (partitionFn volume ε b 0)| + b * ψ P)
        (measurable_gibbsAt hE measurable_id) (fun z => (gibbsAt_pos hE _ _).le) (fun P => integral_gibbsAt hE P) (fun P => integrable_gibbsAt hE P)
        ((integrable_const _).add (hψ.integrable.const_mul b))
    have hm : Measurable fun q : ℝ × Mom d => gibbsAt volume ε b q.1 q.2 := measurable_gibbsAt hE measurable_id
    refine integrable_phase (f := fun q => gibbsAt volume ε b q.1 q.2 * Real.log (gibbsAt volume ε b q.1 q.2)) ?_
    refine ((h1.const_mul b).add h2).mono' (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h3 := gibbsAt_pos hE q.1 q.2
    have h4 : Real.log (gibbsAt volume ε b q.1 q.2) = -b * ε q.2 q.1 - Real.log (partitionFn volume ε b q.1) := by
      rw [gibbsAt, Real.log_div (Real.exp_pos _).ne' (hE.partitionFn_pos _).ne', Real.log_exp]
    have h5 : |Real.log (gibbsAt volume ε b q.1 q.2)| ≤ b * ε q.2 q.1 + (|Real.log (partitionFn volume ε b 0)| + b * ψ q.1) := by
      have h6 := abs_le.1 (hψ.log_zero_le hE hb q.1)
      have h7 := abs_le.1 (le_refl |Real.log (partitionFn volume ε b 0)|)
      have h8 := mul_nonneg hb.le (hE.nonneg q.2 q.1)
      rw [h4, abs_le]
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
    rw [norm_mul, Real.norm_of_nonneg h3.le, Real.norm_eq_abs]
    calc _ ≤ gibbsAt volume ε b q.1 q.2 * (b * ε q.2 q.1 + (|Real.log (partitionFn volume ε b 0)| + b * ψ q.1)) := mul_le_mul_of_nonneg_left h5 h3.le
      _ = _ := by simp only [Pi.add_apply]; ring

omit [MeasurableSpace X] in
theorem smooth_rest [NormedAddCommGroup X] [NormedSpace ℝ X] (hε : ε = energyNR ∨ ε = energyRel) (P : ℝ) :
    C1On univ fun (_ : ℝ) (y : X × Mom d) => restState ε b (P, y) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × X × Mom d => ε q.2.2 P := (contDiff_energy hε).comp ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const)
  have h2 : ContDiff ℝ 1 fun q : ℝ × X × Mom d => Real.exp (-b * ε q.2.2 P) / partitionFn volume ε b P := (contDiff_const.mul h1).exp.div_const _
  exact h2.contDiffOn

theorem measurable_rest (hE : EnergyLaw volume ε b) : Measurable (Function.uncurry fun (_ : ℝ) (z : ℝ × X × Mom d) => restState ε b z) :=
  (measurable_gibbsAt hE measurable_id).comp (by fun_prop : Measurable fun q : ℝ × ℝ × X × Mom d => (q.2.1, q.2.2.2))

end Rest

open Rest

/-- The mean velocities of the uniform plasma vanish, if the mean drift is zero. -/
theorem rest_velocities {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b S : ℝ} {g : Measure ℝ} (hU : UniformFacts n ε b g S) :
    (Integrable (fun q => velZ ε q.2 q.1) (uniformState ε b g) ∧ ∫ q, velZ ε q.2 q.1 ∂uniformState ε b g = 0) ∧
      ∀ j, Integrable (fun q => velW ε j q.2 q.1) (uniformState ε b g) ∧ ∫ q, velW ε j q.2 q.1 ∂uniformState ε b g = 0 := by
  have := hU.prob
  refine ⟨⟨hU.mem_z.integrable one_le_two, hU.mean_z⟩, fun j => ⟨(hU.mem_w j).integrable one_le_two, ?_⟩⟩
  obtain ⟨T, hT, hv⟩ := hU.refl.2
  refine integral_odd_of_map hT (hU.meas_w j) fun q => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (hv q).1
  · exact (hv q).2.2 i

/-- The mean of `P` over a nonrelativistic beam is its drift. -/
theorem mean_beam_NR (d : ℕ) {b : ℝ} (hb : 0 < b) (u : ℝ) : ∫ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P = u := by
  have h1 := integral_beamDensity (energyLaw_NR d hb) (beamFinite_NR d hb u)
  have h2 : Integrable fun P : ℝ => (P - u) * Real.exp (-(b / 2) * (P - u) ^ 2) := (integrable_mul_exp_neg_mul_sq (half_pos hb)).comp_sub_right u
  have h3 : ∫ P : ℝ, (P - u) * Real.exp (-(b / 2) * (P - u) ^ 2) = 0 := by
    rw [integral_sub_right_eq_self (fun y : ℝ => y * Real.exp (-(b / 2) * y ^ 2)) u]
    have h4 := integral_neg_eq_self (fun y : ℝ => y * Real.exp (-(b / 2) * y ^ 2)) volume
    simp only [neg_sq, neg_mul, integral_neg] at h4 ⊢
    linarith
  have h5 : Integrable (beamDensity (volume : Measure (Mom d)) energyNR b u) := by
    by_contra h6
    rw [integral_undef h6] at h1
    exact zero_ne_one h1
  have h7 : ∀ P, beamDensity (volume : Measure (Mom d)) energyNR b u P * P
      = √(b / (2 * π)) * ((P - u) * Real.exp (-(b / 2) * (P - u) ^ 2)) + u * beamDensity (volume : Measure (Mom d)) energyNR b u P := fun P => by
    rw [beamDensity_NR d hb]
    ring
  simp only [h7]
  rw [integral_add (h2.const_mul _) (h5.const_mul u), integral_const_mul, integral_const_mul, h3, h1]
  ring

theorem mean_beams_NR (d : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hu : Integrable (fun u => u ^ 2) ν) (hν0 : ∫ u, u ∂ν = 0) :
    ∫ P, P ∂beamMomentum (volume : Measure (Mom d)) energyNR b ν = 0 := by
  have := beamMomentum_isProbability (energyLaw_NR d hb) (Eventually.of_forall (beamFinite_NR d hb) : ∀ᵐ u ∂ν, _)
  have h1 : Integrable (fun P : ℝ => P) (beamMomentum (volume : Measure (Mom d)) energyNR b ν) := by
    refine ((integrable_sq_beamMomentum_NR d hb hu).add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  refine (integral_beamMomentum (φ := fun P => P) (energyLaw_NR d hb) measurable_id h1).2.trans ?_
  simpa only [mean_beam_NR d hb] using hν0

/-- What both kinetic energies provide for the uniform plasma. -/
theorem rest_facts {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsProbabilityMeasure (beamMomentum volume ε b ν) ∧ (∃ ψ, EnergyGrowth ε (beamMomentum volume ε b ν) 0 ψ) ∧
      ∃ S, UniformFacts n ε b (beamMomentum volume ε b ν) S := by
  rcases hε with ⟨rfl, hu⟩ | ⟨rfl, δ₀, hδ₀, hu⟩
  · have := beamMomentum_isProbability (energyLaw_NR (n + 1) hb) (Eventually.of_forall (beamFinite_NR (n + 1) hb) : ∀ᵐ u ∂ν, _)
    exact ⟨this, exists_energyGrowth (Or.inl ⟨rfl, integrable_sq_beamMomentum_NR _ hb hu⟩) 0, _,
      uniformFacts_NR n hb (integrable_sq_beamMomentum_NR _ hb hu) (mean_beams_NR _ hb hu hν0)⟩
  · have hu1 : ∀ᵐ u ∂ν, |u| < 1 := hu.mono fun u hu => by linarith
    have := beamMomentum_isProbability (energyLaw_Rel (n + 1) hb) (hu1.mono fun u hu => beamFinite_Rel (n + 1) hb hu)
    exact ⟨this, exists_energyGrowth (Or.inr ⟨rfl, OptStart.integrable_abs_beams _ hb hδ₀ hu⟩) 0, _,
      uniformFacts_Rel n hb hu1 hν0⟩

/-- **The definition of a solution in one dimension can be met,** for both kinetic energies: the uniform plasma without fields is a solution for all times. -/
theorem exists_solution_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L : ℝ} (lam : ℝ) (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution1 ε (beamMomentum volume ε b ν) L lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩ (fun _ => restState ε b) := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨hgp, ⟨ψ, hψ⟩, S, hU⟩ := rest_facts (n := n) hb hε hν0
  set g := beamMomentum volume ε b ν
  have hE : EnergyLaw volume ε b := trial_energyLaw hε' hb
  have := boxMeasure_isProbability hL
  have := uniformState_isProbability (g := g) hE
  have hv := rest_velocities hU
  have hone := fun x : ℝ => moment_rest (g := g) hE (φ := fun _ _ => 1) (integrable_const 1) x
  have hfin := finite_rest (m := boxMeasure L) hε' hb hψ
  have hdx : dx (fun _ _ : ℝ => (0 : ℝ)) = fun _ _ => 0 := by
    funext t x
    simp [dx]
  have hforce : ∀ t P x (w : Mom (n + 1)) j, Fields1.force ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩ ε t P x w j = 0 := fun t P x w j => by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fields1.force, dx]
  exact
    { zero_mem := mem_univ _
      interval := ordConnected_univ
      nontrivial := nontrivial_univ
      smooth_A := contDiffOn_const
      smooth_Ez := by simpa [dt, C1On, Function.uncurry_def] using contDiffOn_const
      smooth_By := by simpa [dx, C1On, Function.uncurry_def] using contDiffOn_const
      smooth_Ex := contDiffOn_const
      smooth_Et := fun _ => contDiffOn_const
      smooth_Bt := fun _ => contDiffOn_const
      periodic_A := fun _ _ _ => rfl
      periodic_Ex := fun _ _ _ => rfl
      periodic_Et := fun _ _ _ _ => rfl
      periodic_Bt := fun _ _ _ _ => rfl
      periodic_ρ := Eventually.of_forall fun _ _ _ _ _ => rfl
      measurable := measurable_rest hE
      nonneg := fun _ _ z => (gibbsAt_pos hE _ _).le
      smooth_ρ := Eventually.of_forall fun P => smooth_rest hε' P
      mass := Eventually.of_forall fun P _ _ => mass_rest hE P
      charge_finite := fun _ _ x => (hone x).1
      current_finite := fun _ _ x => ⟨(moment_rest hE hv.1.1 x).1, fun j => (moment_rest hE (hv.2 j).1 x).1⟩
      vlasov := Eventually.of_forall fun P t _ x w => by simp [hforce, dt, restState]
      faraday := fun _ _ _ _ => by simp [dt, dx]
      ampere_z := fun _ _ x => by rw [(moment_rest hE hv.1.1 x).2, hv.1.2]; simp [dt, hdx]
      ampere_x := fun _ _ x => by rw [(moment_rest hE (hv.2 0).1 x).2, (hv.2 0).2]; simp [dt]
      ampere_t := fun i _ _ x => by rw [(moment_rest hE (hv.2 i.succ).1 x).2, (hv.2 i.succ).2]; simp [dt, dx]
      gauss := fun _ _ x => by rw [(hone x).2]; simp [dx]
      finite_energy := hfin.1
      finite_entropy := hfin.2 }

/-- **The definition of a solution in two dimensions can be met,** for both kinetic energies: the uniform plasma without fields is a solution for all times. -/
theorem exists_solution_2 {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution2 ε (beamMomentum volume ε b ν) L₁ L₂ lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩ (fun _ => restState ε b) := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨hgp, ⟨ψ, hψ⟩, S, hU⟩ := rest_facts (n := 1) hb hε hν0
  set g := beamMomentum volume ε b ν
  have hE : EnergyLaw volume ε b := trial_energyLaw hε' hb
  have := rectMeasure_isProbability h₁ h₂
  have := uniformState_isProbability (g := g) hE
  have hv := rest_velocities hU
  have hone := fun x : ℝ × ℝ => moment_rest (g := g) hE (φ := fun _ _ => 1) (integrable_const 1) x
  have hfin := finite_rest (m := rectMeasure L₁ L₂) hε' hb hψ
  have hforce : ∀ t P x (w : Mom 2) j, Fields2.force ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩ ε t P x w j = 0 := fun t P x w j => by
    fin_cases j <;> simp [Fields2.force, d1, d2]
  exact
    { zero_mem := mem_univ _
      interval := ordConnected_univ
      nontrivial := nontrivial_univ
      smooth_A := contDiffOn_const
      smooth_Ez := by simpa [dt, C1On, Function.uncurry_def] using contDiffOn_const
      smooth_A1 := by simpa [d1, C1On, Function.uncurry_def] using contDiffOn_const
      smooth_A2 := by simpa [d2, C1On, Function.uncurry_def] using contDiffOn_const
      smooth_E1 := contDiffOn_const
      smooth_E2 := contDiffOn_const
      smooth_Bz := contDiffOn_const
      periodic_A := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      periodic_E1 := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      periodic_E2 := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      periodic_Bz := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      periodic_ρ := Eventually.of_forall fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      measurable := measurable_rest hE
      nonneg := fun _ _ z => (gibbsAt_pos hE _ _).le
      smooth_ρ := Eventually.of_forall fun P => smooth_rest hε' P
      mass := Eventually.of_forall fun P _ _ => mass_rest hE P
      charge_finite := fun _ _ x => (hone x).1
      current_finite := fun _ _ x => ⟨(moment_rest hE hv.1.1 x).1, fun j => (moment_rest hE (hv.2 j).1 x).1⟩
      vlasov := Eventually.of_forall fun P t _ x w => by simp [hforce, dt, d1, d2, restState]
      faraday := fun _ _ _ => by simp [dt, d1, d2]
      ampere_z := fun _ _ x => by rw [(moment_rest hE hv.1.1 x).2, hv.1.2]; simp [dt, d1, d2]
      ampere_1 := fun _ _ x => by rw [(moment_rest hE (hv.2 0).1 x).2, (hv.2 0).2]; simp [dt, d2]
      ampere_2 := fun _ _ x => by rw [(moment_rest hE (hv.2 1).1 x).2, (hv.2 1).2]; simp [dt, d1]
      gauss := fun _ _ x => by rw [(hone x).2]; simp [d1, d2]
      finite_energy := hfin.1
      finite_entropy := hfin.2 }

/-- Uniform beams with mean drift zero and without fields are a solution for all times, if `⟨u²⟩` is finite (nonrelativistic) or `|u| ≤ 1 - δ₀` (relativistic).
Here in one dimension. -/
theorem solution_1_exists {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L : ℝ} (lam : ℝ) (hb : 0 < b) (hL : 0 < L) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution1 ε (beamMomentum volume ε b ν) L lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 :=
  exists_solution_1 lam hb hL hε hν0

/-- The same in two dimensions. -/
theorem solution_2_exists {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ : ℝ} (lam : ℝ) (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    IsSolution2 ε (beamMomentum volume ε b ν) L₁ L₂ lam univ ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
      fun _ z => Real.exp (-b * ε z.2.2 z.1) / partitionFn volume ε b z.1 :=
  exists_solution_2 lam hb h₁ h₂ hε hν0

end WeibelThreshold
