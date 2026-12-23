-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialState.lean - the condition for the bound at every wavelength is sharp: neutral states with a negative budget in long boxes
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.States
public import WeibelThreshold.TrialBump
public import WeibelThreshold.TrialSmooth
public import WeibelThreshold.TrialBudget

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

/-! ### Input for the general computation -/

theorem trial_energyLaw {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) : EnergyLaw volume ε b := by
  rcases hε with rfl | rfl
  · exact energyLaw_NR d hb
  · exact energyLaw_Rel d hb

/-- The energy grows like `P²` for nonrelativistic electrons and like `|P|` for relativistic ones. -/
theorem exists_energyGrowth {d : ℕ} {ε : Mom d → ℝ → ℝ} {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) (a : ℝ) :
    ∃ ψ : ℝ → ℝ, EnergyGrowth ε g a ψ := by
  rcases hε with ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · refine ⟨fun P => P ^ 2 + a ^ 2, hg.add (integrable_const _), fun P => by positivity, fun s hs w P => ?_⟩
    have h1 : energyNR w (P - s) - energyNR w 0 = (P - s) ^ 2 / 2 := by unfold energyNR; ring
    have h2 : s ^ 2 ≤ a ^ 2 := sq_le_sq.2 hs
    rw [h1, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (P + s)]
  · refine ⟨fun P => |P| + |a|, hg.add (integrable_const _), fun P => by positivity, fun s hs w P => ?_⟩
    have h1 : energyRel w (P - s) - energyRel w 0 = √(1 + ‖w‖ ^ 2 + (P - s) ^ 2) - √(1 + ‖w‖ ^ 2 + 0 ^ 2) := by unfold energyRel; ring
    have h2 := abs_sqrt_sub_le (c := 1 + ‖w‖ ^ 2) (x := P - s) (y := 0) (by positivity)
    rw [h1]
    rw [sub_zero] at h2
    have h3 : |P - s| ≤ |P| + |s| := abs_sub P s
    linarith

/-- The trial state is continuously differentiable in position and momentum. -/
theorem contDiff_trialState {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ} (hε : ε = energyNR ∨ ε = energyRel) (hb : 0 < b) (a : ℝ) (ϱ : ℝ → ℝ) (c P : ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ContDiff ℝ 1 fun y : X × Mom d => trialState volume ε b a ϱ χ c (P, y) := by
  have hE := trial_energyLaw (d := d) hε hb
  have h1 : ContDiff ℝ 1 fun y : X × Mom d => χ y.1 := hχ.comp contDiff_fst
  have h2 : ContDiff ℝ 1 fun y : X × Mom d => P - a * χ y.1 := contDiff_const.sub (contDiff_const.mul h1)
  have h3 : ContDiff ℝ 1 fun y : X × Mom d => ε y.2 (P - a * χ y.1) := (contDiff_energy hε).comp (contDiff_snd.prodMk h2)
  have h4 : ContDiff ℝ 1 fun y : X × Mom d => partitionFn volume ε b (P - a * χ y.1) := (contDiff_partitionFn hε hE hb).comp h2
  have h5 : ContDiff ℝ 1 fun y : X × Mom d => trialWeight ϱ χ c P y.1 := contDiff_const.add (contDiff_const.mul (h1.sub contDiff_const))
  exact h5.mul ((contDiff_const.mul h3).exp.div h4 fun y => (hE.partitionFn_pos _).ne')

/-- A coordinate `y` along the long side of a box, in units of its length: it is distributed like a number between zero and one. -/
structure BoxCoordinate {X : Type*} [MeasurableSpace X] (m : Measure X) (y : X → ℝ) : Prop where
  measurable : Measurable y
  mem : ∀ᵐ x ∂m, y x ∈ Ioc (0 : ℝ) 1
  middle : ∀ s : ℝ, 0 ≤ s → s < 1 → m.real {x | |y x - 1 / 2| ≤ s / 2} = s

theorem boxCoordinate_1 {L : ℝ} (hL : 0 < L) : BoxCoordinate (boxMeasure L) fun x => x / L where
  measurable := measurable_id.div_const L
  mem := ae_box_mem hL
  middle _ h0 h1 := boxMeasure_middle hL h0 h1

theorem boxCoordinate_2 {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) : BoxCoordinate (rectMeasure L₁ L₂) fun x => x.1 / L₁ := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have hp : MeasurePreserving Prod.fst (rectMeasure L₁ L₂) (boxMeasure L₁) := measurePreserving_fst
  refine ⟨measurable_fst.div_const L₁, hp.quasiMeasurePreserving.ae (ae_box_mem h₁), fun s h0 h1 => ?_⟩
  exact (hp.measureReal_preimage (measurableSet_middle L₁ s).nullMeasurableSet).trans (boxMeasure_middle h₁ h0 h1)

theorem boxCoordinate_2_snd {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) : BoxCoordinate (rectMeasure L₁ L₂) fun x => x.2 / L₂ := by
  have := boxMeasure_isProbability h₁
  have := boxMeasure_isProbability h₂
  have hp : MeasurePreserving Prod.snd (rectMeasure L₁ L₂) (boxMeasure L₂) := measurePreserving_snd
  refine ⟨measurable_snd.div_const L₂, hp.quasiMeasurePreserving.ae (ae_box_mem h₂), fun s h0 h1 => ?_⟩
  exact (hp.measureReal_preimage (measurableSet_middle L₂ s).nullMeasurableSet).trans (boxMeasure_middle h₂ h0 h1)

/-- The bump function in a box is admissible for the general computation. -/
theorem trialBump_of {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {y : X → ℝ} (hy : BoxCoordinate m y) {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1) {θ K : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hK : 0 ≤ K) (hKθ : K * θ ≤ 1)
    (hone : ∀ y ∈ Ioc (0 : ℝ) 1, |y - 1 / 2| ≤ (1 - θ) * θ / 2 → h y = 1) (hzero : ∀ y ∈ Ioc (0 : ℝ) 1, ¬ |y - 1 / 2| ≤ θ / 2 → h y = 0) :
    TrialBump m (fun x => h (y x)) {x | |y x - 1 / 2| ≤ θ / 2} {x | |y x - 1 / 2| ≤ (1 - θ) * θ / 2} K (∫ x, h (y x) ∂m) := by
  have hms : ∀ s : ℝ, MeasurableSet {x | |y x - 1 / 2| ≤ s} := fun s => measurableSet_le ((hy.measurable.sub_const _).abs) measurable_const
  have hb : TrialBump m (fun x => h (y x)) {x | |y x - 1 / 2| ≤ θ / 2} {x | |y x - 1 / 2| ≤ (1 - θ) * θ / 2} 0 (∫ x, h (y x) ∂m) :=
    { measurable := hm.comp hy.measurable
      nonneg := fun x => h0 _
      le_one := fun x => h1 _
      meas₀ := hms _
      meas₁ := hms _
      subset := fun x hx => le_trans (mem_setOf_eq ▸ hx) (by nlinarith)
      eq_one := hy.mem.mono fun x hx => hone _ hx
      eq_zero := hy.mem.mono fun x hx => hzero _ hx
      mean := rfl
      small := by simp }
  have hc := hb.mean_le.trans_eq (hy.middle θ hθ0.le hθ1)
  exact { hb with small := (mul_le_mul_of_nonneg_left hc hK).trans hKθ }

/-! ### The trial state for all boxes at once -/

/-- One bump `h` and one profile `ϱ` give, in every box with a coordinate `y`, a neutral state whose budget is at most its field energy minus a fixed number. -/
theorem exists_trial {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ (h ϱ : ℝ → ℝ) (D κ : ℝ), 0 < κ ∧ ContDiff ℝ 2 h ∧ Function.Periodic h 1 ∧ (∀ y, |deriv h y| ≤ D) ∧
      ∀ (X : Type) [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] (y : X → ℝ), BoxCoordinate m y → ∃ c : ℝ,
        IsBoxState volume ε g m (fun x => a * h (y x)) (trialState volume ε b a ϱ (fun x => h (y x)) c) ∧
        (∀ x, Integrable (fun q : ℝ × Mom d => trialState volume ε b a ϱ (fun x => h (y x)) c (q.1, x, q.2)) (g.prod volume) ∧
          ∫ q : ℝ × Mom d, trialState volume ε b a ϱ (fun x => h (y x)) c (q.1, x, q.2) ∂g.prod volume = 1) ∧
        ∀ Em : ℝ, b * boxBudget volume ε b g m Em (fun x => a * h (y x)) (trialState volume ε b a ϱ (fun x => h (y x)) c) ≤ b * Em - κ := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  have hE := trial_energyLaw (d := d) hε' hb
  have hE2 := trial_energyLaw (d := d) hε' (half_pos hb)
  obtain ⟨ψ, hψ⟩ := exists_energyGrowth hε a
  obtain ⟨ϱ, K, gain, hϱ⟩ := exists_trialProfile hE hb ha
  have hK := hϱ.K_nonneg
  have hgain := hϱ.gain_pos
  have hC := (trialConst_bounds hb hψ hϱ).1
  set C := trialConst b K g ψ with hCdef
  have hden : 0 < 4 * gain + 6 * C := by positivity
  set θ := min (gain / (4 * gain + 6 * C)) (1 / (K + 2)) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθK : θ * (K + 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hθg : θ * (4 * gain + 6 * C) ≤ gain := (le_div_iff₀ hden).1 (min_le_left _ _)
  have hθ1 : θ < 1 := by nlinarith
  obtain ⟨h, hh, hper, h0, h1, ⟨D, hD⟩, hone, hzero⟩ := exists_bump hθ0 hθ1
  refine ⟨h, ϱ, D, θ * gain / 2, by positivity, hh, hper, hD, fun X _ m _ y hy => ⟨∫ x, h (y x) ∂m, ?_⟩⟩
  have hχ := trialBump_of hy hh.continuous.measurable h0 h1 hθ0 hθ1 hK (by nlinarith) hone hzero
  refine ⟨trialState_isBoxState hE hE2 hb hψ hϱ hχ, fun x => trialState_density hE hϱ hχ x, fun Em => ?_⟩
  exact trial_budget_le hE hE2 hb hψ hϱ hχ hθ0 hθ1 (by linarith) (hy.middle θ hθ0.le hθ1)
    (hy.middle _ (mul_nonneg (by linarith) hθ0.le) (by nlinarith)) Em

/-! ### The field energy of a long wave -/

theorem exists_long {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 < κ) : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → E / L ^ 2 < κ := by
  refine ⟨E / κ + 1, by positivity, fun L hL => ?_⟩
  have h1 : 1 ≤ L := le_trans (by have : 0 ≤ E / κ := by positivity
                                  linarith) hL
  have h2 : E < κ * L := by
    have : E / κ < L := by linarith
    rwa [div_lt_iff₀' hκ] at this
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem deriv_wave {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a L x : ℝ) : deriv (fun r => a * h (r / L)) x = a * (deriv h (x / L) * (1 / L)) := by
  have h1 : HasDerivAt h (deriv h (x / L)) (x / L) := (hh.differentiable two_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => r / L) (1 / L) x := (hasDerivAt_id x).div_const L
  exact ((h1.comp x h2).const_mul a).deriv

theorem sq_deriv_wave_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ y, |deriv h y| ≤ D) (a L x : ℝ) :
    deriv (fun r => a * h (r / L)) x ^ 2 ≤ a ^ 2 * D ^ 2 / L ^ 2 := by
  have h1 : deriv h (x / L) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2
  rw [deriv_wave hh]
  calc (a * (deriv h (x / L) * (1 / L))) ^ 2 = a ^ 2 * deriv h (x / L) ^ 2 / L ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem integral_le_of_bounds {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {f : X → ℝ} {C : ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ C) :
    ∫ x, f x ∂m ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := C) (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

theorem magneticEnergy1_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ y, |deriv h y| ≤ D) (a lam : ℝ) {L : ℝ} (hL : 0 < L) :
    magneticEnergy1 L lam (fun x => a * h (x / L)) ≤ lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L ^ 2) := by
  have := boxMeasure_isProbability hL
  unfold magneticEnergy1
  rw [← integral_boxMeasure hL]
  exact mul_le_mul_of_nonneg_left (integral_le_of_bounds (fun x => sq_nonneg _) (sq_deriv_wave_le hh hD a L)) (by positivity)

theorem magneticEnergy2_le {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ y, |deriv h y| ≤ D) (a lam : ℝ) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    magneticEnergy2 L₁ L₂ lam (fun x => a * h (x.1 / L₁)) ≤ lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L₁ ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  unfold magneticEnergy2
  refine mul_le_mul_of_nonneg_left (integral_le_of_bounds (fun x => by positivity) fun x => ?_) (by positivity)
  simpa using sq_deriv_wave_le hh hD a L₁ x.1

theorem magneticEnergy2_le_snd {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {D : ℝ} (hD : ∀ y, |deriv h y| ≤ D) (a lam : ℝ) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    magneticEnergy2 L₁ L₂ lam (fun x => a * h (x.2 / L₂)) ≤ lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L₂ ^ 2) := by
  have := rectMeasure_isProbability h₁ h₂
  unfold magneticEnergy2
  refine mul_le_mul_of_nonneg_left (integral_le_of_bounds (fun x => by positivity) fun x => ?_) (by positivity)
  simpa using sq_deriv_wave_le hh hD a L₂ x.2

/-- The two ways to write the budget agree for a state in one dimension. -/
theorem budget_eq_boxBudget {d : ℕ} {ε : Mom d → ℝ → ℝ} {b : ℝ} {g : Measure ℝ} [IsProbabilityMeasure g] {L : ℝ} (hL : 0 < L) {A : ℝ → ℝ} {ρ : ℝ × ℝ × Mom d → ℝ}
    (hs : IsBoxState volume ε g (boxMeasure L) A ρ) (hZ : Integrable (fun P => Real.log (partitionFn (volume : Measure (Mom d)) ε b P)) g) (Em : ℝ) :
    budget volume ε b g L Em A ρ = boxBudget volume ε b g (boxMeasure L) Em A ρ := by
  have := boxMeasure_isProbability hL
  have h1 : kineticEnergy volume ε g L A ρ = ∫ P, kineticAt volume ε (boxMeasure L) A ρ P ∂g := integral_prod _ hs.finite_energy
  have h2 : entropyIntegral volume g L ρ = ∫ P, entropyAt volume (boxMeasure L) ρ P ∂g := integral_prod _ hs.finite_entropy
  rw [budget, boxBudget, integral_add hs.integrable_entropyAt hZ, h1, h2]

/-! ### Theorem 6(b) -/

/-- **Theorem 6(b), one dimension.** -/
theorem every_wavelength_sharp_1 {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ (A : ℝ → ℝ) (ρ : ℝ × ℝ × Mom (n + 1) → ℝ),
      IsNeutralState1 ε g L A ρ ∧ budget volume ε b g L (magneticEnergy1 L lam A) A ρ < 0 := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨h, ϱ, D, κ, hκ, hh, hper, hD, htrial⟩ := exists_trial hb hε ha
  obtain ⟨L₀, hL₀, hlong⟩ := exists_long (E := b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2))) (by positivity) hκ
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hLpos := hL₀.trans_le hL
  have := boxMeasure_isProbability hLpos
  obtain ⟨c, hs, hdens, hbud⟩ := htrial ℝ (boxMeasure L) (fun x => x / L) (boxCoordinate_1 hLpos)
  have hχ : ContDiff ℝ 2 fun x : ℝ => h (x / L) := hh.comp (contDiff_id.div_const L)
  have hχper : ∀ x : ℝ, h ((x + L) / L) = h (x / L) := fun x => by rw [add_div, div_self hLpos.ne', hper]
  obtain ⟨ψ, hψ⟩ := exists_energyGrowth hε a
  refine ⟨fun x => a * h (x / L), trialState volume ε b a ϱ (fun x => h (x / L)) c, ?_, ?_⟩
  · exact
      { smooth_A := contDiff_const.mul hχ
        periodic_A := fun x => by simp only [hχper]
        state := ⟨hs.measurable, hs.nonneg, hs.mass, hs.finite_energy, hs.finite_entropy⟩
        smooth_ρ := Eventually.of_forall fun P => contDiff_trialState hε' hb a ϱ c P (hχ.of_le one_le_two)
        periodic_ρ := Eventually.of_forall fun P x w => by simp only [trialState, trialWeight, hχper]
        charge_finite := fun x => by simpa [MomentFinite] using (hdens x).1
        neutral := fun x => by simpa [moment] using (hdens x).2 }
  · rw [budget_eq_boxBudget hLpos hs (integrable_log_partitionFn (trial_energyLaw hε' hb) hb hψ)]
    have h1 := hbud (magneticEnergy1 L lam fun x => a * h (x / L))
    have h2 := mul_le_mul_of_nonneg_left (magneticEnergy1_le hh hD a lam hLpos) hb.le
    have h3 := hlong L hL
    have h4 : b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L ^ 2)) = b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2)) / L ^ 2 := by ring
    exact neg_of_mul_neg_right (by linarith) hb.le

/-- Theorem 6(b) in two dimensions, with the first side as the long one. -/
theorem every_wavelength_sharp_2_fst {ε : Mom 2 → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, L₀ ≤ L₁ → 0 < L₂ → ∃ (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ),
      IsNeutralState2 ε g L₁ L₂ A ρ ∧ boxBudget volume ε b g (rectMeasure L₁ L₂) (magneticEnergy2 L₁ L₂ lam A) A ρ < 0 := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨h, ϱ, D, κ, hκ, hh, hper, hD, htrial⟩ := exists_trial hb hε ha
  obtain ⟨L₀, hL₀, hlong⟩ := exists_long (E := b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2))) (by positivity) hκ
  refine ⟨L₀, hL₀, fun L₁ L₂ hL h₂ => ?_⟩
  have h₁ := hL₀.trans_le hL
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨c, hs, hdens, hbud⟩ := htrial (ℝ × ℝ) (rectMeasure L₁ L₂) (fun x => x.1 / L₁) (boxCoordinate_2 h₁ h₂)
  have hχ : ContDiff ℝ 2 fun x : ℝ × ℝ => h (x.1 / L₁) := hh.comp (contDiff_fst.div_const L₁)
  have hχper : ∀ x : ℝ, h ((x + L₁) / L₁) = h (x / L₁) := fun x => by rw [add_div, div_self h₁.ne', hper]
  refine ⟨fun x => a * h (x.1 / L₁), trialState volume ε b a ϱ (fun x => h (x.1 / L₁)) c, ?_, ?_⟩
  · exact
      { smooth_A := contDiff_const.mul hχ
        periodic_A := ⟨fun x₁ x₂ => by simp only [hχper], fun x₁ x₂ => rfl⟩
        state := hs
        smooth_ρ := Eventually.of_forall fun P => contDiff_trialState hε' hb a ϱ c P (hχ.of_le one_le_two)
        periodic_ρ := Eventually.of_forall fun P w => ⟨fun x₁ x₂ => by simp only [trialState, trialWeight, hχper], fun x₁ x₂ => rfl⟩
        charge_finite := fun x => by simpa [MomentFinite] using (hdens x).1
        neutral := fun x => by simpa [moment] using (hdens x).2 }
  · have h1 := hbud (magneticEnergy2 L₁ L₂ lam fun x => a * h (x.1 / L₁))
    have h2 := mul_le_mul_of_nonneg_left (magneticEnergy2_le hh hD a lam h₁ h₂) hb.le
    have h3 := hlong L₁ hL
    have h4 : b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L₁ ^ 2)) = b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2)) / L₁ ^ 2 := by ring
    exact neg_of_mul_neg_right (by linarith) hb.le

/-- The same with the second side as the long one. -/
theorem every_wavelength_sharp_2_snd {ε : Mom 2 → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, L₀ ≤ L₂ → 0 < L₁ → ∃ (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ),
      IsNeutralState2 ε g L₁ L₂ A ρ ∧ boxBudget volume ε b g (rectMeasure L₁ L₂) (magneticEnergy2 L₁ L₂ lam A) A ρ < 0 := by
  have hε' : ε = energyNR ∨ ε = energyRel := hε.imp And.left And.left
  obtain ⟨h, ϱ, D, κ, hκ, hh, hper, hD, htrial⟩ := exists_trial hb hε ha
  obtain ⟨L₀, hL₀, hlong⟩ := exists_long (E := b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2))) (by positivity) hκ
  refine ⟨L₀, hL₀, fun L₁ L₂ hL h₁ => ?_⟩
  have h₂ := hL₀.trans_le hL
  have := rectMeasure_isProbability h₁ h₂
  obtain ⟨c, hs, hdens, hbud⟩ := htrial (ℝ × ℝ) (rectMeasure L₁ L₂) (fun x => x.2 / L₂) (boxCoordinate_2_snd h₁ h₂)
  have hχ : ContDiff ℝ 2 fun x : ℝ × ℝ => h (x.2 / L₂) := hh.comp (contDiff_snd.div_const L₂)
  have hχper : ∀ x : ℝ, h ((x + L₂) / L₂) = h (x / L₂) := fun x => by rw [add_div, div_self h₂.ne', hper]
  refine ⟨fun x => a * h (x.2 / L₂), trialState volume ε b a ϱ (fun x => h (x.2 / L₂)) c, ?_, ?_⟩
  · exact
      { smooth_A := contDiff_const.mul hχ
        periodic_A := ⟨fun x₁ x₂ => rfl, fun x₁ x₂ => by simp only [hχper]⟩
        state := hs
        smooth_ρ := Eventually.of_forall fun P => contDiff_trialState hε' hb a ϱ c P (hχ.of_le one_le_two)
        periodic_ρ := Eventually.of_forall fun P w => ⟨fun x₁ x₂ => rfl, fun x₁ x₂ => by simp only [trialState, trialWeight, hχper]⟩
        charge_finite := fun x => by simpa [MomentFinite] using (hdens x).1
        neutral := fun x => by simpa [moment] using (hdens x).2 }
  · have h1 := hbud (magneticEnergy2 L₁ L₂ lam fun x => a * h (x.2 / L₂))
    have h2 := mul_le_mul_of_nonneg_left (magneticEnergy2_le_snd hh hD a lam h₁ h₂) hb.le
    have h3 := hlong L₂ hL
    have h4 : b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2 / L₂ ^ 2)) = b * (lam ^ 2 / 2 * (a ^ 2 * D ^ 2)) / L₂ ^ 2 := by ring
    exact neg_of_mul_neg_right (by linarith) hb.le

/-- **Theorem 6(b), two dimensions.** Either side may be the long one. -/
theorem every_wavelength_sharp_2 {ε : Mom 2 → ℝ → ℝ} {b lam : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hε : ε = energyNR ∧ Integrable (fun P => P ^ 2) g ∨ ε = energyRel ∧ Integrable (fun P => |P|) g) {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn volume ε b (P - a) / partitionFn volume ε b P) ∂g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, 0 < L₁ → 0 < L₂ → L₀ ≤ max L₁ L₂ → ∃ (A : ℝ × ℝ → ℝ) (ρ : ℝ × (ℝ × ℝ) × Mom 2 → ℝ),
      IsNeutralState2 ε g L₁ L₂ A ρ ∧ boxBudget volume ε b g (rectMeasure L₁ L₂) (magneticEnergy2 L₁ L₂ lam A) A ρ < 0 := by
  obtain ⟨M₁, hM₁, H₁⟩ := every_wavelength_sharp_2_fst (lam := lam) hb hε ha
  obtain ⟨M₂, -, H₂⟩ := every_wavelength_sharp_2_snd (lam := lam) hb hε ha
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁, fun L₁ L₂ h₁ h₂ hL => ?_⟩
  rcases le_total L₂ L₁ with h | h
  · rw [max_eq_left h] at hL
    exact H₁ L₁ L₂ ((le_max_left _ _).trans hL) h₂
  · rw [max_eq_right h] at hL
    exact H₂ L₁ L₂ ((le_max_right _ _).trans hL) h₁

end WeibelThreshold
