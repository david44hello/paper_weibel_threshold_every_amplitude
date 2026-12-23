-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
TrialGibbs.lean - the normalized equilibrium at a given canonical momentum, its mean energy, and the density profile of the trial state
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.SquareNonrel

@[expose] public section

open MeasureTheory Filter Set
open scoped Real

namespace WeibelThreshold

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {ε : W → ℝ → ℝ} {b : ℝ}

/-! ### Integrals over the momentum `w` at fixed base point -/

section Fibre

variable {Q : Type*} [MeasurableSpace Q] {κ : Measure Q} [SFinite κ] [SFinite μ]

/-- A nonnegative function on a product is integrable if its fibre integrals are bounded by an integrable function. -/
theorem integrable_of_fibre {F : Q × W → ℝ} (hm : Measurable F) (h0 : ∀ z, 0 ≤ F z) (hi : ∀ q, Integrable (fun w => F (q, w)) μ)
    {Ψ : Q → ℝ} (hΨ : Integrable Ψ κ) (hle : ∀ q, ∫ w, F (q, w) ∂μ ≤ Ψ q) : Integrable F (κ.prod μ) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hi, ?_⟩
  simp_rw [Real.norm_of_nonneg (h0 _)]
  refine hΨ.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun w => h0 _)]
  exact hle q

/-- A function of the base point can be integrated against a density that is normalized on every fibre. -/
theorem integrable_mul_fibre {G : Q × W → ℝ} (hG : Measurable G) (h0 : ∀ z, 0 ≤ G z) (h1 : ∀ q, ∫ w, G (q, w) ∂μ = 1)
    (hi : ∀ q, Integrable (fun w => G (q, w)) μ) {φ : Q → ℝ} (hφ : Integrable φ κ) : Integrable (fun z : Q × W => φ z.1 * G z) (κ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : Q × W => φ z.1 * G z) (κ.prod μ) := hφ.1.comp_fst.mul hG.aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun q => (hi q).const_mul (φ q), ?_⟩
  simp_rw [norm_mul, Real.norm_of_nonneg (h0 _), integral_const_mul, h1, mul_one]
  exact hφ.norm

theorem integral_mul_fibre {G : Q × W → ℝ} (hG : Measurable G) (h0 : ∀ z, 0 ≤ G z) (h1 : ∀ q, ∫ w, G (q, w) ∂μ = 1)
    (hi : ∀ q, Integrable (fun w => G (q, w)) μ) {φ : Q → ℝ} (hφ : Integrable φ κ) :
    ∫ z : Q × W, φ z.1 * G z ∂κ.prod μ = ∫ q, φ q ∂κ := by
  rw [integral_prod _ (integrable_mul_fibre hG h0 h1 hi hφ)]
  simp_rw [integral_const_mul, h1, mul_one]

end Fibre

/-! ### The normalized equilibrium -/

/-- The equilibrium `exp (-b ε(w,p)) / Z(p)` at kinetic momentum `p` along the ignorable direction. -/
noncomputable def gibbsAt (μ : Measure W) (ε : W → ℝ → ℝ) (b p : ℝ) (w : W) : ℝ := Real.exp (-b * ε w p) / partitionFn μ ε b p

section Gibbs

variable (hE : EnergyLaw μ ε b)
include hE

theorem gibbsAt_pos [NeZero μ] (p : ℝ) (w : W) : 0 < gibbsAt μ ε b p w := div_pos (Real.exp_pos _) (hE.partitionFn_pos p)

theorem integrable_gibbsAt (p : ℝ) : Integrable (gibbsAt μ ε b p) μ := (hE.integrable_exp p).div_const _

theorem integral_gibbsAt [NeZero μ] (p : ℝ) : ∫ w, gibbsAt μ ε b p w ∂μ = 1 := by
  unfold gibbsAt
  rw [integral_div]
  exact div_self (hE.partitionFn_pos p).ne'

theorem measurable_gibbsAt [SFinite μ] {Q : Type*} [MeasurableSpace Q] {p : Q → ℝ} (hp : Measurable p) :
    Measurable fun z : Q × W => gibbsAt μ ε b (p z.1) z.2 := by
  have h1 : Measurable fun z : Q × W => ε z.2 (p z.1) := hE.measurable.comp (measurable_snd.prodMk (hp.comp measurable_fst))
  exact ((h1.const_mul (-b)).exp).div (hE.measurable_partitionFn.comp (hp.comp measurable_fst))

theorem integrable_energy_gibbsAt (hb : 0 < b) (hE2 : EnergyLaw μ ε (b / 2)) (p : ℝ) : Integrable (fun w => ε w p * gibbsAt μ ε b p w) μ := by
  have hm : Measurable fun w => ε w p := hE.measurable.comp (measurable_id.prodMk measurable_const)
  have h : Integrable (fun w => ε w p * Real.exp (-b * ε w p)) μ := by
    refine ((hE2.integrable_exp p).const_mul (2 / b)).mono' (hm.mul (hm.const_mul (-b)).exp).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    have h0 := hE.nonneg w p
    rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
    have h1 : b / 2 * ε w p ≤ Real.exp (b / 2 * ε w p) := by linarith [Real.add_one_le_exp (b / 2 * ε w p)]
    have h2 : Real.exp (-(b / 2) * ε w p) = Real.exp (b / 2 * ε w p) * Real.exp (-b * ε w p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc ε w p * Real.exp (-b * ε w p) = 2 / b * (b / 2 * ε w p * Real.exp (-b * ε w p)) := by field_simp
      _ ≤ 2 / b * (Real.exp (b / 2 * ε w p) * Real.exp (-b * ε w p)) := by gcongr
      _ = _ := by rw [h2]
  refine (h.div_const (partitionFn μ ε b p)).congr (Eventually.of_forall fun w => ?_)
  simp only [gibbsAt]
  ring

/-- The mean energy at `p` is at most `(2/b) [ln Z_{b/2}(p) - ln Z_b(p)]`. -/
theorem mean_energy_le [NeZero μ] (hb : 0 < b) (hE2 : EnergyLaw μ ε (b / 2)) (p : ℝ) :
    ∫ w, ε w p * gibbsAt μ ε b p w ∂μ ≤ 2 / b * (Real.log (partitionFn μ ε (b / 2) p) - Real.log (partitionFn μ ε b p)) := by
  have hZ := hE.partitionFn_pos p
  have hei := integrable_energy_gibbsAt hE hb hE2 p
  have hgi := integrable_gibbsAt hE p
  have hlog : ∀ w, gibbsAt μ ε b p w * Real.log (gibbsAt μ ε b p w)
      = -b * (ε w p * gibbsAt μ ε b p w) - Real.log (partitionFn μ ε b p) * gibbsAt μ ε b p w := fun w => by
    have h : Real.log (gibbsAt μ ε b p w) = -b * ε w p - Real.log (partitionFn μ ε b p) := by
      rw [gibbsAt, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rw [h]
    ring
  have hsi : Integrable (fun w => gibbsAt μ ε b p w * Real.log (gibbsAt μ ε b p w)) μ := by
    simp_rw [hlog]
    exact (hei.const_mul _).sub (hgi.const_mul _)
  have h := fiber_free_energy (r := gibbsAt μ ε b p) (E := fun w => ε w p) (β := b / 2) (fun w => (gibbsAt_pos hE p w).le) (integral_gibbsAt hE p)
    hei hsi (hE2.integrable_exp p) rfl (hE2.partitionFn_pos p)
  simp_rw [hlog] at h
  rw [integral_sub (hei.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul, integral_gibbsAt hE p] at h
  change 0 ≤ _ + b / 2 * ∫ w, ε w p * gibbsAt μ ε b p w ∂μ + Real.log (partitionFn μ ε (b / 2) p) at h
  set U := ∫ w, ε w p * gibbsAt μ ε b p w ∂μ
  have h2 : b / 2 * U ≤ Real.log (partitionFn μ ε (b / 2) p) - Real.log (partitionFn μ ε b p) := by linarith
  calc U = 2 / b * (b / 2 * U) := by field_simp
    _ ≤ _ := by gcongr

end Gibbs

/-! ### Growth of the energy in the canonical momentum -/

/-- The energy at canonical momentum `P` grows at most like `ψ(P)`, for all potentials up to `|a|`, and `ψ` is integrable with respect to `g`. -/
structure EnergyGrowth (ε : W → ℝ → ℝ) (g : Measure ℝ) (a : ℝ) (ψ : ℝ → ℝ) : Prop where
  integrable : Integrable ψ g
  nonneg : ∀ P, 0 ≤ ψ P
  bound : ∀ s, |s| ≤ |a| → ∀ w P, |ε w (P - s) - ε w 0| ≤ ψ P

section Growth

variable {g : Measure ℝ} {a : ℝ} {ψ : ℝ → ℝ} [NeZero μ]

theorem EnergyGrowth.log_le (hψ : EnergyGrowth ε g a ψ) (hE : EnergyLaw μ ε b) (hb : 0 < b) {s : ℝ} (hs : |s| ≤ |a|) (P : ℝ) :
    |Real.log (partitionFn μ ε b (P - s)) - Real.log (partitionFn μ ε b 0)| ≤ b * ψ P :=
  hE.abs_log_partitionFn_sub_le hb fun w => hψ.bound s hs w P

theorem EnergyGrowth.log_zero_le (hψ : EnergyGrowth ε g a ψ) (hE : EnergyLaw μ ε b) (hb : 0 < b) (P : ℝ) :
    |Real.log (partitionFn μ ε b P) - Real.log (partitionFn μ ε b 0)| ≤ b * ψ P := by
  simpa using hψ.log_le hE hb (s := 0) (by simp) P

theorem EnergyGrowth.log_ratio_le (hψ : EnergyGrowth ε g a ψ) (hE : EnergyLaw μ ε b) (hb : 0 < b) {s : ℝ} (hs : |s| ≤ |a|) (P : ℝ) :
    |Real.log (partitionFn μ ε b (P - s)) - Real.log (partitionFn μ ε b P)| ≤ 2 * b * ψ P := by
  have h1 := hψ.log_le hE hb hs P
  have h2 := hψ.log_zero_le hE hb P
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem EnergyGrowth.mean_energy_le (hψ : EnergyGrowth ε g a ψ) (hE : EnergyLaw μ ε b) (hE2 : EnergyLaw μ ε (b / 2)) (hb : 0 < b) {s : ℝ}
    (hs : |s| ≤ |a|) (P : ℝ) :
    ∫ w, ε w (P - s) * gibbsAt μ ε b (P - s) w ∂μ
      ≤ 2 / b * |Real.log (partitionFn μ ε (b / 2) 0) - Real.log (partitionFn μ ε b 0)| + 3 * ψ P := by
  have h1 := (abs_le.1 (hψ.log_le hE hb hs P)).1
  have h2 := (abs_le.1 (hψ.log_le hE2 (half_pos hb) hs P)).2
  have h3 := le_abs_self (Real.log (partitionFn μ ε (b / 2) 0) - Real.log (partitionFn μ ε b 0))
  refine (WeibelThreshold.mean_energy_le hE hb hE2 (P - s)).trans ?_
  calc _ ≤ 2 / b * (|Real.log (partitionFn μ ε (b / 2) 0) - Real.log (partitionFn μ ε b 0)| + 3 / 2 * b * ψ P) := by
        gcongr
        linarith
    _ = _ := by field_simp

end Growth

/-! ### The profile in `P` -/

/-- The profile `ϱ` of the trial state: proportional to `Z(P-a)/Z(P)` for bounded `P` and zero otherwise, with mean one. The number `gain > 0` is the logarithm of its
normalization. -/
structure TrialProfile (μ : Measure W) (ε : W → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (a : ℝ) (ϱ : ℝ → ℝ) (K gain : ℝ) : Prop where
  measurable : Measurable ϱ
  nonneg : ∀ P, 0 ≤ ϱ P
  le : ∀ P, ϱ P ≤ K
  mean_one : ∫ P, ϱ P ∂g = 1
  log_eq : ∀ P, ϱ P * Real.log (ϱ P) = ϱ P * (Real.log (partitionFn μ ε b (P - a)) - Real.log (partitionFn μ ε b P) - gain)
  gain_pos : 0 < gain

theorem partition_ratio_le [NeZero μ] (hE : EnergyLaw μ ε b) (hb : 0 < b) (a : ℝ) {r P : ℝ} (hP : |P| ≤ r) :
    partitionFn μ ε b (P - a) / partitionFn μ ε b P ≤ Real.exp (b * (|a| * (r + |a| + 1))) := by
  rw [div_le_iff₀ (hE.partitionFn_pos P)]
  refine hE.partitionFn_le hb fun w => (hE.shift w P a).trans ?_
  gcongr

/-- If the mean of `Z(P-a)/Z(P)` is larger than one, there is such a profile. -/
theorem exists_trialProfile [SFinite μ] [NeZero μ] (hE : EnergyLaw μ ε b) (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g] {a : ℝ}
    (ha : 1 < ∫⁻ P, ENNReal.ofReal (partitionFn μ ε b (P - a) / partitionFn μ ε b P) ∂g) :
    ∃ (ϱ : ℝ → ℝ) (K gain : ℝ), TrialProfile μ ε b g a ϱ K gain := by
  have hZ := hE.partitionFn_pos
  have hZm := hE.measurable_partitionFn
  set R : ℝ → ℝ := fun P => partitionFn μ ε b (P - a) / partitionFn μ ε b P with hR
  have hR0 : ∀ P, 0 < R P := fun P => div_pos (hZ _) (hZ _)
  have hRm : Measurable R := (hZm.comp (measurable_id.sub_const a)).div hZm
  have hun : (⋃ j : ℕ, Metric.closedBall (0 : ℝ) j) = univ := Metric.iUnion_closedBall_nat 0
  rw [← setLIntegral_univ, ← hun, setLIntegral_iUnion_of_directed _
    (directed_of_isDirected_le fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij)), lt_iSup_iff] at ha
  obtain ⟨j, hj⟩ := ha
  set S := Metric.closedBall (0 : ℝ) (j : ℝ) with hS
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hmem : ∀ P ∈ S, |P| ≤ j := fun P hP => by simpa [hS] using hP
  set K := Real.exp (b * (|a| * (j + |a| + 1))) with hK
  have hRK : ∀ P ∈ S, R P ≤ K := fun P hP => partition_ratio_le hE hb a (hmem P hP)
  have hRi : IntegrableOn R S g := by
    refine Integrable.of_bound (C := K) hRm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with P hP
    rw [Real.norm_of_nonneg (hR0 P).le]
    exact hRK P hP
  set N := ∫ P in S, R P ∂g with hN
  have hN1 : 1 < N := by
    rw [← ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall fun P => (hR0 P).le)] at hj
    rw [← ENNReal.ofReal_one] at hj
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 hj
  have hN0 : 0 < N := one_pos.trans hN1
  refine ⟨S.indicator fun P => R P / N, K, Real.log N, ⟨(hRm.div_const N).indicator hSm, fun P => ?_, fun P => ?_, ?_, fun P => ?_, Real.log_pos hN1⟩⟩
  · exact indicator_nonneg (fun P _ => (div_pos (hR0 P) hN0).le) P
  · by_cases hP : P ∈ S
    · rw [indicator_of_mem hP]
      calc R P / N ≤ R P := div_le_self (hR0 P).le hN1.le
        _ ≤ K := hRK P hP
    · rw [indicator_of_notMem hP]
      exact (Real.exp_pos _).le
  · rw [integral_indicator hSm, integral_div, ← hN, div_self hN0.ne']
  · by_cases hP : P ∈ S
    · rw [indicator_of_mem hP, Real.log_div (hR0 P).ne' hN0.ne', hR]
      simp only
      rw [Real.log_div (hZ _).ne' (hZ _).ne']
    · rw [indicator_of_notMem hP]
      simp

end WeibelThreshold
