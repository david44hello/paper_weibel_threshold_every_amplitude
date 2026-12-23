-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinearSystem.lean - the linearized equations for the amplitudes of A = a cos kx and E_x = e sin kx: solution for all times, conserved form
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearVolterra
public import WeibelThreshold.Linear

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace WeibelThreshold.OptLinear

/-! ### Amplitudes of the perturbed density

The density perturbation is `Y = C cos kx + D sin kx`. The arguments `x, y` are the velocities along the box and along the ignorable direction. -/

/-- The amplitude `C` of `cos kx`. -/
noncomputable def ampCos (b k : ℝ) (ad e : ℝ → ℝ) (s x y : ℝ) : ℝ := b * x * pastSin e s (k * x) - b * y * pastCos ad s (k * x)

/-- The amplitude `D` of `sin kx`. -/
noncomputable def ampSin (b k : ℝ) (ad e : ℝ → ℝ) (s x y : ℝ) : ℝ := -(b * x * pastCos e s (k * x)) - b * y * pastSin ad s (k * x)

section Amp

variable {b k : ℝ} {ad e ad' e' : ℝ → ℝ}

theorem hasDerivAt_ampCos (had : Continuous ad) (he : Continuous e) (s x y : ℝ) :
    HasDerivAt (fun s => ampCos b k ad e s x y) (-(k * x * ampSin b k ad e s x y) - b * y * ad s) s := by
  refine (((hasDerivAt_pastSin he s (k * x)).const_mul (b * x)).sub ((hasDerivAt_pastCos had s (k * x)).const_mul (b * y))).congr_deriv ?_
  unfold ampSin
  ring

theorem hasDerivAt_ampSin (had : Continuous ad) (he : Continuous e) (s x y : ℝ) :
    HasDerivAt (fun s => ampSin b k ad e s x y) (k * x * ampCos b k ad e s x y - b * x * e s) s := by
  refine (((hasDerivAt_pastCos he s (k * x)).const_mul (b * x)).neg.sub ((hasDerivAt_pastSin had s (k * x)).const_mul (b * y))).congr_deriv ?_
  unfold ampCos
  ring

theorem ampCos_zero (x y : ℝ) : ampCos b k ad e 0 x y = 0 := by simp [ampCos, pastCos_zero, pastSin_zero]

theorem ampSin_zero (x y : ℝ) : ampSin b k ad e 0 x y = 0 := by simp [ampSin, pastCos_zero, pastSin_zero]

theorem ampCos_neg (s x y : ℝ) : ampCos b k ad e s (-x) y = ampCos b k ad e s x y := by
  simp only [ampCos, mul_neg, pastCos_neg, pastSin_neg]
  ring

theorem ampSin_neg (s x y : ℝ) : ampSin b k ad e s (-x) y = -ampSin b k ad e s x y := by
  simp only [ampSin, mul_neg, pastCos_neg, pastSin_neg]
  ring

theorem continuous_pastCos_comp {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ} (hφ : Continuous φ) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => pastCos φ (f z) (g z) :=
  Continuous.comp (g := fun z : ℝ × ℝ => pastCos φ z.1 z.2) (f := fun z => (f z, g z)) (continuous_pastCos hφ) (hf.prodMk hg)

theorem continuous_pastSin_comp {X : Type*} [TopologicalSpace X] {φ : ℝ → ℝ} (hφ : Continuous φ) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => pastSin φ (f z) (g z) :=
  Continuous.comp (g := fun z : ℝ × ℝ => pastSin φ z.1 z.2) (f := fun z => (f z, g z)) (continuous_pastSin hφ) (hf.prodMk hg)

/-- The amplitudes are continuous in all variables together. -/
theorem continuous_ampCos (had : Continuous ad) (he : Continuous e) {X : Type*} [TopologicalSpace X] {s x y : X → ℝ} (hs : Continuous s) (hx : Continuous x)
    (hy : Continuous y) : Continuous fun z => ampCos b k ad e (s z) (x z) (y z) := by
  unfold ampCos
  exact ((continuous_const.mul hx).mul (continuous_pastSin_comp he hs (continuous_const.mul hx))).sub
    ((continuous_const.mul hy).mul (continuous_pastCos_comp had hs (continuous_const.mul hx)))

theorem continuous_ampSin (had : Continuous ad) (he : Continuous e) {X : Type*} [TopologicalSpace X] {s x y : X → ℝ} (hs : Continuous s) (hx : Continuous x)
    (hy : Continuous y) : Continuous fun z => ampSin b k ad e (s z) (x z) (y z) := by
  unfold ampSin
  exact ((continuous_const.mul hx).mul (continuous_pastCos_comp he hs (continuous_const.mul hx))).neg.sub
    ((continuous_const.mul hy).mul (continuous_pastSin_comp had hs (continuous_const.mul hx)))

theorem abs_two_terms_le {b x y p q J : ℝ} (hp : |p| ≤ J) (hq : |q| ≤ J) : |b * x * p| + |b * y * q| ≤ |b| * J * (|x| + |y|) := by
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 : |b| * |x| * |p| ≤ |b| * |x| * J := by gcongr
  have h2 : |b| * |y| * |q| ≤ |b| * |y| * J := by gcongr
  linarith

theorem abs_ampCos_sub_le (had : Continuous ad) (he : Continuous e) (had' : Continuous ad') (he' : Continuous e') {J s : ℝ}
    (h1 : |∫ r in (0 : ℝ)..s, (|ad r - ad' r|)| ≤ J) (h2 : |∫ r in (0 : ℝ)..s, (|e r - e' r|)| ≤ J) (x y : ℝ) :
    |ampCos b k ad e s x y - ampCos b k ad' e' s x y| ≤ |b| * J * (|x| + |y|) := by
  have h3 : ampCos b k ad e s x y - ampCos b k ad' e' s x y
      = b * x * pastSin (fun r => e r - e' r) s (k * x) - b * y * pastCos (fun r => ad r - ad' r) s (k * x) := by
    rw [pastSin_sub he he', pastCos_sub had had']
    unfold ampCos
    ring
  rw [h3]
  exact (abs_sub _ _).trans (abs_two_terms_le ((abs_pastSin_le (he.sub he') _ _).trans h2) ((abs_pastCos_le (had.sub had') _ _).trans h1))

/-- Bounds of the amplitudes on `[-T, T]`. -/
theorem exists_amp_bound (had : Continuous ad) (he : Continuous e) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |s| ≤ T → |ad s| ≤ M ∧ |e s| ≤ M ∧
      ∀ x y, |ampCos b k ad e s x y| ≤ M * (|x| + |y|) ∧ |ampSin b k ad e s x y| ≤ M * (|x| + |y|) := by
  obtain ⟨M₁, h0, h1⟩ := exists_past_bound had T
  obtain ⟨M₂, h0', h2⟩ := exists_past_bound he T
  have hb := abs_nonneg b
  refine ⟨M₁ + M₂ + |b| * (M₁ + M₂), by positivity, fun s hs => ?_⟩
  obtain ⟨h3, h4⟩ := h1 s hs
  obtain ⟨h5, h6⟩ := h2 s hs
  have h7 : 0 ≤ |b| * (M₁ + M₂) := by positivity
  refine ⟨by linarith, by linarith, fun x y => ?_⟩
  have h8 : |b| * (M₁ + M₂) * (|x| + |y|) ≤ (M₁ + M₂ + |b| * (M₁ + M₂)) * (|x| + |y|) := by
    gcongr
    linarith
  constructor
  · exact ((abs_sub _ _).trans (abs_two_terms_le ((h6 (k * x)).2.trans (by linarith)) ((h4 (k * x)).1.trans (by linarith)))).trans h8
  · refine ((abs_sub _ _).trans ?_).trans h8
    rw [abs_neg]
    exact abs_two_terms_le ((h6 (k * x)).1.trans (by linarith)) ((h4 (k * x)).2.trans (by linarith))

end Amp

/-! ### Integrals over the momenta -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω}

theorem hasDerivAt_moment {G G' : ℝ → Ω → ℝ} {ω : Ω → ℝ} (hω : Integrable ω F) (hG : ∀ s, AEStronglyMeasurable (G s) F)
    (hG' : ∀ s, AEStronglyMeasurable (G' s) F) (hd : ∀ s q, HasDerivAt (fun s => G s q) (G' s q) s)
    (hb : ∀ T, ∃ M, ∀ s, |s| ≤ T → ∀ q, |G s q| ≤ M * ω q ∧ |G' s q| ≤ M * ω q) (s : ℝ) :
    HasDerivAt (fun s => ∫ q, G s q ∂F) (∫ q, G' s q ∂F) s := by
  obtain ⟨M, hM⟩ := hb (|s| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') (s := {r : ℝ | |r| < |s| + 1}) (bound := fun q => M * ω q) ?_
    (Eventually.of_forall hG) ?_ (hG' s) (Eventually.of_forall fun q r hr => (hM r (le_of_lt hr) q).2) (hω.const_mul M)
    (Eventually.of_forall fun q r _ => hd r q)).2
  · exact (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  · exact (hω.const_mul M).mono' (hG s) (Eventually.of_forall fun q => (hM s (by linarith) q).1)

theorem continuous_moment_of_bound {G : ℝ → Ω → ℝ} {ω : Ω → ℝ} (hω : Integrable ω F) (hG : ∀ s, AEStronglyMeasurable (G s) F)
    (hc : ∀ q, Continuous fun s => G s q) (hb : ∀ T, ∃ M, ∀ s, |s| ≤ T → ∀ q, |G s q| ≤ M * ω q) : Continuous fun s => ∫ q, G s q ∂F := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain ⟨M, hM⟩ := hb (|s| + 1)
  refine continuousAt_of_dominated (F := G) (bound := fun q => M * ω q) (Eventually.of_forall hG) ?_ (hω.const_mul M) (Eventually.of_forall fun q => (hc q).continuousAt)
  have h1 : {r : ℝ | |r| < |s| + 1} ∈ 𝓝 s := (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  filter_upwards [h1] with r hr
  exact Eventually.of_forall fun q => hM r (le_of_lt hr) q

/-- The inequality of Cauchy and Schwarz, with a parameter. -/
theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 F) (hg : MemLp g 2 F) {δ : ℝ} (hδ : 0 < δ) :
    |∫ q, f q * g q ∂F| ≤ (1 / δ * ∫ q, f q ^ 2 ∂F + δ * ∫ q, g q ^ 2 ∂F) / 2 := by
  have h1 : Integrable (fun q => (1 / δ * f q ^ 2 + δ * g q ^ 2) / 2) F := ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _)).div_const 2
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h1 (Eventually.of_forall fun q => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul]
    have h2 : (|f q| - δ * |g q|) ^ 2 = f q ^ 2 - 2 * δ * (|f q| * |g q|) + δ ^ 2 * g q ^ 2 := by
      rw [← sq_abs (f q), ← sq_abs (g q)]
      ring
    have h3 : 1 / δ * f q ^ 2 + δ * g q ^ 2 - 2 * (|f q| * |g q|) = 1 / δ * (|f q| - δ * |g q|) ^ 2 := by
      rw [h2]
      field_simp
      ring
    have h4 : 0 ≤ 1 / δ * (|f q| - δ * |g q|) ^ 2 := by positivity
    linarith
  · rw [integral_div, integral_add (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]

/-- The velocities `x` along the box and `y` along the ignorable direction in the uniform state. -/
structure Plasma (F : Measure Ω) (x y : Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure F
  meas_x : Measurable x
  meas_y : Measurable y
  mem_x : MemLp x 2 F
  mem_y : MemLp y 2 F
  mean : ∫ q, y q ∂F = 0
  flip : ∃ T : Ω → Ω, MeasurePreserving T F F ∧ ∀ q, x (T q) = -x q ∧ y (T q) = y q
  ne_zero : ∀ᵐ q ∂F, x q ≠ 0

variable {x y : Ω → ℝ} {b k : ℝ} {ad e : ℝ → ℝ}

/-- The weight that dominates all integrands. -/
def wt (x y : Ω → ℝ) (q : Ω) : ℝ := 1 + x q ^ 2 + y q ^ 2

omit [MeasurableSpace Ω] in
theorem wt_bounds (x y : Ω → ℝ) (q : Ω) : |x q| + |y q| ≤ wt x y q ∧ (|x q| + |y q|) ^ 2 ≤ 2 * wt x y q := by
  unfold wt
  constructor <;> nlinarith [sq_abs (x q), sq_abs (y q), sq_nonneg (|x q| - 1), sq_nonneg (|y q| - 1), sq_nonneg (|x q| - |y q|)]

namespace Plasma

theorem integrable_wt (hP : Plasma F x y) : Integrable (wt x y) F := by
  have := hP.prob
  exact ((integrable_const (1 : ℝ)).add hP.mem_x.integrable_sq).add hP.mem_y.integrable_sq

theorem measurable_ampCos (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) : Measurable fun q => ampCos b k ad e s (x q) (y q) :=
  (continuous_ampCos (X := ℝ × ℝ) (s := fun _ => s) had he continuous_const continuous_fst continuous_snd).measurable.comp (hP.meas_x.prodMk hP.meas_y)

theorem measurable_ampSin (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) : Measurable fun q => ampSin b k ad e s (x q) (y q) :=
  (continuous_ampSin (X := ℝ × ℝ) (s := fun _ => s) had he continuous_const continuous_fst continuous_snd).measurable.comp (hP.meas_x.prodMk hP.meas_y)

theorem memLp_ampCos (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) : MemLp (fun q => ampCos b k ad e s (x q) (y q)) 2 F := by
  obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he |s|
  have h1 : MemLp (fun q => M * (|x q| + |y q|)) 2 F := (hP.mem_x.abs.add hP.mem_y.abs).const_mul M
  refine h1.mono (hP.measurable_ampCos had he s).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact ((hM s le_rfl).2.2 _ _).1

theorem memLp_ampSin (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) : MemLp (fun q => ampSin b k ad e s (x q) (y q)) 2 F := by
  obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he |s|
  have h1 : MemLp (fun q => M * (|x q| + |y q|)) 2 F := (hP.mem_x.abs.add hP.mem_y.abs).const_mul M
  refine h1.mono (hP.measurable_ampSin had he s).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact ((hM s le_rfl).2.2 _ _).2

/-- Integrals of odd functions of `x` vanish. -/
theorem integral_ampSin (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) :
    ∫ q, ampSin b k ad e s (x q) (y q) ∂F = 0 ∧ ∫ q, y q * ampSin b k ad e s (x q) (y q) ∂F = 0 := by
  obtain ⟨T, hT, h⟩ := hP.flip
  have hm := hP.measurable_ampSin (b := b) (k := k) had he s
  exact ⟨integral_odd_of_map hT hm fun q => by rw [(h q).1, (h q).2, ampSin_neg],
    integral_odd_of_map hT (hP.meas_y.mul hm) fun q => by rw [(h q).1, (h q).2, ampSin_neg]; ring⟩

/-- The current along the ignorable direction is continuous in time. -/
theorem continuous_current (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) :
    Continuous fun s => ∫ q, y q * ampCos b k ad e s (x q) (y q) ∂F := by
  refine continuous_moment_of_bound hP.integrable_wt (fun s => (hP.meas_y.mul (hP.measurable_ampCos had he s)).aestronglyMeasurable) (fun q => ?_) fun T => ?_
  · exact continuous_const.mul (continuous_ampCos had he continuous_id continuous_const continuous_const)
  · obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he T
    refine ⟨2 * M, fun s hs q => ?_⟩
    have h1 := ((hM s hs).2.2 (x q) (y q)).1
    have h2 := (wt_bounds x y q).2
    have h3 := abs_nonneg (x q)
    have h4 := abs_nonneg (y q)
    rw [abs_mul]
    calc |y q| * |ampCos b k ad e s (x q) (y q)| ≤ (|x q| + |y q|) * (M * (|x q| + |y q|)) := by
          gcongr
          linarith
      _ = M * (|x q| + |y q|) ^ 2 := by ring
      _ ≤ M * (2 * wt x y q) := by gcongr
      _ = _ := by ring

/-- The derivative of the charge. -/
theorem hasDerivAt_charge (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) :
    HasDerivAt (fun s => ∫ q, ampCos b k ad e s (x q) (y q) ∂F) (-(k * ∫ q, x q * ampSin b k ad e s (x q) (y q) ∂F)) s := by
  have h1 := hasDerivAt_moment (F := F) (G := fun s q => ampCos b k ad e s (x q) (y q)) (G' := fun s q => -(k * x q * ampSin b k ad e s (x q) (y q)) - b * y q * ad s)
    hP.integrable_wt (fun s => (hP.measurable_ampCos had he s).aestronglyMeasurable)
    (fun s => (((hP.meas_x.const_mul k).mul (hP.measurable_ampSin had he s)).neg.sub ((hP.meas_y.const_mul b).mul_const _)).aestronglyMeasurable)
    (fun s q => hasDerivAt_ampCos had he s _ _) (fun T => by
      obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he T
      refine ⟨M + (2 * |k| * M + |b| * M), fun s hs q => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hM s hs
      obtain ⟨h4, h5⟩ := h3 (x q) (y q)
      obtain ⟨h6, h7⟩ := wt_bounds x y q
      have hx := abs_nonneg (x q)
      have hy := abs_nonneg (y q)
      have hk := abs_nonneg k
      have hb := abs_nonneg b
      have hw : 0 ≤ wt x y q := by linarith
      have h8 : 0 ≤ (2 * |k| * M + |b| * M) * wt x y q := by positivity
      constructor
      · calc _ ≤ M * (|x q| + |y q|) := h4
          _ ≤ M * wt x y q := by gcongr
          _ ≤ _ := by linarith
      · have h9 : |k * x q * ampSin b k ad e s (x q) (y q)| ≤ |k| * (2 * M * wt x y q) := by
          have h13 : |x q| * |ampSin b k ad e s (x q) (y q)| ≤ 2 * M * wt x y q := by
            calc |x q| * |ampSin b k ad e s (x q) (y q)| ≤ (|x q| + |y q|) * (M * (|x q| + |y q|)) := by
                  gcongr
                  linarith
              _ = M * (|x q| + |y q|) ^ 2 := by ring
              _ ≤ M * (2 * wt x y q) := by gcongr
              _ = _ := by ring
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left h13 hk
        have h10 : |b * y q * ad s| ≤ |b| * wt x y q * M := by
          rw [abs_mul, abs_mul]
          gcongr
          linarith
        have h11 := abs_sub (-(k * x q * ampSin b k ad e s (x q) (y q))) (b * y q * ad s)
        rw [abs_neg] at h11
        have h12 : 0 ≤ M * wt x y q := by positivity
        linarith) s
  refine h1.congr_deriv ?_
  have h2 : Integrable (fun q => x q * ampSin b k ad e s (x q) (y q)) F := hP.mem_x.integrable_mul (hP.memLp_ampSin had he s)
  have := hP.prob
  have h3 : Integrable y F := hP.mem_y.integrable one_le_two
  have h4 : (fun q => -(k * x q * ampSin b k ad e s (x q) (y q)) - b * y q * ad s) = fun q => -k * (x q * ampSin b k ad e s (x q) (y q)) - (b * ad s) * y q := by
    funext q
    ring
  rw [h4, integral_sub (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul, hP.mean]
  ring

/-- The derivative of the quadratic form of the density perturbation. -/
theorem hasDerivAt_square (hP : Plasma F x y) (had : Continuous ad) (he : Continuous e) (s : ℝ) :
    HasDerivAt (fun s => ∫ q, (ampCos b k ad e s (x q) (y q) ^ 2 + ampSin b k ad e s (x q) (y q) ^ 2) ∂F)
      (-(2 * b) * (ad s * ∫ q, y q * ampCos b k ad e s (x q) (y q) ∂F + e s * ∫ q, x q * ampSin b k ad e s (x q) (y q) ∂F)) s := by
  have h1 := hasDerivAt_moment (F := F) (G := fun s q => ampCos b k ad e s (x q) (y q) ^ 2 + ampSin b k ad e s (x q) (y q) ^ 2)
    (G' := fun s q => -(2 * b) * (ad s * (y q * ampCos b k ad e s (x q) (y q)) + e s * (x q * ampSin b k ad e s (x q) (y q))))
    hP.integrable_wt (fun s => (((hP.measurable_ampCos had he s).pow_const 2).add ((hP.measurable_ampSin had he s).pow_const 2)).aestronglyMeasurable)
    (fun s => ((((hP.meas_y.mul (hP.measurable_ampCos had he s)).const_mul _).add ((hP.meas_x.mul (hP.measurable_ampSin had he s)).const_mul _)).const_mul _).aestronglyMeasurable)
    (fun s q => (((hasDerivAt_ampCos had he s (x q) (y q)).pow 2).add ((hasDerivAt_ampSin had he s (x q) (y q)).pow 2)).congr_deriv (by push_cast; ring))
    (fun T => by
      obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he T
      refine ⟨4 * M ^ 2 + 8 * |b| * M ^ 2, fun s hs q => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hM s hs
      obtain ⟨h4, h5⟩ := h3 (x q) (y q)
      obtain ⟨h6, h7⟩ := wt_bounds x y q
      have hx := abs_nonneg (x q)
      have hy := abs_nonneg (y q)
      have hb := abs_nonneg b
      have hw : 0 ≤ wt x y q := by linarith
      set A := |x q| + |y q|
      have hA : 0 ≤ A := by positivity
      have h8 : M ^ 2 * A ^ 2 ≤ M ^ 2 * (2 * wt x y q) := by gcongr
      have h9 : 0 ≤ 8 * |b| * M ^ 2 * wt x y q := by positivity
      have h10 : 0 ≤ 4 * M ^ 2 * wt x y q := by positivity
      constructor
      · rw [abs_of_nonneg (by positivity), ← sq_abs (ampCos _ _ _ _ _ _ _), ← sq_abs (ampSin _ _ _ _ _ _ _)]
        have h11 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        have h12 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        linarith [mul_pow M A 2]
      · have h11 : |ad s * (y q * ampCos b k ad e s (x q) (y q))| ≤ M * (A * (M * A)) := by
          rw [abs_mul, abs_mul]
          gcongr
          exact le_add_of_nonneg_left hx
        have h12 : |e s * (x q * ampSin b k ad e s (x q) (y q))| ≤ M * (A * (M * A)) := by
          rw [abs_mul, abs_mul]
          gcongr
          exact le_add_of_nonneg_right hy
        rw [abs_mul, abs_neg, abs_mul, abs_two]
        calc _ ≤ 2 * |b| * (M * (A * (M * A)) + M * (A * (M * A))) := by
              gcongr
              exact (abs_add_le _ _).trans (add_le_add h11 h12)
          _ = 4 * |b| * (M ^ 2 * A ^ 2) := by ring
          _ ≤ 4 * |b| * (M ^ 2 * (2 * wt x y q)) := by gcongr
          _ ≤ _ := by linarith) s
  refine h1.congr_deriv ?_
  have h2 : Integrable (fun q => x q * ampSin b k ad e s (x q) (y q)) F := hP.mem_x.integrable_mul (hP.memLp_ampSin had he s)
  have h3 : Integrable (fun q => y q * ampCos b k ad e s (x q) (y q)) F := hP.mem_y.integrable_mul (hP.memLp_ampCos had he s)
  rw [integral_const_mul, integral_add (h3.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]

end Plasma

end Moments

end WeibelThreshold.OptLinear
