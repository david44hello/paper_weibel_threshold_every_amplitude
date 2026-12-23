-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Linear.lean - the linear threshold: modes of the equations linearized about a uniform plasma
-/
-- version 1.0, December 2026
module

public import WeibelThreshold.Modes
public import WeibelThreshold.Kinetics
public import WeibelThreshold.Beams

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ComplexConjugate

namespace WeibelThreshold

/-! ### The mode equations on a general measure space -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {n : ℕ} {v0 vz : Ω → ℝ} {vt : Fin n → Ω → ℝ}

/-- The equations of a mode for velocities `v₀, v_z, v_{i+1}` on any measure space. `D` stands for `∫ ∂_p v_z`. -/
structure ModeEqs (F : Measure Ω) (v0 vz : Ω → ℝ) (vt : Fin n → Ω → ℝ) (D b lam k : ℝ) (σ : ℂ) (y : Ω → ℂ) (a ex : ℂ) (et bt : Fin n → ℂ) :
    Prop where
  mem : MemLp y 2 F
  vlasov : ∀ᵐ q ∂F, (σ + Complex.I * k * v0 q) * y q
    = -b * v0 q * ex + Complex.I * k * b * v0 q * vz q * a - b * ∑ i, vt i q * et i
  faraday : ∀ i, σ * bt i = -Complex.I * k * et i
  ampere_z : lam ^ 2 * (σ ^ 2 + k ^ 2) * a = ∫ q, vz q * y q ∂F - a * D
  ampere_x : lam ^ 2 * σ * ex = ∫ q, v0 q * y q ∂F
  ampere_t : ∀ i, lam ^ 2 * (σ * et i + Complex.I * k * bt i) = ∫ q, vt i q * y q ∂F
  gauss : lam ^ 2 * (Complex.I * k * ex) = -∫ q, y q ∂F

/-- The velocities are square integrable, and `v_z` is orthogonal to the components along `w`. -/
structure Velocities (F : Measure Ω) (v0 vz : Ω → ℝ) (vt : Fin n → Ω → ℝ) : Prop where
  mem0 : MemLp v0 2 F
  memz : MemLp vz 2 F
  memt : ∀ i, MemLp (vt i) 2 F
  orth0 : ∫ q, v0 q * vz q ∂F = 0
  ortht : ∀ i, ∫ q, vt i q * vz q ∂F = 0

theorem integrable_vel_mul {v : Ω → ℝ} {y : Ω → ℂ} (hv : MemLp v 2 F) (hy : MemLp y 2 F) : Integrable (fun q => (v q : ℂ) * y q) F :=
  MemLp.integrable_mul (hv.ofReal (K := ℂ)) hy

/-- The part `y - b v_z a` of a perturbation is square integrable. -/
theorem memLp_reduced {y : Ω → ℂ} (hz : MemLp vz 2 F) (hy : MemLp y 2 F) (b : ℝ) (a : ℂ) : MemLp (fun q => y q - b * a * vz q) 2 F :=
  hy.sub ((hz.ofReal (K := ℂ)).const_mul (b * a))

theorem integral_vel_mul_reduced {v : Ω → ℝ} {y : Ω → ℂ} (hv : MemLp v 2 F) (hz : MemLp vz 2 F) (hy : MemLp y 2 F) (b : ℝ) (a : ℂ) :
    ∫ q, (v q : ℂ) * (y q - b * a * vz q) ∂F = ∫ q, (v q : ℂ) * y q ∂F - b * a * ((∫ q, v q * vz q ∂F : ℝ) : ℂ) := by
  have h1 := integrable_vel_mul hv hy
  have h2 : Integrable (fun q => ((v q * vz q : ℝ) : ℂ)) F := (MemLp.integrable_mul hv hz).ofReal
  have h3 : ∀ q, (v q : ℂ) * (y q - b * a * vz q) = v q * y q - b * a * ((v q * vz q : ℝ) : ℂ) := fun q => by push_cast; ring
  simp_rw [h3]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, integral_complex_ofReal]

theorem re_mul_conj_x (σ e : ℂ) (lam : ℝ) : (e * conj (lam ^ 2 * σ * e)).re = σ.re * (lam ^ 2 * ‖e‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have : (lam : ℂ) ^ 2 = ((lam ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem re_mul_conj_z (σ a : ℂ) (r s : ℝ) :
    (σ * a * conj ((r * σ ^ 2 + s) * a)).re = σ.re * ((r * ‖σ‖ ^ 2 + s) * ‖a‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, pow_two, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem re_mul_conj_t {σ e β : ℂ} {k : ℝ} (lam : ℝ) (h : σ * β = -Complex.I * k * e) :
    (e * conj (lam ^ 2 * (σ * e + Complex.I * k * β))).re = σ.re * (lam ^ 2 * (‖e‖ ^ 2 + ‖β‖ ^ 2)) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have : (lam : ℂ) ^ 2 = ((lam ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  simp only [map_mul, map_add, neg_mul, Complex.neg_re, Complex.neg_im, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_I] at hre him ⊢
  linear_combination (-lam ^ 2 * β.re) * hre + (-lam ^ 2 * β.im) * him

variable {D b lam k : ℝ} {σ : ℂ} {y : Ω → ℂ} {a ex : ℂ} {et bt : Fin n → ℂ}

/-- The Vlasov equation for `y - b v_z a`, multiplied by the conjugate, real part. -/
theorem ModeEqs.pointwise (hm : ModeEqs F v0 vz vt D b lam k σ y a ex et bt) :
    ∀ᵐ q ∂F, σ.re * ‖y q - b * a * vz q‖ ^ 2
      = -b * (ex * conj (v0 q * (y q - b * a * vz q)) + σ * a * conj (vz q * (y q - b * a * vz q))
        + ∑ i, et i * conj (vt i q * (y q - b * a * vz q))).re := by
  filter_upwards [hm.vlasov] with q hq
  set Y : ℂ := y q - b * a * vz q with hY
  have h1 : (σ + Complex.I * k * v0 q) * Y = -b * (v0 q * ex + vz q * (σ * a) + ∑ i, vt i q * et i) := by
    rw [hY]
    linear_combination hq
  have h2 : (σ + Complex.I * k * v0 q) * ((‖Y‖ ^ 2 : ℝ) : ℂ)
      = ((-b : ℝ) : ℂ) * (ex * conj (v0 q * Y) + σ * a * conj (vz q * Y) + ∑ i, et i * conj (vt i q * Y)) := by
    have h3 : ∑ i, et i * conj (vt i q * Y) = (∑ i, vt i q * et i) * conj Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
    rw [h3, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj']
    linear_combination conj Y * h1
  have h4 := congrArg Complex.re h2
  rw [Complex.re_ofReal_mul] at h4
  rw [← h4, mul_comm (σ + Complex.I * k * v0 q), Complex.re_ofReal_mul]
  simp [mul_comm]

/-- **The conserved quadratic form.** For a mode with rate `σ` it is multiplied by `2 Re σ`, and it is conserved, so the product vanishes. -/
theorem ModeEqs.energy_identity (hm : ModeEqs F v0 vz vt D b lam k σ y a ex et bt) (hv : Velocities F v0 vz vt) :
    σ.re * (∫ q, ‖y q - b * a * vz q‖ ^ 2 ∂F + b * (lam ^ 2 * ‖ex‖ ^ 2
      + (lam ^ 2 * ‖σ‖ ^ 2 + ((k * lam) ^ 2 - (b * ∫ q, vz q ^ 2 ∂F - D))) * ‖a‖ ^ 2 + ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2))) = 0 := by
  have hYm := memLp_reduced hv.memz hm.mem b a
  have i0 := integrable_vel_mul hv.mem0 hYm
  have iz := integrable_vel_mul hv.memz hYm
  have it := fun i => integrable_vel_mul (hv.memt i) hYm
  have conjInt : ∀ {f : Ω → ℂ}, Integrable f F → Integrable (fun q => conj (f q)) F := fun hf => (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp hf
  have J0 : ∫ q, (v0 q : ℂ) * (y q - b * a * vz q) ∂F = lam ^ 2 * σ * ex := by
    rw [integral_vel_mul_reduced hv.mem0 hv.memz hm.mem, ← hm.ampere_x, hv.orth0]
    simp
  have Jz : ∫ q, (vz q : ℂ) * (y q - b * a * vz q) ∂F
      = (((lam ^ 2 : ℝ) : ℂ) * σ ^ 2 + (((k * lam) ^ 2 - (b * ∫ q, vz q ^ 2 ∂F - D) : ℝ) : ℂ)) * a := by
    rw [integral_vel_mul_reduced hv.memz hv.memz hm.mem]
    simp_rw [← pow_two]
    push_cast
    linear_combination -hm.ampere_z
  have Jt : ∀ i, ∫ q, (vt i q : ℂ) * (y q - b * a * vz q) ∂F = lam ^ 2 * (σ * et i + Complex.I * k * bt i) := fun i => by
    rw [integral_vel_mul_reduced (hv.memt i) hv.memz hm.mem, ← hm.ampere_t, hv.ortht]
    simp
  have g0 := (conjInt i0).const_mul ex
  have gz := (conjInt iz).const_mul (σ * a)
  have gt : Integrable (fun q => ∑ i, et i * conj (vt i q * (y q - b * a * vz q))) F := integrable_finsetSum _ fun i _ => (conjInt (it i)).const_mul (et i)
  have hint := integral_congr_ae hm.pointwise
  rw [integral_const_mul, integral_const_mul] at hint
  have hre := integral_re (𝕜 := ℂ) ((g0.add gz).add gt)
  simp only [Pi.add_apply, RCLike.re_eq_complex_re] at hre
  have hadd := (integral_add (g0.add gz) gt).trans (by rw [integral_add' g0 gz])
  simp only [Pi.add_apply] at hadd
  rw [hre, hadd, integral_finsetSum _ fun i _ => (conjInt (it i)).const_mul (et i)] at hint
  simp only [integral_const_mul, integral_conj] at hint
  rw [J0, Jz] at hint
  simp only [Jt] at hint
  rw [Complex.add_re, Complex.add_re, Complex.re_sum, re_mul_conj_x, re_mul_conj_z] at hint
  simp only [fun i => re_mul_conj_t lam (hm.faraday i)] at hint
  rw [← Finset.mul_sum] at hint
  linear_combination hint

/-- At `k = 0` the potential of a growing mode vanishes if `D = ∫ ∂_p v_z` is not negative. -/
theorem ModeEqs.potential_eq_zero (hm : ModeEqs F v0 vz vt D b lam 0 σ y a ex et bt) (hv : Velocities F v0 vz vt) (hlam : 0 < lam) (hσ : 0 < σ.re)
    (hD : 0 ≤ D) : a = 0 := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hzy : ∫ q, (vz q : ℂ) * y q ∂F = 0 := by
    have h0 : Integrable (fun q => ((v0 q * vz q : ℝ) : ℂ)) F := (MemLp.integrable_mul hv.mem0 hv.memz).ofReal
    have ht : ∀ i, Integrable (fun q => ((vt i q * vz q : ℝ) : ℂ)) F := fun i => (MemLp.integrable_mul (hv.memt i) hv.memz).ofReal
    have h1 : ∀ᵐ q ∂F, σ * ((vz q : ℂ) * y q) = -b * ex * ((v0 q * vz q : ℝ) : ℂ) - ∑ i, b * et i * ((vt i q * vz q : ℝ) : ℂ) := by
      filter_upwards [hm.vlasov] with q hq
      have h2 : ∑ i, b * et i * ((vt i q * vz q : ℝ) : ℂ) = b * vz q * ∑ i, vt i q * et i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h2]
      push_cast at hq ⊢
      linear_combination (vz q : ℂ) * hq
    have h3 := integral_congr_ae h1
    rw [integral_const_mul, integral_sub (h0.const_mul _) (integrable_finsetSum _ fun i _ => (ht i).const_mul _), integral_const_mul,
      integral_finsetSum _ fun i _ => (ht i).const_mul _] at h3
    simp only [integral_const_mul, integral_complex_ofReal, hv.orth0, hv.ortht] at h3
    simpa [hσ0] using h3
  have hz := hm.ampere_z
  rw [hzy] at hz
  have h4 : ((lam ^ 2 : ℝ) * σ ^ 2 + (D : ℂ)) * a = 0 := by
    push_cast at hz ⊢
    linear_combination hz
  rcases mul_eq_zero.1 h4 with h | h
  · exfalso
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im] at hre him
    have h5 : lam * lam * (2 * σ.re) * σ.im = 0 := by linear_combination him
    have h6 : σ.im = 0 := by
      rcases mul_eq_zero.1 h5 with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
    rw [h6] at hre
    have : 0 < lam * lam * (σ.re * σ.re) := by positivity
    nlinarith
  · exact h

/-- **No growing mode.** At and below the threshold of the wavenumber `k`, and for `k = 0`, a mode with `Re σ > 0` vanishes. -/
theorem ModeEqs.eq_zero (hm : ModeEqs F v0 vz vt D b lam k σ y a ex et bt) (hv : Velocities F v0 vz vt) (hb : 0 < b) (hlam : 0 < lam)
    (hσ : 0 < σ.re) (hD : 0 ≤ D) (hk : k = 0 ∨ b * ∫ q, vz q ^ 2 ∂F - D ≤ (k * lam) ^ 2) :
    y =ᵐ[F] 0 ∧ a = 0 ∧ ex = 0 ∧ et = 0 ∧ bt = 0 := by
  have hid := (mul_eq_zero.1 (hm.energy_identity hv)).resolve_left hσ.ne'
  have hYn : 0 ≤ ∫ q, ‖y q - b * a * vz q‖ ^ 2 ∂F := integral_nonneg fun q => sq_nonneg _
  have hSn : 0 ≤ ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2) := Finset.sum_nonneg fun i _ => by positivity
  have hen : 0 ≤ lam ^ 2 * ‖ex‖ ^ 2 := by positivity
  have hσn : 0 < ‖σ‖ := norm_pos_iff.2 fun h => by simp [h] at hσ
  have ha : a = 0 := by
    rcases hk with rfl | hk
    · exact hm.potential_eq_zero hv hlam hσ hD
    · set c : ℝ := (k * lam) ^ 2 - (b * ∫ q, vz q ^ 2 ∂F - D) with hc
      have hc0 : 0 ≤ c := by linarith
      have h1 : 0 ≤ c * ‖a‖ ^ 2 := by positivity
      have h2 : 0 ≤ lam ^ 2 * ‖σ‖ ^ 2 * ‖a‖ ^ 2 := by positivity
      have h3 : lam ^ 2 * ‖ex‖ ^ 2 + (lam ^ 2 * ‖σ‖ ^ 2 + c) * ‖a‖ ^ 2 + ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2) ≤ 0 := by
        by_contra hcon
        have := mul_pos hb (not_le.1 hcon)
        linarith
      have h4 : lam ^ 2 * ‖σ‖ ^ 2 * ‖a‖ ^ 2 = 0 := by nlinarith
      have h5 : ‖a‖ ^ 2 = 0 := (mul_eq_zero.1 h4).resolve_left (by positivity)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  subst ha
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_mul, sub_zero] at hid hYn
  have hs := mul_nonneg hb.le (add_nonneg hen hSn)
  have hY0 : ∫ q, ‖y q‖ ^ 2 ∂F = 0 := by linarith
  have hs0 : lam ^ 2 * ‖ex‖ ^ 2 + ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2) = 0 := by
    have : b * (lam ^ 2 * ‖ex‖ ^ 2 + ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have he0 : lam ^ 2 * ‖ex‖ ^ 2 = 0 := by linarith
  have hsum : ∑ i, lam ^ 2 * (‖et i‖ ^ 2 + ‖bt i‖ ^ 2) = 0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 hsum
  have hl2 : lam ^ 2 ≠ 0 := by positivity
  have hzero : ∀ {z : ℂ}, ‖z‖ ^ 2 = 0 → z = 0 := fun h => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  refine ⟨?_, rfl, hzero ((mul_eq_zero.1 he0).resolve_left hl2), funext fun i => ?_, funext fun i => ?_⟩
  · have h := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) (memLp_two_iff_integrable_sq_norm hm.mem.aestronglyMeasurable |>.1 hm.mem)).1 hY0
    filter_upwards [h] with q hq
    exact hzero hq
  · have h := (mul_eq_zero.1 (hi i (Finset.mem_univ i))).resolve_left hl2
    exact hzero (by nlinarith [sq_nonneg ‖et i‖, sq_nonneg ‖bt i‖])
  · have h := (mul_eq_zero.1 (hi i (Finset.mem_univ i))).resolve_left hl2
    exact hzero (by nlinarith [sq_nonneg ‖et i‖, sq_nonneg ‖bt i‖])

/-! ### Existence of a growing mode below the threshold -/

/-- `θ = k² v² / (s² + k² v²)`, the part of the resonance factor `i k v / (s + i k v)` that is even in `v`. -/
noncomputable def resEven (k s v : ℝ) : ℝ := (k * v) ^ 2 / (s ^ 2 + (k * v) ^ 2)

/-- The odd part of the resonance factor, without the factor `i`. -/
noncomputable def resOdd (k s v : ℝ) : ℝ := s * (k * v) / (s ^ 2 + (k * v) ^ 2)

theorem resEven_nonneg (k s v : ℝ) : 0 ≤ resEven k s v := by unfold resEven; positivity

theorem resEven_le_one (k s v : ℝ) : resEven k s v ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg s]) (by positivity)

theorem abs_resOdd_le_one (k s v : ℝ) : |resOdd k s v| ≤ 1 := by
  unfold resOdd
  rw [abs_div, abs_of_nonneg (show 0 ≤ s ^ 2 + (k * v) ^ 2 by positivity)]
  refine div_le_one_of_le₀ (abs_le.2 ⟨?_, ?_⟩) (by positivity)
  · nlinarith [sq_nonneg (s + k * v), sq_nonneg s, sq_nonneg (k * v)]
  · nlinarith [sq_nonneg (s - k * v), sq_nonneg s, sq_nonneg (k * v)]

theorem resEven_neg (k s v : ℝ) : resEven k s (-v) = resEven k s v := by unfold resEven; ring_nf

theorem resOdd_neg (k s v : ℝ) : resOdd k s (-v) = -resOdd k s v := by
  unfold resOdd
  rw [mul_neg, neg_sq, mul_neg, neg_div]

theorem measurable_resEven (k s : ℝ) : Measurable (resEven k s) := by unfold resEven; fun_prop

theorem measurable_resOdd (k s : ℝ) : Measurable (resOdd k s) := by unfold resOdd; fun_prop

/-- Two reflections preserve the uniform state: `w 0 ↦ -w 0` alone, and `w ↦ -w`. -/
structure Reflections (F : Measure Ω) (v0 vz : Ω → ℝ) (vt : Fin n → Ω → ℝ) : Prop where
  flip : ∃ T : Ω → Ω, MeasurePreserving T F F ∧ ∀ q, v0 (T q) = -v0 q ∧ vz (T q) = vz q ∧ ∀ i, vt i (T q) = vt i q
  neg : ∃ T : Ω → Ω, MeasurePreserving T F F ∧ ∀ q, v0 (T q) = -v0 q ∧ vz (T q) = vz q ∧ ∀ i, vt i (T q) = -vt i q

theorem integral_odd_of_map {T : Ω → Ω} (hT : MeasurePreserving T F F) {f : Ω → ℝ} (hf : Measurable f) (h : ∀ q, f (T q) = -f q) : ∫ q, f q ∂F = 0 := by
  have h1 : ∫ q, f q ∂F = ∫ q, f (T q) ∂F := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable
  simp only [h, integral_neg] at h1
  linarith

theorem Reflections.velocities (hr : Reflections F v0 vz vt) (m0 : Measurable v0) (mz : Measurable vz) (mt : ∀ i, Measurable (vt i))
    (h0 : MemLp v0 2 F) (hz : MemLp vz 2 F) (ht : ∀ i, MemLp (vt i) 2 F) : Velocities F v0 vz vt := by
  obtain ⟨T, hT, hv⟩ := hr.neg
  exact ⟨h0, hz, ht, integral_odd_of_map hT (m0.mul mz) fun q => by rw [(hv q).1, (hv q).2.1]; ring,
    fun i => integral_odd_of_map hT ((mt i).mul mz) fun q => by rw [(hv q).2.2 i, (hv q).2.1]; ring⟩

theorem continuous_moment {f : Ω → ℝ} (hf : Integrable f F) (m0 : Measurable v0) (hk : k ≠ 0) (hne : ∀ᵐ q ∂F, v0 q ≠ 0) :
    Continuous fun s => ∫ q, f q * resEven k s (v0 q) ∂F := by
  refine continuous_of_dominated (bound := fun q => ‖f q‖) (fun s => ?_) (fun s => ?_) hf.norm ?_
  · exact hf.1.mul ((measurable_resEven k s).comp m0).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    rw [norm_mul, Real.norm_of_nonneg (resEven_nonneg _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (resEven_le_one _ _ _)
  · filter_upwards [hne] with q hq
    have : ∀ s : ℝ, s ^ 2 + (k * v0 q) ^ 2 ≠ 0 := fun s => by positivity
    unfold resEven
    exact continuous_const.mul (continuous_const.div (by fun_prop) this)

theorem moment_zero (f : Ω → ℝ) (hk : k ≠ 0) (hne : ∀ᵐ q ∂F, v0 q ≠ 0) : ∫ q, f q * resEven k 0 (v0 q) ∂F = ∫ q, f q ∂F := by
  refine integral_congr_ae ?_
  filter_upwards [hne] with q hq
  have : k * v0 q ≠ 0 := mul_ne_zero hk hq
  simp [resEven, this]

theorem integrable_mul_resEven {f : Ω → ℝ} (hf : Integrable f F) (m0 : Measurable v0) (k s : ℝ) : Integrable (fun q => f q * resEven k s (v0 q)) F := by
  refine hf.mono (hf.1.mul ((measurable_resEven k s).comp m0).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  rw [norm_mul, Real.norm_of_nonneg (resEven_nonneg _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (resEven_le_one _ _ _)

/-- The determinant of the field equations changes sign, so it has a root `s > 0`. -/
theorem exists_root [IsProbabilityMeasure F] (hz : MemLp vz 2 F) (m0 : Measurable v0) (hb : 0 < b) (hlam : 0 < lam) (hk : k ≠ 0)
    (hne : ∀ᵐ q ∂F, v0 q ≠ 0) (hz0 : ∫ q, vz q ∂F = 0) (hthr : (k * lam) ^ 2 < b * ∫ q, vz q ^ 2 ∂F - D) :
    ∃ s : ℝ, 0 < s ∧ (lam ^ 2 * (s ^ 2 + k ^ 2) + D - b * ∫ q, vz q ^ 2 * resEven k s (v0 q) ∂F) * (lam ^ 2 * k ^ 2 + b * ∫ q, 1 * resEven k s (v0 q) ∂F)
      + (b * ∫ q, vz q * resEven k s (v0 q) ∂F) ^ 2 = 0 := by
  have i0 : Integrable (fun _ : Ω => (1 : ℝ)) F := integrable_const _
  have i1 : Integrable vz F := hz.integrable one_le_two
  have i2 : Integrable (fun q => vz q ^ 2) F := hz.integrable_sq
  set f : ℝ → ℝ := fun s => (lam ^ 2 * (s ^ 2 + k ^ 2) + D - b * ∫ q, vz q ^ 2 * resEven k s (v0 q) ∂F)
    * (lam ^ 2 * k ^ 2 + b * ∫ q, 1 * resEven k s (v0 q) ∂F) + (b * ∫ q, vz q * resEven k s (v0 q) ∂F) ^ 2 with hf
  have hfc : Continuous f := by
    have c0 := continuous_moment (k := k) i0 m0 hk hne
    have c1 := continuous_moment (k := k) i1 m0 hk hne
    have c2 := continuous_moment (k := k) i2 m0 hk hne
    exact ((((by fun_prop : Continuous fun s : ℝ => lam ^ 2 * (s ^ 2 + k ^ 2) + D)).sub (c2.const_mul b)).mul (continuous_const.add (c0.const_mul b))).add
      ((c1.const_mul b).pow 2)
  set S : ℝ := b * ∫ q, vz q ^ 2 ∂F - D with hS
  have hkl : 0 < (k * lam) ^ 2 := by positivity
  have hf0 : f 0 < 0 := by
    simp only [hf]
    rw [moment_zero _ hk hne, moment_zero _ hk hne, moment_zero _ hk hne, hz0]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    have h1 : lam ^ 2 * (0 ^ 2 + k ^ 2) + D - b * ∫ q, vz q ^ 2 ∂F < 0 := by nlinarith
    have h2 : 0 < lam ^ 2 * k ^ 2 + b * (1 * 1) := by positivity
    nlinarith [mul_neg_of_neg_of_pos h1 h2]
  have hSpos : 0 < S := hkl.trans hthr
  set m : ℝ := √S / lam with hm
  have hm0 : 0 < m := div_pos (Real.sqrt_pos.2 hSpos) hlam
  have hm2 : lam ^ 2 * m ^ 2 = S := by
    rw [hm, div_pow, Real.sq_sqrt hSpos.le]
    field_simp
  have hfm : 0 < f m := by
    have h2 : ∫ q, vz q ^ 2 * resEven k m (v0 q) ∂F ≤ ∫ q, vz q ^ 2 ∂F :=
      integral_mono (integrable_mul_resEven i2 m0 k m) i2 fun q => mul_le_of_le_one_right (sq_nonneg _) (resEven_le_one _ _ _)
    have h0 : 0 ≤ ∫ q, 1 * resEven k m (v0 q) ∂F := integral_nonneg fun q => by rw [one_mul]; exact resEven_nonneg _ _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    have h4 : 0 < lam ^ 2 * (m ^ 2 + k ^ 2) + D - b * ∫ q, vz q ^ 2 * resEven k m (v0 q) ∂F := by nlinarith
    have h5 : 0 < lam ^ 2 * k ^ 2 + b * ∫ q, 1 * resEven k m (v0 q) ∂F := by positivity
    simp only [hf]
    positivity
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hm0.le hfc.continuousOn ⟨hf0.le, hfm.le⟩
  refine ⟨s, lt_of_le_of_ne hs.1 fun h => ?_, hfs⟩
  rw [← h] at hfs
  exact hf0.ne hfs

/-- Real and imaginary part of a perturbation: `(φ - v_z a)` times the resonance factor. -/
theorem memLp_response [IsProbabilityMeasure F] (hz : MemLp vz 2 F) (m0 : Measurable v0) {r : ℝ → ℝ} (hr : Measurable r) (hr1 : ∀ v, |r v| ≤ 1) (b φ a : ℝ) :
    MemLp (fun q => -b * (φ - vz q * a) * r (v0 q)) 2 F := by
  have h1 : MemLp (fun q => -b * (φ - vz q * a)) 2 F := ((memLp_const φ).sub (hz.mul_const a)).const_mul (-b)
  refine h1.of_le (h1.aestronglyMeasurable.mul (hr.comp m0).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hr1 _)

theorem integral_vel_mul_parts {v yr yi : Ω → ℝ} (hv : MemLp v 2 F) (hr : MemLp yr 2 F) (hi : MemLp yi 2 F) :
    ∫ q, (v q : ℂ) * ((yr q : ℂ) + Complex.I * yi q) ∂F = ((∫ q, v q * yr q ∂F : ℝ) : ℂ) + Complex.I * ((∫ q, v q * yi q ∂F : ℝ) : ℂ) := by
  have h1 : Integrable (fun q => ((v q * yr q : ℝ) : ℂ)) F := (MemLp.integrable_mul hv hr).ofReal
  have h2 : Integrable (fun q => ((v q * yi q : ℝ) : ℂ)) F := (MemLp.integrable_mul hv hi).ofReal
  have h3 : ∀ q, (v q : ℂ) * ((yr q : ℂ) + Complex.I * yi q) = ((v q * yr q : ℝ) : ℂ) + Complex.I * ((v q * yi q : ℝ) : ℂ) := fun q => by
    push_cast
    ring
  simp_rw [h3]
  rw [integral_add h1 (h2.const_mul _), integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

theorem integral_response_even [IsProbabilityMeasure F] {f : Ω → ℝ} (h0 : Integrable f F) (h1 : Integrable (fun q => f q * vz q) F) (m0 : Measurable v0) (b φ a s : ℝ) :
    ∫ q, f q * (-b * (φ - vz q * a) * resEven k s (v0 q)) ∂F
      = -b * (φ * ∫ q, f q * resEven k s (v0 q) ∂F - a * ∫ q, f q * vz q * resEven k s (v0 q) ∂F) := by
  have i0 := integrable_mul_resEven h0 m0 k s
  have i1 := integrable_mul_resEven h1 m0 k s
  have h : ∀ q, f q * (-b * (φ - vz q * a) * resEven k s (v0 q)) = -b * (φ * (f q * resEven k s (v0 q)) - a * (f q * vz q * resEven k s (v0 q))) :=
    fun q => by ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]

/-- **A growing mode below the threshold.** -/
theorem exists_modeEqs [IsProbabilityMeasure F] (hr : Reflections F v0 vz vt) (m0 : Measurable v0) (mz : Measurable vz) (mt : ∀ i, Measurable (vt i))
    (h0 : MemLp v0 2 F) (hz : MemLp vz 2 F) (ht : ∀ i, MemLp (vt i) 2 F) (hb : 0 < b) (hlam : 0 < lam) (hk : k ≠ 0)
    (hne : ∀ᵐ q ∂F, v0 q ≠ 0) (hz0 : ∫ q, vz q ∂F = 0) (hthr : (k * lam) ^ 2 < b * ∫ q, vz q ^ 2 ∂F - D) :
    ∃ s : ℝ, 0 < s ∧ ∃ (y : Ω → ℂ) (a ex : ℂ), a ≠ 0 ∧ ModeEqs F v0 vz vt D b lam k s y a ex 0 0 := by
  obtain ⟨s, hs, hdet⟩ := exists_root (D := D) hz m0 hb hlam hk hne hz0 hthr
  set M0 : ℝ := ∫ q, 1 * resEven k s (v0 q) ∂F with hM0
  set M1 : ℝ := ∫ q, vz q * resEven k s (v0 q) ∂F with hM1
  set M2 : ℝ := ∫ q, vz q ^ 2 * resEven k s (v0 q) ∂F with hM2
  have hM0n : 0 ≤ M0 := integral_nonneg fun q => by rw [one_mul]; exact resEven_nonneg _ _ _
  set a : ℝ := lam ^ 2 * k ^ 2 + b * M0 with ha
  set φ : ℝ := b * M1 with hφ
  have ha0 : 0 < a := by positivity
  set yr : Ω → ℝ := fun q => -b * (φ - vz q * a) * resEven k s (v0 q) with hyr
  set yi : Ω → ℝ := fun q => -b * (φ - vz q * a) * resOdd k s (v0 q) with hyi
  have Lr : MemLp yr 2 F := memLp_response hz m0 (measurable_resEven k s) (fun v => by rw [abs_of_nonneg (resEven_nonneg _ _ _)]; exact resEven_le_one _ _ _) b φ a
  have Li : MemLp yi 2 F := memLp_response hz m0 (measurable_resOdd k s) (abs_resOdd_le_one k s) b φ a
  have mr : Measurable yr := ((measurable_const.sub (mz.mul_const a)).const_mul (-b)).mul ((measurable_resEven k s).comp m0)
  have mi : Measurable yi := ((measurable_const.sub (mz.mul_const a)).const_mul (-b)).mul ((measurable_resOdd k s).comp m0)
  have L1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 F := memLp_const 1
  have i1 : Integrable vz F := hz.integrable one_le_two
  have i2 : Integrable (fun q => vz q * vz q) F := MemLp.integrable_mul hz hz
  -- the moments of the response
  have E0 : ∫ q, (1 : ℝ) * yr q ∂F = -b * (φ * M0 - a * M1) := by
    have h := integral_response_even (k := k) (vz := vz) (f := fun _ => (1 : ℝ)) (integrable_const _) (by simpa using i1) m0 b φ a s
    rw [hM0, hM1]
    simpa only [one_mul] using h
  have Ez : ∫ q, vz q * yr q ∂F = -b * (φ * M1 - a * M2) := by
    have h := integral_response_even (k := k) (vz := vz) (f := vz) i1 i2 m0 b φ a s
    simpa only [← pow_two] using h
  obtain ⟨T, hT, hTv⟩ := hr.flip
  obtain ⟨R, hR, hRv⟩ := hr.neg
  have O0 : ∫ q, (1 : ℝ) * yi q ∂F = 0 := integral_odd_of_map hT (measurable_const.mul mi) fun q => by
    simp only [hyi, (hTv q).1, (hTv q).2.1, resOdd_neg]
    ring
  have Oz : ∫ q, vz q * yi q ∂F = 0 := integral_odd_of_map hT (mz.mul mi) fun q => by
    simp only [hyi, (hTv q).1, (hTv q).2.1, resOdd_neg]
    ring
  have Ox : ∫ q, v0 q * yr q ∂F = 0 := integral_odd_of_map hT (m0.mul mr) fun q => by
    simp only [hyr, (hTv q).1, (hTv q).2.1, resEven_neg]
    ring
  have Ex : ∫ q, v0 q * yi q ∂F = s / k * (-b * (φ * M0 - a * M1)) := by
    rw [← E0, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hyr, hyi, resEven, resOdd]
    field_simp
  have Otr : ∀ i, ∫ q, vt i q * yr q ∂F = 0 := fun i => integral_odd_of_map hR ((mt i).mul mr) fun q => by
    simp only [hyr, (hRv q).1, (hRv q).2.1, (hRv q).2.2 i, resEven_neg]
    ring
  have Oti : ∀ i, ∫ q, vt i q * yi q ∂F = 0 := fun i => integral_odd_of_map hT ((mt i).mul mi) fun q => by
    simp only [hyi, (hTv q).1, (hTv q).2.1, (hTv q).2.2 i, resOdd_neg]
    ring
  have hpoisson : -b * (φ * M0 - a * M1) = lam ^ 2 * k ^ 2 * φ := by rw [ha, hφ]; ring
  have hampere : lam ^ 2 * (s ^ 2 + k ^ 2) * a = -b * (φ * M1 - a * M2) - a * D := by rw [hφ]; linear_combination hdet
  refine ⟨s, hs, fun q => (yr q : ℂ) + Complex.I * yi q, a, Complex.I * k * φ, by exact_mod_cast ha0.ne', ?_⟩
  refine ⟨(Lr.ofReal (K := ℂ)).add ((Li.ofReal (K := ℂ)).const_mul Complex.I), Eventually.of_forall fun q => ?_, fun i => by simp, ?_, ?_, fun i => ?_, ?_⟩
  · have hd : ((s : ℂ) ^ 2 + (k * v0 q) ^ 2) ≠ 0 := by
      have : s ^ 2 + (k * v0 q) ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    have hres : ((s : ℂ) + Complex.I * k * v0 q) * ((k * v0 q) ^ 2 / (s ^ 2 + (k * v0 q) ^ 2) + Complex.I * (s * (k * v0 q) / (s ^ 2 + (k * v0 q) ^ 2)))
        = Complex.I * (k * v0 q) := by
      rw [show ((k : ℂ) * v0 q) ^ 2 / (s ^ 2 + (k * v0 q) ^ 2) + Complex.I * (s * (k * v0 q) / (s ^ 2 + (k * v0 q) ^ 2))
        = ((k * v0 q) ^ 2 + Complex.I * (s * (k * v0 q))) / (s ^ 2 + (k * v0 q) ^ 2) by ring, mul_div_assoc', div_eq_iff hd]
      linear_combination (s : ℂ) * (k * v0 q) ^ 2 * Complex.I_sq
    simp only [hyr, hyi, resEven, resOdd, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    push_cast
    linear_combination (-(b : ℂ) * (φ - vz q * a)) * hres
  · rw [integral_vel_mul_parts hz Lr Li, Ez, Oz, Complex.ofReal_zero, mul_zero, add_zero]
    exact_mod_cast hampere
  · rw [integral_vel_mul_parts h0 Lr Li, Ox, Ex, hpoisson]
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    push_cast
    field_simp
    ring
  · rw [integral_vel_mul_parts (ht i) Lr Li, Otr, Oti]
    simp
  · have h := integral_vel_mul_parts L1 Lr Li
    rw [E0, O0, hpoisson] at h
    simp only [Complex.ofReal_one, one_mul] at h
    rw [h]
    push_cast
    linear_combination (lam : ℂ) ^ 2 * k ^ 2 * φ * Complex.I_sq

end Abstract

/-! ### The uniform state -/

section Uniform

variable {d : ℕ} {ε h k : Mom d → ℝ → ℝ} {b : ℝ} {g : Measure ℝ}

/-- The density of the uniform state with respect to `g(dP) dw`. -/
noncomputable def uniformDensity (ε : Mom d → ℝ → ℝ) (b : ℝ) (q : ℝ × Mom d) : ℝ := Real.exp (-b * ε q.2 q.1) / partitionFn volume ε b q.1

theorem measurable_uniformDensity (hε : EnergyLaw volume ε b) : Measurable (uniformDensity ε b) :=
  ((hε.measurable.comp measurable_swap).const_mul (-b)).exp.div (hε.measurable_partitionFn.comp measurable_fst)

theorem uniformDensity_nonneg (hε : EnergyLaw volume ε b) (q : ℝ × Mom d) : 0 ≤ uniformDensity ε b q :=
  div_nonneg (Real.exp_pos _).le (hε.partitionFn_pos _).le

theorem lintegral_uniformDensity (hε : EnergyLaw volume ε b) (P : ℝ) : ∫⁻ w, ENNReal.ofReal (uniformDensity ε b (P, w)) = 1 := by
  have hi : Integrable (fun w => uniformDensity ε b (P, w)) := (hε.integrable_exp P).div_const (partitionFn volume ε b P)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => uniformDensity_nonneg hε _)]
  have : ∫ w, uniformDensity ε b (P, w) = 1 := by
    simp only [uniformDensity]
    rw [integral_div]
    exact div_self (hε.partitionFn_pos P).ne'
  rw [this, ENNReal.ofReal_one]

/-- The canonical momentum has the distribution `g`. -/
theorem measurePreserving_uniformState_fst (hε : EnergyLaw volume ε b) [SFinite g] : MeasurePreserving Prod.fst (uniformState ε b g) g := by
  refine ⟨measurable_fst, ?_⟩
  ext s hs
  have hm := (measurable_uniformDensity hε).ennreal_ofReal
  change (((g.prod volume).withDensity fun q => ENNReal.ofReal (uniformDensity ε b q)).map Prod.fst) s = g s
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs), ← lintegral_indicator (measurable_fst hs),
    lintegral_prod _ (hm.indicator (measurable_fst hs)).aemeasurable, ← lintegral_indicator_one hs]
  refine lintegral_congr fun P => ?_
  by_cases hP : P ∈ s
  · simp [Set.indicator, hP, lintegral_uniformDensity hε P]
  · simp [Set.indicator, hP]

theorem uniformState_isProbability (hε : EnergyLaw volume ε b) [IsProbabilityMeasure g] : IsProbabilityMeasure (uniformState ε b g) := by
  have h1 := (measurePreserving_uniformState_fst (g := g) hε).measure_preimage MeasurableSet.univ.nullMeasurableSet
  exact ⟨by simpa using h1⟩

theorem integral_uniformState_fst (hε : EnergyLaw volume ε b) [SFinite g] {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ q, φ q.1 ∂uniformState ε b g = ∫ P, φ P ∂g := by
  conv_rhs => rw [← (measurePreserving_uniformState_fst (g := g) hε).map_eq]
  exact (integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable).symm

theorem integrable_uniformState_iff (hε : EnergyLaw volume ε b) {φ : ℝ × Mom d → ℝ} :
    Integrable φ (uniformState ε b g) ↔ Integrable (fun q => uniformDensity ε b q * φ q) (g.prod volume) := by
  have h1 := integrable_withDensity_iff_integrable_smul' (μ := g.prod (volume : Measure (Mom d))) (g := φ) (measurable_uniformDensity hε).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simp only [ENNReal.toReal_ofReal (uniformDensity_nonneg hε _), smul_eq_mul] at h1
  exact h1

/-- An integral over the uniform state, first over `w` and then over `P`. -/
theorem integral_uniformState (hε : EnergyLaw volume ε b) [SFinite g] {φ : ℝ × Mom d → ℝ} (hi : Integrable φ (uniformState ε b g)) :
    ∫ q, φ q ∂uniformState ε b g = ∫ P, (∫ w, uniformDensity ε b (P, w) * φ (P, w)) ∂g := by
  have h1 := integral_withDensity_eq_integral_toReal_smul (μ := g.prod (volume : Measure (Mom d))) (measurable_uniformDensity hε).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ
  simp only [ENNReal.toReal_ofReal (uniformDensity_nonneg hε _), smul_eq_mul] at h1
  exact h1.trans (integral_prod _ ((integrable_uniformState_iff hε).1 hi))

/-- A function of `|w|` and `p`. -/
def IsRadial (f : Mom d → ℝ → ℝ) : Prop := ∀ w w' p, ‖w‖ = ‖w'‖ → f w p = f w' p

theorem measurePreserving_uniformState (hε : EnergyLaw volume ε b) (hr : IsRadial ε) [SFinite g] (T : Mom d ≃ₗᵢ[ℝ] Mom d) :
    MeasurePreserving (fun q : ℝ × Mom d => (q.1, T q.2)) (uniformState ε b g) (uniformState ε b g) := by
  have h1 : MeasurePreserving (fun q : ℝ × Mom d => (q.1, T q.2)) (g.prod volume) (g.prod volume) := (MeasurePreserving.id g).prod T.measurePreserving
  have hm := (measurable_uniformDensity hε).ennreal_ofReal
  have hinv : ∀ q : ℝ × Mom d, uniformDensity ε b (q.1, T q.2) = uniformDensity ε b q := fun q => by
    simp only [uniformDensity, hr (T q.2) q.2 q.1 (T.norm_map _)]
  refine ⟨h1.measurable, ?_⟩
  ext s hs
  change (((g.prod volume).withDensity fun q => ENNReal.ofReal (uniformDensity ε b q)).map _) s
    = ((g.prod volume).withDensity fun q => ENNReal.ofReal (uniformDensity ε b q)) s
  rw [Measure.map_apply h1.measurable hs, withDensity_apply _ (h1.measurable hs), withDensity_apply _ hs, ← h1.setLIntegral_comp_preimage hs hm]
  simp only [hinv]

/-- The reflection of the component `w 0`. -/
noncomputable def flipZero (n : ℕ) : Mom (n + 1) ≃ₗᵢ[ℝ] Mom (n + 1) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipZero_zero (n : ℕ) (w : Mom (n + 1)) : flipZero n w 0 = -w 0 := by
  simp [flipZero, LinearIsometryEquiv.piLpCongrRight_apply]

theorem flipZero_succ (n : ℕ) (w : Mom (n + 1)) (i : Fin n) : flipZero n w i.succ = w i.succ := by
  simp [flipZero, LinearIsometryEquiv.piLpCongrRight_apply, Fin.succ_ne_zero]

theorem ae_coord_ne_zero (n : ℕ) : ∀ᵐ w : Mom (n + 1), w 0 ≠ 0 := by
  have h1 : (LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) : Mom (n + 1) →L[ℝ] ℝ).toLinearMap) ≠ ⊤ := fun h => by
    have h2 : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1)) : Mom (n + 1) →L[ℝ] ℝ).toLinearMap := by
      rw [h]; trivial
    simp at h2
  have h3 := Measure.addHaar_submodule (volume : Measure (Mom (n + 1))) _ h1
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) h3
  simpa using hw

theorem Kinetic.deriv_velZ (hK : Kinetic ε h k) (w : Mom d) (p : ℝ) : deriv (velZ ε w) p = h w p + p * (p * k w p) := by
  have h1 : velZ ε w = fun p => p * h w p := funext fun p => hK.velZ_eq w p
  rw [h1]
  exact ((hasDerivAt_id p).mul (hK.deriv_h_p w p)).deriv.trans (by simp)

theorem Kinetic.continuous_velZ_prod (hK : Kinetic ε h k) : Continuous fun q : ℝ × Mom d => velZ ε q.2 q.1 := by
  simp only [hK.velZ_eq]
  exact continuous_fst.mul (hK.cont_h.comp continuous_swap)

theorem Kinetic.continuous_velW_prod (hK : Kinetic ε h k) (i : Fin d) : Continuous fun q : ℝ × Mom d => velW ε i q.2 q.1 := by
  simp only [hK.velW_eq]
  exact (by fun_prop : Continuous fun q : ℝ × Mom d => q.2 i).mul (hK.cont_h.comp continuous_swap)

theorem Kinetic.continuous_deriv_velZ (hK : Kinetic ε h k) : Continuous fun q : ℝ × Mom d => deriv (velZ ε q.2) q.1 := by
  simp only [hK.deriv_velZ]
  exact (hK.cont_h.comp continuous_swap).add (continuous_fst.mul (continuous_fst.mul (hK.cont_k.comp continuous_swap)))

end Uniform

/-! ### Relativistic beams -/

section Beam

variable {d : ℕ} {b : ℝ}

/-- `exp (-b ε(w, P) + b u P)`, the beam with drift `u` without its normalization. -/
noncomputable def beamWeight (b u : ℝ) (w : Mom d) (P : ℝ) : ℝ := Real.exp (-b * energyRel w P + b * u * P)

theorem beamWeight_pos (b u : ℝ) (w : Mom d) (P : ℝ) : 0 < beamWeight b u w P := Real.exp_pos _

theorem continuous_beamWeight (b u : ℝ) : Continuous fun q : ℝ × Mom d => beamWeight b u q.2 q.1 := by
  unfold beamWeight energyRel
  fun_prop

theorem integrable_beamWeight (hb : 0 < b) {u : ℝ} (hu : |u| < 1) (w : Mom d) : Integrable (beamWeight b u w) := by
  have h1 := (integrable_exp_neg_norm (volume : Measure ℝ) (mul_pos hb (sub_pos.2 hu))).const_mul (Real.exp b)
  refine h1.mono' ((continuous_beamWeight b u).comp (by fun_prop : Continuous fun P : ℝ => (P, w))).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
  rw [Real.norm_of_nonneg (beamWeight_pos b u w P).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := (energyLaw_Rel d hb).moment w P
  have h3 : u * P ≤ |u| * |P| := by rw [← abs_mul]; exact le_abs_self _
  rw [Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le, mul_le_mul_of_nonneg_left h3 hb.le]

theorem integrable_beamWeight_prod (hb : 0 < b) {u : ℝ} (hu : |u| < 1) :
    Integrable (fun q : ℝ × Mom d => beamWeight b u q.2 q.1) (volume.prod volume) := by
  have hε := energyLaw_Rel d hb
  have hform : ∀ (P : ℝ) (w : Mom d), beamWeight b u w P = Real.exp (-b * energyRel w P) * Real.exp (b * u * P) := fun P w => Real.exp_add _ _
  rw [integrable_prod_iff (continuous_beamWeight b u).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun P => ?_, ?_⟩
  · simp only [hform]
    exact (hε.integrable_exp P).mul_const _
  · refine (beamFinite_Rel d hb hu).congr (Eventually.of_forall fun P => ?_)
    simp only [Real.norm_of_nonneg (beamWeight_pos b u _ _).le]
    simp only [hform]
    rw [integral_mul_const]
    rfl

theorem integral_beamWeight (hb : 0 < b) {u : ℝ} (hu : |u| < 1) :
    ∫ w : Mom d, ∫ P, beamWeight b u w P = beamNorm (volume : Measure (Mom d)) energyRel b u := by
  rw [← integral_integral_swap (f := fun (P : ℝ) (w : Mom d) => beamWeight b u w P) (integrable_beamWeight_prod hb hu)]
  refine integral_congr_ae (Eventually.of_forall fun P => ?_)
  simp only [beamWeight, Real.exp_add]
  rw [integral_mul_const]
  rfl

theorem velZ_Rel (w : Mom d) (p : ℝ) : velZ energyRel w p = p * (1 / lorentz w p) := kinetic_Rel.velZ_eq w p

theorem hasDerivAt_velZ_Rel (w : Mom d) (p : ℝ) : HasDerivAt (velZ energyRel w) (deriv (velZ energyRel w) p) p := by
  refine DifferentiableAt.hasDerivAt ?_
  have h1 : velZ energyRel w = fun p => p * (1 / lorentz w p) := funext fun p => velZ_Rel w p
  rw [h1]
  exact ((hasDerivAt_id p).mul (kinetic_Rel.deriv_h_p w p)).differentiableAt

theorem abs_velZ_Rel_le (w : Mom d) (p : ℝ) : |velZ energyRel w p| ≤ 1 := by
  have hγ := lorentz_pos w p
  have h1 : |p| ≤ lorentz w p := Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖w‖])
  rw [velZ_Rel, abs_mul, abs_of_pos (one_div_pos.2 hγ), mul_one_div]
  exact (div_le_one hγ).2 h1

theorem abs_velW_Rel_le (i : Fin d) (w : Mom d) (p : ℝ) : |velW energyRel i w p| ≤ 1 := by
  have hγ := lorentz_pos w p
  have h1 : |w i| ≤ lorentz w p := (abs_coord_le i w).trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
  rw [kinetic_Rel.velW_eq, abs_mul, abs_of_pos (one_div_pos.2 hγ), mul_one_div]
  exact (div_le_one hγ).2 h1

theorem deriv_velZ_Rel (w : Mom d) (p : ℝ) : deriv (velZ energyRel w) p = 1 / lorentz w p * (1 - velZ energyRel w p ^ 2) := by
  rw [kinetic_Rel.deriv_velZ, velZ_Rel]
  have := (lorentz_pos w p).ne'
  field_simp
  ring

theorem deriv_velZ_Rel_mem (w : Mom d) (p : ℝ) : 0 ≤ deriv (velZ energyRel w) p ∧ deriv (velZ energyRel w) p ≤ 1 := by
  have h1 := (sq_le_one_iff_abs_le_one _).2 (abs_velZ_Rel_le w p)
  have h2 : 1 / lorentz w p ≤ 1 := kinetic_Rel.h_le_one w p
  have h3 : 0 ≤ 1 / lorentz w p := kinetic_Rel.h_nonneg w p
  rw [deriv_velZ_Rel]
  constructor
  · exact mul_nonneg h3 (by linarith)
  · nlinarith [sq_nonneg (velZ energyRel w p)]

theorem hasDerivAt_beamWeight (b u : ℝ) (w : Mom d) (p : ℝ) :
    HasDerivAt (beamWeight b u w) (-b * (velZ energyRel w p - u) * beamWeight b u w p) p := by
  have h1 : HasDerivAt (energyRel w) (velZ energyRel w p) p := by
    rw [velZ_Rel]
    exact kinetic_Rel.deriv_ε_p w p
  have h2 := ((h1.const_mul (-b)).add ((hasDerivAt_id p).const_mul (b * u))).exp
  refine h2.congr_deriv ?_
  simp only [beamWeight, Pi.add_apply, id]
  ring

theorem integrable_mul_beamWeight (hb : 0 < b) {u : ℝ} (hu : |u| < 1) (w : Mom d) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Integrable fun p => f p * beamWeight b u w p :=
  (integrable_beamWeight hb hu w).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hC)

theorem continuous_velZ_Rel (w : Mom d) : Continuous (velZ energyRel w) :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_velZ_Rel w p).continuousAt

theorem continuous_deriv_velZ_Rel (w : Mom d) : Continuous (deriv (velZ energyRel w)) := by
  have h1 : Continuous fun p => 1 / lorentz w p := continuous_iff_continuousAt.2 fun p => (kinetic_Rel.deriv_h_p w p).continuousAt
  rw [show deriv (velZ energyRel w) = fun p => 1 / lorentz w p * (1 - velZ energyRel w p ^ 2) from funext fun p => deriv_velZ_Rel w p]
  exact h1.mul (continuous_const.sub ((continuous_velZ_Rel w).pow 2))

/-- The mean velocity of a beam is `u`, at every `w`. -/
theorem integral_velZ_beamWeight (hb : 0 < b) {u : ℝ} (hu : |u| < 1) (w : Mom d) :
    ∫ P, velZ energyRel w P * beamWeight b u w P = u * ∫ P, beamWeight b u w P := by
  have i0 := integrable_beamWeight hb hu w
  have i1 := integrable_mul_beamWeight hb hu w (continuous_velZ_Rel w) (abs_velZ_Rel_le w)
  have h1 : ∀ P, -b * (velZ energyRel w P - u) * beamWeight b u w P = -b * (velZ energyRel w P * beamWeight b u w P) + b * u * beamWeight b u w P :=
    fun P => by ring
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_beamWeight b u w)
    (((i1.const_mul (-b)).add (i0.const_mul (b * u))).congr (Eventually.of_forall fun P => (h1 P).symm)) i0
  simp only [h1] at h2
  rw [integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h3 : b * ((∫ P, velZ energyRel w P * beamWeight b u w P) - u * ∫ P, beamWeight b u w P) = 0 := by linear_combination -h2
  linarith [(mul_eq_zero.1 h3).resolve_left hb.ne']

/-- Integration by parts in `P`: `∫ (∂_p v_z - b v_z²) = -b u²` for a beam, at every `w`. -/
theorem integral_shift_beamWeight (hb : 0 < b) {u : ℝ} (hu : |u| < 1) (w : Mom d) :
    ∫ P, (deriv (velZ energyRel w) P - b * velZ energyRel w P ^ 2) * beamWeight b u w P = -b * u ^ 2 * ∫ P, beamWeight b u w P := by
  have hsq : ∀ p, |velZ energyRel w p ^ 2| ≤ 1 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).2 (abs_velZ_Rel_le w p)
  have i1 := integrable_mul_beamWeight hb hu w (continuous_velZ_Rel w) (abs_velZ_Rel_le w)
  have i2 : Integrable fun P => velZ energyRel w P ^ 2 * beamWeight b u w P := integrable_mul_beamWeight hb hu w ((continuous_velZ_Rel w).pow 2) hsq
  have i3 := integrable_mul_beamWeight hb hu w (continuous_deriv_velZ_Rel w) (C := 1) fun p => by
    rw [abs_of_nonneg (deriv_velZ_Rel_mem w p).1]
    exact (deriv_velZ_Rel_mem w p).2
  have i4 : Integrable fun P => deriv (velZ energyRel w) P * beamWeight b u w P - b * (velZ energyRel w P ^ 2 * beamWeight b u w P) :=
    i3.sub (i2.const_mul b)
  have hd : ∀ P, HasDerivAt (fun P => velZ energyRel w P * beamWeight b u w P)
      ((deriv (velZ energyRel w) P * beamWeight b u w P - b * (velZ energyRel w P ^ 2 * beamWeight b u w P))
        + b * u * (velZ energyRel w P * beamWeight b u w P)) P := fun P =>
    ((hasDerivAt_velZ_Rel w P).mul (hasDerivAt_beamWeight b u w P)).congr_deriv (by ring)
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable hd (i4.add (i1.const_mul (b * u))) i1
  rw [integral_add i4 (i1.const_mul (b * u)), integral_const_mul, integral_velZ_beamWeight hb hu w] at h2
  have h4 : ∀ P, (deriv (velZ energyRel w) P - b * velZ energyRel w P ^ 2) * beamWeight b u w P
      = deriv (velZ energyRel w) P * beamWeight b u w P - b * (velZ energyRel w P ^ 2 * beamWeight b u w P) := fun P => by ring
  simp only [h4]
  linear_combination h2

/-- The average over the uniform state of beams is the average over the drift velocities `u` of the averages over each beam. -/
theorem integral_uniformState_beams (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| < 1) {φ : ℝ × Mom d → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ q, |φ q| ≤ C) {c : ℝ → ℝ}
    (hc : ∀ u, |u| < 1 → ∀ w, ∫ P, φ (P, w) * beamWeight b u w P = c u * ∫ P, beamWeight b u w P) :
    ∫ q, φ q ∂uniformState energyRel b (beamMomentum (volume : Measure (Mom d)) energyRel b ν) = ∫ u, c u ∂ν := by
  have hε := energyLaw_Rel d hb
  have hν' : ∀ᵐ u ∂ν, BeamFinite (volume : Measure (Mom d)) energyRel b u := hν.mono fun u hu => beamFinite_Rel d hb hu
  have := beamMomentum_isProbability hε hν'
  have := uniformState_isProbability (g := beamMomentum (volume : Measure (Mom d)) energyRel b ν) hε
  have hi : Integrable φ (uniformState energyRel b (beamMomentum (volume : Measure (Mom d)) energyRel b ν)) :=
    Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hj := (integrable_uniformState_iff hε).1 hi
  have hmΦ : Measurable fun P : ℝ => ∫ w : Mom d, uniformDensity energyRel b (P, w) * φ (P, w) :=
    ((measurable_uniformDensity hε).mul hφ).stronglyMeasurable.integral_prod_right.measurable
  rw [integral_uniformState hε hi, (integral_beamMomentum hε hmΦ hj.integral_prod_left).2]
  refine integral_congr_ae ?_
  filter_upwards [hν] with u hu
  have hN := beamNorm_pos hε (beamFinite_Rel d hb hu)
  have h1 : ∀ P, beamDensity (volume : Measure (Mom d)) energyRel b u P * ∫ w : Mom d, uniformDensity energyRel b (P, w) * φ (P, w)
      = (beamNorm (volume : Measure (Mom d)) energyRel b u)⁻¹ * ∫ w : Mom d, φ (P, w) * beamWeight b u w P := fun P => by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hZ := (hε.partitionFn_pos P).ne'
    simp only [beamDensity, uniformDensity, beamWeight, Real.exp_add]
    field_simp
  have h2 : Integrable (fun q : ℝ × Mom d => φ q * beamWeight b u q.2 q.1) (volume.prod volume) :=
    (integrable_beamWeight_prod hb hu).bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)
  simp only [h1]
  rw [integral_const_mul, integral_integral_swap (f := fun (P : ℝ) (w : Mom d) => φ (P, w) * beamWeight b u w P) h2]
  simp only [hc u hu]
  rw [integral_const_mul, integral_beamWeight hb hu]
  field_simp

end Beam

/-! ### Modes about a uniform state -/

section Modes

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b lam S : ℝ} {g : Measure ℝ}

/-- What the linear threshold uses about a uniform state. `S` is the threshold value of `(k λ)²`. -/
structure UniformFacts (n : ℕ) (ε : Mom (n + 1) → ℝ → ℝ) (b : ℝ) (g : Measure ℝ) (S : ℝ) : Prop where
  prob : IsProbabilityMeasure (uniformState ε b g)
  refl : Reflections (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) (fun (i : Fin n) q => velW ε (Fin.succ i) q.2 q.1)
  meas_w : ∀ j, Measurable fun q : ℝ × Mom (n + 1) => velW ε j q.2 q.1
  meas_z : Measurable fun q : ℝ × Mom (n + 1) => velZ ε q.2 q.1
  mem_w : ∀ j, MemLp (fun q => velW ε j q.2 q.1) 2 (uniformState ε b g)
  mem_z : MemLp (fun q => velZ ε q.2 q.1) 2 (uniformState ε b g)
  shift : Integrable (fun q => deriv (velZ ε q.2) q.1) (uniformState ε b g)
  shift_nonneg : 0 ≤ ∫ q, deriv (velZ ε q.2) q.1 ∂uniformState ε b g
  ne_zero : ∀ᵐ q ∂uniformState ε b g, velW ε 0 q.2 q.1 ≠ 0
  mean_z : ∫ q, velZ ε q.2 q.1 ∂uniformState ε b g = 0
  source : b * ∫ q, velZ ε q.2 q.1 ^ 2 ∂uniformState ε b g - ∫ q, deriv (velZ ε q.2) q.1 ∂uniformState ε b g = S

theorem IsMode.modeEqs {κ : ℝ} {σ : ℂ} {y : ℝ × Mom (n + 1) → ℂ} {a ex : ℂ} {et bt : Fin n → ℂ} (hm : IsMode ε b g lam κ σ y a ex et bt) :
    ModeEqs (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) (fun (i : Fin n) q => velW ε (Fin.succ i) q.2 q.1)
      (∫ q, deriv (velZ ε q.2) q.1 ∂uniformState ε b g) b lam κ σ y a ex et bt :=
  ⟨hm.square_integrable, hm.vlasov, hm.faraday, by rw [hm.ampere_z, integral_complex_ofReal], hm.ampere_x, hm.ampere_t, hm.gauss⟩

theorem ModeEqs.isMode (hU : UniformFacts n ε b g S) {κ : ℝ} {σ : ℂ} {y : ℝ × Mom (n + 1) → ℂ} {a ex : ℂ} {et bt : Fin n → ℂ}
    (hm : ModeEqs (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) (fun (i : Fin n) q => velW ε (Fin.succ i) q.2 q.1)
      (∫ q, deriv (velZ ε q.2) q.1 ∂uniformState ε b g) b lam κ σ y a ex et bt) : IsMode ε b g lam κ σ y a ex et bt := by
  have := hU.prob
  exact ⟨hm.mem, hm.mem.integrable one_le_two, ⟨integrable_vel_mul hU.mem_z hm.mem, fun j => integrable_vel_mul (hU.mem_w j) hm.mem⟩, hU.shift,
    hm.vlasov, hm.faraday, by rw [hm.ampere_z, integral_complex_ofReal], hm.ampere_x, hm.ampere_t, hm.gauss⟩

/-- Below or at the threshold of the wavenumber `κ`, and for `κ = 0`, there is no growing mode. -/
theorem UniformFacts.no_mode (hU : UniformFacts n ε b g S) (hb : 0 < b) (hlam : 0 < lam) {κ : ℝ} (hκ : κ = 0 ∨ S ≤ (κ * lam) ^ 2) {σ : ℂ}
    (hσ : 0 < σ.re) : ¬ HasMode n ε b g lam κ σ := by
  rintro ⟨y, a, ex, et, bt, hm, hne⟩
  refine hne (hm.modeEqs.eq_zero (hU.refl.velocities (hU.meas_w 0) hU.meas_z (fun i => hU.meas_w _) (hU.mem_w 0) hU.mem_z fun i => hU.mem_w _)
    hb hlam hσ hU.shift_nonneg ?_)
  rwa [hU.source]

theorem UniformFacts.threshold (hU : UniformFacts n ε b g S) (hb : 0 < b) (hlam : 0 < lam) {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n ε b g lam κ σ) ↔ (κ * lam) ^ 2 < S := by
  constructor
  · rintro ⟨σ, hσ, hm⟩
    by_contra hcon
    exact hU.no_mode hb hlam (Or.inr (not_lt.1 hcon)) (by simpa using hσ) hm
  · intro hthr
    have := hU.prob
    rw [← hU.source] at hthr
    obtain ⟨s, hs, y, a, ex, ha, hm⟩ := exists_modeEqs hU.refl (hU.meas_w 0) hU.meas_z (fun i => hU.meas_w _) (hU.mem_w 0) hU.mem_z (fun i => hU.mem_w _)
      hb hlam hκ hU.ne_zero hU.mean_z hthr
    exact ⟨s, hs, y, a, ex, 0, 0, hm.isMode hU, fun h => ha h.2.1⟩

theorem UniformFacts.stable (hU : UniformFacts n ε b g S) (hb : 0 < b) (hlam : 0 < lam) {k₁ : ℝ} (hthr : S ≤ (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ}
    (hσ : 0 < σ.re) : ¬ HasMode n ε b g lam (j * k₁) σ := by
  refine hU.no_mode hb hlam ?_ hσ
  rcases eq_or_ne j 0 with rfl | hj
  · left; simp
  · right
    have h0 : (0 : ℤ) < j ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast h0
    calc S ≤ (k₁ * lam) ^ 2 := hthr
      _ ≤ (j : ℝ) ^ 2 * (k₁ * lam) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
      _ = (j * k₁ * lam) ^ 2 := by ring

theorem uniform_reflections (hε : EnergyLaw volume ε b) (hK : Kinetic ε h k) (hrε : IsRadial ε) (hrh : IsRadial h) [SFinite g] :
    Reflections (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) (fun (i : Fin n) q => velW ε (Fin.succ i) q.2 q.1) := by
  refine ⟨⟨_, measurePreserving_uniformState hε hrε (flipZero n), fun q => ?_⟩, ⟨_, measurePreserving_uniformState hε hrε (LinearIsometryEquiv.neg ℝ), fun q => ?_⟩⟩
  · have h1 := hrh (flipZero n q.2) q.2 q.1 ((flipZero n).norm_map _)
    simp only [hK.velW_eq, hK.velZ_eq, h1, flipZero_zero, flipZero_succ]
    simp
  · have h1 := hrh (LinearIsometryEquiv.neg ℝ q.2) q.2 q.1 ((LinearIsometryEquiv.neg ℝ).norm_map _)
    simp only [hK.velW_eq, hK.velZ_eq, h1]
    simp

theorem uniform_velW_ne_zero (hK : Kinetic ε h k) (hpos : ∀ w p, 0 < h w p) [SFinite g] : ∀ᵐ q ∂uniformState ε b g, velW ε 0 q.2 q.1 ≠ 0 := by
  have h1 : ∀ᵐ q ∂g.prod (volume : Measure (Mom (n + 1))), q.2 0 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (ae_coord_ne_zero n)
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h1] with q hq
  rw [hK.velW_eq]
  exact mul_ne_zero hq (hpos _ _).ne'

end Modes

/-! ### The two kinetic energies -/

theorem isRadial_energyNR (d : ℕ) : IsRadial (energyNR (d := d)) := fun w w' p hw => by simp only [energyNR, hw]

theorem isRadial_energyRel (d : ℕ) : IsRadial (energyRel (d := d)) := fun w w' p hw => by simp only [energyRel, hw]

theorem isRadial_lorentz_inv (d : ℕ) : IsRadial (d := d) fun w p => 1 / lorentz w p := fun w w' p hw => by simp only [lorentz, hw]

theorem uniformDensity_NR (d : ℕ) (b : ℝ) (q : ℝ × Mom d) :
    uniformDensity energyNR b q = (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * Real.exp (-(b / 2) * ‖q.2‖ ^ 2) := by
  have h1 : Real.exp (-b * energyNR q.2 q.1) = Real.exp (-(b / 2) * q.1 ^ 2) * Real.exp (-(b / 2) * ‖q.2‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    unfold energyNR
    ring
  rw [uniformDensity, partitionFn_NR d b q.1, h1, mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_inv_mul]

theorem memLp_coord_NR {d : ℕ} {b : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g] (j : Fin d) :
    MemLp (fun q : ℝ × Mom d => q.2 j) 2 (uniformState energyNR b g) := by
  have hc : Continuous fun q : ℝ × Mom d => q.2 j := by fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable, integrable_uniformState_iff (energyLaw_NR d hb)]
  have h1 : Integrable fun w : Mom d => (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹ * Real.exp (-(b / 2) * ‖w‖ ^ 2) * w j ^ 2 := by
    refine ((integrable_sq_gauss d (half_pos hb)).const_mul (partitionFn (volume : Measure (Mom d)) energyNR b 0)⁻¹).mono (by fun_prop)
      (Eventually.of_forall fun w => ?_)
    have hZ := (energyLaw_NR d hb).partitionFn_pos 0
    have h2 : w j ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le j w) 2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  refine ((integrable_const (1 : ℝ)).mul_prod h1).congr (Eventually.of_forall fun q => ?_)
  simp only [uniformDensity_NR, one_mul]

theorem uniformFacts_NR (n : ℕ) {b : ℝ} (hb : 0 < b) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) :
    UniformFacts n energyNR b g (b * ∫ P, P ^ 2 ∂g - 1) := by
  have hε := energyLaw_NR (n + 1) hb
  have hK := kinetic_NR (d := n + 1)
  have hp := uniformState_isProbability (g := g) hε
  have hz : ∀ (w : Mom (n + 1)) p, velZ energyNR w p = p := fun w p => by rw [hK.velZ_eq, mul_one]
  have hw : ∀ i (w : Mom (n + 1)) p, velW energyNR i w p = w i := fun i w p => by rw [hK.velW_eq, mul_one]
  have hd : ∀ (w : Mom (n + 1)) p, deriv (velZ energyNR w) p = 1 := fun w p => by rw [hK.deriv_velZ]; simp
  have hfst := measurePreserving_uniformState_fst (g := g) hε
  refine ⟨hp, uniform_reflections hε hK (isRadial_energyNR _) (fun _ _ _ _ => rfl), fun j => (hK.continuous_velW_prod j).measurable, hK.continuous_velZ_prod.measurable,
    fun j => ?_, ?_, ?_, ?_, uniform_velW_ne_zero hK fun _ _ => one_pos, ?_, ?_⟩
  · simp only [hw]
    exact memLp_coord_NR hb j
  · simp only [hz]
    exact ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hg2).comp_measurePreserving hfst
  · simp only [hd]
    exact integrable_const _
  · simp [hd]
  · simp only [hz]
    exact (integral_uniformState_fst hε measurable_id).trans hg0
  · simp only [hz, hd]
    rw [integral_uniformState_fst hε (φ := fun P => P ^ 2) (by fun_prop)]
    simp

theorem uniformFacts_Rel (n : ℕ) {b : ℝ} (hb : 0 < b) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, |u| < 1) (hν0 : ∫ u, u ∂ν = 0) :
    UniformFacts n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) (b * ∫ u, u ^ 2 ∂ν) := by
  have hε := energyLaw_Rel (n + 1) hb
  have hK := kinetic_Rel (d := n + 1)
  have := beamMomentum_isProbability hε (hν.mono fun u hu => beamFinite_Rel (n + 1) hb hu)
  have hp := uniformState_isProbability (g := beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) hε
  have mz := (hK.continuous_velZ_prod).measurable
  have md := (hK.continuous_deriv_velZ).measurable
  have hsq : ∀ (w : Mom (n + 1)) p, velZ energyRel w p ^ 2 ≤ 1 := fun w p => (sq_le_one_iff_abs_le_one _).2 (abs_velZ_Rel_le w p)
  have memz : MemLp (fun q : ℝ × Mom (n + 1) => velZ energyRel q.2 q.1) 2 (uniformState energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν)) :=
    MemLp.of_bound mz.aestronglyMeasurable 1 (Eventually.of_forall fun q => abs_velZ_Rel_le _ _)
  have ishift : Integrable (fun q : ℝ × Mom (n + 1) => deriv (velZ energyRel q.2) q.1)
      (uniformState energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν)) :=
    Integrable.of_bound md.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (deriv_velZ_Rel_mem _ _).1]
      exact (deriv_velZ_Rel_mem _ _).2)
  refine ⟨hp, uniform_reflections hε hK (isRadial_energyRel _) (isRadial_lorentz_inv _), fun j => (hK.continuous_velW_prod j).measurable, mz,
    fun j => MemLp.of_bound (hK.continuous_velW_prod j).aestronglyMeasurable 1 (Eventually.of_forall fun q => abs_velW_Rel_le _ _ _), memz, ishift,
    integral_nonneg fun q => (deriv_velZ_Rel_mem _ _).1, uniform_velW_ne_zero hK fun w p => one_div_pos.2 (lorentz_pos w p), ?_, ?_⟩
  · rw [integral_uniformState_beams hb hν mz (C := 1) (fun q => abs_velZ_Rel_le _ _) (c := fun u => u) fun u hu w => integral_velZ_beamWeight hb hu w]
    exact hν0
  · have h1 := integral_uniformState_beams (d := n + 1) hb hν (φ := fun q => deriv (velZ energyRel q.2) q.1 - b * velZ energyRel q.2 q.1 ^ 2)
      (md.sub ((mz.pow_const 2).const_mul b)) (C := 1 + b) (fun q => by
        have h2 := deriv_velZ_Rel_mem q.2 q.1
        have h3 := hsq q.2 q.1
        have h4 : 0 ≤ velZ energyRel q.2 q.1 ^ 2 := sq_nonneg _
        rw [abs_le]
        constructor <;> nlinarith) (c := fun u => -b * u ^ 2) fun u hu w => integral_shift_beamWeight hb hu w
    rw [integral_sub ishift (memz.integrable_sq.const_mul b), integral_const_mul, integral_const_mul] at h1
    linear_combination -h1

/-! ### The linear threshold -/

section Linear

variable (n : ℕ) {b lam : ℝ}

/-- **Linear threshold, nonrelativistic electrons with any distribution `g` of the canonical momentum** of mean zero and finite second moment.
For the beams of Theorem 2, `b E[P²] - 1 = b ⟨u²⟩`. For cold beams and for Theorem 19 it is `s - 1`. -/
theorem linear_threshold_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyNR b g lam k σ) ↔ (k * lam) ^ 2 < b * ∫ P, P ^ 2 ∂g - 1 :=
  (uniformFacts_NR n hb hg2 hg0).threshold hb hlam hk

/-- At and above the threshold for the smallest wavenumber `k₁` of the box no mode grows, for real or complex `σ`. -/
theorem linear_stable_nonrelativistic (hb : 0 < b) (hlam : 0 < lam) {g : Measure ℝ} [IsProbabilityMeasure g] (hg2 : Integrable (fun P => P ^ 2) g)
    (hg0 : ∫ P, P ∂g = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ P, P ^ 2 ∂g - 1 ≤ (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ} (hσ : 0 < σ.re) :
    ¬ HasMode n energyNR b g lam (j * k₁) σ :=
  (uniformFacts_NR n hb hg2 hg0).stable hb hlam hthr j hσ

/-- **Proposition 3, relativistic beams.** -/
theorem linear_threshold_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k : ℝ} (hk : k ≠ 0) :
    (∃ σ : ℝ, 0 < σ ∧ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam k σ) ↔ (k * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν :=
  (uniformFacts_Rel n hb (hν.mono fun u hu => by linarith) hν0).threshold hb hlam hk

theorem linear_stable_relativistic (hb : 0 < b) (hlam : 0 < lam) {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ᵐ u ∂ν, |u| ≤ 1 - δ) (hν0 : ∫ u, u ∂ν = 0) {k₁ : ℝ} (hk₁ : 0 < k₁) (hthr : b * ∫ u, u ^ 2 ∂ν < (k₁ * lam) ^ 2) (j : ℤ) {σ : ℂ}
    (hσ : 0 < σ.re) : ¬ HasMode n energyRel b (beamMomentum (volume : Measure (Mom (n + 1))) energyRel b ν) lam (j * k₁) σ :=
  (uniformFacts_Rel n hb (hν.mono fun u hu => by linarith) hν0).stable hb hlam hthr.le j hσ

end Linear

end WeibelThreshold
