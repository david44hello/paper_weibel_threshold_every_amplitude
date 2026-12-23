-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalLinear.lean - a linear solution that ends in A = cos kx and starts with a potential as small as we like
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearDecay
public import WeibelThreshold.OptimalLinearFacts
public import WeibelThreshold.OptimalLinearSmooth

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ContDiff

namespace WeibelThreshold

namespace OptLinear

/-! ### The reversed solution

If `C, D` are the amplitudes of the solution that starts from `A = cos kx`, the reversed density perturbation at time `t` is `C cos kx - D sin kx`, taken at the time `t₁ - t`. -/

section Back

variable {n : ℕ} {b k t₁ : ℝ} {ad e : ℝ → ℝ} {v0 vz : ℝ × Mom (n + 1) → ℝ} {d0 dz : Fin (n + 1) → ℝ × Mom (n + 1) → ℝ}

noncomputable def backY (b k t₁ : ℝ) (ad e : ℝ → ℝ) (v0 vz : ℝ × Mom (n + 1) → ℝ) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ :=
  Real.cos (k * x) * ampCos b k ad e (t₁ - t) (v0 q) (vz q) - Real.sin (k * x) * ampSin b k ad e (t₁ - t) (v0 q) (vz q)

noncomputable def backYt (b k t₁ : ℝ) (ad e : ℝ → ℝ) (v0 vz : ℝ × Mom (n + 1) → ℝ) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ :=
  Real.cos (k * x) * (k * v0 q * ampSin b k ad e (t₁ - t) (v0 q) (vz q) + b * vz q * ad (t₁ - t))
    + Real.sin (k * x) * (k * v0 q * ampCos b k ad e (t₁ - t) (v0 q) (vz q) - b * v0 q * e (t₁ - t))

noncomputable def backYx (b k t₁ : ℝ) (ad e : ℝ → ℝ) (v0 vz : ℝ × Mom (n + 1) → ℝ) (t x : ℝ) (q : ℝ × Mom (n + 1)) : ℝ :=
  -(k * Real.sin (k * x)) * ampCos b k ad e (t₁ - t) (v0 q) (vz q) - k * Real.cos (k * x) * ampSin b k ad e (t₁ - t) (v0 q) (vz q)

noncomputable def backYw (b k t₁ : ℝ) (ad e : ℝ → ℝ) (v0 vz : ℝ × Mom (n + 1) → ℝ) (d0 dz : Fin (n + 1) → ℝ × Mom (n + 1) → ℝ) (i : Fin (n + 1)) (t x : ℝ)
    (q : ℝ × Mom (n + 1)) : ℝ :=
  Real.cos (k * x) * ampCosD b k ad e (t₁ - t) (v0 q) (vz q) (d0 i q) (dz i q) - Real.sin (k * x) * ampSinD b k ad e (t₁ - t) (v0 q) (vz q) (d0 i q) (dz i q)

theorem hasDerivAt_reversed {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' (t₁ - t)) : HasDerivAt (fun t => f (t₁ - t)) (-f') t := by
  have h1 : HasDerivAt (fun t => t₁ - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub t₁
  exact (HasDerivAt.comp t (h₂ := f) (h := fun t => t₁ - t) hf h1).congr_deriv (by ring)

theorem backY_deriv_t (had : Continuous ad) (he : Continuous e) (t x : ℝ) (q : ℝ × Mom (n + 1)) :
    HasDerivAt (fun s => backY b k t₁ ad e v0 vz s x q) (backYt b k t₁ ad e v0 vz t x q) t := by
  refine (((hasDerivAt_reversed (hasDerivAt_ampCos had he (t₁ - t) (v0 q) (vz q))).const_mul (Real.cos (k * x))).sub
    ((hasDerivAt_reversed (hasDerivAt_ampSin had he (t₁ - t) (v0 q) (vz q))).const_mul (Real.sin (k * x)))).congr_deriv ?_
  unfold backYt
  ring

theorem backY_deriv_x (t x : ℝ) (q : ℝ × Mom (n + 1)) :
    HasDerivAt (fun r => backY b k t₁ ad e v0 vz t r q) (backYx b k t₁ ad e v0 vz t x q) x := by
  have h1 : HasDerivAt (fun r => k * r) k x := by simpa using (hasDerivAt_id x).const_mul k
  refine ((h1.cos.mul_const (ampCos b k ad e (t₁ - t) (v0 q) (vz q))).sub (h1.sin.mul_const (ampSin b k ad e (t₁ - t) (v0 q) (vz q)))).congr_deriv ?_
  unfold backYx
  ring

theorem backY_deriv_w (hV : VelFacts v0 vz d0 dz) (had : Continuous ad) (he : Continuous e) (i : Fin (n + 1)) (t x P : ℝ) (w : Mom (n + 1)) :
    HasLineDerivAt ℝ (fun w' => backY b k t₁ ad e v0 vz t x (P, w')) (backYw b k t₁ ad e v0 vz d0 dz i t x (P, w)) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun r : ℝ => v0 (P, w + r • EuclideanSpace.single i (1 : ℝ))) (d0 i (P, w)) 0 := hV.deriv0 i P w
  have h2 : HasDerivAt (fun r : ℝ => vz (P, w + r • EuclideanSpace.single i (1 : ℝ))) (dz i (P, w)) 0 := hV.derivz i P w
  have h3 := ((hasDerivAt_ampCos_comp (b := b) (k := k) had he (t₁ - t) h1 h2).const_mul (Real.cos (k * x))).sub
    ((hasDerivAt_ampSin_comp (b := b) (k := k) had he (t₁ - t) h1 h2).const_mul (Real.sin (k * x)))
  simp only [zero_smul, add_zero] at h3
  exact h3

section Continuity

theorem cont_vel {f : ℝ × Mom (n + 1) → ℝ} (hf : Continuous f) : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => f z.2.2 := hf.comp (by fun_prop)

theorem cont_time : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => t₁ - z.1 := by fun_prop

theorem continuous_backY (hV : VelFacts v0 vz d0 dz) (had : Continuous ad) (he : Continuous e) :
    Continuous (fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => backY b k t₁ ad e v0 vz z.1 z.2.1 z.2.2) ∧
    Continuous (fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => backYt b k t₁ ad e v0 vz z.1 z.2.1 z.2.2) ∧
    Continuous (fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => backYx b k t₁ ad e v0 vz z.1 z.2.1 z.2.2) := by
  have c0 := cont_vel hV.smooth0.continuous
  have cz := cont_vel hV.smoothz.continuous
  have hC := continuous_ampCos (b := b) (k := k) had he (cont_time (n := n) (t₁ := t₁)) c0 cz
  have hD := continuous_ampSin (b := b) (k := k) had he (cont_time (n := n) (t₁ := t₁)) c0 cz
  have hcos : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Real.cos (k * z.2.1) := by fun_prop
  have hsin : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Real.sin (k * z.2.1) := by fun_prop
  have h1 : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => ad (t₁ - z.1) := had.comp cont_time
  have h2 : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => e (t₁ - z.1) := he.comp cont_time
  refine ⟨(hcos.mul hC).sub (hsin.mul hD), ?_, ?_⟩
  · exact (hcos.mul (((continuous_const.mul c0).mul hD).add ((continuous_const.mul cz).mul h1))).add
      (hsin.mul (((continuous_const.mul c0).mul hC).sub ((continuous_const.mul c0).mul h2)))
  · exact ((continuous_const.mul hsin).neg.mul hC).sub ((continuous_const.mul hcos).mul hD)

theorem continuous_backYw (hV : VelFacts v0 vz d0 dz) (had : Continuous ad) (he : Continuous e) (i : Fin (n + 1)) :
    Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => backYw b k t₁ ad e v0 vz d0 dz i z.1 z.2.1 z.2.2 := by
  have c0 := cont_vel hV.smooth0.continuous
  have cz := cont_vel hV.smoothz.continuous
  have e0 := cont_vel (hV.cont_d0 i)
  have ez := cont_vel (hV.cont_dz i)
  have hcos : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Real.cos (k * z.2.1) := by fun_prop
  have hsin : Continuous fun z : ℝ × ℝ × (ℝ × Mom (n + 1)) => Real.sin (k * z.2.1) := by fun_prop
  exact (hcos.mul (continuous_ampCosD (b := b) (k := k) had he (cont_time (n := n) (t₁ := t₁)) c0 cz e0 ez)).sub
    (hsin.mul (continuous_ampSinD (b := b) (k := k) had he (cont_time (n := n) (t₁ := t₁)) c0 cz e0 ez))

/-- The state at one time is a smooth function of position and momentum. -/
theorem contDiff_backY (hV : VelFacts v0 vz d0 dz) (had : Continuous ad) (he : Continuous e) (t : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom (n + 1) => backY b k t₁ ad e v0 vz t z.2.1 (z.1, z.2.2) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom (n + 1) => (z.1, z.2.2) := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × Mom (n + 1) => k * z.2.1 := contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have h3 := hV.smooth0.comp h1
  have h4 := hV.smoothz.comp h1
  exact ((Real.contDiff_cos.comp h2).mul (contDiff_ampCos had he (t₁ - t) h3 h4)).sub ((Real.contDiff_sin.comp h2).mul (contDiff_ampSin had he (t₁ - t) h3 h4))

end Continuity

/-! ### Growth in the momenta -/

theorem abs_trig_le {c s p q M : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hp : |p| ≤ M) (hq : |q| ≤ M) : |c * p| + |s * q| ≤ 2 * M := by
  rw [abs_mul, abs_mul]
  have h1 : |c| * |p| ≤ 1 * M := mul_le_mul hc hp (abs_nonneg _) zero_le_one
  have h2 : |s| * |q| ≤ 1 * M := mul_le_mul hs hq (abs_nonneg _) zero_le_one
  linarith

theorem back_vlasov (t x : ℝ) (q : ℝ × Mom (n + 1)) :
    backYt b k t₁ ad e v0 vz t x q + v0 q * backYx b k t₁ ad e v0 vz t x q
      = -b * v0 q * (e (t₁ - t) * Real.sin (k * x)) - b * vz q * (-ad (t₁ - t) * Real.cos (k * x)) := by
  unfold backYt backYx
  ring

theorem exists_back_growth (hV : VelFacts v0 vz d0 dz) (had : Continuous ad) (he : Continuous e) (b k t₁ : ℝ) :
    ∃ C, ∀ t ∈ Icc 0 t₁, ∀ x P (w : Mom (n + 1)), |backY b k t₁ ad e v0 vz t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖)) ∧
      |backYt b k t₁ ad e v0 vz t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖) ^ 2) ∧ |backYx b k t₁ ad e v0 vz t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖)) ∧
      ∀ i, |backYw b k t₁ ad e v0 vz d0 dz i t x (P, w)| ≤ C * ((1 + |P|) * (1 + ‖w‖)) := by
  obtain ⟨M, hM0, hM⟩ := exists_amp_bound (b := b) (k := k) had he t₁
  obtain ⟨N, hN0, hN⟩ := exists_ampD_bound b k had he t₁
  have hb := abs_nonneg b
  have hk := abs_nonneg k
  refine ⟨2 * M + 2 * |k| * M + 2 * |b| * M + 2 * N, fun t ht x P w => ?_⟩
  have hs : |t₁ - t| ≤ t₁ := by
    rw [abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  obtain ⟨m1, m2, m3⟩ := hM _ hs
  obtain ⟨m4, m5⟩ := m3 (v0 (P, w)) (vz (P, w))
  have hP := abs_nonneg P
  have hw := norm_nonneg w
  have h0 := hV.le0 P w
  have hz := hV.lez P w
  set Λ := (1 + |P|) * (1 + ‖w‖) with hΛ
  have hPw : 0 ≤ |P| * ‖w‖ := by positivity
  have hΛ1 : Λ = 1 + |P| + ‖w‖ + |P| * ‖w‖ := by rw [hΛ]; ring
  have hΛ0 : 0 ≤ Λ := by positivity
  have hsum : |v0 (P, w)| + |vz (P, w)| ≤ Λ := by linarith
  have hsum1 : 1 + |v0 (P, w)| + |vz (P, w)| ≤ Λ := by linarith
  have cC : |ampCos b k ad e (t₁ - t) (v0 (P, w)) (vz (P, w))| ≤ M * Λ := m4.trans (by gcongr)
  have cD : |ampSin b k ad e (t₁ - t) (v0 (P, w)) (vz (P, w))| ≤ M * Λ := m5.trans (by gcongr)
  have hcos := Real.abs_cos_le_one (k * x)
  have hsin := Real.abs_sin_le_one (k * x)
  have p1 : 0 ≤ M * Λ := by positivity
  have p2 : 0 ≤ |k| * M * Λ := by positivity
  have p3 : 0 ≤ |b| * M * Λ := by positivity
  have p4 : 0 ≤ N * Λ := by positivity
  have gx : |backYx b k t₁ ad e v0 vz t x (P, w)| ≤ 2 * |k| * M * Λ := by
    have h1 : backYx b k t₁ ad e v0 vz t x (P, w) = -(k * (Real.sin (k * x) * ampCos b k ad e (t₁ - t) (v0 (P, w)) (vz (P, w))
        + Real.cos (k * x) * ampSin b k ad e (t₁ - t) (v0 (P, w)) (vz (P, w)))) := by
      unfold backYx
      ring
    rw [h1, abs_neg, abs_mul]
    calc _ ≤ |k| * (2 * (M * Λ)) := by
          gcongr
          exact (abs_add_le _ _).trans (abs_trig_le hsin hcos cC cD)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have h1 := (abs_sub _ _).trans (abs_trig_le hcos hsin cC cD)
    calc _ ≤ 2 * (M * Λ) := h1
      _ ≤ _ := by linarith
  · have h2 : backYt b k t₁ ad e v0 vz t x (P, w) = -(v0 (P, w) * backYx b k t₁ ad e v0 vz t x (P, w))
        - b * (Real.sin (k * x) * (v0 (P, w) * e (t₁ - t)) - Real.cos (k * x) * (vz (P, w) * ad (t₁ - t))) := by
      linear_combination back_vlasov (b := b) (k := k) (t₁ := t₁) (ad := ad) (e := e) (v0 := v0) (vz := vz) t x (P, w)
    have h3 : |v0 (P, w) * backYx b k t₁ ad e v0 vz t x (P, w)| ≤ (1 + ‖w‖) * (2 * |k| * M * Λ) := by
      rw [abs_mul]
      exact mul_le_mul (by linarith) gx (abs_nonneg _) (by positivity)
    have h4 : |v0 (P, w) * e (t₁ - t)| ≤ M * Λ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul m2 (by linarith) (abs_nonneg _) hM0
    have h5 : |vz (P, w) * ad (t₁ - t)| ≤ M * Λ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul m1 (by linarith) (abs_nonneg _) hM0
    have h6 : |b * (Real.sin (k * x) * (v0 (P, w) * e (t₁ - t)) - Real.cos (k * x) * (vz (P, w) * ad (t₁ - t)))| ≤ |b| * (2 * (M * Λ)) := by
      rw [abs_mul]
      gcongr
      exact (abs_sub _ _).trans (abs_trig_le hsin hcos h4 h5)
    have h7 : Λ ≤ (1 + ‖w‖) * Λ := le_mul_of_one_le_left hΛ0 (by linarith)
    have h8 : (1 + |P|) * (1 + ‖w‖) ^ 2 = (1 + ‖w‖) * Λ := by rw [hΛ]; ring
    have h9 : |b| * (2 * (M * Λ)) ≤ |b| * (2 * (M * ((1 + ‖w‖) * Λ))) := by gcongr
    have q1 : 0 ≤ M * ((1 + ‖w‖) * Λ) := by positivity
    have q2 : 0 ≤ N * ((1 + ‖w‖) * Λ) := by positivity
    rw [h2, h8]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  · linarith
  · obtain ⟨n1, n2⟩ := hN _ hs (v0 (P, w)) (vz (P, w)) (d0 i (P, w)) (dz i (P, w)) (hV.le_d0 i _) (hV.le_dz i _)
    have h1 := (abs_sub _ _).trans (abs_trig_le hcos hsin (n1.trans (by gcongr : _ ≤ N * Λ)) (n2.trans (by gcongr : _ ≤ N * Λ)))
    calc _ ≤ 2 * (N * Λ) := h1
      _ ≤ _ := by linarith

end Back

/-! ### The equations -/

section Equations

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b k lam S t₁ : ℝ} {g : Measure ℝ} {a ad e : ℝ → ℝ}

theorem plasma_of_facts (hU : UniformFacts n ε b g S) :
    Plasma (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) := by
  obtain ⟨T, hT, h⟩ := hU.refl.flip
  exact ⟨hU.prob, hU.meas_w 0, hU.meas_z, hU.mem_w 0, hU.mem_z, hU.mean_z, ⟨T, hT, fun q => ⟨(h q).1, (h q).2.1⟩⟩, hU.ne_zero⟩

theorem integral_three {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ F) (h₂ : Integrable f₂ F) (h₃ : Integrable f₃ F) (c₁ c₂ c₃ : ℝ) :
    ∫ q, (c₁ * f₁ q - c₂ * f₂ q + c₃ * f₃ q) ∂F = c₁ * ∫ q, f₁ q ∂F - c₂ * ∫ q, f₂ q ∂F + c₃ * ∫ q, f₃ q ∂F := by
  have h4 : Integrable (fun q => c₁ * f₁ q - c₂ * f₂ q) F := (h₁.const_mul c₁).sub (h₂.const_mul c₂)
  rw [integral_add h4 (h₃.const_mul c₃), integral_sub (h₁.const_mul c₁) (h₂.const_mul c₂), integral_const_mul, integral_const_mul, integral_const_mul]

/-- Charge and current of the reversed solution. -/
theorem back_moments (hP : Plasma (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1)) (had : Continuous ad) (he : Continuous e) (t x α : ℝ) :
    ∫ q, (backY b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) t x q + b * velZ ε q.2 q.1 * α) ∂uniformState ε b g
      = Real.cos (k * x) * ∫ q, ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1) ∂uniformState ε b g ∧
    ∫ q, velZ ε q.2 q.1 * (backY b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) t x q + b * velZ ε q.2 q.1 * α) ∂uniformState ε b g
      = Real.cos (k * x) * ∫ q, velZ ε q.2 q.1 * ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1) ∂uniformState ε b g
        + b * α * ∫ q, velZ ε q.2 q.1 ^ 2 ∂uniformState ε b g := by
  have := hP.prob
  have mC := hP.memLp_ampCos (b := b) (k := k) had he (t₁ - t)
  have mD := hP.memLp_ampSin (b := b) (k := k) had he (t₁ - t)
  obtain ⟨o1, o2⟩ := hP.integral_ampSin (b := b) (k := k) had he (t₁ - t)
  have jC : Integrable (fun q : ℝ × Mom (n + 1) => velZ ε q.2 q.1 * ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1)) (uniformState ε b g) :=
    hP.mem_y.integrable_mul mC
  have jD : Integrable (fun q : ℝ × Mom (n + 1) => velZ ε q.2 q.1 * ampSin b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1)) (uniformState ε b g) :=
    hP.mem_y.integrable_mul mD
  constructor
  · have h1 : (fun q : ℝ × Mom (n + 1) => backY b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) t x q + b * velZ ε q.2 q.1 * α)
        = fun q => (Real.cos (k * x) * ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1)
          - Real.sin (k * x) * ampSin b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1)) + b * α * velZ ε q.2 q.1 := by
      funext q
      unfold backY
      ring
    rw [h1, integral_three (mC.integrable one_le_two) (mD.integrable one_le_two) (hP.mem_y.integrable one_le_two), o1, hP.mean]
    ring
  · have h1 : (fun q : ℝ × Mom (n + 1) => velZ ε q.2 q.1 * (backY b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) t x q + b * velZ ε q.2 q.1 * α))
        = fun q => (Real.cos (k * x) * (velZ ε q.2 q.1 * ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1))
          - Real.sin (k * x) * (velZ ε q.2 q.1 * ampSin b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1))) + b * α * velZ ε q.2 q.1 ^ 2 := by
      funext q
      unfold backY
      ring
    rw [h1, integral_three jC jD hP.mem_y.integrable_sq, o2]
    ring

/-- **The reversed solution.** -/
theorem exists_back (hU : UniformFacts n ε b g S) (hε : ε = energyNR ∨ ε = energyRel) (hk : k ≠ 0) (hlam : lam ≠ 0)
    (h : LinSol (uniformState ε b g) (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) b k ((k * lam) ^ 2 - S) lam a ad e) (t₁ : ℝ) :
    ∃ V : LinearBack ε b g lam k t₁, V.a 0 = a t₁ := by
  have hP := plasma_of_facts hU
  obtain ⟨d0, dz, hV⟩ := velFacts (n := n) hε
  have had := h.cont_ad
  have he := h.cont_e
  obtain ⟨C, hC⟩ := exists_back_growth hV had he b k t₁
  obtain ⟨cY, cYt, cYx⟩ := continuous_backY (b := b) (k := k) (t₁ := t₁) hV had he
  have ha : Continuous a := continuous_iff_continuousAt.2 fun s => (h.deriv_a s).continuousAt
  have hcur := hP.continuous_current (b := b) (k := k) had he
  refine ⟨{
    a := fun t => a (t₁ - t)
    ad := fun t => -ad (t₁ - t)
    add := fun t => (-((k * lam) ^ 2 - S) * a (t₁ - t) + ∫ q, velZ ε q.2 q.1 * ampCos b k ad e (t₁ - t) (velW ε 0 q.2 q.1) (velZ ε q.2 q.1) ∂uniformState ε b g) / lam ^ 2
    e := fun t => e (t₁ - t)
    Y := backY b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1)
    Yt := backYt b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1)
    Yx := backYx b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1)
    Yw := backYw b k t₁ ad e (fun q => velW ε 0 q.2 q.1) (fun q => velZ ε q.2 q.1) d0 dz
    C := C
    deriv_a := fun t => hasDerivAt_reversed (h.deriv_a (t₁ - t))
    deriv_ad := fun t => (hasDerivAt_reversed (h.deriv_ad (t₁ - t))).neg.congr_deriv (neg_neg _)
    cont_add := ?_
    cont_e := he.comp (by fun_prop)
    smooth_Y := contDiff_backY hV had he 0
    cont_Y := cY
    cont_Yt := cYt
    cont_Yx := cYx
    cont_Yw := continuous_backYw hV had he
    deriv_Yt := backY_deriv_t had he
    deriv_Yx := backY_deriv_x
    deriv_Yw := backY_deriv_w hV had he
    growth := hC
    periodic := ?_
    even := ?_
    even_transverse := ?_
    vlasov := fun t x P w => back_vlasov t x (P, w)
    ampere := ?_
    gauss := ?_
    end_a := by simp only [sub_self, h.start_a]
    end_ad := by simp only [sub_self, h.start_ad, neg_zero]
    end_e := by simp only [sub_self, h.start_e hk hlam]
    end_Y := ?_ }, ?_⟩
  · have h1 : Continuous fun t : ℝ => t₁ - t := by fun_prop
    exact ((continuous_const.mul (ha.comp h1)).add (hcur.comp h1)).div_const _
  · intro t x q
    have h1 : k * (x + 2 * π / k) = k * x + 2 * π := by field_simp
    simp only [backY, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t x P w
    have h0 := hV.flip0 P w
    have hz := hV.flipz 0 P w
    simp only at h0 hz
    simp only [backY, h0, hz, ampCos_neg, ampSin_neg, mul_neg, Real.cos_neg, Real.sin_neg, neg_neg, neg_mul]
  · intro i t x P w
    have h0 := hV.flipt i P w
    have hz := hV.flipz (Fin.succ i) P w
    simp only at h0 hz
    simp only [backY, h0, hz]
  · intro t x
    rw [(back_moments (k := k) (t₁ := t₁) hP had he t x (a (t₁ - t) * Real.cos (k * x))).2, ← hU.source]
    field_simp
    ring
  · intro t x
    rw [(back_moments (k := k) (t₁ := t₁) hP had he t x (a (t₁ - t) * Real.cos (k * x))).1]
    linear_combination Real.cos (k * x) * h.gauss (t₁ - t)
  · intro x q
    simp only [backY, sub_self, ampCos_zero, ampSin_zero, mul_zero]
  · simp only [sub_zero]

end Equations

end OptLinear

open OptLinear

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The potential of the linear solution comes close to zero: for every `η > 0` there is a linear solution that ends in `A = cos kx` and starts with `|a(0)| ≤ η`. -/
theorem exists_linearBack (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀)
    (hν0 : ∫ u, u ∂ν = 0) (hthr : b * ∫ u, u ^ 2 ∂ν < (2 * π / L * lam) ^ 2) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∃ V : LinearBack ε b (beamMomentum volume ε b ν) lam (2 * π / L) t₁, |V.a 0| ≤ η := by
  have hk : 2 * π / L ≠ 0 := by positivity
  have hU := uniformFacts_beams (n := n) hb hε hν0
  have hP := plasma_of_facts hU
  obtain ⟨a, ad, e, h⟩ := hP.exists_linSol b ((2 * π / L * lam) ^ 2 - b * ∫ u, u ^ 2 ∂ν) hk hlam.ne'
  obtain ⟨t₁, ht₁, h1⟩ := h.exists_abs_le hP hb hk hlam.ne' (sub_pos.2 hthr) hη
  obtain ⟨V, hV⟩ := exists_back hU (hε.imp And.left And.left) hk hlam.ne' h t₁
  exact ⟨t₁, ht₁, V, by rwa [hV]⟩

end WeibelThreshold
