-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist19.lean - bounds of the starts: decay of the density and of its derivatives, smallness in the amplitude
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist17
public import WeibelThreshold.OptimalExist18

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-! ### Periodic functions that vanish for large momenta -/

section Bounded
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L R : ℝ}

theorem exists_norm_bound (hL : 0 < L) {f : ℝ × PS n → F} (hf : Continuous f) (h0 : ∀ P x w, R < |P| ∨ R < ‖w‖ → f (P, x, w) = 0)
    (hper : ∀ P x w, f (P, x + L, w) = f (P, x, w)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖f z‖ ≤ K := by
  obtain ⟨K, h1, h2⟩ := OptStart.exists_bound (d := n + 1) (y := fun z => ‖f z‖) hL hf.norm (fun P x w h => by rw [h0 P x w h, norm_zero]) (fun P x w => by rw [hper])
  exact ⟨K, h1, fun z => (le_abs_self _).trans (h2 z)⟩

theorem fderiv_zero_outside {f : ℝ × PS n → F} (h0 : ∀ P x w, R < |P| ∨ R < ‖w‖ → f (P, x, w) = 0) :
    ∀ P x w, R < |P| ∨ R < ‖w‖ → fderiv ℝ f (P, x, w) = 0 := fun P x w h => by
  have ho : IsOpen {z : ℝ × PS n | R < |z.1| ∨ R < ‖z.2.2‖} :=
    (isOpen_lt (f := fun _ : ℝ × PS n => R) (g := fun z => |z.1|) continuous_const (by fun_prop)).union
      (isOpen_lt (f := fun _ : ℝ × PS n => R) (g := fun z => ‖z.2.2‖) continuous_const (by fun_prop))
  have h1 : f =ᶠ[𝓝 (P, x, w)] fun _ => 0 := by
    filter_upwards [ho.mem_nhds h] with z hz
    exact h0 z.1 z.2.1 z.2.2 hz
  rw [h1.fderiv_eq]
  simp

theorem fderiv_periodic {f : ℝ × PS n → F} (hper : ∀ P x w, f (P, x + L, w) = f (P, x, w)) :
    ∀ P x w, fderiv ℝ f (P, x + L, w) = fderiv ℝ f (P, x, w) := fun P x w => by
  have h1 : (fun z : ℝ × PS n => f (z + (0, L, 0))) = f := by
    funext z
    have h2 : z + ((0, L, 0) : ℝ × PS n) = (z.1, z.2.1 + L, z.2.2) := by ext <;> simp
    rw [h2, hper]
  have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (P, x, w)) (0, L, 0)
  rw [h1] at h3
  rw [h3]
  congr 1
  ext <;> simp

/-- The slices at fixed `P` of a perturbation have bounded derivatives. -/
theorem exists_slice_bounds (hL : 0 < L) {y : ℝ × PS n → ℝ} (hy : ContDiff ℝ ∞ y) (h0 : ∀ P x w, R < |P| ∨ R < ‖w‖ → y (P, x, w) = 0)
    (hper : ∀ P x w, y (P, x + L, w) = y (P, x, w)) : ∃ a : ℝ, 0 ≤ a ∧ (∀ P z, ‖fderiv ℝ (fun z : PS n => y (P, z)) z‖ ≤ a) ∧
      ∀ P z z', ‖fderiv ℝ (fun z : PS n => y (P, z)) z - fderiv ℝ (fun z : PS n => y (P, z)) z'‖ ≤ a * ‖z - z'‖ := by
  have hy1 : ContDiff ℝ ∞ (fderiv ℝ y) := hy.fderiv_right (by simp)
  obtain ⟨a₁, h1, h2⟩ := exists_norm_bound hL hy1.continuous (fderiv_zero_outside h0) (fderiv_periodic hper)
  obtain ⟨a₂, h3, h4⟩ := exists_norm_bound hL (hy1.continuous_fderiv (by simp)) (fderiv_zero_outside (fderiv_zero_outside h0)) (fderiv_periodic (fderiv_periodic hper))
  have hi : ‖ContinuousLinearMap.inr ℝ ℝ (PS n)‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ (PS n)
  have hd : ∀ P z, fderiv ℝ (fun z : PS n => y (P, z)) z = (fderiv ℝ y (P, z)).comp (ContinuousLinearMap.inr ℝ ℝ (PS n)) := fun P z => by
    have e1 : HasFDerivAt y (fderiv ℝ y (P, z)) (P, z) := (hy.differentiable (by simp) _).hasFDerivAt
    exact (e1.comp z (hasFDerivAt_prodMk_right P z)).fderiv
  refine ⟨max a₁ a₂, le_max_of_le_left h1, fun P z => ?_, fun P z z' => ?_⟩
  · rw [hd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ a₁ * 1 := by gcongr; exact h2 _
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  · rw [hd, hd, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have e1 : ‖fderiv ℝ y (P, z) - fderiv ℝ y (P, z')‖ ≤ a₂ * ‖((P, z) : ℝ × PS n) - (P, z')‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hy1.differentiable (by simp) q) (fun q _ => h4 q) (mem_univ _) (mem_univ _)
    have e2 : ‖((P, z) : ℝ × PS n) - (P, z')‖ = ‖z - z'‖ := by simp [Prod.norm_def]
    rw [e2] at e1
    calc _ ≤ a₂ * ‖z - z'‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr; exact le_max_right _ _

end Bounded

/-! ### The kinetic energy -/

theorem fderiv_energy_apply {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (P : ℝ) (w v : Mom (n + 1)) :
    fderiv ℝ (fun w => ε w P) w v = ∑ i, v i * velW ε i w P := by
  have hd : DifferentiableAt ℝ (fun w => ε w P) w :=
    ((OptStart.smooth_energy hε).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) w
  have h1 : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Mom (n + 1)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, velW, hd.lineDeriv_eq_fderiv]

theorem sum_abs_le (v : Mom (n + 1)) {c : Fin (n + 1) → ℝ} {a : ℝ} (hc : ∀ i, |c i| ≤ a) : |∑ i, v i * c i| ≤ (n + 1) * a * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (n + 1), ‖v‖ * a := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le i v) (hc i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- The derivative of the kinetic energy in `w`. -/
theorem energy_bounds {ε : Mom (n + 1) → ℝ → ℝ} (hε : ε = energyNR ∨ ε = energyRel) (P : ℝ) :
    (∀ w, ‖fderiv ℝ (fun w => ε w P) w‖ ≤ 4 * (n + 1) * ‖w‖) ∧
    ∀ w w', ‖fderiv ℝ (fun w => ε w P) w - fderiv ℝ (fun w => ε w P) w'‖ ≤ 4 * (n + 1) * ‖w - w'‖ := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  have ht := (tame_vel hε).1
  constructor
  · intro w
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_energy_apply hε, Real.norm_eq_abs]
    refine (sum_abs_le v (a := ‖w‖) fun i => ?_).trans ?_
    · rw [hK.velW_eq, abs_mul, abs_of_nonneg (hK.h_nonneg w P)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hK.h_le_one w P)).trans (abs_coord_le i w)
    · gcongr
      linarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  · intro w w'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.sub_apply, fderiv_energy_apply hε, fderiv_energy_apply hε, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have h1 : ∀ i, v i * velW ε i w P - v i * velW ε i w' P = v i * (velW ε i w P - velW ε i w' P) := fun i => by ring
    simp only [h1]
    refine (sum_abs_le v (a := 4 * ‖w - w'‖) fun i => ?_).trans (le_of_eq (by ring))
    have := (ht i).lip w P w' P
    simpa using this

/-! ### Exponentials -/

theorem norm_smul_add_smulRight_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ} (hr : 0 ≤ r) (D₂ : V →L[ℝ] V →L[ℝ] ℝ) (D₁ D₁' : V →L[ℝ] ℝ) :
    ‖r • D₂ + D₁.smulRight D₁'‖ ≤ r * ‖D₂‖ + ‖D₁‖ * ‖D₁'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h0 : (r • D₂ + D₁.smulRight D₁') v = r • D₂ v + D₁ v • D₁' := rfl
  have h1 : ‖r • D₂ v‖ ≤ r * (‖D₂‖ * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (D₂.le_opNorm v) hr
  have h2 : ‖D₁ v • D₁'‖ ≤ ‖D₁‖ * ‖v‖ * ‖D₁'‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (D₁.le_opNorm v) (norm_nonneg _)
  rw [h0]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

/-- Derivatives of `exp E / m`, if the derivative of `E` grows at most linearly and is Lipschitz continuous. -/
theorem exp_quot_bounds {E : PS n → ℝ} (hE : ContDiff ℝ ∞ E) {a : ℝ} (ha : 0 ≤ a) (h1 : ∀ z, ‖fderiv ℝ E z‖ ≤ a * (1 + ‖z.2‖))
    (h2 : ∀ z z', ‖fderiv ℝ E z - fderiv ℝ E z'‖ ≤ a * ‖z - z'‖) {m : ℝ} (hm : 0 < m) (z : PS n) :
    ‖fderiv ℝ (fun z => Real.exp (E z) / m) z‖ ≤ Real.exp (E z) / m * ((1 + a + a ^ 2) * (1 + ‖z.2‖) ^ 2) ∧
    ‖fderiv ℝ (fderiv ℝ fun z => Real.exp (E z) / m) z‖ ≤ Real.exp (E z) / m * ((1 + a + a ^ 2) * (1 + ‖z.2‖) ^ 2) := by
  have hEd : ∀ z, HasFDerivAt E (fderiv ℝ E z) z := fun z => (hE.differentiable (by simp) z).hasFDerivAt
  have hE1 : ContDiff ℝ ∞ (fderiv ℝ E) := hE.fderiv_right (by simp)
  have hr : ∀ z, HasFDerivAt (fun z => Real.exp (E z) / m) ((Real.exp (E z) / m) • fderiv ℝ E z) z := fun z => by
    have h3 := (hEd z).exp.mul_const m⁻¹
    simp only [← div_eq_mul_inv] at h3
    refine h3.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    ring
  have hr1 : (fderiv ℝ fun z => Real.exp (E z) / m) = fun z => (Real.exp (E z) / m) • fderiv ℝ E z := funext fun z => (hr z).fderiv
  have h4 : HasFDerivAt (fun z => (Real.exp (E z) / m) • fderiv ℝ E z)
      ((Real.exp (E z) / m) • fderiv ℝ (fderiv ℝ E) z + ((Real.exp (E z) / m) • fderiv ℝ E z).smulRight (fderiv ℝ E z)) z :=
    (hr z).smul (hE1.differentiable (by simp) z).hasFDerivAt
  have hq : 0 < Real.exp (E z) / m := by positivity
  have hW : 1 ≤ 1 + ‖z.2‖ := by linarith [norm_nonneg z.2]
  have hW2 : 1 + ‖z.2‖ ≤ (1 + ‖z.2‖) ^ 2 := le_self_pow₀ hW (by norm_num)
  have h5 : ‖(Real.exp (E z) / m) • fderiv ℝ E z‖ ≤ Real.exp (E z) / m * (a * (1 + ‖z.2‖)) := by
    rw [norm_smul, Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left (h1 z) hq.le
  constructor
  · rw [hr1]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hq.le)
    calc a * (1 + ‖z.2‖) ≤ (1 + a + a ^ 2) * (1 + ‖z.2‖) := by gcongr; nlinarith
      _ ≤ _ := by gcongr
  · rw [hr1, h4.fderiv]
    have h6 : ‖fderiv ℝ (fderiv ℝ E) z‖ ≤ a := by
      refine (hE1.differentiable (by simp) z).hasFDerivAt.le_of_lip' ha (Eventually.of_forall fun z' => h2 z' z)
    refine (norm_smul_add_smulRight_le hq.le _ _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left h6 hq.le) (mul_le_mul h5 (h1 z) (norm_nonneg _) (by positivity))).trans ?_)
    calc Real.exp (E z) / m * a + Real.exp (E z) / m * (a * (1 + ‖z.2‖)) * (a * (1 + ‖z.2‖))
      _ = Real.exp (E z) / m * (a * 1 + a ^ 2 * (1 + ‖z.2‖) ^ 2) := by ring
      _ ≤ Real.exp (E z) / m * (a * (1 + ‖z.2‖) ^ 2 + a ^ 2 * (1 + ‖z.2‖) ^ 2) := by gcongr; exact hW.trans hW2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hq.le
          nlinarith [sq_nonneg (1 + ‖z.2‖)]

/-- A polynomial factor is absorbed by half of the exponential decay. -/
theorem poly_exp_le {β₁ : ℝ} (hβ : 0 < β₁) {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 2 * Real.exp (-β₁ * x) ≤ (1 + 4 / β₁) ^ 2 * Real.exp (-(β₁ / 2) * x) := by
  have h1 : 1 + x ≤ (1 + 4 / β₁) * Real.exp (β₁ / 4 * x) := by
    have h2 := Real.add_one_le_exp (β₁ / 4 * x)
    have h3 : x = 4 / β₁ * (β₁ / 4 * x) := by field_simp
    have h4 : 1 ≤ Real.exp (β₁ / 4 * x) := Real.one_le_exp (by positivity)
    have h5 : x ≤ 4 / β₁ * Real.exp (β₁ / 4 * x) := by
      calc x = 4 / β₁ * (β₁ / 4 * x) := h3
        _ ≤ _ := by gcongr; linarith
    linarith
  calc _ ≤ ((1 + 4 / β₁) * Real.exp (β₁ / 4 * x)) ^ 2 * Real.exp (-β₁ * x) := by gcongr
    _ = (1 + 4 / β₁) ^ 2 * (Real.exp (β₁ / 4 * x) * Real.exp (β₁ / 4 * x) * Real.exp (-β₁ * x)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-! ### The starts -/

/-- The perturbation with the amplitude `a`. -/
theorem pert_scale {ε : Mom (n + 1) → ℝ → ℝ} {b L R K : ℝ} {y : ℝ × PS n → ℝ} (h : OptStart.Pert ε b L R K y) (a : ℝ) :
    OptStart.Pert ε b L R (|a| * K) fun z => a * y z where
  energy := h.energy
  b_pos := h.b_pos
  L_pos := h.L_pos
  smooth := contDiff_const.mul h.smooth
  zero P x w hz := by simp only [h.zero P x w hz, mul_zero]
  periodic P x w := by simp only [h.periodic P x w]
  bound z := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bound z) (abs_nonneg a)

/-- The density stays between two multiples of the uniform density. -/
theorem density_ge {ε : Mom (n + 1) → ℝ → ℝ} {b L R K : ℝ} {y : ℝ × PS n → ℝ} (h : OptStart.Pert ε b L R K y) (z : ℝ × PS n) :
    Real.exp (-(2 * K)) * gibbsAt volume ε b z.1 z.2.2 ≤ perturbedDensity ε b L y z := by
  have hZ := h.law.partitionFn_pos z.1
  rw [OptStart.perturbedDensity_eq, gibbsAt]
  calc _ = Real.exp (-K) * Real.exp (-b * ε z.2.2 z.1) / (Real.exp K * partitionFn volume ε b z.1) := by
        rw [show -(2 * K) = -K + -K by ring, Real.exp_add, Real.exp_neg]
        have := (Real.exp_pos K).ne'
        field_simp
    _ ≤ _ := div_le_div₀ (Real.exp_pos _).le (h.le_exp z) (h.mass_pos _) (h.mass_le _)

theorem abs_density_sub_le {ε : Mom (n + 1) → ℝ → ℝ} {b L R K : ℝ} {y : ℝ × PS n → ℝ} (h : OptStart.Pert ε b L R K y) (z : ℝ × PS n) :
    |perturbedDensity ε b L y z - gibbsAt volume ε b z.1 z.2.2| ≤ (Real.exp (2 * K) - 1) * gibbsAt volume ε b z.1 z.2.2 := by
  have h1 := h.density_le z
  have h2 := density_ge h z
  have h3 := (gibbsAt_pos h.law z.1 z.2.2).le
  have h4 : 2 ≤ Real.exp (2 * K) + Real.exp (-(2 * K)) := by
    have e1 := Real.add_one_le_exp (2 * K)
    have e2 := Real.add_one_le_exp (-(2 * K))
    linarith
  refine abs_le.2 ⟨?_, by linarith⟩
  nlinarith

theorem exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

theorem abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
    exact exp_sub_one_le h
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- **The bounds of the starts.** For amplitudes `|a| ≤ 1` the density and its derivatives decay uniformly, and the distance to the uniform state and the
differences in the position are of the order of `a`. -/
theorem exists_dat {ε : Mom (n + 1) → ℝ → ℝ} {b L R K : ℝ} {y : ℝ × PS n → ℝ} (h : OptStart.Pert ε b L R K y) {s : ℝ} (hs : 0 < s) :
    ∃ KG β D : ℝ, 0 ≤ KG ∧ 0 < β ∧ β ≤ 1 ∧ 0 ≤ D ∧ ∀ a : ℝ, |a| ≤ 1 →
      Dat β (fun P => KG * Real.exp (s * |P|)) (fun P z => perturbedDensity ε b L (fun z => a * y z) (P, z)) ∧
      (∀ P (z : PS n), |perturbedDensity ε b L (fun z => a * y z) (P, z) - gibbsAt volume ε b P z.2| ≤ |a| * D * (KG * Real.exp (s * |P|) * Real.exp (-β * ‖z.2‖))) ∧
      ∀ k P (z : PS n), |perturbedDensity ε b L (fun z => a * y z) (P, z + (k, 0)) - perturbedDensity ε b L (fun z => a * y z) (P, z)|
        ≤ |a| * D * |k| * (KG * Real.exp (s * |P|) * Real.exp (-β * ‖z.2‖)) := by
  obtain ⟨K₁, β₁, hK₁, hβ₁, hdec⟩ := exists_gibbs_decay (n + 1) h.b_pos h.energy hs
  obtain ⟨a₀, ha₀, hy1, hy2⟩ := exists_slice_bounds h.L_pos h.smooth h.zero h.periodic
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.bound 0)
  have hb := h.b_pos
  -- constants
  set A : ℝ := b * (4 * (n + 1)) + a₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set KG : ℝ := Real.exp (2 * K) * K₁ * ((1 + A + A ^ 2) * (1 + 4 / β₁) ^ 2) with hKG
  have hKG0 : 0 ≤ KG := by positivity
  set β : ℝ := min (β₁ / 2) 1 with hβ
  have hβ0 : 0 < β := lt_min (by positivity) one_pos
  have hP2 : ∀ a : ℝ, |a| ≤ 1 → OptStart.Pert ε b L R (|a| * K) fun z => a * y z := fun a _ => pert_scale h a
  -- the uniform state with polynomial factors
  have hmain : ∀ (P : ℝ) (w : Mom (n + 1)), Real.exp (2 * K) * gibbsAt volume ε b P w * ((1 + A + A ^ 2) * (1 + ‖w‖) ^ 2)
      ≤ KG * Real.exp (s * |P|) * Real.exp (-β * ‖w‖) := fun P w => by
    have e1 := poly_exp_le hβ₁ (norm_nonneg w)
    have e2 : Real.exp (-(β₁ / 2) * ‖w‖) ≤ Real.exp (-β * ‖w‖) := by
      refine Real.exp_le_exp.2 ?_
      have : β ≤ β₁ / 2 := min_le_left _ _
      nlinarith [norm_nonneg w]
    calc _ ≤ Real.exp (2 * K) * (K₁ * Real.exp (s * |P|) * Real.exp (-β₁ * ‖w‖)) * ((1 + A + A ^ 2) * (1 + ‖w‖) ^ 2) := by gcongr; exact hdec P w
      _ = Real.exp (2 * K) * K₁ * (1 + A + A ^ 2) * Real.exp (s * |P|) * ((1 + ‖w‖) ^ 2 * Real.exp (-β₁ * ‖w‖)) := by ring
      _ ≤ Real.exp (2 * K) * K₁ * (1 + A + A ^ 2) * Real.exp (s * |P|) * ((1 + 4 / β₁) ^ 2 * Real.exp (-β * ‖w‖)) := by
          exact mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) (by positivity)
      _ = _ := by rw [hKG]; ring
  have hone : ∀ w : Mom (n + 1), 1 ≤ (1 + A + A ^ 2) * (1 + ‖w‖) ^ 2 := fun w =>
    one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (by linarith [norm_nonneg w]))
  have hgib : ∀ (P : ℝ) (w : Mom (n + 1)), Real.exp (2 * K) * gibbsAt volume ε b P w ≤ KG * Real.exp (s * |P|) * Real.exp (-β * ‖w‖) := fun P w => by
    have := (gibbsAt_pos h.law P w).le
    exact (le_mul_of_one_le_right (by positivity) (hone w)).trans (hmain P w)
  have hle : ∀ a : ℝ, |a| ≤ 1 → ∀ P (z : PS n), perturbedDensity ε b L (fun z => a * y z) (P, z) ≤ Real.exp (2 * K) * gibbsAt volume ε b P z.2 := fun a ha P z => by
    refine ((hP2 a ha).density_le (P, z)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (gibbsAt_pos h.law _ _).le)
    nlinarith [mul_le_mul_of_nonneg_right ha hK]
  refine ⟨KG, β, 2 * K + a₀ * Real.exp (2 * K), hKG0, hβ0, min_le_right _ _, by positivity, fun a ha => ⟨?_, fun P z => ?_, fun k P z => ?_⟩⟩
  · -- the exponent
    have hEs : ∀ P, ContDiff ℝ ∞ fun z : PS n => -b * ε z.2 P + a * y (P, z) := fun P => by
      have e1 : ContDiff ℝ ∞ fun z : PS n => ε z.2 P := (OptStart.smooth_energy h.energy).comp (contDiff_snd.prodMk contDiff_const)
      have e2 : ContDiff ℝ ∞ fun z : PS n => y (P, z) := h.smooth.comp (contDiff_const.prodMk contDiff_id)
      exact (contDiff_const.mul e1).add (contDiff_const.mul e2)
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ (Mom (n + 1))
    have hEd : ∀ P (z : PS n), fderiv ℝ (fun z : PS n => -b * ε z.2 P + a * y (P, z)) z
        = (-b) • (fderiv ℝ (fun w => ε w P) z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))) + a • fderiv ℝ (fun z : PS n => y (P, z)) z := fun P z => by
      have e1 : HasFDerivAt (fun w => ε w P) (fderiv ℝ (fun w => ε w P) z.2) z.2 :=
        (((OptStart.smooth_energy h.energy).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) z.2).hasFDerivAt
      have e2 : HasFDerivAt (fun z : PS n => y (P, z)) (fderiv ℝ (fun z : PS n => y (P, z)) z) z :=
        ((h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
      exact (((e1.comp z hasFDerivAt_snd).const_mul (-b)).add (e2.const_mul a)).fderiv
    have hE1 : ∀ P (z : PS n), ‖fderiv ℝ (fun z : PS n => -b * ε z.2 P + a * y (P, z)) z‖ ≤ A * (1 + ‖z.2‖) := fun P z => by
      rw [hEd]
      have e1 := (energy_bounds h.energy P).1 z.2
      calc _ ≤ b * (4 * (n + 1) * ‖z.2‖ * 1) + 1 * a₀ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, norm_neg, Real.norm_of_nonneg hb.le]
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
            · rw [norm_smul]
              gcongr
              exacts [ha, hy1 P z]
        _ ≤ _ := by
            rw [hA]
            have : 0 ≤ a₀ * ‖z.2‖ := by positivity
            have : 0 ≤ b * (4 * ((n : ℝ) + 1)) := by positivity
            nlinarith
    have hE2 : ∀ P (z z' : PS n), ‖fderiv ℝ (fun z : PS n => -b * ε z.2 P + a * y (P, z)) z - fderiv ℝ (fun z : PS n => -b * ε z.2 P + a * y (P, z)) z'‖
        ≤ A * ‖z - z'‖ := fun P z z' => by
      rw [hEd, hEd]
      have e1 := (energy_bounds h.energy P).2 z.2 z'.2
      have e2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
      have e3 : ∀ (D₁ D₂ : Mom (n + 1) →L[ℝ] ℝ) (Q₁ Q₂ : PS n →L[ℝ] ℝ), (-b) • D₁.comp (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))) + a • Q₁
          - ((-b) • D₂.comp (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))) + a • Q₂)
          = (-b) • (D₁ - D₂).comp (ContinuousLinearMap.snd ℝ ℝ (Mom (n + 1))) + a • (Q₁ - Q₂) := fun D₁ D₂ Q₁ Q₂ => by
        ext v <;> simp <;> ring
      rw [e3]
      calc _ ≤ b * (4 * (n + 1) * ‖z - z'‖ * 1) + 1 * (a₀ * ‖z - z'‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, norm_neg, Real.norm_of_nonneg hb.le]
              gcongr
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (e1.trans (by gcongr)) hsnd (norm_nonneg _) (by positivity))
            · rw [norm_smul]
              gcongr
              exacts [ha, hy2 P z z']
        _ = _ := by rw [hA]; ring
    have hq := fun P z => exp_quot_bounds (hEs P) hA0 (hE1 P) (hE2 P) ((hP2 a ha).mass_pos P) z
    have hbd : ∀ P (z : PS n), Real.exp (-b * ε z.2 P + a * y (P, z)) / OptStart.massOf ε b L (fun z => a * y z) P * ((1 + A + A ^ 2) * (1 + ‖z.2‖) ^ 2)
        ≤ KG * Real.exp (s * |P|) * Real.exp (-β * ‖z.2‖) := fun P z =>
      (mul_le_mul_of_nonneg_right (hle a ha P z) (by positivity)).trans (hmain P z.2)
    exact
      { cont := (hP2 a ha).smooth_density.continuous
        smooth := fun P => by exact_mod_cast contDiff_infty.1 ((hP2 a ha).smooth_density.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun z : PS n => (P, z))) 2
        le0 := fun P z => by
          rw [abs_of_pos ((hP2 a ha).density_pos _)]
          exact (hle a ha P z).trans (hgib P z.2)
        le1 := fun P z => (hq P z).1.trans (hbd P z)
        le2 := fun P z => (hq P z).2.trans (hbd P z) }
  · have e1 := abs_density_sub_le (hP2 a ha) (P, z)
    refine e1.trans ?_
    have e2 := (gibbsAt_pos h.law P z.2).le
    have e3 := exp_sub_one_le (x := 2 * (|a| * K)) (by positivity)
    have e4 : Real.exp (2 * (|a| * K)) ≤ Real.exp (2 * K) := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right ha hK])
    calc _ ≤ 2 * (|a| * K) * Real.exp (2 * K) * gibbsAt volume ε b P z.2 := by
          refine mul_le_mul_of_nonneg_right (e3.trans (by gcongr)) e2
      _ = |a| * (2 * K) * (Real.exp (2 * K) * gibbsAt volume ε b P z.2) := by ring
      _ ≤ |a| * (2 * K + a₀ * Real.exp (2 * K)) * (KG * Real.exp (s * |P|) * Real.exp (-β * ‖z.2‖)) := by
          have e5 : 0 ≤ a₀ * Real.exp (2 * K) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)) (hgib P z.2) (by positivity) (by positivity)
  · have hz : z + ((k, 0) : PS n) = (z.1 + k, z.2) := by ext <;> simp
    have e0 : |y (P, z + (k, 0)) - y (P, z)| ≤ a₀ * |k| := by
      have e1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z : PS n => y (P, z))
        (fun z _ => (h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z) (fun z _ => hy1 P z) (mem_univ z) (mem_univ (z + (k, 0)))
      rw [add_sub_cancel_left] at e1
      have e2 : ‖((k, 0) : PS n)‖ = |k| := by simp [Prod.norm_def]
      rwa [e2] at e1
    set t := a * (y (P, z + (k, 0)) - y (P, z)) with ht
    have e1 : perturbedDensity ε b L (fun z => a * y z) (P, z + (k, 0)) = perturbedDensity ε b L (fun z => a * y z) (P, z) * Real.exp t := by
      rw [OptStart.perturbedDensity_eq, OptStart.perturbedDensity_eq, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      simp only [ht, hz]
      ring
    have e2 : |t| ≤ |a| * (a₀ * |k|) := by rw [ht, abs_mul]; gcongr
    have e3 : |t| ≤ 2 * K := by
      rw [ht, abs_mul]
      have e4 := h.bound (P, z + (k, 0))
      have e5 := h.bound (P, z)
      calc _ ≤ 1 * (K + K) := by
            gcongr
            exact (abs_sub _ _).trans (add_le_add e4 e5)
        _ = _ := by ring
    have hpos := ((hP2 a ha).density_pos (P, z)).le
    rw [e1, ← mul_sub_one, abs_mul, abs_of_nonneg hpos]
    calc _ ≤ Real.exp (2 * K) * gibbsAt volume ε b P z.2 * (|a| * (a₀ * |k|) * Real.exp (2 * K)) := by
          have e6 := (gibbsAt_pos h.law P z.2).le
          refine mul_le_mul (hle a ha P z) ((abs_exp_sub_one_le' t).trans ?_) (abs_nonneg _) (by positivity)
          gcongr
      _ = |a| * (a₀ * Real.exp (2 * K)) * |k| * (Real.exp (2 * K) * gibbsAt volume ε b P z.2) := by ring
      _ ≤ _ := by
          have e6 := (gibbsAt_pos h.law P z.2).le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)) (abs_nonneg k)) (hgib P z.2) (by positivity) (by positivity)

end WeibelThreshold.OptExist
