-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Modes2.lean - the linear threshold in a rectangle: a rotation of the momenta turns every plane wave into the one-dimensional case
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalLinearFacts

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace WeibelThreshold

namespace Rotation

/-- The rotation of the plane with `(R w)₀ = c w₀ + s w₁` and `(R w)₁ = -s w₀ + c w₁`, for `c² + s² = 1`. -/
theorem exists_rotation {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ R : Mom 2 ≃ₗᵢ[ℝ] Mom 2, ∀ w, R w 0 = c * w 0 + s * w 1 ∧ R w 1 = -s * w 0 + c * w 1 := by
  let f : Mom 2 →ₗ[ℝ] Mom 2 :=
    { toFun := fun w => WithLp.toLp 2 ![c * w 0 + s * w 1, -s * w 0 + c * w 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have hf : ∀ w, ‖f w‖ = ‖w‖ := fun w => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    change (c * w 0 + s * w 1) ^ 2 + (-s * w 0 + c * w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * h
  refine ⟨(⟨f, hf⟩ : Mom 2 →ₗᵢ[ℝ] Mom 2).toLinearIsometryEquiv rfl, fun w => ⟨?_, ?_⟩⟩ <;> rfl

theorem integral_comp_pres {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {R : Ω → Ω} (hR : MeasurePreserving R F F) {f : Ω → ℂ} (hf : AEStronglyMeasurable f F) :
    ∫ q, f (R q) ∂F = ∫ q, f q ∂F := by
  have h := integral_map hR.aemeasurable (f := f) (by rwa [hR.map_eq])
  rw [hR.map_eq] at h
  exact h.symm

theorem ae_zero_of_comp {Ω : Type*} [MeasurableSpace Ω] {F : Measure Ω} {R : Ω → Ω} (hR : MeasurePreserving R F F) {f : Ω → ℂ} (hf : AEStronglyMeasurable f F)
    (h : (fun q => f (R q)) =ᵐ[F] 0) : f =ᵐ[F] 0 := by
  have h1 := eLpNorm_comp_measurePreserving (p := 2) hf hR
  exact (eLpNorm_eq_zero_iff two_ne_zero).1 (h1.symm.trans ((eLpNorm_eq_zero_iff two_ne_zero).2 h))

section Turn

variable {ε h k : Mom 2 → ℝ → ℝ} {b lam κ c s : ℝ} {g : Measure ℝ} [SFinite g] {σ : ℂ} {y : ℝ × Mom 2 → ℂ} {a : ℂ}

/-- A mode with the wave vector `κ (c, s)`, turned into the direction of the first axis. -/
theorem IsMode2.turn {e₁ e₂ bz : ℂ} (hε : EnergyLaw volume ε b) (hK : Kinetic ε h k) (hrε : IsRadial ε) (hrh : IsRadial h) (hrk : IsRadial k) (hcs : c ^ 2 + s ^ 2 = 1)
    (hm : IsMode2 ε b g lam (κ * c) (κ * s) σ y a e₁ e₂ bz) :
    ∃ R : ℝ × Mom 2 → ℝ × Mom 2, MeasurePreserving R (uniformState ε b g) (uniformState ε b g) ∧
      IsMode (n := 1) ε b g lam κ σ (fun q => y (R q)) a (c * e₁ + s * e₂) (fun _ => -s * e₁ + c * e₂) fun _ => bz := by
  obtain ⟨T, hT⟩ := exists_rotation (c := c) (s := -s) (by rw [neg_sq]; exact hcs)
  have hR := measurePreserving_uniformState (g := g) hε hrε T
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hh : ∀ w p, h (T w) p = h w p := fun w p => hrh _ _ _ (T.norm_map w)
  have hk : ∀ w p, k (T w) p = k w p := fun w p => hrk _ _ _ (T.norm_map w)
  have hz : ∀ w p, velZ ε (T w) p = velZ ε w p := fun w p => by rw [hK.velZ_eq, hK.velZ_eq, hh]
  have hd : ∀ w p, deriv (velZ ε (T w)) p = deriv (velZ ε w) p := fun w p => by rw [hK.deriv_velZ, hK.deriv_velZ, hh, hk]
  have h0 : ∀ w p, velW ε 0 w p = c * velW ε 0 (T w) p + s * velW ε 1 (T w) p := fun w p => by
    rw [hK.velW_eq, hK.velW_eq, hK.velW_eq, hh, (hT w).1, (hT w).2]
    linear_combination -(w 0 * h w p) * hcs
  have h1 : ∀ w p, velW ε 1 w p = -s * velW ε 0 (T w) p + c * velW ε 1 (T w) p := fun w p => by
    rw [hK.velW_eq, hK.velW_eq, hK.velW_eq, hh, (hT w).1, (hT w).2]
    linear_combination -(w 1 * h w p) * hcs
  have i0 := hm.finite_currents.2 0
  have i1 := hm.finite_currents.2 1
  have j0 : Integrable (fun q : ℝ × Mom 2 => (velW ε 0 q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine ((hR.integrable_comp_of_integrable i0).const_mul (c : ℂ) |>.add ((hR.integrable_comp_of_integrable i1).const_mul (s : ℂ))).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Function.comp_apply, h0 q.2 q.1]
    push_cast
    ring
  have j1 : Integrable (fun q : ℝ × Mom 2 => (velW ε 1 q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine ((hR.integrable_comp_of_integrable i0).const_mul (-s : ℂ) |>.add ((hR.integrable_comp_of_integrable i1).const_mul (c : ℂ))).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Function.comp_apply, h1 q.2 q.1]
    push_cast
    ring
  have e0 : ∫ q : ℝ × Mom 2, (velW ε 0 q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g
      = c * ∫ q, (velW ε 0 q.2 q.1 : ℂ) * y q ∂uniformState ε b g + s * ∫ q, (velW ε 1 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i1.const_mul _)]
    refine Eq.trans ?_ (integral_comp_pres hR (f := fun q : ℝ × Mom 2 => (c : ℂ) * ((velW ε 0 q.2 q.1 : ℂ) * y q) + (s : ℂ) * ((velW ε 1 q.2 q.1 : ℂ) * y q))
      ((i0.const_mul (c : ℂ)).add (i1.const_mul (s : ℂ))).aestronglyMeasurable)
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, h0 q.2 q.1]
    push_cast
    ring
  have e1 : ∫ q : ℝ × Mom 2, (velW ε 1 q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g
      = -s * ∫ q, (velW ε 0 q.2 q.1 : ℂ) * y q ∂uniformState ε b g + c * ∫ q, (velW ε 1 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i1.const_mul _)]
    refine Eq.trans ?_ (integral_comp_pres hR (f := fun q : ℝ × Mom 2 => (-s : ℂ) * ((velW ε 0 q.2 q.1 : ℂ) * y q) + (c : ℂ) * ((velW ε 1 q.2 q.1 : ℂ) * y q))
      ((i0.const_mul (-s : ℂ)).add (i1.const_mul (c : ℂ))).aestronglyMeasurable)
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, h1 q.2 q.1]
    push_cast
    ring
  have ez : ∫ q : ℝ × Mom 2, (velZ ε q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g = ∫ q, (velZ ε q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_comp_pres hR hm.finite_currents.1.aestronglyMeasurable]
    simp only [hz]
  have iz : Integrable (fun q : ℝ × Mom 2 => (velZ ε q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine (hR.integrable_comp_of_integrable hm.finite_currents.1).congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, hz]
  refine ⟨_, hR, ⟨hm.square_integrable.comp_measurePreserving hR, hR.integrable_comp_of_integrable hm.finite_charge, ⟨iz, fun j => ?_⟩, hm.finite_shift, ?_, fun _ => ?_, ?_, ?_, fun i => ?_, ?_⟩⟩
  · fin_cases j
    · exact j0
    · exact j1
  · filter_upwards [hR.quasiMeasurePreserving.ae hm.vlasov] with q hq
    have q0 := h0 q.2 q.1
    have q1 := h1 q.2 q.1
    simp only [hz] at hq
    rw [Fin.sum_univ_one]
    change (σ + Complex.I * κ * (velW ε 0 q.2 q.1 : ℂ)) * y (q.1, T q.2) = -b * (velW ε 0 q.2 q.1 : ℂ) * (c * e₁ + s * e₂)
      + Complex.I * κ * b * (velW ε 0 q.2 q.1 : ℂ) * velZ ε q.2 q.1 * a - b * ((velW ε 1 q.2 q.1 : ℂ) * (-s * e₁ + c * e₂))
    rw [q0, q1]
    push_cast at hq ⊢
    linear_combination hq + b * ((velW ε 0 (T q.2) q.1 : ℂ) * e₁ + (velW ε 1 (T q.2) q.1 : ℂ) * e₂) * hC
  · have := hm.faraday
    push_cast at this
    linear_combination this
  · have := hm.ampere_z
    rw [ez, ← this]
    push_cast
    linear_combination -(lam : ℂ) ^ 2 * κ ^ 2 * a * hC
  · refine Eq.trans ?_ e0.symm
    have a1 := hm.ampere_1
    have a2 := hm.ampere_2
    push_cast at a1 a2
    linear_combination (c : ℂ) * a1 + (s : ℂ) * a2
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Eq.trans ?_ e1.symm
    have a1 := hm.ampere_1
    have a2 := hm.ampere_2
    push_cast at a1 a2
    linear_combination -(s : ℂ) * a1 + (c : ℂ) * a2 - (lam : ℂ) ^ 2 * Complex.I * κ * bz * hC
  · have h2 := integral_comp_pres hR hm.finite_charge.aestronglyMeasurable
    have := hm.gauss
    push_cast at this
    rw [h2, ← this]
    ring

/-- A mode along the first axis, turned into the direction `(c, s)`. -/
theorem IsMode.turn {ex : ℂ} {et bt : Fin 1 → ℂ} (hε : EnergyLaw volume ε b) (hK : Kinetic ε h k) (hrε : IsRadial ε) (hrh : IsRadial h) (hrk : IsRadial k) (hcs : c ^ 2 + s ^ 2 = 1)
    (hm : IsMode (n := 1) ε b g lam κ σ y a ex et bt) :
    ∃ R : ℝ × Mom 2 → ℝ × Mom 2, MeasurePreserving R (uniformState ε b g) (uniformState ε b g) ∧
      IsMode2 ε b g lam (κ * c) (κ * s) σ (fun q => y (R q)) a (c * ex - s * et 0) (s * ex + c * et 0) (bt 0) := by
  obtain ⟨T, hT⟩ := exists_rotation hcs
  have hR := measurePreserving_uniformState (g := g) hε hrε T
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hh : ∀ w p, h (T w) p = h w p := fun w p => hrh _ _ _ (T.norm_map w)
  have hk : ∀ w p, k (T w) p = k w p := fun w p => hrk _ _ _ (T.norm_map w)
  have hz : ∀ w p, velZ ε (T w) p = velZ ε w p := fun w p => by rw [hK.velZ_eq, hK.velZ_eq, hh]
  have h0 : ∀ w p, velW ε 0 w p = c * velW ε 0 (T w) p - s * velW ε 1 (T w) p := fun w p => by
    rw [hK.velW_eq, hK.velW_eq, hK.velW_eq, hh, (hT w).1, (hT w).2]
    linear_combination -(w 0 * h w p) * hcs
  have h1 : ∀ w p, velW ε 1 w p = s * velW ε 0 (T w) p + c * velW ε 1 (T w) p := fun w p => by
    rw [hK.velW_eq, hK.velW_eq, hK.velW_eq, hh, (hT w).1, (hT w).2]
    linear_combination -(w 1 * h w p) * hcs
  have i0 : Integrable (fun q : ℝ × Mom 2 => (velW ε 0 q.2 q.1 : ℂ) * y q) (uniformState ε b g) := hm.finite_currents.2 0
  have i1 : Integrable (fun q : ℝ × Mom 2 => (velW ε 1 q.2 q.1 : ℂ) * y q) (uniformState ε b g) := hm.finite_currents.2 1
  have a1 : (lam : ℂ) ^ 2 * σ * ex = ∫ q : ℝ × Mom 2, (velW ε 0 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := hm.ampere_x
  have a2 : (lam : ℂ) ^ 2 * (σ * et 0 + Complex.I * κ * bt 0) = ∫ q : ℝ × Mom 2, (velW ε 1 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := hm.ampere_t 0
  have j0 : Integrable (fun q : ℝ × Mom 2 => (velW ε 0 q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine ((hR.integrable_comp_of_integrable i0).const_mul (c : ℂ) |>.add ((hR.integrable_comp_of_integrable i1).const_mul (-s : ℂ))).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Function.comp_apply, h0 q.2 q.1]
    push_cast
    ring
  have j1 : Integrable (fun q : ℝ × Mom 2 => (velW ε 1 q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine ((hR.integrable_comp_of_integrable i0).const_mul (s : ℂ) |>.add ((hR.integrable_comp_of_integrable i1).const_mul (c : ℂ))).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Function.comp_apply, h1 q.2 q.1]
    push_cast
    ring
  have e0 : ∫ q : ℝ × Mom 2, (velW ε 0 q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g
      = c * ∫ q, (velW ε 0 q.2 q.1 : ℂ) * y q ∂uniformState ε b g + -s * ∫ q, (velW ε 1 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i1.const_mul _)]
    refine Eq.trans ?_ (integral_comp_pres hR (f := fun q : ℝ × Mom 2 => (c : ℂ) * ((velW ε 0 q.2 q.1 : ℂ) * y q) + (-s : ℂ) * ((velW ε 1 q.2 q.1 : ℂ) * y q))
      ((i0.const_mul (c : ℂ)).add (i1.const_mul (-s : ℂ))).aestronglyMeasurable)
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, h0 q.2 q.1]
    push_cast
    ring
  have e1 : ∫ q : ℝ × Mom 2, (velW ε 1 q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g
      = s * ∫ q, (velW ε 0 q.2 q.1 : ℂ) * y q ∂uniformState ε b g + c * ∫ q, (velW ε 1 q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i1.const_mul _)]
    refine Eq.trans ?_ (integral_comp_pres hR (f := fun q : ℝ × Mom 2 => (s : ℂ) * ((velW ε 0 q.2 q.1 : ℂ) * y q) + (c : ℂ) * ((velW ε 1 q.2 q.1 : ℂ) * y q))
      ((i0.const_mul (s : ℂ)).add (i1.const_mul (c : ℂ))).aestronglyMeasurable)
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, h1 q.2 q.1]
    push_cast
    ring
  have ez : ∫ q : ℝ × Mom 2, (velZ ε q.2 q.1 : ℂ) * y (q.1, T q.2) ∂uniformState ε b g = ∫ q, (velZ ε q.2 q.1 : ℂ) * y q ∂uniformState ε b g := by
    rw [← integral_comp_pres hR hm.finite_currents.1.aestronglyMeasurable]
    simp only [hz]
  have iz : Integrable (fun q : ℝ × Mom 2 => (velZ ε q.2 q.1 : ℂ) * y (q.1, T q.2)) (uniformState ε b g) := by
    refine (hR.integrable_comp_of_integrable hm.finite_currents.1).congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, hz]
  refine ⟨_, hR, ⟨hm.square_integrable.comp_measurePreserving hR, hR.integrable_comp_of_integrable hm.finite_charge, ⟨iz, fun j => ?_⟩, hm.finite_shift, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · fin_cases j
    · exact j0
    · exact j1
  · filter_upwards [hR.quasiMeasurePreserving.ae hm.vlasov] with q hq
    have q0 := h0 q.2 q.1
    have q1 := h1 q.2 q.1
    have hq' : (σ + Complex.I * κ * (velW ε 0 (T q.2) q.1 : ℂ)) * y (q.1, T q.2) = -b * (velW ε 0 (T q.2) q.1 : ℂ) * ex
        + Complex.I * κ * b * (velW ε 0 (T q.2) q.1 : ℂ) * velZ ε q.2 q.1 * a - b * ((velW ε 1 (T q.2) q.1 : ℂ) * et 0) := by
      rw [Fin.sum_univ_one] at hq
      simp only [hz] at hq
      exact hq
    rw [q0, q1]
    push_cast
    linear_combination hq' + (Complex.I * κ * (velW ε 0 (T q.2) q.1 : ℂ) * y (q.1, T q.2) + b * (velW ε 0 (T q.2) q.1 : ℂ) * ex
      + b * (velW ε 1 (T q.2) q.1 : ℂ) * et 0 - Complex.I * κ * b * (velW ε 0 (T q.2) q.1 : ℂ) * velZ ε q.2 q.1 * a) * hC
  · have := hm.faraday 0
    push_cast
    linear_combination this + Complex.I * κ * et 0 * hC
  · have := hm.ampere_z
    rw [ez, ← this]
    push_cast
    linear_combination (lam : ℂ) ^ 2 * κ ^ 2 * a * hC
  · rw [e0, ← a1, ← a2]
    push_cast
    ring
  · rw [e1, ← a1, ← a2]
    push_cast
    ring
  · have h2 := integral_comp_pres hR hm.finite_charge.aestronglyMeasurable
    rw [h2, ← hm.gauss]
    push_cast
    linear_combination (lam : ℂ) ^ 2 * Complex.I * κ * ex * hC

/-- **Isotropy.** The modes with the wave vector `κ (c, s)` have the same rates as the one-dimensional modes with the wavenumber `κ`. -/
theorem hasMode2_iff (hε : EnergyLaw volume ε b) (hK : Kinetic ε h k) (hrε : IsRadial ε) (hrh : IsRadial h) (hrk : IsRadial k) (hcs : c ^ 2 + s ^ 2 = 1) :
    HasMode2 ε b g lam (κ * c) (κ * s) σ ↔ HasMode 1 ε b g lam κ σ := by
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  constructor
  · rintro ⟨y, a, e₁, e₂, bz, hm, hne⟩
    obtain ⟨R, hR, hm'⟩ := IsMode2.turn hε hK hrε hrh hrk hcs hm
    refine ⟨_, _, _, _, _, hm', fun ⟨hy, ha, hx, ht, hbt⟩ => hne ⟨ae_zero_of_comp hR hm.finite_charge.aestronglyMeasurable hy, ha, ?_, ?_, congrFun hbt 0⟩⟩
    · have ht0 : -(s : ℂ) * e₁ + c * e₂ = 0 := congrFun ht 0
      linear_combination (c : ℂ) * hx - (s : ℂ) * ht0 - e₁ * hC
    · have ht0 : -(s : ℂ) * e₁ + c * e₂ = 0 := congrFun ht 0
      linear_combination (s : ℂ) * hx + (c : ℂ) * ht0 - e₂ * hC
  · rintro ⟨y, a, ex, et, bt, hm, hne⟩
    obtain ⟨R, hR, hm'⟩ := IsMode.turn hε hK hrε hrh hrk hcs hm
    refine ⟨_, _, _, _, _, hm', fun ⟨hy, ha, h1, h2, hbz⟩ => hne ⟨ae_zero_of_comp hR hm.finite_charge.aestronglyMeasurable hy, ha, ?_, ?_, ?_⟩⟩
    · linear_combination (c : ℂ) * h1 + (s : ℂ) * h2 - ex * hC
    · ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Pi.zero_apply]
      linear_combination -(s : ℂ) * h1 + (c : ℂ) * h2 - et 0 * hC
    · ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hbz

end Turn

/-- Length and direction of a wave vector. -/
theorem exists_direction (k₁ k₂ : ℝ) : ∃ κ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ k₁ = κ * c ∧ k₂ = κ * s ∧ κ ^ 2 = k₁ ^ 2 + k₂ ^ 2 := by
  have hs : √(k₁ ^ 2 + k₂ ^ 2) ^ 2 = k₁ ^ 2 + k₂ ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_ne (√(k₁ ^ 2 + k₂ ^ 2)) 0 with h | h
  · rw [h] at hs
    have h1 : k₁ = 0 := by nlinarith [sq_nonneg k₁, sq_nonneg k₂]
    have h2 : k₂ = 0 := by nlinarith [sq_nonneg k₁, sq_nonneg k₂]
    exact ⟨0, 1, 0, by norm_num, by simp [h1], by simp [h2], by simp [h1, h2]⟩
  · refine ⟨_, k₁ / √(k₁ ^ 2 + k₂ ^ 2), k₂ / √(k₁ ^ 2 + k₂ ^ 2), ?_, by field_simp, by field_simp, hs⟩
    have h2 : k₁ ^ 2 + k₂ ^ 2 ≠ 0 := fun h0 => h (by rw [h0, Real.sqrt_zero])
    rw [div_pow, div_pow, ← add_div, hs, div_self h2]

/-- What the rotation uses, for both kinetic energies. -/
theorem exists_radial {ε : Mom 2 → ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hε : ε = energyNR ∨ ε = energyRel) :
    ∃ h k, EnergyLaw volume ε b ∧ Kinetic ε h k ∧ IsRadial ε ∧ IsRadial h ∧ IsRadial k := by
  rcases hε with rfl | rfl
  · exact ⟨_, _, energyLaw_NR 2 hb, kinetic_NR, isRadial_energyNR 2, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · exact ⟨_, _, energyLaw_Rel 2 hb, kinetic_Rel, isRadial_energyRel 2, isRadial_lorentz_inv 2, fun w w' p hw => by simp only [lorentz, hw]⟩

/-- A wavenumber `2π m / l` with an integer `m ≠ 0` is at least `2π / ℓ` if `l ≤ ℓ`. -/
theorem sq_wavenumber_le {l ℓ : ℝ} (hl : 0 < l) (hle : l ≤ ℓ) {m : ℤ} (hm : m ≠ 0) : (2 * π / ℓ) ^ 2 ≤ (2 * π * m / l) ^ 2 := by
  have h0 : (0 : ℤ) < m ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h0
  have h2 : 2 * π / ℓ ≤ 2 * π / l := div_le_div_of_nonneg_left (by positivity) hl hle
  have h3 : (2 * π / ℓ) ^ 2 ≤ (2 * π / l) ^ 2 := pow_le_pow_left₀ (by have := hl.trans_le hle; positivity) h2 2
  calc _ ≤ (2 * π / l) ^ 2 := h3
    _ ≤ (m : ℝ) ^ 2 * (2 * π / l) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
    _ = _ := by ring

end Rotation

open Rotation

/-- **The linear threshold in a rectangle.** -/
theorem linear_threshold_2 {ε : Mom 2 → ℝ → ℝ} {b L₁ L₂ ℓ lam : ℝ} (hb : 0 < b) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hℓ : ℓ = max L₁ L₂) (hlam : 0 < lam) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hε : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) (hν0 : ∫ u, u ∂ν = 0) :
    ((∃ (m₁ m₂ : ℤ) (σ : ℝ), 0 < σ ∧ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) ↔ (2 * π / ℓ * lam) ^ 2 < b * ∫ u, u ^ 2 ∂ν) ∧
      (b * ∫ u, u ^ 2 ∂ν ≤ (2 * π / ℓ * lam) ^ 2 → ∀ (m₁ m₂ : ℤ) (σ : ℂ), 0 < σ.re →
        ¬ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ) := by
  obtain ⟨h, k, hlaw, hK, hrε, hrh, hrk⟩ := exists_radial hb (hε.imp And.left And.left)
  have hU : UniformFacts 1 ε b (beamMomentum (volume : Measure (Mom 2)) ε b ν) (b * ∫ u, u ^ 2 ∂ν) := OptLinear.uniformFacts_beams (n := 1) hb hε hν0
  have hg : SFinite (beamMomentum (volume : Measure (Mom 2)) ε b ν) := by unfold beamMomentum; infer_instance
  have hl1 : L₁ ≤ ℓ := hℓ ▸ le_max_left _ _
  have hl2 : L₂ ≤ ℓ := hℓ ▸ le_max_right _ _
  have hℓ0 : 0 < ℓ := h₁.trans_le hl1
  have hstable : b * ∫ u, u ^ 2 ∂ν ≤ (2 * π / ℓ * lam) ^ 2 → ∀ (m₁ m₂ : ℤ) (σ : ℂ), 0 < σ.re →
      ¬ HasMode2 ε b (beamMomentum volume ε b ν) lam (2 * π * m₁ / L₁) (2 * π * m₂ / L₂) σ := by
    intro hthr m₁ m₂ σ hσ hm
    obtain ⟨κ, c, s, hcs, hc, hs, hκ⟩ := exists_direction (2 * π * m₁ / L₁) (2 * π * m₂ / L₂)
    rw [hc, hs, hasMode2_iff hlaw hK hrε hrh hrk hcs] at hm
    refine hU.no_mode hb hlam ?_ hσ hm
    have hbig : (2 * π / ℓ) ^ 2 ≤ κ ^ 2 → b * ∫ u, u ^ 2 ∂ν ≤ (κ * lam) ^ 2 := fun hle => by
      rw [mul_pow] at hthr ⊢
      exact hthr.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    by_cases hm1 : m₁ = 0
    · by_cases hm2 : m₂ = 0
      · left
        rw [hm1, hm2] at hκ
        simpa using hκ
      · exact Or.inr (hbig (by rw [hκ]; exact (sq_wavenumber_le h₂ hl2 hm2).trans (le_add_of_nonneg_left (sq_nonneg _))))
    · exact Or.inr (hbig (by rw [hκ]; exact (sq_wavenumber_le h₁ hl1 hm1).trans (le_add_of_nonneg_right (sq_nonneg _))))
  refine ⟨⟨fun ⟨m₁, m₂, σ, hσ, hm⟩ => ?_, fun hthr => ?_⟩, hstable⟩
  · by_contra hcon
    exact hstable (not_lt.1 hcon) m₁ m₂ σ (by simpa using hσ) hm
  · obtain ⟨σ, hσ, hm⟩ := (hU.threshold hb hlam (κ := 2 * π / ℓ) (by positivity)).2 hthr
    rcases le_total L₂ L₁ with hle | hle
    · refine ⟨1, 0, σ, hσ, ?_⟩
      have h3 := (hasMode2_iff hlaw hK hrε hrh hrk (c := 1) (s := 0) (by norm_num)).2 hm
      rw [hℓ, max_eq_left hle] at h3
      simpa using h3
    · refine ⟨0, 1, σ, hσ, ?_⟩
      have h3 := (hasMode2_iff hlaw hK hrε hrh hrk (c := 0) (s := 1) (by norm_num)).2 hm
      rw [hℓ, max_eq_right hle] at h3
      simpa using h3

end WeibelThreshold
