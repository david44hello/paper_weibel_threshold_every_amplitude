-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist5.lean - the density along the characteristics: quadratic remainder in the position
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist4

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace WeibelThreshold.OptExist

variable {n : ℕ}

/-- A function of the position with a derivative and with a quadratic remainder `q h²`. -/
def QD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (q : ℝ) : Prop := ∀ x, ∃ m : E, ∀ h : ℝ, ‖f (x + h) - f x - h • m‖ ≤ q * h ^ 2

/-- Products of functions with quadratic remainders. -/
theorem quad_mul {u₁ u₂ : ℝ → ℝ} {m₁ m₂ B₁ B₂ L₁ L₂ q₁ q₂ x : ℝ} (hB₁ : |u₁ x| ≤ B₁) (hB₂ : |u₂ x| ≤ B₂) (hL₁ : ∀ h : ℝ, |u₁ (x + h) - u₁ x| ≤ L₁ * |h|)
    (hL₂ : ∀ h : ℝ, |u₂ (x + h) - u₂ x| ≤ L₂ * |h|) (hq₁ : ∀ h : ℝ, |u₁ (x + h) - u₁ x - h * m₁| ≤ q₁ * h ^ 2)
    (hq₂ : ∀ h : ℝ, |u₂ (x + h) - u₂ x - h * m₂| ≤ q₂ * h ^ 2) (h : ℝ) :
    |u₁ (x + h) * u₂ (x + h) - u₁ x * u₂ x - h * (m₁ * u₂ x + u₁ x * m₂)| ≤ (q₁ * B₂ + B₁ * q₂ + L₁ * L₂) * h ^ 2 := by
  have h1 := hq₁ h
  have h2 := hq₂ h
  have h3 := hL₁ h
  have h4 := hL₂ h
  calc _ = |(u₁ (x + h) - u₁ x - h * m₁) * u₂ x + u₁ x * (u₂ (x + h) - u₂ x - h * m₂) + (u₁ (x + h) - u₁ x) * (u₂ (x + h) - u₂ x)| := by congr 1; ring
    _ ≤ (q₁ * h ^ 2) * B₂ + B₁ * (q₂ * h ^ 2) + (L₁ * |h|) * (L₂ * |h|) := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        have e1 := (abs_nonneg _).trans h1
        have e2 := (abs_nonneg _).trans hB₁
        have e3 := (abs_nonneg _).trans h3
        gcongr
    _ = (q₁ * B₂ + B₁ * q₂) * h ^ 2 + L₁ * L₂ * |h| ^ 2 := by ring
    _ = _ := by rw [sq_abs]; ring

section
variable {C T θ κ : ℝ} {v vz : Mom (n + 1) → ℝ → ℝ} (hv : Vel C v vz) (hp : Par C T θ κ) {F : ℝ → ℝ → FV} (hF : Adm κ F)
include hv hp hF

/-- With quadratic remainders of the fields, the characteristic equations are smooth. -/
theorem Vel.smoothField {k : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) (P : ℝ) :
    SmoothField (pField v vz F P) (fun s => fderiv ℝ (pField v vz F P s)) (lipK C κ P).toNNReal (C * (1 + ‖(0 : Mom (n + 1))‖) + 2 * C * (2 + |P|) * κ)
      (12 * C * (2 + |P|) * (1 + k)) := by
  have hC := zero_le_one.trans hv.one_le
  refine (hv.good hp hF P).smoothField (by positivity) fun s z => ?_
  obtain ⟨m, hm⟩ := hQ s z.1
  exact hv.quad_rhs hp.κ_le hk (hF.le s) (hF.lip s) hm z.2

/-- The derivative of the backward flow. -/
noncomputable def dbk (v vz : Mom (n + 1) → ℝ → ℝ) (F : ℝ → ℝ → FV) (P t : ℝ) (z : PS n) : PS n →L[ℝ] PS n :=
  dtraj (pField v vz F P) (fun s => fderiv ℝ (pField v vz F P s)) t z 0

/-- Quadratic remainder of the backward flow. -/
theorem Vel.bk_quad {k K₂ μ : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) (hK : 0 ≤ K₂) (hμ : 1 ≤ μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hQt : ∀ s ∈ Icc 0 t, QD (F s) (K₂ * Real.exp (μ * s))) (P : ℝ) (z ζ : PS n) :
    ‖bk v vz F P t (z + ζ) - bk v vz F P t z - dbk v vz F P t z ζ‖ ≤
      (Real.exp (C * T) * Real.exp (θ * (2 + |P|))) ^ 3 * (12 * C * (2 + |P|) * ((T + 1) * (1 + K₂ * Real.exp (μ * t)))) * ‖ζ‖ ^ 2 := by
  have hC := zero_le_one.trans hv.one_le
  have hμ0 : 0 < μ := by linarith
  have hS := hv.smoothField hp hF hk hQ P
  have hI : ∀ s, HasDerivAt (fun s => 12 * C * (2 + |P|) * (s + K₂ * (Real.exp (μ * s) / μ))) (12 * C * (2 + |P|) * (1 + K₂ * Real.exp (μ * s))) s := fun s => by
    have h3 : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * s) * μ) s := by simpa using ((hasDerivAt_id s).const_mul μ).exp
    exact (((hasDerivAt_id s).add ((h3.div_const μ).const_mul K₂)).const_mul _).congr_deriv (by field_simp)
  have h1 := hS.quad_back hI (fun s => by positivity) ht0 (fun s hs z' ζ' => by
    obtain ⟨m, hm⟩ := hQt s hs z'.1
    obtain ⟨D, hD⟩ := hv.quad_rhs hp.κ_le (P := P) (by positivity) (hF.le s) (hF.lip s) hm z'.2
    have h2 : HasFDerivAt (pField v vz F P s) D z' := hasFDerivAt_of_quad hD
    rw [h2.fderiv]
    exact hD ζ') z ζ
  refine h1.trans ?_
  have h4 := Real.exp_pos (μ * t)
  have h5 := Real.exp_pos (μ * 0)
  have h6 : Real.exp (μ * t) / μ ≤ Real.exp (μ * t) := div_le_self h4.le hμ
  have h7 : 0 < Real.exp (μ * 0) / μ := by positivity
  have hT := hp.T_nonneg
  gcongr ?_ * _
  refine mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (hv.exp_lipK_le hp ht0 ht P) 3) ?_ ?_ (by positivity)
  · rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h6 hK, mul_nonneg hK h7.le, mul_nonneg hT (mul_nonneg hK h4.le)]
  · rw [← mul_sub]
    refine mul_nonneg (by positivity) ?_
    have h8 : Real.exp (μ * 0) / μ ≤ Real.exp (μ * t) / μ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h8 hK]

variable {β : ℝ} {G : ℝ → ℝ} {ρ : ℝ → PS n → ℝ}

/-- The constant of the quadratic remainder. -/
noncomputable def cQ (C T θ : ℝ) : ℝ := C + C * Real.exp (C * T) ^ 2 / θ + 12 * C ^ 2 * (T + 1) * Real.exp (C * T) ^ 3 / θ ^ 2 + C * Real.exp (C * T)

/-- The integrand of a moment has a quadratic remainder in the position. -/
theorem Vel.psi_quad {φ : Mom (n + 1) → ℝ → ℝ} (hφ : ∀ w p, |φ w p| ≤ C * (1 + |p| + ‖w‖)) (hφt : Tame C φ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : Dat β G ρ)
    {k K₂ μ : ℝ} (hk : 0 ≤ k) (hQ : ∀ s, QD (F s) k) (hK : 0 ≤ K₂) (hμ : 1 ≤ μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hQt : ∀ s ∈ Icc 0 t, QD (F s) (K₂ * Real.exp (μ * s))) (q : ℝ × Mom (n + 1)) :
    QD (fun x => psi v vz F ρ φ t x q) (cQ C T θ * (1 + K₂ * Real.exp (μ * t)) * wt β θ G q) := by
  intro x
  obtain ⟨P, w⟩ := q
  have hC := zero_le_one.trans hv.one_le
  have hC1 := hv.one_le
  have hθ := hp.θ_pos
  have hT := hp.T_nonneg
  have hG := hρ.G_nonneg P
  obtain ⟨-, a2⟩ := hv.tube hp hF hβ0 hβ1 hρ ht0 ht P x w
  have a1 : ∀ y, ‖(bk v vz F P t (y, w)).2 - w‖ ≤ θ * (2 + |P|) := fun y => (hv.tube hp hF hβ0 hβ1 hρ ht0 ht P y w).1
  have h5 := hp.r_le P
  have hE : 1 ≤ Real.exp (θ * (2 + |P|)) := Real.one_le_exp (by positivity)
  set X := Real.exp (θ * (2 + |P|)) with hX
  set M := Real.exp (C * T) with hMdef
  set Q := K₂ * Real.exp (μ * t) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  set W := 1 + ‖w‖ with hW
  have hW1 : 1 ≤ W := by simp [hW]
  have hW0 : 0 ≤ W := by linarith
  have hM : 0 < M := Real.exp_pos _
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set H := G P * Real.exp (-β * ‖w‖) with hH
  have hH0 : 0 ≤ H := mul_nonneg hG (Real.exp_pos _).le
  have hX0 : 0 < X := Real.exp_pos _
  -- the first factor
  let u₁ : ℝ → ℝ := fun y => φ w (P - F t y 0)
  have b1 : |u₁ x| ≤ C * ((2 + |P|) * W) := hv.phi_le hφ ((hF.le t x).trans hp.κ_le) P w
  have hA : ∀ h : ℝ, |F t (x + h) 0 - F t x 0| ≤ |h| := fun h => by
    refine (abs_apply_le (F t (x + h) - F t x) 0).trans ((hF.lip t _ _).trans ?_)
    rw [add_sub_cancel_left]
    exact mul_le_of_le_one_left (abs_nonneg _) hp.κ_le
  have l1 : ∀ h : ℝ, |u₁ (x + h) - u₁ x| ≤ C * |h| := fun h => by
    have h9 := hφt.lip w (P - F t (x + h) 0) w (P - F t x 0)
    rw [sub_self, norm_zero, zero_add, show P - F t (x + h) 0 - (P - F t x 0) = -(F t (x + h) 0 - F t x 0) by ring, abs_neg] at h9
    exact h9.trans (mul_le_mul_of_nonneg_left (hA h) hC)
  obtain ⟨m, hm⟩ := hQt t ⟨ht0, le_rfl⟩ x
  obtain ⟨D, hD1, hD2⟩ := hφt.quad w (P - F t x 0)
  have q1 : ∀ h : ℝ, |u₁ (x + h) - u₁ x - h * D (0, -m 0)| ≤ C * (1 + Q) * h ^ 2 := fun h => by
    have e1 := hD2 0 (-(F t (x + h) 0 - F t x 0))
    rw [add_zero, norm_zero, zero_add, abs_neg, show P - F t x 0 + -(F t (x + h) 0 - F t x 0) = P - F t (x + h) 0 by ring] at e1
    have e2 := hD1 0 (-(F t (x + h) 0 - F t x 0 - h * m 0))
    rw [norm_zero, zero_add, abs_neg] at e2
    have e3 : |F t (x + h) 0 - F t x 0 - h * m 0| ≤ Q * h ^ 2 := (abs_apply_le (F t (x + h) - F t x - h • m) 0).trans (hm h)
    have e4 : D (0, -(F t (x + h) 0 - F t x 0)) - h * D (0, -m 0) = D (0, -(F t (x + h) 0 - F t x 0 - h * m 0)) := by
      rw [← smul_eq_mul, ← map_smul, ← map_sub]
      congr 1
      ext
      · simp
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
    calc _ = |(φ w (P - F t (x + h) 0) - φ w (P - F t x 0) - D (0, -(F t (x + h) 0 - F t x 0))) + (D (0, -(F t (x + h) 0 - F t x 0)) - h * D (0, -m 0))| := by
          simp only [u₁]; congr 1; ring
      _ ≤ C * |F t (x + h) 0 - F t x 0| ^ 2 + C * (Q * h ^ 2) := (abs_add_le _ _).trans (add_le_add e1 (by rw [e4]; exact e2.trans (by gcongr)))
      _ ≤ C * |h| ^ 2 + C * (Q * h ^ 2) := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hA h) 2) hC
          linarith
      _ = _ := by rw [sq_abs]; ring
  -- the second factor
  let u₂ : ℝ → ℝ := fun y => ρ P (bk v vz F P t (y, w))
  have b2 : |u₂ x| ≤ H * X := (hρ.le0 P _).trans ((hρ.tube_le hβ0 P (a1 x)).trans a2)
  have hz : ∀ h : ℝ, ((x + h, w) : PS n) = (x, w) + (h, 0) := fun h => by simp
  have hn : ∀ h : ℝ, ‖((h, 0) : PS n)‖ = |h| := fun h => by simp [Prod.norm_def]
  have lZ : ∀ h : ℝ, ‖bk v vz F P t (x + h, w) - bk v vz F P t (x, w)‖ ≤ M * X * |h| := fun h => by
    have e1 := (hv.good hp hF P).norm_traj_sub_le t 0 (x + h, w) (x, w)
    rw [hz, add_sub_cancel_left, hn, zero_sub, abs_neg, abs_of_nonneg ht0] at e1
    rw [hz]
    exact e1.trans (mul_le_mul_of_nonneg_right (hv.exp_lipK_le hp ht0 ht P) (abs_nonneg _))
  have l2 : ∀ h : ℝ, |u₂ (x + h) - u₂ x| ≤ H * X * (M * X) * |h| := fun h => by
    refine (hρ.tube_sub_le hβ0 P (a1 x) (a1 (x + h))).trans ?_
    rw [mul_assoc (H * X)]
    exact mul_le_mul a2 (lZ h) (norm_nonneg _) (by positivity)
  set R := (M * X) ^ 3 * (12 * C * (2 + |P|) * ((T + 1) * (1 + Q))) with hR
  have hR0 : 0 ≤ R := by positivity
  let D' := fderiv ℝ (ρ P) (bk v vz F P t (x, w))
  have q2 : ∀ h : ℝ, |u₂ (x + h) - u₂ x - h * D' (dbk v vz F P t (x, w) (1, 0))| ≤ H * X * ((M * X) ^ 2 + R) * h ^ 2 := fun h => by
    have e1 := hρ.tube_quad hβ0 P (a1 x) (a1 (x + h))
    have e2 := hv.bk_quad hp hF hk hQ hK hμ ht0 ht hQt P (x, w) (h, 0)
    rw [← hz, hn, sq_abs] at e2
    have e3 : dbk v vz F P t (x, w) (h, 0) = h • dbk v vz F P t (x, w) (1, 0) := by rw [← map_smul]; congr 1; simp
    have e4 : ‖D'‖ ≤ H * X := (hρ.le1 P _).trans ((hρ.tube_le hβ0 P (a1 x)).trans a2)
    have e5 : |D' (bk v vz F P t (x + h, w) - bk v vz F P t (x, w)) - h * D' (dbk v vz F P t (x, w) (1, 0))| ≤ H * X * (R * h ^ 2) := by
      rw [← smul_eq_mul, ← map_smul, ← map_sub, ← e3]
      exact (D'.le_opNorm _).trans (mul_le_mul e4 e2 (norm_nonneg _) (by positivity))
    calc _ = |(u₂ (x + h) - u₂ x - D' (bk v vz F P t (x + h, w) - bk v vz F P t (x, w)))
          + (D' (bk v vz F P t (x + h, w) - bk v vz F P t (x, w)) - h * D' (dbk v vz F P t (x, w) (1, 0)))| := by congr 1; ring
      _ ≤ H * X * (M * X * |h|) ^ 2 + H * X * (R * h ^ 2) := by
          refine (abs_add_le _ _).trans (add_le_add (e1.trans ?_) e5)
          exact mul_le_mul a2 (pow_le_pow_left₀ (norm_nonneg _) (lZ h) 2) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, sq_abs]; ring
  refine ⟨D (0, -m 0) * u₂ x + u₁ x * D' (dbk v vz F P t (x, w) (1, 0)), fun h => ?_⟩
  refine (quad_mul b1 b2 l1 l2 q1 q2 h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg h))
  have hQ1 : 1 ≤ 1 + Q := by linarith
  have p1 : X ≤ X ^ 6 := le_self_pow₀ hE (by norm_num)
  have p2 : X ^ 2 ≤ X ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  have p4 : X ^ 4 ≤ X ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  have hWQ : 1 ≤ W * (1 + Q) := one_le_mul_of_one_le_of_one_le hW1 hQ1
  have t1 : C * (1 + Q) * (H * X) ≤ C * ((1 + Q) * (H * X ^ 6 * W)) := by
    calc _ = C * ((1 + Q) * (H * X * 1)) := by ring
      _ ≤ _ := by gcongr
  have t2 : C * ((2 + |P|) * W) * (H * X * ((M * X) ^ 2)) ≤ C * M ^ 2 / θ * ((1 + Q) * (H * X ^ 6 * W)) := by
    calc _ ≤ C * ((X / θ) * W) * (H * X * ((M * X) ^ 2)) := by gcongr
      _ = C * M ^ 2 / θ * (1 * (H * X ^ 4 * W)) := by ring
      _ ≤ _ := by gcongr
  have t3 : C * ((2 + |P|) * W) * (H * X * R) ≤ 12 * C ^ 2 * (T + 1) * M ^ 3 / θ ^ 2 * ((1 + Q) * (H * X ^ 6 * W)) := by
    calc _ ≤ C * ((X / θ) * W) * (H * X * ((M * X) ^ 3 * (12 * C * (X / θ) * ((T + 1) * (1 + Q))))) := by rw [hR]; gcongr
      _ = _ := by field_simp
  have t4 : C * (H * X * (M * X)) ≤ C * M * ((1 + Q) * (H * X ^ 6 * W)) := by
    calc _ = C * M * (1 * (H * X ^ 2 * 1)) := by ring
      _ ≤ _ := by gcongr
  calc _ = C * (1 + Q) * (H * X) + C * ((2 + |P|) * W) * (H * X * ((M * X) ^ 2)) + C * ((2 + |P|) * W) * (H * X * R) + C * (H * X * (M * X)) := by ring
    _ ≤ (C + C * M ^ 2 / θ + 12 * C ^ 2 * (T + 1) * M ^ 3 / θ ^ 2 + C * M) * ((1 + Q) * (H * X ^ 6 * W)) := by linarith
    _ = _ := by unfold cQ wt; simp only [← hX, ← hMdef, ← hW, hH]; ring

end

end WeibelThreshold.OptExist
