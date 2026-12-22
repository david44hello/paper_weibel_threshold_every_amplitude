-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Particles1.lean - entropy and energy of the electrons with one canonical momentum, one space dimension
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.Kinetics
public import WeibelThreshold.Laws
public import WeibelThreshold.C1Calculus1

@[expose] public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace WeibelThreshold

/-- Power of the electric field on an electron, `-v · E`, at the point `y = (x, w)` and canonical momentum `P`. -/
noncomputable def power1 {n : ℕ} (ε : Mom (n + 1) → ℝ → ℝ) (Φ : Fields1 n) (I : Set ℝ) (s P : ℝ) (y : ℝ × Mom (n + 1)) : ℝ :=
  -(velZ ε y.2 (P - Φ.A s y.1) * dt I Φ.A s y.1 + velW ε 0 y.2 (P - Φ.A s y.1) * Φ.Ex s y.1
    + ∑ i, velW ε (Fin.succ i) y.2 (P - Φ.A s y.1) * Φ.Et i s y.1)

namespace OneDim

/-! ### Velocities and force -/

section

variable {d : ℕ} {ε h k : Mom d → ℝ → ℝ}

theorem hasLineDerivAt_coord_mul (hK : Kinetic ε h k) (i j : Fin d) (w : Mom d) (p : ℝ) :
    HasLineDerivAt ℝ (fun w' => w' j * h w' p) ((if j = i then 1 else 0) * h w p + w j * (w i * k w p)) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (w + s • EuclideanSpace.single i (1 : ℝ)) j) (if j = i then 1 else 0) 0 := by
    have h2 : (fun s : ℝ => (w + s • EuclideanSpace.single i (1 : ℝ)) j) = fun s : ℝ => w j + s * (if j = i then 1 else 0) := by
      funext s
      simp
    rw [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (w j)
  have h3 := HasDerivAt.fun_mul h1 (hK.deriv_h_w i w p)
  exact h3.congr_deriv (by rw [zero_smul, add_zero])

theorem abs_coord_mul_le (hK : Kinetic ε h k) (i : Fin d) (w : Mom d) (p : ℝ) : |w i * h w p| ≤ ‖w‖ := by
  rw [abs_mul, abs_of_nonneg (hK.h_nonneg w p)]
  calc |w i| * h w p ≤ ‖w‖ * 1 := mul_le_mul (abs_coord_le i w) (hK.h_le_one w p) (hK.h_nonneg w p) (norm_nonneg w)
    _ = ‖w‖ := mul_one _

theorem abs_p_mul_le (hK : Kinetic ε h k) (w : Mom d) (p : ℝ) : |p * h w p| ≤ |p| := by
  rw [abs_mul, abs_of_nonneg (hK.h_nonneg w p)]
  exact mul_le_of_le_one_right (abs_nonneg p) (hK.h_le_one w p)

end

section

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {Φ : Fields1 n}

theorem force_zero (hK : Kinetic ε h k) (t P x : ℝ) (w : Mom (n + 1)) :
    Φ.force ε t P x w 0 = -(Φ.Ex t x + ∑ i, w (Fin.succ i) * h w (P - Φ.A t x) * Φ.Bt i t x - (P - Φ.A t x) * h w (P - Φ.A t x) * dx Φ.A t x) := by
  simp only [Fields1.force, Fin.cons_zero, hK.velW_eq, hK.velZ_eq]

theorem force_succ (hK : Kinetic ε h k) (t P x : ℝ) (w : Mom (n + 1)) (i : Fin n) :
    Φ.force ε t P x w (Fin.succ i) = -(Φ.Et i t x - w 0 * h w (P - Φ.A t x) * Φ.Bt i t x) := by
  simp only [Fields1.force, Fin.cons_succ, hK.velW_eq]

/-- The derivative of the force component `j` in the momentum `w j`. -/
noncomputable def forceD (Φ : Fields1 n) (k : Mom (n + 1) → ℝ → ℝ) (t P x : ℝ) (w : Mom (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.cons
    (-(∑ i, w (Fin.succ i) * (w 0 * k w (P - Φ.A t x)) * Φ.Bt i t x - (P - Φ.A t x) * (w 0 * k w (P - Φ.A t x)) * dx Φ.A t x))
    fun i => w 0 * (w (Fin.succ i) * k w (P - Φ.A t x)) * Φ.Bt i t x

theorem forceD_zero (k : Mom (n + 1) → ℝ → ℝ) (t P x : ℝ) (w : Mom (n + 1)) :
    forceD Φ k t P x w 0 = -(∑ i, w (Fin.succ i) * (w 0 * k w (P - Φ.A t x)) * Φ.Bt i t x
      - (P - Φ.A t x) * (w 0 * k w (P - Φ.A t x)) * dx Φ.A t x) := rfl

theorem forceD_succ (k : Mom (n + 1) → ℝ → ℝ) (t P x : ℝ) (w : Mom (n + 1)) (i : Fin n) :
    forceD Φ k t P x w (Fin.succ i) = w 0 * (w (Fin.succ i) * k w (P - Φ.A t x)) * Φ.Bt i t x := rfl

theorem hasLineDerivAt_force (hK : Kinetic ε h k) (t P x : ℝ) (w : Mom (n + 1)) (j : Fin (n + 1)) :
    HasLineDerivAt ℝ (fun w' => Φ.force ε t P x w' j) (forceD Φ k t P x w j) w (EuclideanSpace.single j 1) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [force_zero hK, forceD, Fin.cons_zero]
    have h1 : ∀ i : Fin n, HasDerivAt (fun s : ℝ => (w + s • (EuclideanSpace.single 0 (1 : ℝ) : Mom (n + 1))) (Fin.succ i)
        * h (w + s • EuclideanSpace.single 0 (1 : ℝ)) (P - Φ.A t x) * Φ.Bt i t x)
        (w (Fin.succ i) * (w 0 * k w (P - Φ.A t x)) * Φ.Bt i t x) 0 := fun i => by
      have h2 := HasDerivAt.mul_const (hasLineDerivAt_coord_mul hK 0 (Fin.succ i) w (P - Φ.A t x)) (Φ.Bt i t x)
      simpa [Fin.succ_ne_zero] using h2
    have h3 : HasDerivAt (fun s : ℝ => (P - Φ.A t x) * h (w + s • EuclideanSpace.single 0 (1 : ℝ)) (P - Φ.A t x) * dx Φ.A t x)
        ((P - Φ.A t x) * (w 0 * k w (P - Φ.A t x)) * dx Φ.A t x) 0 :=
      (HasDerivAt.const_mul (P - Φ.A t x) (hK.deriv_h_w 0 w (P - Φ.A t x))).mul_const _
    exact (((HasDerivAt.fun_sum fun i _ => h1 i).const_add (Φ.Ex t x)).sub h3).neg
  · simp only [force_succ hK, forceD, Fin.cons_succ]
    have h2 := HasDerivAt.mul_const (hasLineDerivAt_coord_mul hK (Fin.succ i) 0 w (P - Φ.A t x)) (Φ.Bt i t x)
    have h3 := (HasDerivAt.const_sub (Φ.Et i t x) h2).neg
    refine h3.congr_deriv ?_
    simp [(Fin.succ_ne_zero i).symm]

/-- The velocity field in phase space has divergence zero. -/
theorem divergence_eq_zero (t P x : ℝ) (w : Mom (n + 1)) :
    -(w 0 * ((P - Φ.A t x) * k w (P - Φ.A t x)) * dx Φ.A t x) + 0 + ∑ j, forceD Φ k t P x w j = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [forceD, Fin.cons_zero, Fin.cons_succ]
  have : ∑ i : Fin n, w 0 * (w (Fin.succ i) * k w (P - Φ.A t x)) * Φ.Bt i t x
      = ∑ i : Fin n, w (Fin.succ i) * (w 0 * k w (P - Φ.A t x)) * Φ.Bt i t x := Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- Work of the force and change of the potential: the magnetic terms cancel. -/
theorem power_identity (hK : Kinetic ε h k) (I : Set ℝ) (t P x : ℝ) (w : Mom (n + 1)) :
    -((P - Φ.A t x) * h w (P - Φ.A t x) * dt I Φ.A t x) + velW ε 0 w (P - Φ.A t x) * -((P - Φ.A t x) * h w (P - Φ.A t x) * dx Φ.A t x) + 0 * 0
      + ∑ j, Φ.force ε t P x w j * (w j * h w (P - Φ.A t x)) = power1 ε Φ I t P (x, w) := by
  rw [Fin.sum_univ_succ]
  simp only [force_zero hK, force_succ hK, power1, hK.velW_eq, hK.velZ_eq]
  generalize h w (P - Φ.A t x) = c
  have h1 : ∑ i : Fin n, -(Φ.Et i t x - w 0 * c * Φ.Bt i t x) * (w (Fin.succ i) * c)
      = -∑ i : Fin n, w (Fin.succ i) * c * Φ.Et i t x + (∑ i : Fin n, w (Fin.succ i) * c * Φ.Bt i t x) * (w 0 * c) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  ring

end


/-! ### The transport problem at one canonical momentum -/

section

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {Φ : Fields1 n} {g : Measure ℝ} {I : Set ℝ} {L lam a b P : ℝ} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- What holds at almost every canonical momentum `P`. -/
structure RegularAt (ε : Mom (n + 1) → ℝ → ℝ) (L : ℝ) (I : Set ℝ) (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (P : ℝ) : Prop where
  smooth : C1On I fun t (y : ℝ × Mom (n + 1)) => ρ t (P, y)
  periodic : ∀ t ∈ I, ∀ x w, ρ t (P, x + L, w) = ρ t (P, x, w)
  mass : ∀ t ∈ I, ∫ y, ρ t (P, y) ∂(boxMeasure L).prod volume = 1
  vlasov : ∀ t ∈ I, ∀ x w,
    dt I (fun s (y : ℝ × Mom (n + 1)) => ρ s (P, y)) t (x, w) + velW ε 0 w (P - Φ.A t x) * deriv (fun y => ρ t (P, y, w)) x
      + ∑ j, Φ.force ε t P x w j * dw j (fun w' => ρ t (P, x, w')) w = 0

theorem ae_regularAt (hsol : IsSolution1 ε g L lam I Φ ρ) : ∀ᵐ P ∂g, RegularAt ε L I Φ ρ P := by
  filter_upwards [hsol.smooth_ρ, hsol.periodic_ρ, hsol.mass, hsol.vlasov] with P h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Bounds for all fields on a compact time interval. -/
theorem exists_field_bounds (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, |Φ.A t x| ≤ M ∧ |dt I Φ.A t x| ≤ M ∧ |dx Φ.A t x| ≤ M ∧ |Φ.Ex t x| ≤ M
      ∧ (∑ i, |Φ.Et i t x|) ≤ M ∧ ∑ i, |Φ.Bt i t x| ≤ M := by
  obtain ⟨M1, h1, hM1⟩ := exists_bound hL (continuousOn_uncurry hsol.smooth_A) hsol.periodic_A hab
  obtain ⟨M2, h2, hM2⟩ := exists_bound hL (continuousOn_uncurry hsol.smooth_Ez) (periodic_dt hsol.periodic_A) hab
  obtain ⟨M3, h3, hM3⟩ := exists_bound hL (continuousOn_uncurry hsol.smooth_By) (periodic_dx hsol.periodic_A) hab
  obtain ⟨M4, h4, hM4⟩ := exists_bound hL (continuousOn_uncurry hsol.smooth_Ex) hsol.periodic_Ex hab
  choose M5 h5 hM5 using fun i => exists_bound hL (continuousOn_uncurry (hsol.smooth_Et i)) (hsol.periodic_Et i) hab
  choose M6 h6 hM6 using fun i => exists_bound hL (continuousOn_uncurry (hsol.smooth_Bt i)) (hsol.periodic_Bt i) hab
  have h7 : 0 ≤ ∑ i, M5 i := Finset.sum_nonneg fun i _ => h5 i
  have h8 : 0 ≤ ∑ i, M6 i := Finset.sum_nonneg fun i _ => h6 i
  refine ⟨M1 + M2 + M3 + M4 + ∑ i, M5 i + ∑ i, M6 i, by positivity, fun t ht x => ?_⟩
  have h9 : ∑ i, |Φ.Et i t x| ≤ ∑ i, M5 i := Finset.sum_le_sum fun i _ => hM5 i t ht x
  have h10 : ∑ i, |Φ.Bt i t x| ≤ ∑ i, M6 i := Finset.sum_le_sum fun i _ => hM6 i t ht x
  have := hM1 t ht x
  have := hM2 t ht x
  have := hM3 t ht x
  have := hM4 t ht x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The force grows at most linearly in the momentum. -/
theorem exists_force_growth (hK : Kinetic ε h k) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I) (P : ℝ) :
    ∃ C : ℝ, ∀ j, ∀ t ∈ Icc a b, ∀ x w, |Φ.force ε t P x w j| ≤ C * (1 + ‖w‖) := by
  obtain ⟨M, hM0, hM⟩ := exists_field_bounds hL hsol hab
  refine ⟨M + M + (|P| + M) * M, fun j t ht x w => ?_⟩
  obtain ⟨hA, -, hAx, hEx, hEt, hBt⟩ := hM t ht x
  have hw := norm_nonneg w
  have hP := abs_nonneg P
  have hp : |P - Φ.A t x| ≤ |P| + M := (abs_sub P _).trans (by linarith)
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [force_zero hK, abs_neg]
    have h1 : |∑ i, w (Fin.succ i) * h w (P - Φ.A t x) * Φ.Bt i t x| ≤ ‖w‖ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hBt hw))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_coord_mul_le hK _ _ _) (abs_nonneg _)
    have h2 : |(P - Φ.A t x) * h w (P - Φ.A t x) * dx Φ.A t x| ≤ (|P| + M) * M := by
      rw [abs_mul]
      exact mul_le_mul ((abs_p_mul_le hK _ _).trans hp) hAx (abs_nonneg _) (by positivity)
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hEx h1)) h2)).trans ?_
    have : 0 ≤ (|P| + M) * M * ‖w‖ := by positivity
    nlinarith [mul_nonneg hM0 hw]
  · rw [force_succ hK, abs_neg]
    have h1 : |Φ.Et i t x| ≤ M := (Finset.single_le_sum (f := fun i => |Φ.Et i t x|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hEt
    have h2 : |Φ.Bt i t x| ≤ M := (Finset.single_le_sum (f := fun i => |Φ.Bt i t x|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hBt
    have h3 : |w 0 * h w (P - Φ.A t x) * Φ.Bt i t x| ≤ ‖w‖ * M := by
      rw [abs_mul]
      exact mul_le_mul (abs_coord_mul_le hK _ _ _) h2 (abs_nonneg _) hw
    refine ((abs_sub _ _).trans (add_le_add h1 h3)).trans ?_
    have : 0 ≤ (|P| + M) * M * (1 + ‖w‖) := by positivity
    nlinarith [mul_nonneg hM0 hw]

/-! ### Continuity on `[a, b]` of functions that do not depend on the second position -/

theorem continuousOn_lift {d : ℕ} {f : ℝ → ℝ × Mom d → ℝ} (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) (hab : Icc a b ⊆ I) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => f z.1 (z.2.1.1, z.2.2)) (Icc a b ×ˢ univ) := by
  have h1 : Continuous fun z : ℝ × (ℝ × ℝ) × Mom d => (z.1, (z.2.1.1, z.2.2)) := by fun_prop
  exact hf.comp h1.continuousOn fun z hz => ⟨hab hz.1, mem_univ _⟩

theorem continuousOn_field {d : ℕ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (I ×ˢ univ)) (hab : Icc a b ⊆ I) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => f z.1 z.2.1.1) (Icc a b ×ˢ univ) := by
  have h1 : Continuous fun z : ℝ × (ℝ × ℝ) × Mom d => (z.1, z.2.1.1) := by fun_prop
  exact hf.comp h1.continuousOn fun z hz => ⟨hab hz.1, mem_univ _⟩

theorem continuousOn_kin {d : ℕ} {φ : Mom d → ℝ → ℝ} {A : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ))
    (hA : ContinuousOn (Function.uncurry A) (I ×ˢ univ)) (hab : Icc a b ⊆ I) (P : ℝ) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => φ z.2.2 (P - A z.1 z.2.1.1)) (Icc a b ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => (z.2.2, P - A z.1 z.2.1.1)) (Icc a b ×ˢ univ) :=
    ContinuousOn.prodMk (by fun_prop) (continuousOn_const.sub (continuousOn_field hA hab))
  exact hφ.comp_continuousOn h1

theorem continuousOn_p {d : ℕ} {A : ℝ → ℝ → ℝ} (hA : ContinuousOn (Function.uncurry A) (I ×ˢ univ)) (hab : Icc a b ⊆ I) (P : ℝ) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => P - A z.1 z.2.1.1) (Icc a b ×ˢ univ) := continuousOn_const.sub (continuousOn_field hA hab)

theorem continuousOn_w {d : ℕ} (i : Fin d) (s : Set (ℝ × (ℝ × ℝ) × Mom d)) : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom d => z.2.2 i) s := by
  fun_prop

theorem continuousOn_force (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I) (P : ℝ) (j : Fin (n + 1)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom (n + 1) => Φ.force ε z.1 P z.2.1.1 z.2.2 j) (Icc a b ×ˢ univ) := by
  have hA := continuousOn_uncurry hsol.smooth_A
  have hh := continuousOn_kin hK.cont_h hA hab P
  have hp := continuousOn_p (d := n + 1) hA hab P
  have hB := fun i => continuousOn_field (d := n + 1) (continuousOn_uncurry (hsol.smooth_Bt i)) hab
  have hw : ∀ i : Fin (n + 1), ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom (n + 1) => z.2.2 i) (Icc a b ×ˢ univ) := fun i => continuousOn_w i _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [force_zero hK]
    exact (((continuousOn_field (continuousOn_uncurry hsol.smooth_Ex) hab).add
      (continuousOn_finsetSum _ fun i _ => ((hw _).mul hh).mul (hB i))).sub
      ((hp.mul hh).mul (continuousOn_field (continuousOn_uncurry hsol.smooth_By) hab))).neg
  · simp only [force_succ hK]
    exact ((continuousOn_field (continuousOn_uncurry (hsol.smooth_Et i)) hab).sub (((hw _).mul hh).mul (hB i))).neg

theorem continuousOn_forceD (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I) (P : ℝ) (j : Fin (n + 1)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom (n + 1) => forceD Φ k z.1 P z.2.1.1 z.2.2 j) (Icc a b ×ˢ univ) := by
  have hA := continuousOn_uncurry hsol.smooth_A
  have hk := continuousOn_kin hK.cont_k hA hab P
  have hp := continuousOn_p (d := n + 1) hA hab P
  have hB := fun i => continuousOn_field (d := n + 1) (continuousOn_uncurry (hsol.smooth_Bt i)) hab
  have hw : ∀ i : Fin (n + 1), ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom (n + 1) => z.2.2 i) (Icc a b ×ˢ univ) := fun i => continuousOn_w i _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [forceD_zero]
    have h1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom (n + 1) => ∑ i : Fin n,
        z.2.2 (Fin.succ i) * (z.2.2 0 * k z.2.2 (P - Φ.A z.1 z.2.1.1)) * Φ.Bt i z.1 z.2.1.1) (Icc a b ×ˢ univ) :=
      continuousOn_finsetSum _ fun i _ => ((hw (Fin.succ i)).mul ((hw 0).mul hk)).mul (hB i)
    exact (h1.sub ((hp.mul ((hw 0).mul hk)).mul (continuousOn_field (continuousOn_uncurry hsol.smooth_By) hab))).neg
  · simp only [forceD_succ]
    exact ((hw _).mul ((hw _).mul hk)).mul (hB i)

/-- The kinetic momentum `P - A` along the position. -/
theorem hasDerivAt_p (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (P x : ℝ) :
    HasDerivAt (fun r => P - Φ.A t r) (-dx Φ.A t x) x := (hasDerivAt_dx hsol.smooth_A ht x).const_sub P

/-- The electrons with canonical momentum `P` as a transport problem in a rectangle; nothing depends on the second position. -/
noncomputable def particleData (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I)
    (hP : RegularAt ε L I Φ ρ P) {C : ℝ} (hC : ∀ j, ∀ t ∈ Icc a b, ∀ x w, |Φ.force ε t P x w j| ≤ C * (1 + ‖w‖)) :
    TransportData (n + 1) L 1 a b where
  U s y := ρ s (P, y.1.1, y.2)
  Ut s y := dt I (fun t (y : ℝ × Mom (n + 1)) => ρ t (P, y)) s (y.1.1, y.2)
  U1 s y := deriv (fun r => ρ s (P, r, y.2)) y.1.1
  U2 _ _ := 0
  S _ _ := 0
  a1 s y := velW ε 0 y.2 (P - Φ.A s y.1.1)
  a2 _ _ := 0
  Da1 s y := -(y.2 0 * ((P - Φ.A s y.1.1) * k y.2 (P - Φ.A s y.1.1)) * dx Φ.A s y.1.1)
  Da2 _ _ := 0
  Uw j s y := dw j (fun w' => ρ s (P, y.1.1, w')) y.2
  F j s y := Φ.force ε s P y.1.1 y.2 j
  DF j s y := forceD Φ k s P y.1.1 y.2 j
  C := C
  cont_U := continuousOn_lift (continuousOn_uncurry hP.smooth) hab
  cont_Ut := continuousOn_lift (continuousOn_dt hP.smooth hsol.interval hsol.nontrivial) hab
  cont_U1 := continuousOn_lift (f := fun s y => deriv (fun r => ρ s (P, r, y.2)) y.1) (continuousOn_pos hP.smooth hsol.interval hsol.nontrivial) hab
  cont_U2 := continuousOn_const
  cont_Uw j := continuousOn_lift (f := fun s y => dw j (fun w' => ρ s (P, y.1, w')) y.2)
    (continuousOn_dw hP.smooth hsol.interval hsol.nontrivial j) hab
  cont_S := continuousOn_const
  cont_a1 := by
    simp only [hK.velW_eq]
    exact (continuousOn_w _ _).mul (continuousOn_kin hK.cont_h (continuousOn_uncurry hsol.smooth_A) hab P)
  cont_a2 := continuousOn_const
  cont_Da1 := (((continuousOn_w _ _).mul ((continuousOn_p (continuousOn_uncurry hsol.smooth_A) hab P).mul
    (continuousOn_kin hK.cont_k (continuousOn_uncurry hsol.smooth_A) hab P))).mul (continuousOn_field (continuousOn_uncurry hsol.smooth_By) hab)).neg
  cont_Da2 := continuousOn_const
  cont_F := continuousOn_force hK hsol hab P
  cont_DF := continuousOn_forceD hK hsol hab P
  deriv_t t ht y := hasDerivAt_dt hP.smooth hsol.interval hsol.nontrivial hab ht (y.1.1, y.2)
  deriv_1 t ht x₁ _ w := hasDerivAt_pos' hP.smooth (hab ht) x₁ w
  deriv_2 t _ x₁ x₂ w := hasDerivAt_const x₂ (ρ t (P, x₁, w))
  deriv_w j t ht x w := hasLineDerivAt_dw hP.smooth (hab ht) j x.1 w
  deriv_a1 t ht x₁ _ w := by
    simp only [hK.velW_eq]
    exact (((hK.deriv_h_p w _).comp x₁ (hasDerivAt_p hsol (hab ht) P x₁)).const_mul (w 0)).congr_deriv (by ring)
  deriv_a2 _ _ _ x₂ _ := hasDerivAt_const x₂ (0 : ℝ)
  deriv_F j t _ x w := hasLineDerivAt_force hK t P x.1 w j
  per_U1 t ht x₁ _ w := hP.periodic t (hab ht) x₁ w
  per_U2 _ _ _ _ _ := rfl
  per_a1 t ht x₁ _ w := by simp only [hsol.periodic_A t (hab ht) x₁]
  per_a2 _ _ _ _ _ := rfl
  div_free t _ y := divergence_eq_zero t P y.1.1 y.2
  growth j t ht x w := hC j t ht x.1 w
  equation t ht y := by
    have := hP.vlasov t (hab ht) y.1.1 y.2
    simpa using this

/-- The kinetic energy as a weight along the motion of the electrons; its rate is the power of the electric field. -/
noncomputable def energyWeight (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I)
    (hP : RegularAt ε L I Φ ρ P) {C : ℝ} (hC : ∀ j, ∀ t ∈ Icc a b, ∀ x w, |Φ.force ε t P x w j| ≤ C * (1 + ‖w‖)) :
    Weight (particleData hK hsol hab hP hC) where
  e s y := ε y.2 (P - Φ.A s y.1.1)
  et s y := -((P - Φ.A s y.1.1) * h y.2 (P - Φ.A s y.1.1) * dt I Φ.A s y.1.1)
  e1 s y := -((P - Φ.A s y.1.1) * h y.2 (P - Φ.A s y.1.1) * dx Φ.A s y.1.1)
  e2 _ _ := 0
  R s y := power1 ε Φ I s P (y.1.1, y.2)
  ew j s y := y.2 j * h y.2 (P - Φ.A s y.1.1)
  cont_e := continuousOn_kin hK.cont_ε (continuousOn_uncurry hsol.smooth_A) hab P
  cont_et := (((continuousOn_p (continuousOn_uncurry hsol.smooth_A) hab P).mul (continuousOn_kin hK.cont_h (continuousOn_uncurry hsol.smooth_A) hab P)).mul
    (continuousOn_field (continuousOn_uncurry hsol.smooth_Ez) hab)).neg
  cont_e1 := (((continuousOn_p (continuousOn_uncurry hsol.smooth_A) hab P).mul (continuousOn_kin hK.cont_h (continuousOn_uncurry hsol.smooth_A) hab P)).mul
    (continuousOn_field (continuousOn_uncurry hsol.smooth_By) hab)).neg
  cont_e2 := continuousOn_const
  cont_ew j := (continuousOn_w _ _).mul (continuousOn_kin hK.cont_h (continuousOn_uncurry hsol.smooth_A) hab P)
  cont_R := by
    simp only [power1, hK.velW_eq, hK.velZ_eq]
    have hh := continuousOn_kin hK.cont_h (continuousOn_uncurry hsol.smooth_A) hab P
    exact ((((continuousOn_p (continuousOn_uncurry hsol.smooth_A) hab P).mul hh).mul (continuousOn_field (continuousOn_uncurry hsol.smooth_Ez) hab)).add
      (((continuousOn_w _ _).mul hh).mul (continuousOn_field (continuousOn_uncurry hsol.smooth_Ex) hab)) |>.add
      (continuousOn_finsetSum _ fun i _ => ((continuousOn_w _ _).mul hh).mul (continuousOn_field (continuousOn_uncurry (hsol.smooth_Et i)) hab))).neg
  deriv_t t ht y := ((hK.deriv_ε_p y.2 _).comp t
    ((hasDerivAt_dt hsol.smooth_A hsol.interval hsol.nontrivial hab ht y.1.1).const_sub P)).congr_deriv (by ring)
  deriv_1 t ht x₁ _ w := ((hK.deriv_ε_p w _).comp x₁ (hasDerivAt_p hsol (hab ht) P x₁)).congr_deriv (by ring)
  deriv_2 t _ x₁ x₂ w := hasDerivAt_const x₂ (ε w (P - Φ.A t x₁))
  deriv_w j t _ x w := hK.deriv_ε_w j w (P - Φ.A t x.1)
  per_1 t ht x₁ _ w := by simp only [hsol.periodic_A t (hab ht) x₁]
  per_2 _ _ _ _ _ := rfl
  equation t _ y := power_identity (Φ := Φ) hK I t P y.1.1 y.2

end

/-! ### Back to one space dimension -/

theorem measurePreserving_drop {d : ℕ} {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (fun y : (ℝ × ℝ) × Mom d => (y.1.1, y.2)) (rectPhase d L 1) ((boxMeasure L).prod volume) := by
  have h1 := boxMeasure_isProbability hL
  have h2 := boxMeasure_isProbability one_pos
  exact (measurePreserving_fst (μ := boxMeasure L) (ν := boxMeasure 1)).prod (MeasurePreserving.id volume)

theorem integral_drop {d : ℕ} {L : ℝ} (hL : 0 < L) {f : ℝ × Mom d → ℝ} (hf : Continuous f) :
    ∫ y, f (y.1.1, y.2) ∂rectPhase d L 1 = ∫ y, f y ∂(boxMeasure L).prod volume := by
  have h := measurePreserving_drop (d := d) hL
  rw [← h.map_eq]
  exact (integral_map h.aemeasurable hf.aestronglyMeasurable).symm

theorem integrable_drop {d : ℕ} {L : ℝ} (hL : 0 < L) {f : ℝ × Mom d → ℝ} (hf : Continuous f) :
    Integrable (fun y : (ℝ × ℝ) × Mom d => f (y.1.1, y.2)) (rectPhase d L 1) ↔ Integrable f ((boxMeasure L).prod volume) :=
  (measurePreserving_drop hL).integrable_comp hf.aestronglyMeasurable

section

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {Φ : Fields1 n} {g : Measure ℝ} {I : Set ℝ} {L lam a b P : ℝ} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

theorem particleData_isDensity (hL : 0 < L) (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I)
    (hP : RegularAt ε L I Φ ρ P) {C : ℝ} (hC : ∀ j, ∀ t ∈ Icc a b, ∀ x w, |Φ.force ε t P x w j| ≤ C * (1 + ‖w‖)) :
    (particleData hK hsol hab hP hC).IsDensity where
  source _ _ _ := rfl
  nonneg t ht _ := hsol.nonneg t (hab ht) _
  mass t ht := (integral_drop hL (continuous_at_time hP.smooth (hab ht))).trans (hP.mass t (hab ht))

/-- The power is at most a constant times `1 + ε`, with the same constant for all canonical momenta. -/
theorem exists_power_bound (hK : Kinetic ε h k) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) (hab : Icc a b ⊆ I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a b, ∀ P y, |power1 ε Φ I s P y| ≤ K * (1 + ε y.2 (P - Φ.A s y.1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_field_bounds hL hsol hab
  refine ⟨M + M + M, by positivity, fun s hs P y => ?_⟩
  obtain ⟨-, hAt, -, hEx, hEt, -⟩ := hM s hs y.1
  simp only [power1, hK.velW_eq, hK.velZ_eq, abs_neg]
  set p := P - Φ.A s y.1
  have he : 0 ≤ 1 + ε y.2 p := add_nonneg zero_le_one (hK.ε_nonneg _ _)
  have h1 : |p * h y.2 p * dt I Φ.A s y.1| ≤ (1 + ε y.2 p) * M := by
    rw [abs_mul]
    exact mul_le_mul (hK.p_le _ _) hAt (abs_nonneg _) he
  have h2 : |y.2 0 * h y.2 p * Φ.Ex s y.1| ≤ (1 + ε y.2 p) * M := by
    rw [abs_mul]
    exact mul_le_mul (hK.w_le _ _ _) hEx (abs_nonneg _) he
  have h3 : |∑ i, y.2 (Fin.succ i) * h y.2 p * Φ.Et i s y.1| ≤ (1 + ε y.2 p) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hEt he))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hK.w_le _ _ _) (abs_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq ?_
  ring

theorem continuous_energy_at (hK : Kinetic ε h k) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) (P : ℝ) :
    Continuous fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A t y.1) := by
  have h1 : Continuous fun y : ℝ × Mom (n + 1) => (y.2, P - Φ.A t y.1) :=
    continuous_snd.prodMk (continuous_const.sub ((continuous_at_time hsol.smooth_A ht).comp continuous_fst))
  exact hK.cont_ε.comp h1

/-- Growth of the kinetic energy at one canonical momentum between time 0 and a time `s`. -/
theorem growth_on (hK : Kinetic ε h k) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) (hle : a ≤ b) (hab : Icc a b ⊆ I) (h0 : 0 = a ∨ 0 = b)
    {K : ℝ} (hK0 : 0 ≤ K) (hKb : ∀ s ∈ Icc a b, ∀ P y, |power1 ε Φ I s P y| ≤ K * (1 + ε y.2 (P - Φ.A s y.1)))
    (hP : RegularAt ε L I Φ ρ P) (hfin : Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((boxMeasure L).prod volume))
    {s : ℝ} (hs : s ∈ Icc a b) :
    Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A s y.1) * ρ s (P, y)) ((boxMeasure L).prod volume) ∧
      ∫ y, (1 + ε y.2 (P - Φ.A s y.1)) * ρ s (P, y) ∂(boxMeasure L).prod volume
        ≤ Real.exp (K * |s|) * ∫ y, (1 + ε y.2 (P - Φ.A 0 y.1)) * ρ 0 (P, y) ∂(boxMeasure L).prod volume := by
  obtain ⟨C, hC⟩ := exists_force_growth hK hL hsol hab P
  have hD := particleData_isDensity hL hK hsol hab hP hC
  have hc1 : ∀ t ∈ I, Continuous fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A t y.1) * ρ t (P, y) := fun t ht =>
    (continuous_energy_at hK hsol ht P).mul (continuous_at_time hP.smooth ht)
  have hc2 : ∀ t ∈ I, Continuous fun y : ℝ × Mom (n + 1) => (1 + ε y.2 (P - Φ.A t y.1)) * ρ t (P, y) := fun t ht =>
    (continuous_const.add (continuous_energy_at hK hsol ht P)).mul (continuous_at_time hP.smooth ht)
  obtain ⟨h1, h2⟩ := hD.weight_bound hL one_pos hle (energyWeight hK hsol hab hP hC) (fun _ _ _ => hK.ε_nonneg _ _) hK0
    (fun t ht y => hKb t ht P (y.1.1, y.2)) h0 ((integrable_drop hL (hc1 0 hsol.zero_mem)).2 hfin) hs
  rw [sub_zero] at h2
  refine ⟨(integrable_drop hL (hc1 s (hab hs))).1 h1, ?_⟩
  rw [← integral_drop hL (hc2 s (hab hs)), ← integral_drop hL (hc2 0 hsol.zero_mem)]
  exact h2

/-- Energy balance at one canonical momentum on a time interval that starts or ends at time 0. -/
theorem balance_on (hK : Kinetic ε h k) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) (hle : a ≤ b) (hab : Icc a b ⊆ I) (h0 : 0 = a ∨ 0 = b)
    (hP : RegularAt ε L I Φ ρ P) (hfin : Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((boxMeasure L).prod volume)) :
    kineticAt volume ε (boxMeasure L) (Φ.A b) (ρ b) P - kineticAt volume ε (boxMeasure L) (Φ.A a) (ρ a) P
      = ∫ s in a..b, ∫ y, power1 ε Φ I s P y * ρ s (P, y) ∂(boxMeasure L).prod volume := by
  obtain ⟨C, hC⟩ := exists_force_growth hK hL hsol hab P
  obtain ⟨K, hK0, hKb⟩ := exists_power_bound hK hL hsol hab
  have hD := particleData_isDensity hL hK hsol hab hP hC
  have hc1 : ∀ t ∈ I, Continuous fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A t y.1) * ρ t (P, y) := fun t ht =>
    (continuous_energy_at hK hsol ht P).mul (continuous_at_time hP.smooth ht)
  have hc3 : ∀ t ∈ Icc a b, Continuous fun y : ℝ × Mom (n + 1) => power1 ε Φ I t P y * ρ t (P, y) := fun t ht => by
    have h1 : Continuous fun y : ℝ × Mom (n + 1) => ((y.1, (0 : ℝ)), y.2) := by fun_prop
    exact ((continuous_slice (energyWeight hK hsol hab hP hC).cont_R ht).comp h1).mul (continuous_at_time hP.smooth (hab ht))
  have key := hD.weight_balance hL one_pos hle (energyWeight hK hsol hab hP hC) (fun _ _ _ => hK.ε_nonneg _ _) hK0
    (fun t ht y => hKb t ht P (y.1.1, y.2)) h0 ((integrable_drop hL (hc1 0 hsol.zero_mem)).2 hfin)
  unfold kineticAt
  rw [← integral_drop hL (hc1 b (hab (right_mem_Icc.2 hle))), ← integral_drop hL (hc1 a (hab (left_mem_Icc.2 hle)))]
  refine key.trans (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le hle] at hs
  exact integral_drop hL (hc3 s hs)

theorem ends (t : ℝ) : (0 : ℝ) = 0 ⊓ t ∧ t = 0 ⊔ t ∨ (0 : ℝ) = 0 ⊔ t ∧ t = 0 ⊓ t := by
  rcases le_total 0 t with h | h <;> simp [h]

end

end OneDim

section

variable {n : ℕ} {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L lam : ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ} {ε : Mom (n + 1) → ℝ → ℝ}

/-- On a bounded time interval the power is at most a constant times `1 + ε`. -/
theorem power1_bound (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ uIcc 0 t, ∀ P y, |power1 ε Φ I s P y| ≤ K * (1 + ε y.2 (P - Φ.A s y.1)) := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  exact OneDim.exists_power_bound hK hL hsol (hsol.interval.uIcc_subset hsol.zero_mem ht)

/-- Entropy law at one canonical momentum, with a bound for `∫ |ρ log ρ|`. -/
theorem particle1_entropy (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) :
    ∀ᵐ P ∂g, Integrable (fun y => ρ 0 (P, y) * Real.log (ρ 0 (P, y))) ((boxMeasure L).prod volume) → ∀ t ∈ I,
      Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((boxMeasure L).prod volume) ∧
        entropyAt volume (boxMeasure L) (ρ t) P = entropyAt volume (boxMeasure L) (ρ 0) P ∧
        ∫ y, |ρ t (P, y) * Real.log (ρ t (P, y))| ∂(boxMeasure L).prod volume ≤ 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(boxMeasure L).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  filter_upwards [OneDim.ae_regularAt hsol] with P hP hfin t ht
  have hab : Icc (0 ⊓ t) (0 ⊔ t) ⊆ I := hsol.interval.uIcc_subset hsol.zero_mem ht
  obtain ⟨C, hC⟩ := OneDim.exists_force_growth hK hL hsol hab P
  have hD := OneDim.particleData_isDensity hL hK hsol hab hP hC
  have hc : ∀ s ∈ I, Continuous fun y : ℝ × Mom (n + 1) => ρ s (P, y) * Real.log (ρ s (P, y)) := fun s hs =>
    Real.continuous_mul_log.comp (OneDim.continuous_at_time hP.smooth hs)
  have h0 := (OneDim.integrable_drop hL (hc 0 hsol.zero_mem)).2 hfin
  obtain ⟨h1, h2⟩ := hD.entropy hL one_pos inf_le_sup (OneDim.ends t) h0
  have h3 := (hD.entropy_integrable_bound hL one_pos inf_le_sup (OneDim.ends t) h0).2
  refine ⟨(OneDim.integrable_drop hL (hc t ht)).1 h1, ?_, ?_⟩
  · exact (OneDim.integral_drop hL (hc t ht)).symm.trans (h2.trans (OneDim.integral_drop hL (hc 0 hsol.zero_mem)))
  · rw [← OneDim.integral_drop hL (hc t ht).abs, ← OneDim.integral_drop hL (hc 0 hsol.zero_mem).abs]
    exact h3

/-- The kinetic energy at one canonical momentum stays finite, with a bound on `[0, t]` that is uniform in `P`. -/
theorem particle1_growth (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ P ∂g, Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((boxMeasure L).prod volume) →
      ∀ s ∈ uIcc 0 t, Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A s y.1) * ρ s (P, y)) ((boxMeasure L).prod volume) ∧
        ∫ y, (1 + ε y.2 (P - Φ.A s y.1)) * ρ s (P, y) ∂(boxMeasure L).prod volume ≤ C * ∫ y, (1 + ε y.2 (P - Φ.A 0 y.1)) * ρ 0 (P, y) ∂(boxMeasure L).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  obtain ⟨K, hK0, hKb⟩ := power1_bound hε hL hsol ht
  refine ⟨Real.exp (K * |t|), (Real.exp_pos _).le, ?_⟩
  filter_upwards [OneDim.ae_regularAt hsol] with P hP hfin s hs
  have h0 : (0 : ℝ) = 0 ⊓ t ∨ (0 : ℝ) = 0 ⊔ t := (OneDim.ends t).imp And.left And.left
  obtain ⟨h1, h2⟩ := OneDim.growth_on hK hL hsol inf_le_sup (hsol.interval.uIcc_subset hsol.zero_mem ht) h0 hK0 hKb hP hfin hs
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK0)) ?_)⟩
  · simpa using abs_sub_left_of_mem_uIcc hs
  · exact integral_nonneg fun y => mul_nonneg (add_nonneg zero_le_one (hK.ε_nonneg _ _)) (hsol.nonneg 0 hsol.zero_mem _)

/-- Energy balance at one canonical momentum: the kinetic energy changes by the work of the electric field. -/
theorem particle1_balance (hε : ε = energyNR ∨ ε = energyRel) (hL : 0 < L) (hsol : IsSolution1 ε g L lam I Φ ρ) :
    ∀ᵐ P ∂g, Integrable (fun y : ℝ × Mom (n + 1) => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((boxMeasure L).prod volume) → ∀ t ∈ I,
      kineticAt volume ε (boxMeasure L) (Φ.A t) (ρ t) P - kineticAt volume ε (boxMeasure L) (Φ.A 0) (ρ 0) P
        = ∫ s in (0 : ℝ)..t, ∫ y, power1 ε Φ I s P y * ρ s (P, y) ∂(boxMeasure L).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  filter_upwards [OneDim.ae_regularAt hsol] with P hP hfin t ht
  rcases le_total 0 t with h0 | h0
  · exact OneDim.balance_on hK hL hsol h0 (hsol.interval.out hsol.zero_mem ht) (Or.inl rfl) hP hfin
  · have key := OneDim.balance_on hK hL hsol h0 (hsol.interval.out ht hsol.zero_mem) (Or.inr rfl) hP hfin
    rw [intervalIntegral.integral_symm, ← key]
    ring

end

end WeibelThreshold
