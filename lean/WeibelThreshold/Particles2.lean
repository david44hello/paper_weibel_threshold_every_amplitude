-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
Particles2.lean - entropy and energy of the electrons with one canonical momentum, two space dimensions
-/
-- version 2.1, December 2026
module

public import WeibelThreshold.C1Calculus
public import WeibelThreshold.Kinetics
public import WeibelThreshold.Laws

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace WeibelThreshold

/-- Power of the electric field on an electron, `-v · E`, at the point `y = (x, w)` and canonical momentum `P`. -/
noncomputable def power2 (ε : Mom 2 → ℝ → ℝ) (Φ : Fields2) (I : Set ℝ) (s P : ℝ) (y : (ℝ × ℝ) × Mom 2) : ℝ :=
  -(velZ ε y.2 (P - Φ.A s y.1) * dt I Φ.A s y.1 + velW ε 0 y.2 (P - Φ.A s y.1) * Φ.E1 s y.1 + velW ε 1 y.2 (P - Φ.A s y.1) * Φ.E2 s y.1)

/-! ### Fields and densities on a compact time interval -/

/-- `M` bounds the potential, its derivatives and the fields on the time interval `[t₀, t₁]`. -/
structure FieldBound2 (Φ : Fields2) (I : Set ℝ) (t₀ t₁ M : ℝ) : Prop where
  A : ∀ s ∈ Icc t₀ t₁, ∀ x, |Φ.A s x| ≤ M
  At : ∀ s ∈ Icc t₀ t₁, ∀ x, |dt I Φ.A s x| ≤ M
  A1 : ∀ s ∈ Icc t₀ t₁, ∀ x, |d1 Φ.A s x| ≤ M
  A2 : ∀ s ∈ Icc t₀ t₁, ∀ x, |d2 Φ.A s x| ≤ M
  E1 : ∀ s ∈ Icc t₀ t₁, ∀ x, |Φ.E1 s x| ≤ M
  E2 : ∀ s ∈ Icc t₀ t₁, ∀ x, |Φ.E2 s x| ≤ M
  Bz : ∀ s ∈ Icc t₀ t₁, ∀ x, |Φ.Bz s x| ≤ M

/-- What a solution says about the electrons with one canonical momentum `P`; it holds for almost every `P`. -/
structure RegularAt2 (ε : Mom 2 → ℝ → ℝ) (L₁ L₂ : ℝ) (I : Set ℝ) (Φ : Fields2) (ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ) (P : ℝ) : Prop where
  smooth : C1On I fun t (y : (ℝ × ℝ) × Mom 2) => ρ t (P, y)
  periodic : ∀ t ∈ I, ∀ w, Periodic2 L₁ L₂ fun x => ρ t (P, x, w)
  mass : ∀ t ∈ I, ∫ y, ρ t (P, y) ∂(rectMeasure L₁ L₂).prod volume = 1
  vlasov : ∀ t ∈ I, ∀ (x : ℝ × ℝ) (w : Mom 2),
    dt I (fun s (y : (ℝ × ℝ) × Mom 2) => ρ s (P, y)) t (x, w)
      + velW ε 0 w (P - Φ.A t x) * d1 (fun s y => ρ s (P, y, w)) t x + velW ε 1 w (P - Φ.A t x) * d2 (fun s y => ρ s (P, y, w)) t x
      + ∑ j, Φ.force ε t P x w j * dw j (fun w' => ρ t (P, x, w')) w = 0

/-- A function of time and position, as a function on time and phase space. -/
theorem C1On.continuousOn_phase {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : C1On I f) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => f z.1 z.2.1) (Icc t₀ t₁ ×ˢ univ) :=
  hf.continuousOn.comp (f := fun z : ℝ × (ℝ × ℝ) × Mom 2 => (z.1, z.2.1)) (by fun_prop) fun _ hz => ⟨hI hz.1, mem_univ _⟩

/-- A continuous function of momentum, at the kinetic momentum `p = P - A(s, x)`. -/
theorem C1On.continuousOn_momentum {I : Set ℝ} {A : ℝ → ℝ × ℝ → ℝ} (hA : C1On I A) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I) (P : ℝ) {φ : Mom 2 → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => φ z.2.2 (P - A z.1 z.2.1)) (Icc t₀ t₁ ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => (z.2.2, P - A z.1 z.2.1)) (Icc t₀ t₁ ×ˢ univ) :=
    ContinuousOn.prodMk (by fun_prop) (continuousOn_const.sub (hA.continuousOn_phase hI))
  exact hφ.comp_continuousOn h1

/-- The derivative in the momentum alone, from the derivative in position and momentum. -/
theorem hasLineDerivAt_snd {f : (ℝ × ℝ) × Mom 2 → ℝ} {f' : (ℝ × ℝ) × Mom 2 →L[ℝ] ℝ} {y : (ℝ × ℝ) × Mom 2} (hf : HasFDerivAt f f' y) (v : Mom 2) :
    HasLineDerivAt ℝ (fun w' => f (y.1, w')) (f' (0, v)) y.2 v := by
  have h : HasFDerivAt (fun w' => f (y.1, w')) (f'.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Mom 2))) y.2 :=
    HasFDerivAt.comp y.2 (g := f) (f := fun w' => (y.1, w')) hf (hasFDerivAt_prodMk_right y.1 y.2)
  exact h.hasLineDerivAt v

theorem continuousOn_coord (i : Fin 2) (S : Set (ℝ × (ℝ × ℝ) × Mom 2)) : ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => z.2.2 i) S := by
  fun_prop

section

variable {g : Measure ℝ} {I : Set ℝ} {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ}

theorem IsSolution2.uniqueDiffOn (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) : UniqueDiffOn ℝ I := uniqueDiffOn_interval hsol.interval hsol.nontrivial

theorem IsSolution2.regularAt (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) : ∀ᵐ P ∂g, RegularAt2 ε L₁ L₂ I Φ ρ P := by
  filter_upwards [hsol.smooth_ρ, hsol.periodic_ρ, hsol.mass, hsol.vlasov] with P h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The fields are bounded on a compact time interval, because they are continuous and periodic. -/
theorem IsSolution2.exists_fieldBound (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I) :
    ∃ M : ℝ, 0 ≤ M ∧ FieldBound2 Φ I t₀ t₁ M := by
  have key : ∀ {f : ℝ → ℝ × ℝ → ℝ}, C1On I f → (∀ t ∈ I, Periodic2 L₁ L₂ (f t)) → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₀ t₁, ∀ x, |f t x| ≤ M :=
    fun hf hp => exists_bound_periodic2 h₁ h₂ (hf.continuousOn.mono (prod_mono hI subset_rfl)) fun t ht => hp t (hI ht)
  obtain ⟨M1, p1, b1⟩ := key hsol.smooth_A hsol.periodic_A
  obtain ⟨M2, p2, b2⟩ := key hsol.smooth_Ez fun t ht => Periodic2.dt hsol.periodic_A ht
  obtain ⟨M3, p3, b3⟩ := key hsol.smooth_A1 fun t ht => (hsol.periodic_A t ht).d1
  obtain ⟨M4, p4, b4⟩ := key hsol.smooth_A2 fun t ht => (hsol.periodic_A t ht).d2
  obtain ⟨M5, p5, b5⟩ := key hsol.smooth_E1 hsol.periodic_E1
  obtain ⟨M6, p6, b6⟩ := key hsol.smooth_E2 hsol.periodic_E2
  obtain ⟨M7, p7, b7⟩ := key hsol.smooth_Bz hsol.periodic_Bz
  refine ⟨M1 + M2 + M3 + M4 + M5 + M6 + M7, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s hs x
  · linarith [b1 s hs x]
  · linarith [b2 s hs x]
  · linarith [b3 s hs x]
  · linarith [b4 s hs x]
  · linarith [b5 s hs x]
  · linarith [b6 s hs x]
  · linarith [b7 s hs x]

/-! ### The force and its divergence -/

theorem force2_zero {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (s P : ℝ) (x : ℝ × ℝ) (w : Mom 2) :
    Φ.force ε s P x w 0 = -(Φ.E1 s x + w 1 * h w (P - Φ.A s x) * Φ.Bz s x - (P - Φ.A s x) * h w (P - Φ.A s x) * d1 Φ.A s x) := by
  simp only [Fields2.force, hK.velW_eq, hK.velZ_eq, Matrix.cons_val_zero]

theorem force2_one {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (s P : ℝ) (x : ℝ × ℝ) (w : Mom 2) :
    Φ.force ε s P x w 1 = -(Φ.E2 s x - w 0 * h w (P - Φ.A s x) * Φ.Bz s x - (P - Φ.A s x) * h w (P - Φ.A s x) * d2 Φ.A s x) := by
  simp only [Fields2.force, hK.velW_eq, hK.velZ_eq, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The derivative of the component `i` of the force in `w i`; the factor `k` is that of `Kinetic`. -/
noncomputable def forceD2 (k : Mom 2 → ℝ → ℝ) (Φ : Fields2) (s P : ℝ) (x : ℝ × ℝ) (w : Mom 2) : Fin 2 → ℝ :=
  ![-(w 1 * (w 0 * k w (P - Φ.A s x)) * Φ.Bz s x - (P - Φ.A s x) * (w 0 * k w (P - Φ.A s x)) * d1 Φ.A s x),
    -(-(w 0 * (w 1 * k w (P - Φ.A s x)) * Φ.Bz s x) - (P - Φ.A s x) * (w 1 * k w (P - Φ.A s x)) * d2 Φ.A s x)]

/-- A momentum component does not change along the other coordinate direction. -/
theorem hasLineDerivAt_other {i j : Fin 2} (hij : j ≠ i) {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (w : Mom 2) (p : ℝ) :
    HasLineDerivAt ℝ (fun w' : Mom 2 => w' j * h w' p) (w j * (w i * k w p)) w (EuclideanSpace.single i 1) := by
  have h1 : HasDerivAt (fun r : ℝ => h (w + r • EuclideanSpace.single i (1 : ℝ)) p) (w i * k w p) 0 := hK.deriv_h_w i w p
  refine (h1.const_mul (w j)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp [hij]

theorem hasLineDerivAt_force2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (s P : ℝ) (x : ℝ × ℝ) (w : Mom 2) (i : Fin 2) :
    HasLineDerivAt ℝ (fun w' => Φ.force ε s P x w' i) (forceD2 k Φ s P x w i) w (EuclideanSpace.single i 1) := by
  have hh := hK.deriv_h_w i w (P - Φ.A s x)
  fin_cases i
  · have h1 := hasLineDerivAt_other (i := 0) (j := 1) (by decide) hK w (P - Φ.A s x)
    simp only [Fin.zero_eta, force2_zero hK]
    exact (((HasDerivAt.mul_const h1 (Φ.Bz s x)).const_add (Φ.E1 s x)).sub ((HasDerivAt.const_mul (P - Φ.A s x) hh).mul_const (d1 Φ.A s x))).neg
  · have h1 := hasLineDerivAt_other (i := 1) (j := 0) (by decide) hK w (P - Φ.A s x)
    simp only [Fin.mk_one, force2_one hK]
    exact (((HasDerivAt.mul_const h1 (Φ.Bz s x)).const_sub (Φ.E2 s x)).sub ((HasDerivAt.const_mul (P - Φ.A s x) hh).mul_const (d2 Φ.A s x))).neg

/-- The force grows at most linearly in `w`. -/
theorem abs_force2_le {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) {t₀ t₁ M : ℝ} (hM : FieldBound2 Φ I t₀ t₁ M) (P : ℝ) {s : ℝ} (hs : s ∈ Icc t₀ t₁)
    (x : ℝ × ℝ) (w : Mom 2) (i : Fin 2) : |Φ.force ε s P x w i| ≤ (M + (|P| + M) * M) * (1 + ‖w‖) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM.A s hs x)
  have hw : ∀ j : Fin 2, |w j * h w (P - Φ.A s x)| ≤ ‖w‖ := fun j => by
    rw [abs_mul, abs_of_nonneg (hK.h_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hK.h_le_one _ _)).trans (abs_coord_le j w)
  have hp : |(P - Φ.A s x) * h w (P - Φ.A s x)| ≤ |P| + M := by
    rw [abs_mul, abs_of_nonneg (hK.h_nonneg _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hK.h_le_one _ _)).trans ((abs_sub _ _).trans (by linarith [hM.A s hs x]))
  have key : ∀ a b c q r : ℝ, |a| ≤ M → |b| ≤ ‖w‖ → |c| ≤ M → |q| ≤ |P| + M → |r| ≤ M →
      |a| + |b * c| + |q * r| ≤ (M + (|P| + M) * M) * (1 + ‖w‖) := fun a b c q r ha hb hc hq hr => by
    have e1 : |b * c| ≤ ‖w‖ * M := by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) (norm_nonneg _)
    have e2 : |q * r| ≤ (|P| + M) * M := by rw [abs_mul]; exact mul_le_mul hq hr (abs_nonneg _) (by positivity)
    have e3 : 0 ≤ (|P| + M) * M * ‖w‖ := by positivity
    nlinarith
  have tri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  have tri' : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  fin_cases i
  · simp only [Fin.zero_eta, force2_zero hK, abs_neg]
    exact (tri' _ _ _).trans (key _ _ _ _ _ (hM.E1 s hs x) (hw 1) (hM.Bz s hs x) hp (hM.A1 s hs x))
  · simp only [Fin.mk_one, force2_one hK, abs_neg]
    exact (tri _ _ _).trans (key _ _ _ _ _ (hM.E2 s hs x) (hw 0) (hM.Bz s hs x) hp (hM.A2 s hs x))

theorem continuousOn_force2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I)
    (P : ℝ) (i : Fin 2) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => Φ.force ε z.1 P z.2.1 z.2.2 i) (Icc t₀ t₁ ×ˢ univ) := by
  have ch := hsol.smooth_A.continuousOn_momentum hI P hK.cont_h
  have cp := continuousOn_const (c := P).sub (hsol.smooth_A.continuousOn_phase hI)
  have cB := hsol.smooth_Bz.continuousOn_phase hI
  fin_cases i
  · simp only [Fin.zero_eta, force2_zero hK]
    exact (((hsol.smooth_E1.continuousOn_phase hI).add (((continuousOn_coord 1 _).mul ch).mul cB)).sub
      ((cp.mul ch).mul (hsol.smooth_A1.continuousOn_phase hI))).neg
  · simp only [Fin.mk_one, force2_one hK]
    exact (((hsol.smooth_E2.continuousOn_phase hI).sub (((continuousOn_coord 0 _).mul ch).mul cB)).sub
      ((cp.mul ch).mul (hsol.smooth_A2.continuousOn_phase hI))).neg

theorem continuousOn_forceD2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I)
    (P : ℝ) (i : Fin 2) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => forceD2 k Φ z.1 P z.2.1 z.2.2 i) (Icc t₀ t₁ ×ˢ univ) := by
  have ck := hsol.smooth_A.continuousOn_momentum hI P hK.cont_k
  have cp := continuousOn_const (c := P).sub (hsol.smooth_A.continuousOn_phase hI)
  have cB := hsol.smooth_Bz.continuousOn_phase hI
  have c0 := continuousOn_coord 0 (Icc t₀ t₁ ×ˢ univ)
  have c1 := continuousOn_coord 1 (Icc t₀ t₁ ×ˢ univ)
  fin_cases i
  · exact (((c1.mul (c0.mul ck)).mul cB).sub ((cp.mul (c0.mul ck)).mul (hsol.smooth_A1.continuousOn_phase hI))).neg
  · exact (((c0.mul (c1.mul ck)).mul cB).neg.sub ((cp.mul (c1.mul ck)).mul (hsol.smooth_A2.continuousOn_phase hI))).neg

/-! ### The transport problem and the kinetic energy -/

/-- A function of the kinetic momentum along a curve in position. -/
theorem hasDerivAt_momentum {φ φ' : ℝ → ℝ} (hφ : ∀ p, HasDerivAt φ (φ' p) p) (P : ℝ) {a : ℝ → ℝ} {a' r : ℝ} (ha : HasDerivAt a a' r) :
    HasDerivAt (fun s => φ (P - a s)) (φ' (P - a r) * -a') r :=
  (hφ (P - a r)).comp r (ha.const_sub P)

/-- The electrons with canonical momentum `P` as a transport problem on `[t₀, t₁]`. -/
noncomputable def transport2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ M : ℝ} (hI : Icc t₀ t₁ ⊆ I)
    (hM : FieldBound2 Φ I t₀ t₁ M) {P : ℝ} (hP : RegularAt2 ε L₁ L₂ I Φ ρ P) : TransportData 2 L₁ L₂ t₀ t₁ where
  U := fun s y => ρ s (P, y)
  Ut := dt I fun s (y : (ℝ × ℝ) × Mom 2) => ρ s (P, y)
  U1 := fun s y => fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ s (P, y')) y ((1, 0), 0)
  U2 := fun s y => fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ s (P, y')) y ((0, 1), 0)
  S := fun _ _ => 0
  a1 := fun s y => y.2 0 * h y.2 (P - Φ.A s y.1)
  a2 := fun s y => y.2 1 * h y.2 (P - Φ.A s y.1)
  Da1 := fun s y => y.2 0 * ((P - Φ.A s y.1) * k y.2 (P - Φ.A s y.1) * -d1 Φ.A s y.1)
  Da2 := fun s y => y.2 1 * ((P - Φ.A s y.1) * k y.2 (P - Φ.A s y.1) * -d2 Φ.A s y.1)
  Uw := fun i s y => fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ s (P, y')) y (0, EuclideanSpace.single i 1)
  F := fun i s y => Φ.force ε s P y.1 y.2 i
  DF := fun i s y => forceD2 k Φ s P y.1 y.2 i
  C := M + (|P| + M) * M
  cont_U := hP.smooth.continuousOn.mono (prod_mono hI subset_rfl)
  cont_Ut := (hP.smooth.continuousOn_dt hsol.uniqueDiffOn).mono (prod_mono hI subset_rfl)
  cont_U1 := (hP.smooth.continuousOn_fderiv hsol.uniqueDiffOn _).mono (prod_mono hI subset_rfl)
  cont_U2 := (hP.smooth.continuousOn_fderiv hsol.uniqueDiffOn _).mono (prod_mono hI subset_rfl)
  cont_Uw := fun i => (hP.smooth.continuousOn_fderiv hsol.uniqueDiffOn _).mono (prod_mono hI subset_rfl)
  cont_S := continuousOn_const
  cont_a1 := (continuousOn_coord 0 _).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)
  cont_a2 := (continuousOn_coord 1 _).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)
  cont_Da1 := (continuousOn_coord 0 _).mul (((continuousOn_const.sub (hsol.smooth_A.continuousOn_phase hI)).mul
    (hsol.smooth_A.continuousOn_momentum hI P hK.cont_k)).mul (hsol.smooth_A1.continuousOn_phase hI).neg)
  cont_Da2 := (continuousOn_coord 1 _).mul (((continuousOn_const.sub (hsol.smooth_A.continuousOn_phase hI)).mul
    (hsol.smooth_A.continuousOn_momentum hI P hK.cont_k)).mul (hsol.smooth_A2.continuousOn_phase hI).neg)
  cont_F := continuousOn_force2 hK hsol hI P
  cont_DF := continuousOn_forceD2 hK hsol hI P
  deriv_t := fun t ht y => hP.smooth.hasDerivAt_dt (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hI) y
  deriv_1 := fun t ht x₁ x₂ w => hP.smooth.hasDerivAt_comp (hI ht) (((hasDerivAt_id x₁).prodMk (hasDerivAt_const x₁ x₂)).prodMk (hasDerivAt_const x₁ w))
  deriv_2 := fun t ht x₁ x₂ w => hP.smooth.hasDerivAt_comp (hI ht) (((hasDerivAt_const x₂ x₁).prodMk (hasDerivAt_id x₂)).prodMk (hasDerivAt_const x₂ w))
  deriv_w := fun i t ht x w => hasLineDerivAt_snd (hP.smooth.hasFDerivAt (hI ht) (x, w)) _
  deriv_a1 := fun t ht x₁ x₂ w => (hasDerivAt_momentum (hK.deriv_h_p w) P (hsol.smooth_A.hasDerivAt_d1 (hI ht) x₁ x₂)).const_mul (w 0)
  deriv_a2 := fun t ht x₁ x₂ w => (hasDerivAt_momentum (hK.deriv_h_p w) P (hsol.smooth_A.hasDerivAt_d2 (hI ht) x₁ x₂)).const_mul (w 1)
  deriv_F := fun i t _ x w => hasLineDerivAt_force2 hK t P x w i
  per_U1 := fun t ht x₁ x₂ w => (hP.periodic t (hI ht) w).1 x₁ x₂
  per_U2 := fun t ht x₁ x₂ w => (hP.periodic t (hI ht) w).2 x₁ x₂
  per_a1 := fun t ht x₁ x₂ w => by simp only [(hsol.periodic_A t (hI ht)).1]
  per_a2 := fun t ht x₁ x₂ w => by simp only [(hsol.periodic_A t (hI ht)).2]
  div_free := fun t _ y => by
    simp only [Fin.sum_univ_two, forceD2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  growth := fun i t ht x w => abs_force2_le hK hM P ht x w i
  equation := fun t ht y => by
    have hv := hP.vlasov t (hI ht) y.1 y.2
    have e1 : d1 (fun s x => ρ s (P, x, y.2)) t y.1 = fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ t (P, y')) y ((1, 0), 0) :=
      (hP.smooth.hasDerivAt_comp (hI ht) (((hasDerivAt_id y.1.1).prodMk (hasDerivAt_const y.1.1 y.1.2)).prodMk (hasDerivAt_const y.1.1 y.2))).deriv
    have e2 : d2 (fun s x => ρ s (P, x, y.2)) t y.1 = fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ t (P, y')) y ((0, 1), 0) :=
      (hP.smooth.hasDerivAt_comp (hI ht) (((hasDerivAt_const y.1.2 y.1.1).prodMk (hasDerivAt_id y.1.2)).prodMk (hasDerivAt_const y.1.2 y.2))).deriv
    have e3 : ∀ j : Fin 2, dw j (fun w' => ρ t (P, y.1, w')) y.2 = fderiv ℝ (fun y' : (ℝ × ℝ) × Mom 2 => ρ t (P, y')) y (0, EuclideanSpace.single j 1) :=
      fun j => (hasLineDerivAt_snd (hP.smooth.hasFDerivAt (hI ht) y) _).lineDeriv
    simp only [e1, e2, e3, hK.velW_eq] at hv
    exact hv

theorem transport2_isDensity {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ M : ℝ} (hI : Icc t₀ t₁ ⊆ I)
    (hM : FieldBound2 Φ I t₀ t₁ M) {P : ℝ} (hP : RegularAt2 ε L₁ L₂ I Φ ρ P) : (transport2 hK hsol hI hM hP).IsDensity where
  source _ _ _ := rfl
  nonneg s hs y := hsol.nonneg s (hI hs) (P, y)
  mass s hs := hP.mass s (hI hs)

theorem power2_eq {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (s P : ℝ) (y : (ℝ × ℝ) × Mom 2) :
    power2 ε Φ I s P y = -((P - Φ.A s y.1) * h y.2 (P - Φ.A s y.1) * dt I Φ.A s y.1 + y.2 0 * h y.2 (P - Φ.A s y.1) * Φ.E1 s y.1
      + y.2 1 * h y.2 (P - Φ.A s y.1) * Φ.E2 s y.1) := by
  simp only [power2, hK.velW_eq, hK.velZ_eq]

theorem continuousOn_power2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ : ℝ} (hI : Icc t₀ t₁ ⊆ I) (P : ℝ) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) × Mom 2 => power2 ε Φ I z.1 P z.2) (Icc t₀ t₁ ×ˢ univ) := by
  have ch := hsol.smooth_A.continuousOn_momentum hI P hK.cont_h
  have cp := continuousOn_const (c := P).sub (hsol.smooth_A.continuousOn_phase hI)
  simp only [power2_eq hK]
  exact ((((cp.mul ch).mul (hsol.smooth_Ez.continuousOn_phase hI)).add (((continuousOn_coord 0 _).mul ch).mul (hsol.smooth_E1.continuousOn_phase hI))).add
    (((continuousOn_coord 1 _).mul ch).mul (hsol.smooth_E2.continuousOn_phase hI))).neg

/-- The bound of the power, with the constant `3 M`. -/
theorem abs_power2_le {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) {t₀ t₁ M : ℝ} (hM : FieldBound2 Φ I t₀ t₁ M) {s : ℝ} (hs : s ∈ Icc t₀ t₁) (P : ℝ)
    (y : (ℝ × ℝ) × Mom 2) : |power2 ε Φ I s P y| ≤ 3 * M * (1 + ε y.2 (P - Φ.A s y.1)) := by
  have hε0 : 0 ≤ 1 + ε y.2 (P - Φ.A s y.1) := add_nonneg zero_le_one (hK.ε_nonneg _ _)
  have key : ∀ a b : ℝ, |a| ≤ 1 + ε y.2 (P - Φ.A s y.1) → |b| ≤ M → |a * b| ≤ (1 + ε y.2 (P - Φ.A s y.1)) * M := fun a b ha hb => by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hε0
  rw [power2_eq hK, abs_neg]
  refine (abs_add_three _ _ _).trans ?_
  linarith [key _ _ (hK.p_le y.2 (P - Φ.A s y.1)) (hM.At s hs y.1), key _ _ (hK.w_le 0 y.2 (P - Φ.A s y.1)) (hM.E1 s hs y.1),
    key _ _ (hK.w_le 1 y.2 (P - Φ.A s y.1)) (hM.E2 s hs y.1)]

/-- The kinetic energy as a weight of the transport problem. Its rate of change is the power of the electric field. -/
noncomputable def energyWeight2 {h k : Mom 2 → ℝ → ℝ} (hK : Kinetic ε h k) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t₀ t₁ M : ℝ} (hI : Icc t₀ t₁ ⊆ I)
    (hM : FieldBound2 Φ I t₀ t₁ M) {P : ℝ} (hP : RegularAt2 ε L₁ L₂ I Φ ρ P) : Weight (transport2 hK hsol hI hM hP) where
  e := fun s y => ε y.2 (P - Φ.A s y.1)
  et := fun s y => (P - Φ.A s y.1) * h y.2 (P - Φ.A s y.1) * -dt I Φ.A s y.1
  e1 := fun s y => (P - Φ.A s y.1) * h y.2 (P - Φ.A s y.1) * -d1 Φ.A s y.1
  e2 := fun s y => (P - Φ.A s y.1) * h y.2 (P - Φ.A s y.1) * -d2 Φ.A s y.1
  R := fun s y => power2 ε Φ I s P y
  ew := fun i s y => y.2 i * h y.2 (P - Φ.A s y.1)
  cont_e := hsol.smooth_A.continuousOn_momentum hI P hK.cont_ε
  cont_et := ((continuousOn_const.sub (hsol.smooth_A.continuousOn_phase hI)).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)).mul
    (hsol.smooth_Ez.continuousOn_phase hI).neg
  cont_e1 := ((continuousOn_const.sub (hsol.smooth_A.continuousOn_phase hI)).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)).mul
    (hsol.smooth_A1.continuousOn_phase hI).neg
  cont_e2 := ((continuousOn_const.sub (hsol.smooth_A.continuousOn_phase hI)).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)).mul
    (hsol.smooth_A2.continuousOn_phase hI).neg
  cont_ew := fun i => (continuousOn_coord i _).mul (hsol.smooth_A.continuousOn_momentum hI P hK.cont_h)
  cont_R := continuousOn_power2 hK hsol hI P
  deriv_t := fun t ht y => hasDerivAt_momentum (hK.deriv_ε_p y.2) P
    (hsol.smooth_A.hasDerivAt_dt (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hI) y.1)
  deriv_1 := fun t ht x₁ x₂ w => hasDerivAt_momentum (hK.deriv_ε_p w) P (hsol.smooth_A.hasDerivAt_d1 (hI ht) x₁ x₂)
  deriv_2 := fun t ht x₁ x₂ w => hasDerivAt_momentum (hK.deriv_ε_p w) P (hsol.smooth_A.hasDerivAt_d2 (hI ht) x₁ x₂)
  deriv_w := fun i t _ x w => hK.deriv_ε_w i w (P - Φ.A t x)
  per_1 := fun t ht x₁ x₂ w => by simp only [(hsol.periodic_A t (hI ht)).1]
  per_2 := fun t ht x₁ x₂ w => by simp only [(hsol.periodic_A t (hI ht)).2]
  equation := fun t _ y => by
    simp only [transport2, Fin.sum_univ_two, force2_zero hK, force2_one hK, power2_eq hK]
    ring

/-- The two times `0` and `t` are the ends of the interval between them. -/
theorem zero_and_time_are_ends (t : ℝ) : (0 : ℝ) = min 0 t ∧ t = max 0 t ∨ (0 : ℝ) = max 0 t ∧ t = min 0 t := by
  rcases le_total 0 t with h | h
  · exact Or.inl ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  · exact Or.inr ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩

theorem IsSolution2.icc_subset (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) : Icc (min 0 t) (max 0 t) ⊆ I :=
  hsol.interval.uIcc_subset hsol.zero_mem ht

end

/-! ### The laws at one canonical momentum -/

section

variable {g : Measure ℝ} [IsProbabilityMeasure g] {I : Set ℝ} {L₁ L₂ lam : ℝ} {Φ : Fields2} {ρ : ℝ → ℝ × (ℝ × ℝ) × Mom 2 → ℝ} {ε : Mom 2 → ℝ → ℝ}

-- The statements keep the assumption that `g` is a probability measure; the proofs do not need it.
set_option linter.unusedSectionVars false

/-- On a bounded time interval the power is at most a constant times `1 + ε`. -/
theorem power2_bound (hε : ε = energyNR ∨ ε = energyRel) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ uIcc 0 t, ∀ P y, |power2 ε Φ I s P y| ≤ K * (1 + ε y.2 (P - Φ.A s y.1)) := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  obtain ⟨M, hM0, hM⟩ := hsol.exists_fieldBound h₁ h₂ (hsol.icc_subset ht)
  exact ⟨3 * M, by positivity, fun s hs P y => abs_power2_le hK hM hs P y⟩

/-- Entropy law at one canonical momentum, with a bound for `∫ |ρ log ρ|`. -/
theorem particle2_entropy (hε : ε = energyNR ∨ ε = energyRel) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) :
    ∀ᵐ P ∂g, Integrable (fun y => ρ 0 (P, y) * Real.log (ρ 0 (P, y))) ((rectMeasure L₁ L₂).prod volume) → ∀ t ∈ I,
      Integrable (fun y => ρ t (P, y) * Real.log (ρ t (P, y))) ((rectMeasure L₁ L₂).prod volume) ∧
        entropyAt volume (rectMeasure L₁ L₂) (ρ t) P = entropyAt volume (rectMeasure L₁ L₂) (ρ 0) P ∧
        ∫ y, |ρ t (P, y) * Real.log (ρ t (P, y))| ∂(rectMeasure L₁ L₂).prod volume ≤ 1 + ∫ y, |ρ 0 (P, y) * Real.log (ρ 0 (P, y))| ∂(rectMeasure L₁ L₂).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  filter_upwards [hsol.regularAt] with P hP hfin t ht
  obtain ⟨M, -, hM⟩ := hsol.exists_fieldBound h₁ h₂ (hsol.icc_subset ht)
  have hD := transport2_isDensity hK hsol (hsol.icc_subset ht) hM hP
  obtain ⟨hi, he⟩ := hD.entropy h₁ h₂ min_le_max (zero_and_time_are_ends t) hfin
  exact ⟨hi, he, (hD.entropy_integrable_bound h₁ h₂ min_le_max (zero_and_time_are_ends t) hfin).2⟩

/-- The kinetic energy at one canonical momentum stays finite, with a bound on `[0, t]` that is uniform in `P`. -/
theorem particle2_growth (hε : ε = energyNR ∨ ε = energyRel) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) {t : ℝ} (ht : t ∈ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ P ∂g, Integrable (fun y : (ℝ × ℝ) × Mom 2 => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((rectMeasure L₁ L₂).prod volume) →
      ∀ s ∈ uIcc 0 t, Integrable (fun y : (ℝ × ℝ) × Mom 2 => ε y.2 (P - Φ.A s y.1) * ρ s (P, y)) ((rectMeasure L₁ L₂).prod volume) ∧
        ∫ y, (1 + ε y.2 (P - Φ.A s y.1)) * ρ s (P, y) ∂(rectMeasure L₁ L₂).prod volume ≤ C * ∫ y, (1 + ε y.2 (P - Φ.A 0 y.1)) * ρ 0 (P, y) ∂(rectMeasure L₁ L₂).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  obtain ⟨M, hM0, hM⟩ := hsol.exists_fieldBound h₁ h₂ (hsol.icc_subset ht)
  refine ⟨Real.exp (3 * M * |t - 0|), (Real.exp_pos _).le, ?_⟩
  filter_upwards [hsol.regularAt] with P hP hfin s hs
  have hD := transport2_isDensity hK hsol (hsol.icc_subset ht) hM hP
  obtain ⟨hi, hle⟩ := hD.weight_bound h₁ h₂ min_le_max (energyWeight2 hK hsol (hsol.icc_subset ht) hM hP) (fun _ _ _ => hK.ε_nonneg _ _)
    (by positivity : 0 ≤ 3 * M) (fun _ hr y => abs_power2_le hK hM hr P y) ((zero_and_time_are_ends t).imp And.left And.left) hfin hs
  refine ⟨hi, hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) (by positivity))) ?_)⟩
  exact integral_nonneg fun y => mul_nonneg (add_nonneg zero_le_one (hK.ε_nonneg _ _)) (hsol.nonneg 0 hsol.zero_mem (P, y))

/-- Energy balance at one canonical momentum: the kinetic energy changes by the work of the electric field. -/
theorem particle2_balance (hε : ε = energyNR ∨ ε = energyRel) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hsol : IsSolution2 ε g L₁ L₂ lam I Φ ρ) :
    ∀ᵐ P ∂g, Integrable (fun y : (ℝ × ℝ) × Mom 2 => ε y.2 (P - Φ.A 0 y.1) * ρ 0 (P, y)) ((rectMeasure L₁ L₂).prod volume) → ∀ t ∈ I,
      kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A t) (ρ t) P - kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A 0) (ρ 0) P
        = ∫ s in (0 : ℝ)..t, ∫ y, power2 ε Φ I s P y * ρ s (P, y) ∂(rectMeasure L₁ L₂).prod volume := by
  obtain ⟨h, k, hK⟩ := exists_kinetic hε
  filter_upwards [hsol.regularAt] with P hP hfin t ht
  obtain ⟨M, hM0, hM⟩ := hsol.exists_fieldBound h₁ h₂ (hsol.icc_subset ht)
  have hD := transport2_isDensity hK hsol (hsol.icc_subset ht) hM hP
  have key := hD.weight_balance h₁ h₂ min_le_max (energyWeight2 hK hsol (hsol.icc_subset ht) hM hP) (fun _ _ _ => hK.ε_nonneg _ _)
    (by positivity : 0 ≤ 3 * M) (fun _ hr y => abs_power2_le hK hM hr P y) ((zero_and_time_are_ends t).imp And.left And.left) hfin
  change kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A (max 0 t)) (ρ (max 0 t)) P - kineticAt volume ε (rectMeasure L₁ L₂) (Φ.A (min 0 t)) (ρ (min 0 t)) P
    = ∫ s in (min 0 t)..(max 0 t), ∫ y, power2 ε Φ I s P y * ρ s (P, y) ∂(rectMeasure L₁ L₂).prod volume at key
  rcases le_total 0 t with h0 | h0
  · rwa [min_eq_left h0, max_eq_right h0] at key
  · rw [min_eq_right h0, max_eq_left h0] at key
    rw [intervalIntegral.integral_symm, ← key, neg_sub]

end

end WeibelThreshold
