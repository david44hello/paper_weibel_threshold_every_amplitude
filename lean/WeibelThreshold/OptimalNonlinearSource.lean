-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalNonlinearSource.lean - the nonlinear estimate: linear part of the source of the pairing, and a quadratic bound for the rest
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalNonlinearFibre

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace WeibelThreshold.OptNL

variable {n : ℕ} {ε h k : Mom (n + 1) → ℝ → ℝ} {b S lam κ t₁ L : ℝ} {g : Measure ℝ} {I : Set ℝ} {Φ : Fields1 n} {ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ}

/-- The part of the source that is linear in the deviation from the uniform state. -/
noncomputable def pairLin (V : LinearBack ε b g lam κ t₁) (R : ℝ) (Φ : Fields1 n) (I : Set ℝ) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ) (t : ℝ) (z : ℝ × ℝ × Mom (n + 1)) : ℝ :=
  -(b * ref ε b z * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2)) * (velZ ε z.2.2 z.1 * dt I Φ.A t z.2.1 + velW ε 0 z.2.2 z.1 * Φ.Ex t z.2.1))
    - (ρ t z - shifted ε b Φ t z.1 z.2.1 z.2.2) * cut R (z.1, z.2.2) * ((b * velZ ε z.2.2 z.1 * V.ad t + b / κ * edot V t) * Real.cos (κ * z.2.1))

/-- The size of the deviation, squared. -/
noncomputable def dev (Φ : Fields1 n) (t x : ℝ) : ℝ := Φ.A t x ^ 2 + dx Φ.A t x ^ 2 + Φ.Ex t x ^ 2

theorem dev_nonneg (Φ : Fields1 n) (t x : ℝ) : 0 ≤ dev Φ t x := by unfold dev; positivity

/-! ### The algebra of the remainder -/

section Algebra

variable {r r₀ A Ax E vz v0 d0 dz G vzw χ Z X W b K : ℝ}

/-- The part of the remainder that contains only the uniform density. -/
theorem remainder_first (hK : 1 ≤ K) (hvz : |vz| ≤ K) (hv0 : |v0| ≤ K) (hb : |b| ≤ K)
    (hd0 : |d0| ≤ K * |A|) (hdz : |dz| ≤ K * |A|) (hG : |G| ≤ K * (|Ax| + |E|)) (hvzw : |vzw| ≤ K) :
    |(d0 * vz - v0 * dz) * Ax - G * (b * v0 * vz * A) + G * vzw * A| ≤ 4 * K ^ 4 * (|A| * (|A| + |Ax| + |E|)) := by
  have hK0 : 0 ≤ K := by linarith
  have a0 := abs_nonneg A
  have a1 := abs_nonneg Ax
  have a2 := abs_nonneg E
  have p2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hG' : |G| ≤ K * (|A| + |Ax| + |E|) := hG.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hA' : |Ax| ≤ |A| + |Ax| + |E| := by linarith
  have hs0 : 0 ≤ |A| + |Ax| + |E| := by positivity
  generalize |A| + |Ax| + |E| = s at *
  have h1 : |(d0 * vz - v0 * dz) * Ax| ≤ 2 * K ^ 2 * (|A| * s) := by
    have h2 : |d0 * vz - v0 * dz| ≤ 2 * K ^ 2 * |A| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h3 := mul_le_mul hd0 hvz (abs_nonneg _) (by positivity)
      have h4 := mul_le_mul hv0 hdz (abs_nonneg _) hK0
      linarith
    rw [abs_mul]
    have h3 := mul_le_mul h2 hA' a1 (by positivity)
    linarith
  have h2 : |G * (b * v0 * vz * A)| ≤ K ^ 4 * (|A| * s) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have h3 := mul_le_mul (mul_le_mul hb hv0 (abs_nonneg _) hK0) hvz (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul hG' (mul_le_mul_of_nonneg_right h3 a0) (by positivity) (by positivity)
    linarith
  have h3 : |G * vzw * A| ≤ K ^ 2 * (|A| * s) := by
    rw [abs_mul, abs_mul]
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul hG' hvzw (abs_nonneg _) (by positivity)) a0
    linarith
  have h4 := mul_le_mul_of_nonneg_right p2 (mul_nonneg a0 hs0)
  have h5 := abs_add_le ((d0 * vz - v0 * dz) * Ax - G * (b * v0 * vz * A)) (G * vzw * A)
  have h6 := abs_sub ((d0 * vz - v0 * dz) * Ax) (G * (b * v0 * vz * A))
  linarith

/-- The part of the remainder that contains the deviation of the density. -/
theorem remainder_second (hK : 1 ≤ K) (hb : |b| ≤ K) (hr₀ : |r₀| ≤ K) (hχ : |χ| ≤ 1) (hvz : |vz| ≤ K)
    (hd0 : |d0| ≤ K * |A|) (hG : |G| ≤ K * (|Ax| + |E|)) (hX : |X| ≤ K) (hW : |W| ≤ K) :
    |(r - r₀ * (1 + b * vz * A)) * (χ * d0 * X + G * W)| ≤ K ^ 7 * (|r - r₀| * (|A| + |Ax| + |E|)) + K ^ 7 * (|A| * (|A| + |Ax| + |E|)) := by
  have hK0 : 0 ≤ K := by linarith
  have a0 := abs_nonneg A
  have p3 : K ^ 2 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
  have p4 : K ^ 5 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
  have h7 : |r - r₀ * (1 + b * vz * A)| ≤ |r - r₀| + K ^ 3 * |A| := by
    have h8 : r - r₀ * (1 + b * vz * A) = (r - r₀) - r₀ * b * vz * A := by ring
    have h9 : |r₀ * b * vz * A| ≤ K ^ 3 * |A| := by
      rw [abs_mul, abs_mul, abs_mul]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hr₀ hb (abs_nonneg _) hK0) hvz (abs_nonneg _) (by positivity)) a0
      linarith
    rw [h8]
    exact (abs_sub _ _).trans (add_le_add le_rfl h9)
  have h8 : |χ * d0 * X + G * W| ≤ K ^ 2 * (|A| + |Ax| + |E|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h3 := mul_le_mul (mul_le_mul hχ hd0 (abs_nonneg _) zero_le_one) hX (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul hG hW (abs_nonneg _) (by positivity)
    linarith
  have hs0 : 0 ≤ |A| + |Ax| + |E| := by positivity
  generalize |A| + |Ax| + |E| = s at *
  rw [abs_mul]
  have h9 := mul_le_mul h7 h8 (abs_nonneg _) (by positivity)
  have h10 := mul_le_mul_of_nonneg_right p3 (mul_nonneg (abs_nonneg (r - r₀)) hs0)
  have h11 := mul_le_mul_of_nonneg_right p4 (mul_nonneg a0 hs0)
  linarith

/-- The remainder, as a bound for real numbers. -/
theorem remainder_le (hK : 1 ≤ K) (hb : |b| ≤ K) (hr₀ : |r₀| ≤ K) (hχ : |χ| ≤ 1) (hvz : |vz| ≤ K) (hv0 : |v0| ≤ K)
    (hd0 : |d0| ≤ K * |A|) (hdz : |dz| ≤ K * |A|) (hG : |G| ≤ K * (|Ax| + |E|)) (hvzw : |vzw| ≤ K) (hZ : |Z| ≤ K) (hX : |X| ≤ K) (hW : |W| ≤ K) :
    |-(b * r₀ * (χ * Z) * ((d0 * vz - v0 * dz) * Ax - G * (b * v0 * vz * A) + G * vzw * A)) + (r - r₀ * (1 + b * vz * A)) * (χ * d0 * X + G * W)|
      ≤ 25 * K ^ 7 * ((r - r₀) ^ 2 + (A ^ 2 + Ax ^ 2 + E ^ 2)) := by
  have hK0 : 0 ≤ K := by linarith
  have h4 := remainder_first (A := A) (Ax := Ax) (E := E) hK hvz hv0 hb hd0 hdz hG hvzw
  have h9 := remainder_second (r := r) (A := A) (Ax := Ax) (E := E) hK hb hr₀ hχ hvz hd0 hG hX hW
  have h5 : |b * r₀ * (χ * Z)| ≤ K ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h3 := mul_le_mul (mul_le_mul hb hr₀ (abs_nonneg _) hK0) (mul_le_mul hχ hZ (abs_nonneg _) zero_le_one) (by positivity) (by positivity)
    linarith
  have h12 : (|A| + |Ax| + |E|) ^ 2 ≤ 3 * (A ^ 2 + Ax ^ 2 + E ^ 2) := by
    rw [← sq_abs A, ← sq_abs Ax, ← sq_abs E]
    nlinarith [sq_nonneg (|A| - |Ax|), sq_nonneg (|A| - |E|), sq_nonneg (|Ax| - |E|)]
  have hA' : |A| ≤ |A| + |Ax| + |E| := by linarith [abs_nonneg Ax, abs_nonneg E]
  have hs0 : 0 ≤ |A| + |Ax| + |E| := by positivity
  generalize |A| + |Ax| + |E| = s at *
  generalize (d0 * vz - v0 * dz) * Ax - G * (b * v0 * vz * A) + G * vzw * A = u at *
  generalize (r - r₀ * (1 + b * vz * A)) * (χ * d0 * X + G * W) = v at *
  have h6 : |b * r₀ * (χ * Z) * u| ≤ 4 * K ^ 7 * (|A| * s) := by
    rw [abs_mul]
    have h3 := mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
    linarith
  have h10 : |r - r₀| * s ≤ 1 / 2 * (r - r₀) ^ 2 + 1 / 2 * s ^ 2 := by nlinarith [sq_nonneg (|r - r₀| - s), sq_abs (r - r₀)]
  have h11 : |A| * s ≤ s ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hA' hs0
  have hK7 : 0 ≤ K ^ 7 := by positivity
  rw [neg_add_eq_sub]
  refine (abs_sub _ _).trans ((add_le_add h9 h6).trans ?_)
  have h13 : |r - r₀| * s + 5 * (|A| * s) ≤ 25 * ((r - r₀) ^ 2 + (A ^ 2 + Ax ^ 2 + E ^ 2)) := by linarith [sq_nonneg (r - r₀), sq_nonneg A, sq_nonneg Ax, sq_nonneg E]
  have h14 := mul_le_mul_of_nonneg_left h13 hK7
  linarith

end Algebra

/-! ### Bounds on the support of the cutoff -/

/-- One on the box `|P|, |w| ≤ 2 R`, zero outside. -/
noncomputable def near {d : ℕ} (R : ℝ) (q : ℝ × Mom d) : ℝ := (Metric.closedBall (0 : ℝ) (2 * R) ×ˢ Metric.closedBall (0 : Mom d) (2 * R)).indicator (fun _ => 1) q

theorem near_nonneg {d : ℕ} (R : ℝ) (q : ℝ × Mom d) : 0 ≤ near R q := indicator_nonneg (fun _ _ => zero_le_one) _

theorem near_cases {d : ℕ} (R : ℝ) (q : ℝ × Mom d) : (near R q = 1 ∧ |q.1| ≤ 2 * R ∧ ‖q.2‖ ≤ 2 * R) ∨ (near R q = 0 ∧ (2 * R < |q.1| ∨ 2 * R < ‖q.2‖)) := by
  by_cases hq : q ∈ Metric.closedBall (0 : ℝ) (2 * R) ×ˢ Metric.closedBall (0 : Mom d) (2 * R)
  · exact Or.inl ⟨indicator_of_mem hq _, by simpa using hq.1, by simpa using hq.2⟩
  · refine Or.inr ⟨indicator_of_notMem hq _, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hq ⟨by simpa using hcon.1, by simpa using hcon.2⟩

/-- A continuous function is bounded on the box. -/
theorem exists_near_bound {d : ℕ} (R : ℝ) {f : ℝ × Mom d → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ q : ℝ × Mom d, |q.1| ≤ 2 * R → ‖q.2‖ ≤ 2 * R → |f q| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) (2 * R)).prod (isCompact_closedBall (0 : Mom d) (2 * R))).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun q h1 h2 => hC q ⟨by simpa using h1, by simpa using h2⟩⟩

/-- The velocity along `x` is Lipschitz in `p` on the box. -/
theorem exists_velW_lip (hS : Setting n ε h k b g S) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ (P : ℝ) (w : Mom (n + 1)) (a : ℝ), |P| ≤ 2 * R → ‖w‖ ≤ 2 * R → |a| ≤ 1 → |velW ε 0 w (P - a) - velW ε 0 w P| ≤ C * |a| := by
  have hc : Continuous fun q : ℝ × Mom (n + 1) => q.2 0 * (q.1 * k q.2 q.1) :=
    (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => q.2 0).mul (continuous_fst.mul (hS.kin.cont_k.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (q.2, q.1))))
  obtain ⟨C, hC⟩ := exists_near_bound (R + 1) hc
  refine ⟨C, fun P w a hP hw ha => ?_⟩
  have hd : ∀ p ∈ Metric.closedBall (0 : ℝ) (2 * R + 1), HasDerivWithinAt (velW ε 0 w) (w 0 * (p * k w p)) (Metric.closedBall 0 (2 * R + 1)) p := fun p _ => by
    have h1 : velW ε 0 w = fun p => w 0 * h w p := funext fun p => hS.kin.velW_eq 0 w p
    rw [h1]
    exact ((hS.kin.deriv_h_p w p).const_mul (w 0)).hasDerivWithinAt
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := C) (fun p hp => hC (p, w) (by
    have : |p| ≤ 2 * R + 1 := by simpa using hp
    simp only
    linarith) (by simp only; linarith)) (convex_closedBall _ _) (x := P) (y := P - a) (by simp; linarith) (by
    have := abs_sub P a
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith)
  simpa using h2

/-! ### The remainder of the source -/

theorem pairS_sub_eq (hκ0 : 0 < κ) (V : LinearBack ε b g lam κ t₁) (R t : ℝ) (z : ℝ × ℝ × Mom (n + 1)) :
    pairS k V R Φ I ρ t z - pairLin V R Φ I ρ t z
      = -(b * ref ε b z * (cut R (z.1, z.2.2) * zf V t z.2.1 (z.1, z.2.2))
          * (((velW ε 0 z.2.2 (z.1 - Φ.A t z.2.1) - velW ε 0 z.2.2 z.1) * velZ ε z.2.2 z.1 - velW ε 0 z.2.2 z.1 * (velZ ε z.2.2 (z.1 - Φ.A t z.2.1) - velZ ε z.2.2 z.1)) * dx Φ.A t z.2.1
            - gam ε Φ t z.1 z.2.1 z.2.2 * (b * velW ε 0 z.2.2 z.1 * velZ ε z.2.2 z.1 * Φ.A t z.2.1)
            + gam ε Φ t z.1 z.2.1 z.2.2 * (z.1 * (z.2.2 0 * k z.2.2 z.1)) * Φ.A t z.2.1))
        + (ρ t z - ref ε b z * (1 + b * velZ ε z.2.2 z.1 * Φ.A t z.2.1))
          * (cut R (z.1, z.2.2) * (velW ε 0 z.2.2 (z.1 - Φ.A t z.2.1) - velW ε 0 z.2.2 z.1) * zx V t z.2.1 (z.1, z.2.2) + gam ε Φ t z.1 z.2.1 z.2.2 * zw V R 0 t z.2.1 (z.1, z.2.2)) := by
  have h1 := zt_add V hκ0 t z.2.1 (z.1, z.2.2)
  simp only at h1
  have h2 : zt V t z.2.1 (z.1, z.2.2) = -(b * velZ ε z.2.2 z.1 * V.ad t + b / κ * edot V t) * Real.cos (κ * z.2.1) - velW ε 0 z.2.2 z.1 * zx V t z.2.1 (z.1, z.2.2) := by linarith
  simp only [pairS, pairLin, shiftedRate, testRate, shifted, h2, ref]
  unfold gam
  ring

/-- **The remainder is quadratic,** with a constant that depends only on the linear solution and on the cutoff. -/
theorem exists_remainder_bound (hS : Setting n ε h k b g S) (V : LinearBack ε b g lam κ t₁) (hκ0 : 0 < κ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : Fields1 n) (I : Set ℝ) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ), ∀ t ∈ Icc 0 t₁, ∀ z : ℝ × ℝ × Mom (n + 1), |Φ.A t z.2.1| ≤ 1 →
      |pairS k V R Φ I ρ t z - pairLin V R Φ I ρ t z| ≤ C * (near R (z.1, z.2.2) * ((ρ t z - ref ε b z) ^ 2 + dev Φ t z.2.1)) := by
  obtain ⟨C1, h1⟩ := exists_velW_lip hS hR
  obtain ⟨C2, h2⟩ := exists_near_bound R hS.continuous_gibbs
  obtain ⟨C3, h3⟩ := exists_near_bound R (f := fun q : ℝ × Mom (n + 1) => q.1 * (q.2 0 * k q.2 q.1)) (continuous_fst.mul
    ((by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => q.2 0).mul (hS.kin.cont_k.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => (q.2, q.1)))))
  obtain ⟨C4, h4⟩ := exists_near_bound R (continuous_cutD (d := n + 1) R 0)
  obtain ⟨C5, h5⟩ := isCompact_Icc.exists_bound_of_continuousOn (V.cont_e.continuousOn (s := Icc 0 t₁))
  have hb := hS.b_pos
  set Q := con V * ((1 + 2 * R) * (1 + 2 * R)) with hQ
  have hQ0 : 0 ≤ Q := by have := con_nonneg V; positivity
  set Z0 := Q + b / κ * |C5| with hZ0
  have hZ00 : 0 ≤ Z0 := by positivity
  set K := 1 + b + |C1| + |C2| + |C3| + (2 * R + 1) + Z0 + (Q + b * |C5|) + (|C4| * Z0 + Q) with hK
  have hbk : 0 ≤ b / κ * |C5| := by positivity
  have hbC : 0 ≤ b * |C5| := by positivity
  have hCZ : 0 ≤ |C4| * Z0 := by positivity
  have q1 := abs_nonneg C1
  have q2 := abs_nonneg C2
  have q3 := abs_nonneg C3
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨25 * K ^ 7, by positivity, fun Φ I ρ t ht z hA => ?_⟩
  rw [pairS_sub_eq hκ0]
  rcases near_cases R (z.1, z.2.2) with ⟨hn, hP, hw⟩ | ⟨hn, hout⟩
  · simp only at hP hw
    rw [hn, one_mul]
    have hPw : ∀ C : ℝ, 0 ≤ C → C * ((1 + |z.1|) * (1 + ‖z.2.2‖)) ≤ C * ((1 + 2 * R) * (1 + 2 * R)) := fun C hC => by gcongr
    have hY := (Y_le V ht z.2.1 z.1 z.2.2).trans (hPw _ (con_nonneg V))
    have hYx := (Yx_le V ht z.2.1 z.1 z.2.2).trans (hPw _ (con_nonneg V))
    have hYw : |V.Yw 0 t z.2.1 (z.1, z.2.2)| ≤ Q := ((V.growth t ht z.2.1 z.1 z.2.2).2.2.2 0).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (hPw _ (con_nonneg V)))
    have he : |V.e t| ≤ |C5| := (h5 t ht).trans (le_abs_self _)
    have hZ : |zf V t z.2.1 (z.1, z.2.2)| ≤ Z0 := by
      refine (abs_sub _ _).trans (add_le_add hY ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < b / κ)]
      calc _ ≤ b / κ * |C5| * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = _ := mul_one _
    have hX : |zx V t z.2.1 (z.1, z.2.2)| ≤ Q + b * |C5| := by
      refine (abs_add_le _ _).trans (add_le_add hYx ?_)
      rw [abs_mul, abs_mul, abs_of_pos hb]
      calc _ ≤ b * |C5| * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = _ := mul_one _
    have hχ : |cut R (z.1, z.2.2)| ≤ 1 := by rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _
    have hW : |zw V R 0 t z.2.1 (z.1, z.2.2)| ≤ |C4| * Z0 + Q := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h6 := (h4 (z.1, z.2.2) hP hw).trans (le_abs_self C4)
      calc _ ≤ |C4| * Z0 + 1 * Q := by gcongr
        _ = _ := by rw [one_mul]
    have hG : |gam ε Φ t z.1 z.2.1 z.2.2| ≤ K * (|dx Φ.A t z.2.1| + |Φ.Ex t z.2.1|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, mul_add]
      have h6 : |velZ ε z.2.2 (z.1 - Φ.A t z.2.1)| ≤ K := by
        refine (hS.velZ_le _ _).trans ((abs_sub _ _).trans ?_)
        rw [hK]
        linarith
      exact add_le_add (mul_le_mul_of_nonneg_right h6 (abs_nonneg _)) (le_mul_of_one_le_left (abs_nonneg _) hK1)
    refine remainder_le (A := Φ.A t z.2.1) hK1 (by rw [abs_of_pos hb, hK]; linarith) ?_ hχ ?_ ?_ ?_ ?_ hG ?_ (hZ.trans (by rw [hK]; linarith)) (hX.trans (by rw [hK]; linarith))
      (hW.trans (by rw [hK]; linarith))
    · exact ((h2 (z.1, z.2.2) hP hw).trans (le_abs_self _)).trans (by rw [hK]; linarith)
    · exact (hS.velZ_le _ _).trans (by rw [hK]; linarith)
    · exact (hS.velW_le _ _ _).trans (by rw [hK]; linarith)
    · refine (h1 z.1 z.2.2 _ hP hw hA).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (abs_nonneg _))
      rw [hK]; linarith
    · exact (hS.slope _ _ _).trans (le_mul_of_one_le_left (abs_nonneg _) hK1)
    · exact ((h3 (z.1, z.2.2) hP hw).trans (le_abs_self _)).trans (by rw [hK]; linarith)
  · have h6 := cut_eq_zero (q := (z.1, z.2.2)) hR hout
    have h7 := cutD_eq_zero (q := (z.1, z.2.2)) hR 0 hout
    simp only [zw, h6, h7, hn]
    simp

end WeibelThreshold.OptNL
