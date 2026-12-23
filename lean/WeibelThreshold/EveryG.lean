-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
EveryG.lean - the one-dimensional nonrelativistic threshold for every distribution of the canonical momentum; exact if b ⟨P²⟩ ≥ 3/2
-/
-- version 1.4, December 2026
module

public import WeibelThreshold.Descent
public import WeibelThreshold.ColdBeams

@[expose] public section

open MeasureTheory Finset Filter
open scoped Real Topology ComplexConjugate

namespace WeibelThreshold

/-! ### A-priori bounds -/

theorem Adm.exists_min_sq {x x' : ℝ → ℝ} (hx : Adm x x') : ∃ t0, ∀ t, x t0 ^ 2 ≤ x t ^ 2 := by
  have h2π := Real.two_pi_pos
  obtain ⟨t0, _, h0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn ⟨0, Set.left_mem_Icc.2 h2π.le⟩ (hx.continuous.pow 2).continuousOn
  refine ⟨t0, fun t => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx.periodic.exists_mem_Ico₀ h2π t
  rw [hxy]
  exact h0 (Set.Ico_subset_Icc_self hy)

/-- The oscillation of `x` is at most `π (1 + D)`. -/
theorem Adm.osc {x x' : ℝ → ℝ} (hx : Adm x x') (a b : ℝ) : |x a - x b| ≤ π * (1 + bigD x x') := by
  have h2π := Real.two_pi_pos
  have hxc := hx.continuous
  have hx'c := hx.cont
  set w := wbar x with hw
  have hw0 : 0 < w := lt_of_lt_of_le one_pos (one_le_wbar hxc)
  set g : ℝ → ℝ := fun t => 1 / 2 * (w⁻¹ * Real.exp (x t ^ 2 / 2)) + 1 / 2 * (w * (x' t ^ 2 * Real.exp (-(x t ^ 2 / 2)))) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have hgx : ∀ t, |x' t| ≤ g t := by
    intro t
    set A := w⁻¹ * Real.exp (x t ^ 2 / 2) with hA
    have hA0 : 0 < A := by positivity
    have h1 : w * (x' t ^ 2 * Real.exp (-(x t ^ 2 / 2))) = |x' t| ^ 2 / A := by
      rw [hA, Real.exp_neg, sq_abs]
      field_simp
    simp only [hg]
    rw [h1, ← hA]
    have h2 : 0 ≤ (A - |x' t|) ^ 2 / A := by positivity
    have h3 : (A - |x' t|) ^ 2 / A = A - 2 * |x' t| + |x' t| ^ 2 / A := by
      field_simp
      ring
    linarith
  have hgm : ∫ t in (0 : ℝ)..(2 * π), g t = π * (1 + bigD x x') := by
    have h1 : mean (2 * π) g = 1 / 2 * (1 + bigD x x') := by
      rw [hg, mean_add (by fun_prop) (by fun_prop), mean_const_mul, mean_const_mul, mean_const_mul, mean_const_mul]
      change 1 / 2 * (w⁻¹ * w) + 1 / 2 * bigD x x' = _
      rw [inv_mul_cancel₀ hw0.ne']
      ring
    unfold mean at h1
    rw [inv_mul_eq_iff_eq_mul₀ h2π.ne'] at h1
    rw [h1]
    ring
  have key : ∀ a ∈ Set.Ico 0 (2 * π), ∀ b ∈ Set.Ico 0 (2 * π), a ≤ b → |x a - x b| ≤ π * (1 + bigD x x') := by
    intro a ha b hb hab
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hx.deriv t) (hx'c.intervalIntegrable a b)
    rw [abs_sub_comm, ← h1]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab (hx'c.abs.intervalIntegrable _ _) (hgc.intervalIntegrable _ _) fun t _ => hgx t).trans ?_
    rw [← hgm]
    exact intervalIntegral.integral_mono_interval ha.1 hab hb.2.le (Eventually.of_forall fun t => hg0 t) (hgc.intervalIntegrable _ _)
  obtain ⟨a', ha', hxa⟩ := hx.periodic.exists_mem_Ico₀ h2π a
  obtain ⟨b', hb', hxb⟩ := hx.periodic.exists_mem_Ico₀ h2π b
  rw [hxa, hxb]
  rcases le_total a' b' with h | h
  · exact key a' ha' b' hb' h
  · rw [abs_sub_comm]
    exact key b' hb' a' ha' h

theorem mean_opA_self_le (N : ℕ) {x : ℝ → ℝ} (hx : Continuous x) : mean (2 * π) (fun t => x t * opA N x t) ≤ N * mean (2 * π) (fun t => x t ^ 2) := by
  refine (opA_le_variance N hx).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  linarith [sq_nonneg (mean (2 * π) x)]

/-- A lower bound of the functional. -/
theorem functional_lower {s κ δ : ℝ} {N : ℕ} (hs : 0 ≤ s) (hδ : 0 < δ) {x x' : ℝ → ℝ} (hx : Adm x x') :
    κ / 2 * bigD x x' + δ * mean (2 * π) (fun t => x t ^ 2) - (s * N / 2) ^ 2 / (2 * δ) ≤ functional s κ δ N x x' := by
  have h2π := Real.two_pi_pos
  have hxc := hx.continuous
  set p := s * N / 2 with hp
  have h1 : 0 ≤ Real.log (wbar x) := Real.log_nonneg (one_le_wbar hxc)
  have h2 := mul_le_mul_of_nonneg_left (mean_opA_self_le N hxc) (by positivity : 0 ≤ s / 2)
  have h3 : ∀ t, (p + δ) * x t ^ 2 + -(p ^ 2 / (2 * δ)) ≤ δ * (Real.exp (x t ^ 2) - 1) := by
    intro t
    have h4 := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg (sq_nonneg (x t))) hδ.le
    have h5 : 0 ≤ (δ * x t ^ 2 - p) ^ 2 / (2 * δ) := by positivity
    have h6 : (δ * x t ^ 2 - p) ^ 2 / (2 * δ) = δ * (x t ^ 2) ^ 2 / 2 - p * x t ^ 2 + p ^ 2 / (2 * δ) := by
      field_simp
      ring
    nlinarith
  have h4 := mean_mono h2π (by fun_prop) (by fun_prop) h3
  rw [mean_add (by fun_prop) (by fun_prop), mean_const h2π, mean_const_mul, mean_const_mul] at h4
  unfold functional
  have h5 : s / 2 * (N * mean (2 * π) fun t => x t ^ 2) = p * mean (2 * π) fun t => x t ^ 2 := by
    rw [hp]
    ring
  rw [h5] at h2
  linarith

theorem mean_deriv_sq_le {x x' : ℝ → ℝ} (hx : Adm x x') {R : ℝ} (hR : ∀ t, |x t| ≤ R) :
    mean (2 * π) (fun t => x' t ^ 2) ≤ Real.exp (R ^ 2 / 2) * bigD x x' := by
  have h2π := Real.two_pi_pos
  have hxc := hx.continuous
  have hx'c := hx.cont
  have h1 : ∀ t, x' t ^ 2 ≤ Real.exp (R ^ 2 / 2) * (x' t ^ 2 * Real.exp (-(x t ^ 2 / 2))) := by
    intro t
    have h2 : x t ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (hR t)).1]) (abs_le.1 (hR t)).2
    have h3 : 1 ≤ Real.exp (R ^ 2 / 2) * Real.exp (-(x t ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc x' t ^ 2 ≤ x' t ^ 2 * (Real.exp (R ^ 2 / 2) * Real.exp (-(x t ^ 2 / 2))) := le_mul_of_one_le_right (sq_nonneg _) h3
      _ = _ := by ring
  have h2 := mean_mono h2π (by fun_prop) (by fun_prop) h1
  rw [mean_const_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact le_mul_of_one_le_left (mean_nonneg h2π fun t => by positivity) (one_le_wbar hxc)

/-! ### The functional is nonnegative -/

set_option maxHeartbeats 1600000 in
theorem functional_nonneg {s κ δ : ℝ} {N : ℕ} (hs : 0 ≤ s) (hκ : 0 < κ) (hδ : 0 < δ) (hN1 : 1 ≤ N) (hsκ : ∀ n : ℕ, 1 ≤ n → s * n ≤ 1 + κ * n ^ 2)
    (hN : s ≤ κ * N) {x x' : ℝ → ℝ} (hx : Adm x x') : 0 ≤ functional s κ δ N x x' := by
  have h2π := Real.two_pi_pos
  by_contra hneg
  rw [not_le] at hneg
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set p := s * N / 2 with hp
  set S : Set ℝ := {r | ∃ z z' : ℝ → ℝ, Adm z z' ∧ functional s κ δ N z z' = r} with hS
  have hDnn : ∀ {z z' : ℝ → ℝ}, Adm z z' → 0 ≤ bigD z z' := fun hz => mul_nonneg (zero_le_one.trans (one_le_wbar hz.continuous)) (mean_nonneg h2π fun t => by positivity)
  have hbdd : BddBelow S := by
    refine ⟨-(p ^ 2 / (2 * δ)), ?_⟩
    rintro r ⟨z, z', hz, rfl⟩
    have h1 := functional_lower (κ := κ) (N := N) hs hδ hz
    have h2 := mul_nonneg (by positivity : 0 ≤ κ / 2) (hDnn hz)
    have h3 : 0 ≤ δ * mean (2 * π) (fun t => z t ^ 2) := mul_nonneg hδ.le (mean_nonneg h2π fun t => sq_nonneg _)
    linarith
  set m := sInf S with hm
  have hm0 : m < 0 := (csInf_le hbdd ⟨x, x', hx, rfl⟩).trans_lt hneg
  -- negative values need a large variance
  have hvar : ∀ {z z' : ℝ → ℝ}, Adm z z' → functional s κ δ N z z' ≤ m / 2 → -m ≤ s * N * (mean (2 * π) (fun t => z t ^ 2) - mean (2 * π) z ^ 2) := by
    intro z z' hz hF
    have h1 : 0 ≤ Real.log (wbar z) := Real.log_nonneg (one_le_wbar hz.continuous)
    have h2 := mul_nonneg (by positivity : 0 ≤ κ / 2) (hDnn hz)
    have h3 : 0 ≤ δ * mean (2 * π) (fun t => Real.exp (z t ^ 2) - 1) := mul_nonneg hδ.le (mean_nonneg h2π fun t => sub_nonneg.2 (Real.one_le_exp (sq_nonneg _)))
    have h4 := mul_le_mul_of_nonneg_left (opA_le_variance N hz.continuous) (by positivity : 0 ≤ s / 2)
    unfold functional at hF
    linarith
  -- constants
  set D0 := p ^ 2 / (κ * δ) with hD0
  set r0 := p ^ 2 / (2 * δ ^ 2) with hr0
  have hD00 : 0 ≤ D0 := by positivity
  have hr00 : 0 ≤ r0 := by positivity
  set R := (1 + r0) / 2 + π * (1 + D0) with hR
  have hπ := Real.pi_pos
  have hR0 : 0 ≤ R := by positivity
  set E := Real.exp (R ^ 2 / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set K0 := E * D0 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set B := Real.exp (R ^ 2 / 4) * ((2 * N + 4 * N ^ 2) * (R * Real.exp (R ^ 2 / 4))) with hB
  have hB0 : 0 ≤ B := by positivity
  set Kc := 2 * Real.exp (R ^ 2 / 2) ^ 3 * N ^ 2 + Real.exp (R ^ 2 / 2) * (R * ((2 * N + 4 * N ^ 2) * (R * Real.exp (R ^ 2 / 4)))) ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K := (1 + Kc) * K0 with hK
  set c := R * B + B ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set C := |stepC κ δ R B K| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  -- a priori bounds
  have hap : ∀ {z z' : ℝ → ℝ}, Adm z z' → functional s κ δ N z z' ≤ 0 → (∀ t, |z t| ≤ R) ∧ mean (2 * π) (fun t => z' t ^ 2) ≤ K0 := by
    intro z z' hz hF
    have h1 := (functional_lower (κ := κ) (N := N) hs hδ hz).trans hF
    rw [← hp] at h1
    have ha2 : 0 ≤ mean (2 * π) (fun t => z t ^ 2) := mean_nonneg h2π fun t => sq_nonneg _
    have hD := hDnn hz
    have h2 : bigD z z' ≤ D0 := by
      rw [hD0, le_div_iff₀ (by positivity)]
      have h3 : κ / 2 * bigD z z' ≤ p ^ 2 / (2 * δ) := by linarith [mul_nonneg hδ.le ha2]
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have h3 : mean (2 * π) (fun t => z t ^ 2) ≤ r0 := by
      rw [hr0, le_div_iff₀ (by positivity)]
      have h4 : δ * mean (2 * π) (fun t => z t ^ 2) ≤ p ^ 2 / (2 * δ) := by linarith [mul_nonneg (half_pos hκ).le hD]
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    obtain ⟨t0, ht0⟩ := hz.exists_min_sq
    have h4 : z t0 ^ 2 ≤ r0 := by
      have h5 := mean_mono h2π (continuous_const (y := z t0 ^ 2)) (hz.continuous.pow 2) ht0
      rw [mean_const h2π] at h5
      exact h5.trans h3
    have h5 : ∀ t, |z t| ≤ R := by
      intro t
      have h6 := hz.osc t t0
      have h7 : |z t0| ≤ (1 + r0) / 2 := by nlinarith [sq_nonneg (|z t0| - 1), sq_abs (z t0)]
      have h8 : |z t| ≤ |z t - z t0| + |z t0| := by
        have := abs_add_le (z t - z t0) (z t0)
        rwa [sub_add_cancel] at this
      have h9 : π * (1 + bigD z z') ≤ π * (1 + D0) := by gcongr
      linarith
    exact ⟨h5, (mean_deriv_sq_le hz h5).trans (mul_le_mul_of_nonneg_left h2 hE0.le)⟩
  -- s is positive
  obtain ⟨z1, ⟨y1, y1', hy1, rfl⟩, hz1⟩ := exists_lt_of_csInf_lt (⟨_, x, x', hx, rfl⟩ : S.Nonempty) (show m < m / 2 by linarith)
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs fun h => ?_
    have := hvar hy1 hz1.le
    rw [← h] at this
    linarith
  set v := -m / (s * N) with hv
  have hv0 : 0 < v := div_pos (by linarith) (by positivity)
  set c0 := κ / 2 * (v / E) * (v / E ^ 2) with hc0'
  have hc00 : 0 < c0 := by positivity
  set h := min (1 / (1 + 2 * c)) (c0 / (2 * (C + 1))) with hh
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  have hh1 : h ≤ 1 / (1 + 2 * c) := min_le_left _ _
  have hh2 : h ≤ c0 / (2 * (C + 1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hh1 hh2
  have hhc : 0 ≤ h * c := mul_nonneg hh0.le hc0
  have hh3 : h ≤ 1 := by linarith
  have hh4 : 2 * h * c ≤ 1 := by linarith
  have hh5 : C * h ^ 2 ≤ h * c0 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hh2 hh0.le
    have h2 := sq_nonneg h
    linarith
  -- the almost-minimizer
  obtain ⟨r, ⟨z, z', hz, rfl⟩, hzm⟩ := exists_lt_of_csInf_lt (⟨_, x, x', hx, rfl⟩ : S.Nonempty)
    (show m < m + min (h * c0 / 2) (-m / 2) by linarith [lt_min (show 0 < h * c0 / 2 by positivity) (show 0 < -m / 2 by linarith)])
  have hzm1 : functional s κ δ N z z' < m + h * c0 / 2 := hzm.trans_le (by linarith [min_le_left (h * c0 / 2) (-m / 2)])
  have hzm2 : functional s κ δ N z z' ≤ m / 2 := (hzm.trans_le (by linarith [min_le_right (h * c0 / 2) (-m / 2)])).le
  obtain ⟨hzR, hzK⟩ := hap hz (by linarith)
  obtain ⟨φ, φ', hφ, hdir, hφB, hφK⟩ := exists_direction hs hκ.le hδ.le hN1 hsκ hN hz hzR
  have hzK' : mean (2 * π) (fun t => z' t ^ 2) ≤ K := by
    refine hzK.trans ?_
    rw [hK]
    exact le_mul_of_one_le_left hK00 (by linarith)
  have hφK' : mean (2 * π) (fun t => φ' t ^ 2) ≤ K := by
    refine hφK.trans ?_
    rw [← hKc, hK]
    exact (mul_le_mul_of_nonneg_left hzK hKc0).trans (mul_le_mul_of_nonneg_right (by linarith) hK00)
  have hstep := functional_step (N := N) hs hκ.le hδ.le hz hφ hzR hφB hzK' hφK' hh0.le hh3 (by rw [← hc]; exact hh4)
  -- size of the derivative
  have hV := hvar hz hzm2
  set V := mean (2 * π) (fun t => z t ^ 2) - mean (2 * π) z ^ 2 with hVdef
  have hvV : v ≤ V := by
    rw [hv, div_le_iff₀ (by positivity)]
    linarith
  have hw1 : 1 ≤ wbar z := one_le_wbar hz.continuous
  have hwE : wbar z ≤ E := by
    have h3 := mean_mono h2π (f := fun t => Real.exp (z t ^ 2 / 2)) (g := fun _ => E) (by have := hz.continuous; fun_prop) continuous_const fun t =>
      Real.exp_le_exp.2 (by linarith [sq_le_sq' (by linarith [(abs_le.1 (hzR t)).1]) (abs_le.1 (hzR t)).2])
    rwa [mean_const h2π] at h3
  have hDV : v / E ≤ bigD z z' := by
    rw [div_le_iff₀ hE0]
    have h3 := wirtinger h2π hz.periodic hz.deriv hz.cont
    rw [div_self h2π.ne', one_pow, one_mul] at h3
    have h4 := mean_deriv_sq_le hz hzR
    linarith
  have hVw : v / E ^ 2 ≤ V / wbar z ^ 2 := div_le_div₀ (hv0.le.trans hvV) hvV (by positivity) (pow_le_pow_left₀ (by linarith) hwE 2)
  have hdir' : dirDeriv s κ δ N z z' φ φ' ≤ -c0 := by
    refine hdir.trans (neg_le_neg ?_)
    rw [hc0']
    have h3 : κ / 2 * (v / E) ≤ κ / 2 * bigD z z' := mul_le_mul_of_nonneg_left hDV (by positivity)
    exact mul_le_mul h3 hVw (by positivity) (mul_nonneg (by positivity) (hDnn hz))
  have hzc := hz.continuous
  have hnew : Adm (fun t => z t + h * φ t) (fun t => z' t + h * φ' t) :=
    ⟨fun t => by simp only [hz.periodic t, hφ.periodic t], fun t => (hz.deriv t).add ((hφ.deriv t).const_mul h), hz.cont.add (hφ.cont.const_mul h)⟩
  have hlow : m ≤ functional s κ δ N (fun t => z t + h * φ t) (fun t => z' t + h * φ' t) := csInf_le hbdd ⟨_, _, hnew, rfl⟩
  have h3 := mul_le_mul_of_nonneg_left hdir' hh0.le
  have h4 : stepC κ δ R B K * h ^ 2 ≤ C * h ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)
  linarith

/-- The bound without the penalty: `(s/2) ⟨x 𝒜 x⟩ ≤ ln⟨W⟩ + (κ/2) D`. -/
theorem opA_le_entropy {s κ : ℝ} {N : ℕ} (hs : 0 ≤ s) (hκ : 0 < κ) (hN1 : 1 ≤ N) (hsκ : ∀ n : ℕ, 1 ≤ n → s * n ≤ 1 + κ * n ^ 2)
    (hN : s ≤ κ * N) {x x' : ℝ → ℝ} (hx : Adm x x') : s / 2 * mean (2 * π) (fun t => x t * opA N x t) ≤ Real.log (wbar x) + κ / 2 * bigD x x' := by
  set P := mean (2 * π) (fun t => Real.exp (x t ^ 2) - 1) with hP
  have hP0 : 0 ≤ P := mean_nonneg Real.two_pi_pos fun t => sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (P + 1) := by positivity
  have h1 := functional_nonneg hs hκ hδ hN1 hsκ hN hx
  unfold functional at h1
  have h2 : η / (P + 1) * P ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The Lebedev-Milin inequality with partial sums -/

theorem mean_exp_le_of_partial {f f' : ℝ → ℝ} (hf : Adm f f') {B : ℝ}
    (hB : ∀ M : ℕ, ∑ j ∈ range M, ((j : ℝ) + 1) * (cosC f (j + 1) ^ 2 + sinC f (j + 1) ^ 2) ≤ B) :
    mean (2 * π) (fun t => Real.exp (f t)) ≤ Real.exp (mean (2 * π) f + B) := by
  have h2π := Real.two_pi_pos
  have : Fact (0 < 2 * π) := ⟨h2π⟩
  have hfcont := hf.continuous
  have hper := hf.periodic
  have hliftc : Continuous (hper.lift : AddCircle (2 * π) → ℝ) := continuous_coinduced_dom.2 hfcont
  set fr : AddCircle (2 * π) → ℝ := hper.lift with hfr
  have hfrx : ∀ x : ℝ, fr (x : AddCircle (2 * π)) = f x := fun x => hper.lift_coe x
  set fc : C(AddCircle (2 * π), ℂ) := ⟨fun x => (fr x : ℂ), Complex.continuous_ofReal.comp hliftc⟩ with hfcdef
  have hfc : ∀ x, fc x = (fr x : ℂ) := fun x => rfl
  have hcoeff : ∀ n : ℤ, fourierCoeff fc n = fourierCoeffOn h2π (fun x => (f x : ℂ)) n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral fc n 0]
    simp only [hfc, hfrx, fourier_coe_apply, zero_add, sub_zero]
  have hnorm : ∀ n : ℕ, ‖fourierCoeff fc (n : ℤ)‖ ^ 2 = cosC f n ^ 2 + sinC f n ^ 2 := by
    intro n
    rw [hcoeff, fourierCoeffOn_real hfcont, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [cosC, sinC]
    ring
  have hreal : ∀ x, conj (fc x) = fc x := fun x => by rw [hfc, Complex.conj_ofReal]
  have hnormneg : ∀ n : ℤ, ‖fourierCoeff fc (-n)‖ = ‖fourierCoeff fc n‖ := fun n => by rw [fourierCoeff_neg_of_real hreal, RCLike.norm_conj]
  have hsN : Summable fun n : ℕ => ‖fourierCoeff fc ((n + 1 : ℕ) : ℤ)‖ := by
    have h1 := (hasSum_deriv_sq hf.periodic hf.deriv hf.cont).summable
    have h2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (h1.add h2)
    have h3 := hnorm (n + 1)
    set r := ‖fourierCoeff fc ((n + 1 : ℕ) : ℤ)‖ with hr
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← h3]
    have h4 : 0 ≤ (((n : ℝ) + 1) * r - 1 / ((n : ℝ) + 1)) ^ 2 := sq_nonneg _
    have h5 : (((n : ℝ) + 1) * r - 1 / ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 * r ^ 2 - 2 * r + 1 / ((n : ℝ) + 1) ^ 2 := by
      field_simp
      ring
    have h6 : 0 ≤ ((n : ℝ) + 1) ^ 2 * r ^ 2 := by positivity
    have h7 : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hs : Summable (fourierCoeff fc) := by
    refine Summable.of_norm ?_
    refine Summable.of_nat_of_neg_add_one ((summable_nat_add_iff 1).1 hsN) ?_
    refine hsN.congr fun n => ?_
    rw [show (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hnormneg]
  have hmain := integral_exp_le_of_summable fc fr hfc hs (B := B) fun M => by
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (hB M)
    rw [hnorm]
  have hint : ∀ g : ℝ → ℝ, ∀ gc : AddCircle (2 * π) → ℝ, (∀ x : ℝ, gc x = g x) → ∫ x, gc x ∂(AddCircle.haarAddCircle (T := 2 * π)) = mean (2 * π) g := by
    intro g gc hg
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add, smul_eq_mul]
    simp only [hg]
    rfl
  rw [hint (fun x => Real.exp (f x)) (fun x => Real.exp (fr x)) (fun x => by simp only [hfrx]), hint f fr hfrx] at hmain
  exact hmain

/-! ### The inequality in the coordinate `τ` -/

/-- For every `x` on the circle there are numbers `m`, `H` with `⟨exp (P x - x²/2)⟩ ≤ Z₀ exp (P m + P² H)` for all `P`, and `ln Z₀ + s H ≤ (κ/2) ⟨x'²⟩`,
`Z₀ = ⟨exp (-x²/2)⟩`, if `s n ≤ 1 + κ n²` for all integers `n ≥ 1`. -/
theorem tau_inequality {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hsκ : ∀ n : ℕ, 1 ≤ n → s * n ≤ 1 + κ * n ^ 2) {X X' : ℝ → ℝ} (hX : Adm X X') :
    ∃ l m H : ℝ, (∀ P, Real.log (mean (2 * π) fun t => Real.exp (P * X t - X t ^ 2 / 2)) ≤ l + P * m + P ^ 2 * H) ∧ l + s * H ≤ κ / 2 * mean (2 * π) (fun t => X' t ^ 2) := by
  have h2π := Real.two_pi_pos
  have hXc := hX.continuous
  have hX'c := hX.cont
  set Z := mean (2 * π) (fun t => Real.exp (-(X t ^ 2 / 2))) with hZ
  have hZ0 : 0 < Z := mean_pos h2π (by fun_prop) fun t => Real.exp_pos _
  set q : ℝ → ℝ := fun t => Z⁻¹ * Real.exp (-(X t ^ 2 / 2)) with hq
  have hqc : Continuous q := by fun_prop
  have hq0 : ∀ t, 0 < q t := fun t => by positivity
  obtain ⟨τ, σ, hτd, hσd, hστ, hτσ, hτper, hσper, hsub⟩ := exists_coordinate h2π hqc (fun t => by simp only [hq, hX.periodic t]) hq0
    (by rw [hq, mean_const_mul]; exact inv_mul_cancel₀ hZ0.ne')
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσd t).continuousAt
  set x : ℝ → ℝ := fun t => X (σ t) with hx
  set x' : ℝ → ℝ := fun t => X' (σ t) * (q (σ t))⁻¹ with hx'
  have hxA : Adm x x' := by
    refine ⟨fun t => by simp only [hx, hσper, hX.periodic (σ t)], fun t => (hX.deriv (σ t)).comp t (hσd t), ?_⟩
    exact (hX'c.comp hσc).mul ((hqc.comp hσc).inv₀ fun t => (hq0 _).ne')
  have hqinv : Continuous fun t => (q t)⁻¹ := hqc.inv₀ fun t => (hq0 t).ne'
  have hwbar : wbar x = Z⁻¹ := by
    unfold wbar
    rw [hsub (fun t => Real.exp (X t ^ 2 / 2)) (by fun_prop)]
    have h1 : (fun t => q t * Real.exp (X t ^ 2 / 2)) = fun _ => Z⁻¹ := by
      ext t
      simp only [hq]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1, mean_const h2π]
  have hbigD : bigD x x' = mean (2 * π) (fun t => X' t ^ 2) := by
    unfold bigD
    rw [hwbar]
    have h1 := hsub (fun t => (X' t * (q t)⁻¹) ^ 2 * Real.exp (-(X t ^ 2 / 2))) (by fun_prop)
    rw [h1, ← mean_const_mul]
    congr 1
    ext t
    have h2 : Real.exp (-(X t ^ 2 / 2)) = Z * q t := by
      simp only [hq]
      field_simp
    rw [h2]
    have := (hq0 t).ne'
    field_simp
  set F := Real.log (wbar x) + κ / 2 * bigD x x' with hF
  refine ⟨Real.log Z, mean (2 * π) x, F / s, fun P => ?_, ?_⟩
  · -- Lebedev-Milin
    have hPA : Adm (fun t => P * x t) (fun t => P * x' t) :=
      ⟨fun t => by simp only [hxA.periodic t], fun t => (hxA.deriv t).const_mul P, hxA.cont.const_mul P⟩
    have h1 := mean_exp_le_of_partial hPA (B := P ^ 2 * (F / s)) fun M => by
      obtain ⟨N, hNM⟩ := exists_nat_ge (max (max (M : ℝ) 1) (s / κ))
      have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hNM
      have hN2 : M ≤ N := by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hNM
      have hN3 : s ≤ κ * N := by
        have := (le_max_right _ _).trans hNM
        rw [div_le_iff₀ hκ] at this
        linarith
      have h2 := opA_le_entropy hs.le hκ hN1 hsκ hN3 hxA
      have h3 := partial_le_opA hN2 hxA.continuous
      have h4 : ∑ j ∈ range M, ((j : ℝ) + 1) * (cosC (fun t => P * x t) (j + 1) ^ 2 + sinC (fun t => P * x t) (j + 1) ^ 2)
          = P ^ 2 * (1 / 2 * ∑ n ∈ range M, 2 * ((n : ℝ) + 1) * (cosC x (n + 1) ^ 2 + sinC x (n + 1) ^ 2)) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [cosC_const_mul, sinC_const_mul]
        ring
      rw [h4]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg P)
      rw [le_div_iff₀ hs]
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ s / 2)
      linarith
    have h2 : mean (2 * π) (fun t => Real.exp (P * X t - X t ^ 2 / 2)) = Z * mean (2 * π) (fun t => Real.exp (P * x t)) := by
      rw [hsub (fun t => Real.exp (P * X t)) (by fun_prop), ← mean_const_mul]
      congr 1
      ext t
      simp only [hq]
      rw [sub_eq_add_neg, Real.exp_add]
      field_simp
    have h3 : 0 < mean (2 * π) (fun t => Real.exp (P * x t)) := mean_pos h2π (by have := hxA.continuous; fun_prop) fun t => Real.exp_pos _
    rw [h2, Real.log_mul hZ0.ne' h3.ne']
    have h4 := Real.log_le_log h3 h1
    rw [Real.log_exp, mean_const_mul] at h4
    linarith
  · rw [mul_div_cancel₀ _ hs.ne', hF, hwbar, hbigD, Real.log_inv]
    linarith

/-! ### The theorem -/

theorem mean_rescale {L : ℝ} (hL : 0 < L) (F : ℝ → ℝ) : mean (2 * π) (fun t => F (L / (2 * π) * t)) = mean L F := by
  have hπ := Real.pi_pos
  unfold mean
  rw [intervalIntegral.integral_comp_mul_left F (by positivity : L / (2 * π) ≠ 0), smul_eq_mul, mul_zero, div_mul_cancel₀ L (by positivity)]
  field_simp

/-- **Every momentum distribution.** One dimension, nonrelativistic, temperature `1/b` in the components `w`, and any distribution `g` of the canonical
momentum with zero mean and `0 < ⟨P²⟩ < ∞`. Let `κ > 0` with `b ⟨P²⟩ n ≤ 1 + κ n²` for all integers `n ≥ 1`. If `(k λ)² > κ`, then at every amplitude and every
time of the solution `Em(t) ≤ B / (1 - κ / (k λ)²)`. -/
theorem weibel_threshold_every_g (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) (hpos : 0 < ∫ P, P ^ 2 ∂g) {κ : ℝ} (hκ : 0 < κ)
    (hsκ : ∀ n : ℕ, 1 ≤ n → b * (∫ P, P ^ 2 ∂g) * n ≤ 1 + κ * n ^ 2)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ} (hsol : IsEvolution volume energyNR g L lam I Em A A' ρ)
    (hthr : κ < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget volume energyNR b g L (Em 0) (A 0) (ρ 0) / (1 - κ / (2 * π / L * lam) ^ 2) := by
  have hπ := Real.pi_pos
  have hε := energyLaw_NR d hb
  have hAc : Continuous (A t) := continuous_iff_continuousAt.2 fun x => (hsol.deriv t ht x).continuousAt
  have hA'c := hsol.deriv_cont t ht
  obtain ⟨M, hM⟩ := periodic_bounded hL (hsol.periodic t ht) hAc
  have hΨ : ∀ P, Real.log (meanPartitionFn (volume : Measure (Mom d)) energyNR b L (A t) P) - Real.log (partitionFn (volume : Measure (Mom d)) energyNR b P)
      = Real.log (tiltMean b L (A t) (fun _ => 1) P) := log_meanPartition_NR d hb hL hAc
  set m2 := ∫ P, P ^ 2 ∂g with hm2
  set r := √b with hr
  have hr2 : r ^ 2 = b := Real.sq_sqrt hb.le
  -- the potential as a function on the circle of length 2π
  set l := L / (2 * π) with hl
  have hl0 : 0 < l := by positivity
  have hX : Adm (fun s => r * A t (l * s)) (fun s => r * (A' t (l * s) * l)) := by
    refine ⟨fun s => ?_, fun s => ?_, by fun_prop⟩
    · have h1 : l * (s + 2 * π) = l * s + L := by
        rw [hl]
        field_simp
      simp only [h1, hsol.periodic t ht (l * s)]
    · have h1 : HasDerivAt (fun s : ℝ => l * s) l s := by simpa using (hasDerivAt_id s).const_mul l
      exact ((hsol.deriv t ht (l * s)).comp s h1).const_mul r
  obtain ⟨l0, m, H, hLM, hle⟩ := tau_inequality (mul_pos hb hpos) hκ hsκ hX
  have hsq : mean (2 * π) (fun s => (r * (A' t (l * s) * l)) ^ 2) = b * l ^ 2 * mean L (fun x => A' t x ^ 2) := by
    rw [← mean_rescale hL, ← mean_const_mul]
    congr 1
    ext s
    rw [← hr2]
    ring
  rw [hsq] at hle
  have hbound : ∀ P, Real.log (tiltMean b L (A t) (fun _ => 1) P) ≤ l0 + (r * m * P + b * H * P ^ 2) := by
    intro P
    have h1 := hLM (r * P)
    have h2 : tiltMean b L (A t) (fun _ => 1) P = mean (2 * π) (fun s => Real.exp (r * P * (r * A t (l * s)) - (r * A t (l * s)) ^ 2 / 2)) := by
      unfold tiltMean
      rw [← mean_rescale hL]
      congr 1
      ext s
      rw [mul_one, ← hr2]
      congr 1
      ring
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    rw [← hr2]
    ring
  have hg1 : Integrable (fun P : ℝ => P) g := by
    refine ((integrable_const (1 : ℝ)).add hg2).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, id]
    nlinarith [sq_nonneg (|P| - 1), sq_abs P, abs_nonneg P]
  have hΨc : Continuous fun v => Real.log (tiltMean b L (A t) (fun _ => 1) v) := continuous_iff_continuousAt.2 fun v =>
    ((hasDerivAt_tiltMean hb hL hAc hM continuous_const v).log (tiltMean_pos hL hAc v).ne').continuousAt
  have hi : Integrable (fun P => Real.log (tiltMean b L (A t) (fun _ => 1) P)) g := by
    refine ((hg1.abs.const_mul (b * M)).add (integrable_const (b * (M ^ 2 / 2)))).mono' hΨc.aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_log_tiltMean_le hb hL hAc hM P).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have hri : Integrable (fun P => r * m * P + b * H * P ^ 2) g := (hg1.const_mul _).add (hg2.const_mul _)
  have hgain : ∫ P, Real.log (tiltMean b L (A t) (fun _ => 1) P) ∂g ≤ l0 + b * m2 * H := by
    have h := integral_mono hi ((integrable_const l0).add hri) hbound
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) hri, integral_add (hg1.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul, hg0,
      integral_const, probReal_univ, one_smul] at h
    linarith
  have hκb : b * (κ / b) = κ := mul_div_cancel₀ κ hb.ne'
  have h := threshold_of_gain hε hb hL hsol (U := κ / b) (by positivity) (by rw [hκb]; exact hthr) ht (by
    simp_rw [hΨ]
    refine hgain.trans (hle.trans (le_of_eq ?_))
    rw [hl]
    field_simp)
  rwa [hκb] at h

/-- **The linear threshold is exact for every momentum distribution with `b ⟨P²⟩ ≥ 3/2`.** One dimension, nonrelativistic, zero mean momentum.
If `(k λ)² > b ⟨P²⟩ - 1`, the linear threshold, then `Em(t) ≤ B / (1 - (b ⟨P²⟩ - 1) / (k λ)²)`. -/
theorem weibel_threshold_three_halves (d : ℕ) {b : ℝ} (hb : 0 < b) {L lam : ℝ} (hL : 0 < L) {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg2 : Integrable (fun P => P ^ 2) g) (hg0 : ∫ P, P ∂g = 0) (h32 : 3 / 2 ≤ b * ∫ P, P ^ 2 ∂g)
    {I : Set ℝ} {Em : ℝ → ℝ} {A A' : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ × ℝ × Mom d → ℝ} (hsol : IsEvolution volume energyNR g L lam I Em A A' ρ)
    (hthr : b * (∫ P, P ^ 2 ∂g) - 1 < (2 * π / L * lam) ^ 2) {t : ℝ} (ht : t ∈ I) :
    Em t ≤ budget volume energyNR b g L (Em 0) (A 0) (ρ 0) / (1 - (b * (∫ P, P ^ 2 ∂g) - 1) / (2 * π / L * lam) ^ 2) := by
  refine weibel_threshold_every_g d hb hL hg2 hg0 ?_ (by linarith) (fun n hn => ?_) hsol hthr ht
  · by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.1 hcon)
    linarith
  · set s := b * ∫ P, P ^ 2 ∂g with hs
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1]
      norm_num
    · have h1 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have h2 : 0 ≤ (n - 1 : ℝ) * ((s - 1) * n - 1) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith

end WeibelThreshold
