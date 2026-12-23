-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
/-
OptimalExist21.lean - classical solutions exist up to any given time, for starts of small amplitude
-/
-- version 2.0, December 2026
module

public import WeibelThreshold.OptimalExist20

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace WeibelThreshold

namespace OptExist

variable {n : ℕ}

/-- A multiple of a perturbation is a perturbation. -/
theorem isPerturbation_scale {L : ℝ} {y : ℝ × ℝ × Mom (n + 1) → ℝ} {ez : ℝ → ℝ} (hy : IsPerturbation L y ez) (a : ℝ) :
    IsPerturbation L (fun z => a * y z) fun x => a * ez x where
  smooth_y := contDiff_const.mul hy.smooth_y
  smooth_ez := contDiff_const.mul hy.smooth_ez
  compact := by
    obtain ⟨R, hR⟩ := hy.compact
    exact ⟨R, fun P x w h => by simp only [hR P x w h, mul_zero]⟩
  periodic_y P x w := by simp only [hy.periodic_y P x w]
  periodic_ez x := by simp only [hy.periodic_ez x]
  even_y P x w := by simp only [hy.even_y P x w]
  even_y_transverse i P x w := by simp only [hy.even_y_transverse i P x w]
  even_ez x := by simp only [hy.even_ez x]

/-- A finite exponential moment gives a finite second moment. -/
theorem integrable_sq_of_exp_moment {ν : Measure ℝ} {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun u => Real.exp (c * |u|)) ν) : Integrable (fun u => u ^ 2) ν := by
  refine (hexp.const_mul (2 / c ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg u))
  have h2 : (c * |u|) ^ 2 / 2 ≤ Real.exp (c * |u|) := by nlinarith [mul_nonneg hc.le (abs_nonneg u)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_pow, sq_abs] at h2
  linarith

/-- The electric field of the start, from Gauss's law. -/
theorem ini_ex {ε : Mom (n + 1) → ℝ → ℝ} {b L R K lam : ℝ} {g : Measure ℝ} [IsProbabilityMeasure g] {y : ℝ × PS n → ℝ} {ez : ℝ → ℝ} (h : OptStart.Pert ε b L R K y)
    {H : ℝ × Mom (n + 1) → ℝ} (hH : Integrable H (g.prod volume)) {D a : ℝ}
    (hn : ∀ P (z : PS n), |perturbedDensity ε b L (fun z => a * y z) (P, z) - gibbsAt volume ε b P z.2| ≤ |a| * D * H (P, z.2))
    (hs : ∀ k P (z : PS n), |perturbedDensity ε b L (fun z => a * y z) (P, z + (k, 0)) - perturbedDensity ε b L (fun z => a * y z) (P, z)| ≤ |a| * D * |k| * H (P, z.2))
    (hper : Function.Periodic (startOf ε b g L lam (fun z => a * y z) ez).ex L) :
    Ini (1 / lam ^ 2 * (|a| * D * ∫ q, H q ∂g.prod volume) * (L + 1)) (1 / lam ^ 2 * (|a| * D * ∫ q, H q ∂g.prod volume))
      (startOf ε b g L lam (fun z => a * y z) ez).ex := by
  have hP := pert_scale h a
  set N := moment g (fun _ => 0) (perturbedDensity ε b L fun z => a * y z) (fun _ _ => 1) with hN
  have hNc : Continuous N := (hP.smooth_charge (g := g)).continuous
  have hNi : ∀ r, Integrable (fun q : ℝ × Mom (n + 1) => perturbedDensity ε b L (fun z => a * y z) (q.1, r, q.2)) (g.prod volume) := fun r => hP.integrable_density r
  have hNe : ∀ r, N r = ∫ q : ℝ × Mom (n + 1), perturbedDensity ε b L (fun z => a * y z) (q.1, r, q.2) ∂g.prod volume := fun r => by simp only [hN, moment, one_mul]
  have hG : ∫ q : ℝ × Mom (n + 1), gibbsAt volume ε b q.1 q.2 ∂g.prod volume = 1 := by
    rw [integral_prod _ (h.integrable_gibbs (g := g))]
    simp [integral_gibbsAt h.law]
  have hc0 : 0 ≤ 1 / lam ^ 2 := by positivity
  have b1 : ∀ r, |1 - N r| ≤ |a| * D * ∫ q, H q ∂g.prod volume := fun r => by
    rw [hNe, ← hG, ← integral_sub (h.integrable_gibbs (g := g)) (hNi r), ← integral_const_mul]
    have h1 : ∀ q : ℝ × Mom (n + 1), ‖gibbsAt volume ε b q.1 q.2 - perturbedDensity ε b L (fun z => a * y z) (q.1, r, q.2)‖ ≤ |a| * D * H q := fun q => by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hn q.1 (r, q.2)
    exact norm_integral_le_of_norm_le (hH.const_mul (|a| * D)) (Eventually.of_forall h1)
  have b2 : ∀ r k, |(1 - N (r + k)) - (1 - N r)| ≤ |a| * D * (∫ q, H q ∂g.prod volume) * |k| := fun r k => by
    rw [show (1 - N (r + k)) - (1 - N r) = -(N (r + k) - N r) by ring, abs_neg, hNe, hNe, ← integral_sub (hNi _) (hNi r),
      show |a| * D * (∫ q, H q ∂g.prod volume) * |k| = |a| * D * |k| * ∫ q, H q ∂g.prod volume by ring, ← integral_const_mul]
    have h3 : ∀ q : ℝ × Mom (n + 1), ‖perturbedDensity ε b L (fun z => a * y z) (q.1, r + k, q.2) - perturbedDensity ε b L (fun z => a * y z) (q.1, r, q.2)‖
        ≤ |a| * D * |k| * H q := fun q => by
      have h1 := hs k q.1 (r, q.2)
      have h2 : ((r, q.2) : PS n) + (k, 0) = (r + k, q.2) := by simp
      rw [h2] at h1
      exact h1
    exact norm_integral_le_of_norm_le (hH.const_mul (|a| * D * |k|)) (Eventually.of_forall h3)
  have hex : (startOf ε b g L lam (fun z => a * y z) ez).ex = fun x => ∫ r in (0 : ℝ)..x, 1 / lam ^ 2 * (1 - N r) := by
    funext x
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hex] at hper ⊢
  refine ini_primitive h.L_pos (continuous_const.mul (continuous_const.sub hNc)) (fun x => ?_) (fun x k => ?_) hper
  · rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (b1 x) hc0
  · rw [← mul_sub, abs_mul, abs_of_nonneg hc0, mul_assoc (1 / lam ^ 2)]
    exact mul_le_mul_of_nonneg_left (b2 x k) hc0

/-- The constants of the source estimates are not negative. -/
theorem c3_c4_nonneg {T θ β : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) {G : ℝ → ℝ} (hG : ∀ P, 0 ≤ G P) (g : Measure ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    0 ≤ c3 4 T θ β G g n c₀ ∧ 0 ≤ c4 4 T θ β G g n c₀ := by
  have hI : 0 ≤ ∫ q, wt β θ G q ∂g.prod (volume : Measure (Mom (n + 1))) := integral_nonneg fun q => by
    have := hG q.1
    simp only [Pi.zero_apply, wt]
    positivity
  have h1 : 0 ≤ cS 4 T θ := by unfold cS; positivity
  have h2 : 0 ≤ cQ 4 T θ := by unfold cQ; positivity
  unfold c3 c4
  constructor <;> positivity

end OptExist

open OptExist

variable {n : ℕ} {ε : Mom (n + 1) → ℝ → ℝ} {b L lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Existence for starts of small amplitude.** Let `(y, ez)` be a perturbation and `T > 0`. With a finite exponential moment of the drifts, there is an amplitude `κ₀ > 0` such
that from the starts with the perturbation `κ (y, ez)`, `|κ| ≤ κ₀`, a classical solution exists on `[0, T]` and keeps the symmetries. -/
theorem solution_exists_small (hb : 0 < b) (hL : 0 < L) (hlam : 0 < lam)
    (hε : ε = energyNR ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀) {c : ℝ} (hc : 0 < c) (hexp : Integrable (fun u => Real.exp (c * |u|)) ν)
    (hν0 : ∫ u, u ∂ν = 0) {y : ℝ × ℝ × Mom (n + 1) → ℝ} {ez : ℝ → ℝ} (hy : IsPerturbation L y ez) {T : ℝ} (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| ≤ κ₀ → ∃ (Φ : Fields1 n) (ρ : ℝ → ℝ × ℝ × Mom (n + 1) → ℝ),
      IsSolution1 ε (beamMomentum volume ε b ν) L lam (Icc 0 T) Φ ρ ∧
      (startOf ε b (beamMomentum volume ε b ν) L lam (fun z => κ * y z) fun x => κ * ez x).Continues (beamMomentum volume ε b ν) (Icc 0 T) Φ ρ := by
  have hε1 : ε = energyNR ∨ ε = energyRel := hε.imp_right And.left
  have hε2 : ε = energyNR ∧ Integrable (fun u => u ^ 2) ν ∨ ε = energyRel ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ u ∂ν, |u| ≤ 1 - δ₀ :=
    hε.imp_left fun h => ⟨h, integrable_sq_of_exp_moment hc hexp⟩
  obtain ⟨R, hR⟩ := hy.compact
  obtain ⟨K, -, hK⟩ := OptStart.exists_bound hL hy.smooth_y.continuous hR hy.periodic_y
  have h : OptStart.Pert ε b L R K y := ⟨hε1, hb, hL, hy.smooth_y, hR, hy.periodic_y, hK⟩
  have hgp := beams_prob (n := n) (ν := ν) hb hε
  obtain ⟨α, hα, hg⟩ := exists_exp_moment (n + 1) (ν := ν) hb hε hc hexp
  have hzz := no_current_z (n := n) hb hε2 hν0
  set g := beamMomentum (volume : Measure (Mom (n + 1))) ε b ν with hgdef
  obtain ⟨KG, β, D, hKG, hβ0, hβ1, hD, hdat⟩ := exists_dat h (half_pos hα)
  set G : ℝ → ℝ := fun P => KG * Real.exp (α / 2 * |P|) with hGdef
  have hG0 : ∀ P, 0 ≤ G P := fun P => by simp only [hGdef]; positivity
  set θ : ℝ := α / 12 with hθdef
  have hθ : 0 < θ := by positivity
  have hint : Integrable (wt (n := n) β θ G) (g.prod volume) := integrable_wt hg hβ0
  obtain ⟨vp, hv, hd, hvs, hvt, hvc⟩ := velocity_facts (n := n) hε1
  obtain ⟨Bz, hBz, hz⟩ := ini_smooth hL hy.smooth_ez hy.periodic_ez
  -- the majorant of the density
  let H : ℝ × Mom (n + 1) → ℝ := fun q => G q.1 * Real.exp (-β * ‖q.2‖)
  have hH0 : ∀ q, 0 ≤ H q := fun q => mul_nonneg (hG0 _) (Real.exp_pos _).le
  have hH : Integrable H (g.prod volume) := by
    refine hint.mono' (by simp only [H, hGdef]; fun_prop) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hH0 q)]
    have h1 : 1 ≤ Real.exp (θ * (2 + |q.1|)) ^ 6 := one_le_pow₀ (Real.one_le_exp (by positivity))
    have h2 := hG0 q.1
    calc G q.1 * Real.exp (-β * ‖q.2‖) = G q.1 * 1 * (1 * Real.exp (-β * ‖q.2‖)) := by ring
      _ ≤ G q.1 * Real.exp (θ * (2 + |q.1|)) ^ 6 * ((1 + ‖q.2‖) * Real.exp (-β * ‖q.2‖)) := by
          gcongr
          linarith [norm_nonneg q.2]
  set IH := ∫ q, H q ∂g.prod volume with hIH
  have hIH0 : 0 ≤ IH := integral_nonneg hH0
  -- the constants
  have hc₀ : 0 ≤ 1 / lam ^ 2 := by positivity
  set M : ℝ := 1 / lam ^ 2 * (D * IH) with hM
  have hM0 : 0 ≤ M := by positivity
  set Cη : ℝ := D + Bz + M * (L + 1) with hCη
  have hML : 0 ≤ M * (L + 1) := by positivity
  have hCη0 : 0 ≤ Cη := by positivity
  set K₀ : ℝ := Bz + M with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨h30, h40⟩ := c3_c4_nonneg (n := n) (β := β) hT.le hθ hG0 g hc₀
  set C₃ := c3 4 T θ β G g n (1 / lam ^ 2) with hC₃
  set C₄ := c4 4 T θ β G g n (1 / lam ^ 2) with hC₄
  set μ : ℝ := max 1 (max (2 * C₃) (2 * C₄)) with hμ
  set κm : ℝ := min 1 (θ / (16 * T)) with hκm
  have hκm0 : 0 < κm := lt_min one_pos (by positivity)
  set κ₁ : ℝ := Real.exp (-(μ * T)) * κm with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκ₁μ : κ₁ * Real.exp (μ * T) = κm := by
    rw [hκ₁, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hden : 0 < 2 * (Cη * (1 + C₃ * T)) + 1 := by positivity
  refine ⟨min 1 (κ₁ / (2 * (Cη * (1 + C₃ * T)) + 1)), lt_min one_pos (by positivity), fun κ hκ => ?_⟩
  have hκ1 : |κ| ≤ 1 := hκ.trans (min_le_left _ _)
  have hκ2 : |κ| * (2 * (Cη * (1 + C₃ * T)) + 1) ≤ κ₁ := (le_div_iff₀ hden).1 (hκ.trans (min_le_right _ _))
  have hκ0 := abs_nonneg κ
  have hs := startOf_admissible hb hL hlam hε2 hν0 (isPerturbation_scale hy κ)
  obtain ⟨d1, d2, d3⟩ := hdat κ hκ1
  -- the uniform state
  have hg0 : ∀ P (z : PS n), perturbedDensity ε b L (fun z => (0 : ℝ) * y z) (P, z) = gibbsAt volume ε b P z.2 := fun P z => by
    have h1 := (hdat 0 (by simp)).2.1 P z
    simpa [sub_eq_zero] using h1
  have hd0 : Dat β G fun P (z : PS n) => gibbsAt volume ε b P z.2 := by
    have h1 := (hdat 0 (by simp)).1
    have h2 : (fun P (z : PS n) => perturbedDensity ε b L (fun z => (0 : ℝ) * y z) (P, z)) = fun P (z : PS n) => gibbsAt volume ε b P z.2 := by
      funext P z
      exact hg0 P z
    rwa [h2] at h1
  have hgc : Continuous fun q : ℝ × Mom (n + 1) => gibbsAt volume ε b q.1 q.2 :=
    hd0.cont.comp (by fun_prop : Continuous fun q : ℝ × Mom (n + 1) => ((q.1, (0, q.2)) : ℝ × PS n))
  have hcfg : Cfg 4 T θ (κ₁ * Real.exp (μ * T)) β G (velW ε 0) (velZ ε) g := by
    refine ⟨hv, ⟨hT.le, hθ, by positivity, ?_, ?_⟩, hβ0.le, hβ1, hint⟩
    · rw [hκ₁μ]; exact min_le_left _ _
    · rw [hκ₁μ]
      calc 4 * 4 * T * κm ≤ 4 * 4 * T * (θ / (16 * T)) := by gcongr; exact min_le_right _ _
        _ = θ := by field_simp; ring
  have htun : Tun 4 T θ β G g n (1 / lam ^ 2) κ₁ μ (2 * (K₀ + C₄ * T)) (|κ| * Cη) K₀ :=
    { c0 := hc₀
      κ0 := hκ₁0.le
      μ1 := le_max_left _ _
      μ3 := (le_max_left _ _).trans (le_max_right _ _)
      μ4 := (le_max_right _ _).trans (le_max_right _ _)
      c3_nonneg := h30
      c4_nonneg := h40
      η0 := by positivity
      K0 := hK₀0
      small := by
        refine le_trans ?_ hκ2
        have h1 : 2 * (|κ| * Cη + C₃ * (|κ| * Cη) * T) = |κ| * (2 * (Cη * (1 + C₃ * T))) := by ring
        rw [← hC₃, h1]
        exact mul_le_mul_of_nonneg_left (by linarith) hκ0
      K2 := le_rfl }
  have hDη : |κ| * D ≤ |κ| * Cη := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have hnear : Near (|κ| * Cη) β G (velW ε 0) (velZ ε) g
      (fun P (z : PS n) => (startOf ε b g L lam (fun z => κ * y z) fun x => κ * ez x).ρ₀ (P, z)) fun P w => gibbsAt volume ε b P w :=
    { dat := d1
      dat0 := hd0
      near := fun P z => (d2 P z).trans (mul_le_mul_of_nonneg_right hDη (hH0 (P, z.2)))
      shift := fun k P z => (d3 k P z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDη (abs_nonneg k)) (hH0 (P, z.2)))
      zero_v := no_current_x hε1 hgc
      zero_vz := hzz }
  have hiz : Ini (|κ| * Cη) K₀ (startOf ε b g L lam (fun z => κ * y z) fun x => κ * ez x).ez :=
    (hz κ hκ1).mono (mul_le_mul_of_nonneg_left (by linarith) hκ0) (by linarith)
  have hix : Ini (|κ| * Cη) K₀ (startOf ε b g L lam (fun z => κ * y z) fun x => κ * ez x).ex := by
    have h1 := ini_ex (lam := lam) (g := g) (ez := fun x => κ * ez x) h hH d2 d3 hs.periodic_ex
    have h2 : 1 / lam ^ 2 * (|κ| * D * IH) = |κ| * M := by rw [hM]; ring
    rw [← hIH, h2] at h1
    refine h1.mono ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hκ0
    · exact (mul_le_of_le_one_left hM0 hκ1).trans (by linarith)
  exact exists_solution hs hT hL hlam hβ0 hcfg htun hd hvs hvt hvc hnear hiz hix

end WeibelThreshold
