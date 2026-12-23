# What to read

A guide to the Lean 4 proofs for *Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams*. Lean and Mathlib `v4.35.0`.

## 1. Start here

1. [RegistryChallenge.lean](RegistryChallenge.lean) has every definition and every compared theorem, without proofs. It imports only Mathlib. Reading this one file is enough to judge what is proved.
2. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the Lean name, a short description and all conditions for each claim of the paper that is proved here. The numbers `b` and `λ` and the lengths of the box are positive. The table does not repeat this.
3. [WeibelThreshold/Paper.lean](WeibelThreshold/Paper.lean) has the same theorems with proofs. Each proof is one line that names the theorem in the library.

The first file is long, because the Vlasov–Maxwell equations, the linearized equations and the starts of Theorem 4 are written out in full.

## 2. The definitions that carry the meaning

- **Classical solutions.** `IsSolution1` and `IsSolution2` are the Vlasov–Maxwell equations with fixed ions, in one and in two space dimensions, for fields that do not vary along `z`. The unknown density is `ρ t (P, x, w)`: at time `t`, for the canonical momentum `P` along `z`, at the position `x`, with the other momenta `w`. The measure `g` is the distribution of `P`. It may consist of point masses, so cold beams are included. In one dimension `w` has `n + 1` components for any `n`, which covers the one or two components of the paper. In two dimensions `w` has two.
- **What a solution has to satisfy.** Fields and a potential that are periodic in the box, and for almost every `P` a density that is periodic too. The magnetic components that come from the potential `A` therefore have mean zero. The other ones, `Bt` in one dimension and `Bz` in two, may have a nonzero mean, which Faraday's law keeps constant. Continuously differentiable fields, a continuously differentiable density for almost every `P`, nonnegative densities of total mass one, convergent charge and current at every point, all four Maxwell equations and the Vlasov equation, and finite energy and entropy at time zero. No decay of derivatives is assumed. The time interval `I` is any interval of positive length that contains zero.
- **These conditions can be met.** `solution_1_exists` and `solution_2_exists` show that uniform beams with mean drift zero and without fields are a solution for all times, if `⟨u²⟩` is finite (nonrelativistic) or `|u| ≤ 1 - δ₀` for some `δ₀ > 0` (relativistic). `bound_optimal_exists` gives solutions whose fields change with time.
- **Beams.** `beamMomentum` is the distribution of `P` for drifting thermal beams with drift velocities distributed by `ν`. All bounds and thresholds for beams assume mean drift zero, that is, no net current of the uniform beams. In Theorem 14 mean drift zero follows from the symmetry of the drifts. A disturbed solution may have a current. `twoColdBeams` is the distribution of `P` for two cold beams, and all theorems use it with positive speeds. `partitionFn` is `Z(p)`, and `energyNR` and `energyRel` are the two kinetic energies.
- **Budget.** `budget` and `boxBudget` are the free energy `B` of the initial state, measured from the uniform reference state with the same `g`.
- **Entropy at one canonical momentum.** `coldness` is `h_P`. Its argument `U` stands for the mean energy of the reference state, and the relativistic theorems use it with `refEnergyRel`. `coldnessNR` is its nonrelativistic form. `kappaNR` and `coldPenalty` are the functions `κ` and `κ₁` of Theorems 10 and 14, and `kappaStar` is the constant `κ_*` of Theorem 19.
- **Modes.** `IsMode` is a solution proportional to `exp(σ t + i k x)` of the equations linearized about the uniform state. `HasMode` says that a nonzero one exists. `IsMode2` and `HasMode2` are the same in two dimensions, with a wave vector.
- **Starts of Theorem 4.** `startOf` is the explicit start with the density `ρ⁰ e^y / mass`, no magnetic field, a given field `E_z`, and `E_x` from Gauss's law. `IsPerturbation` lists what is asked of `y`: smooth, compactly supported in the momenta, periodic and symmetric. `Start1.Continues` says that fields and densities start there, keep the symmetries and have no transverse fields. That they solve the equations is the separate condition `IsSolution1`.

Integrals and suprema in Lean have a value even when they do not converge. Where this could matter, the theorem either assumes that the quantity is finite, as the paper does, or the library proves it. For example, `energy_law_1` proves that the kinetic energy is finite at all times, and `integrable_exp_neg_coldness` that the mean of `exp(-h_P)` in the numerator of Theorem 10 is finite. That the mean of `κ(h_P)` is finite is a condition of the theorem.

## 3. How the proofs go

| Step | Files | Content |
| --- | --- | --- |
| Conservation laws | `Transport`, `Particles1`, `Particles2`, `FieldEnergy1`, `FieldEnergy2`, `Assembly`, `Conservation` | Energy and entropy are constant for every classical solution. A cutoff in the momenta is removed with bounds that follow from the equations, so no decay condition is needed |
| Free energy | `FreeEnergy`, `Bridge`, `ColdBeams` | The inequality `EM(t) ≤ B + G[A(t)]` of Proposition 1, without the relative entropy term |
| One dimension | `LebedevMilin`, `CircleBound`, `Beams`, `Main`, `Seeds` | The Lebedev–Milin inequality from power series, then Theorem 2 |
| Linear theory | `Modes`, `Linear`, `Modes2` | Proposition 3, in the nonrelativistic case for every distribution of the canonical momentum with mean zero and finite second moment. In a rectangle a rotation of `w` turns every plane wave into the one-dimensional case |
| Optimality | `OptimalLinear*`, `OptimalStart`, `OptimalNonlinear*`, `OptimalExist*`, `Optimal` | Theorem 4. See section 4 |
| Every wavelength | `EveryWavelength`, `Trial*`, `Elementary` | Theorem 6, with the Kearns–Saul inequality |
| Torus | `Gibbs`, `Kernel`, `SqFourierBound`, `Torus`, `SharpTorus*` | Theorems 7 and 22 |
| Two dimensions | `Rectangle`, `SquareBox`, `SquareThreshold`, `SquareNonrel`, `TwoDimNonrel`, `Slowdown`, `SquareRel` | Theorems 10 and 14 |
| Unsymmetric beams | `UnsymBessel*`, `UnsymReduce*`, `UnsymHand`, `UnsymBoxes`, `UnsymMain` | Theorem 24. See section 5 |
| Colder beams | `Variance`, `ColdBeams`, `Descent`, `EveryG`, `Pinch*`, `Persist` | Theorems 15 and 19, and the field that persists |

## 4. Theorem 4: a different route from the paper

The paper passes to a weak limit of nonlinear solutions. The Lean proof avoids limits of solutions. It pairs the nonlinear solution with one solution of the linearized equations that runs backwards from the state in which the bound is an equality. For a large enough cutoff in the momenta and a small enough amplitude, the pairing changes in time by less than any given multiple of the amplitude. This gives the lower bound for the field energy at the time `t₁`. The start is then `κ` times a fixed direction with `κ` small, as in the paper.

Existence up to `t₁` is proved by a fixed-point argument for the fields and the orbits of the electrons, for small `κ` and for drifts with a finite exponential moment. Relativistic drifts have to stay below `1 - δ₀` for some `δ₀ > 0`, as in the paper.

## 5. Theorem 24: the finite check

The paper's proof uses interval arithmetic. In Lean the theorem is reduced by hand to an elementary inequality in four real variables, and this one to two simpler inequalities in three free variables. Slow drifts up to `3/10` and strong heating are treated by hand. The remaining region is covered by boxes, and on each box a test in exact rational arithmetic is enough. `UnsymSound.lean` proves that a passed test implies the inequality on the box. The tests in `UnsymStripsA` to `UnsymStripsD` are evaluated by the Lean kernel with `decide +kernel`. No compiled code is trusted.

## 6. Where Lean and the paper differ in form

- The paper asks for solutions "with enough decay in momentum" for the conservation laws. Lean asks for convergent charge and current at every point, and for finite energy and entropy at time zero, and proves the conservation laws from that.
- The Vlasov equation is written at fixed canonical momentum `P`, as in Section 2 of the paper. That `P` is constant along every orbit is built into this form. Lean does not derive it from the equation in the variables `(w, p)`.
- In the nonrelativistic case the linear threshold is stated in Lean for every momentum distribution with mean zero and finite second moment. `beams_mean_square` gives the value for the beams of the paper.
- The paper says in one sentence that the linear threshold in a rectangle is the one-dimensional one. In Lean this is the theorem `linear_threshold_2`.
- Theorem 14 needs only drifts slower than light, without a common distance from the speed of light. The theorems on the linear threshold assume this distance.
- Theorem 19(b) is the value of `κ_*`. Together with part (a) and the linear threshold it says that the threshold is exact.
- The example with the persistent field combines the numerical example of Proposition 17 with Proposition 18(a).

## 7. What is not formalized

- the relative entropy term in Proposition 1, and its equality at time zero,
- Corollary 5 and Proposition 21, on the ceiling at a finite budget,
- the remarks after Theorem 10, among them the optimality of the bound in two dimensions and the bound for long rectangles,
- the second statement of Proposition 17 (electrons at rest between two beams), and Proposition 18(b),
- in Section 6, the barrier inequality (39), the numerical values of the barrier, and the condition for states of small amplitude just above the linear threshold,
- some remarks in the text, among them the optimality of the bound of Theorem 14 and of the coefficient of `D` in Theorem 7, the stronger form of the bound after the proof of Theorem 2, the size of `κ₁(h)` for small `h`, and the values of `κ_*(s)` for `s` below `3/2`,
- the simulations.

The auxiliary results of the paper are proved in the form that the theorems need, not as printed: Lemmas 8 and 9 and Lemma 23 for finite Fourier sums (`SqFourierBound`, `DensitySqBound`, `SharpTorusAux7`), Lemma 16 and Proposition 20 for continuously differentiable functions (`Variance`, `EveryG`).

## 8. Credits and checks

The library builds on Mathlib `v4.35.0`, in particular on its Fourier series on the circle, Parseval's formula, Bochner and interval integrals, Gaussian integrals, and calculus of several variables. The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [AUDIT.md](AUDIT.md) lists them for each theorem. The commands are in [README.md](README.md).

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](../LICENSE).
