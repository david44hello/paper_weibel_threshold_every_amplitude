<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000073](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000073&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weibel_threshold_every_amplitude/
<!-- LIVE-LINKS-END -->

# Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weibel_threshold_every_amplitude).

This folder contains Lean 4 proofs of the main theorems of the paper: Theorems 2, 4, 6, 7, 10, 14, 15, 19, 22 and 24. It also covers the linear threshold (Proposition 3, and its form for a rectangle), states of two beams with a negative budget, and the example of a linearly stable plasma of two cold beams with an explicit initial state, for which the spatial mean of the magnetic energy stays above a positive level in every classical solution with these initial fields, for as long as it exists (from Propositions 17 and 18). The bounds are statements about classical solutions of the Vlasov–Maxwell equations, which are written out in the Lean files. Theorems 6(b) and 19(c) and the first statement of Proposition 17 are about initial states, Theorems 7 and 22 are about probability densities on the torus, and Proposition 3 is about modes of the linearized equations. Conservation of energy, and of entropy at almost every canonical momentum, is proved from the equations.

## What is assumed

Nothing outside Mathlib. No theorem takes a result of the literature as an input. The Lebedev–Milin inequality, the entropy inequalities on the torus and the elementary inequality behind Theorem 24 are proved here. Every hypothesis is a condition on the plasma, on the start or on the solution. The guide lists the few places where these conditions differ in form from the paper. The proofs use only Lean's three standard axioms.

The bounds hold for as long as a classical solution exists. Existence of solutions for general starts is not claimed. For drift distributions with a finite exponential moment, Theorem 4 includes a proof that solutions from its own starts exist up to the time it needs.

Not formalized are:

- the relative entropy term in Proposition 1, and its equality at time zero,
- Corollary 5 and Proposition 21, on the ceiling at a finite budget,
- the remarks after Theorem 10, among them the optimality of the bound in two dimensions and the bound for long rectangles,
- the second statement of Proposition 17 (electrons at rest between two beams), and Proposition 18(b),
- in Section 6, the barrier inequality (39), the numerical values of the barrier, and the condition for states of small amplitude just above the linear threshold,
- some remarks in the text, among them the optimality of the bound of Theorem 14 and of the coefficient of `D` in Theorem 7, the stronger form of the bound after the proof of Theorem 2, the size of `κ₁(h)` for small `h`, and the values of `κ_*(s)` for `s` below `3/2`,
- the simulations.

[WHAT_TO_READ.md](WHAT_TO_READ.md) is the guide to the definitions and proofs. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the Lean theorem, with all its conditions, for each claim of the paper that is proved here.

## How to verify

Install [elan](https://github.com/leanprover/elan), the Lean version manager, and Python 3. Then run in this folder:

```bash
./scripts/check.sh
```

The script downloads the compiled Mathlib, builds all files, and asks Lean for the axioms behind every listed theorem. It ends with

```text
PASS Build, source scan and axiom check of all listed theorems.
```

[RegistryChallenge.lean](RegistryChallenge.lean) contains all definitions and the statements of the theorems without proofs, and imports only Mathlib. To check that the proved theorems are exactly these statements, run

```bash
lake comparator --config comparator.json
```

It ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](../LICENSE).
