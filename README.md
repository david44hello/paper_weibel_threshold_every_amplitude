# Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/KKVMQ.CRSNT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25589544  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25525233

## Abstract

Counter-streaming electron beams generate magnetic fields through the Weibel instability. Linear theory gives a critical wavelength, and only longer waves grow. Can a strong disturbance make shorter waves grow? We prove that for thermal beams of one temperature, the same along and across them, the linear threshold is exact at every amplitude: if every wave that fits in the periodic box is shorter than the critical length, the field energy stays below a fixed multiple of the initial free energy, which measures the disturbance, for as long as the solution exists. We assume collisionless electrons, fixed ions, no net current, no variation along the beams, a common temperature parameter in the frame of the box, and initial canonical momenta distributed as in the uniform beams. The result holds in one dimension and, with a modified bound, in two, where the proof uses a new entropy inequality on the torus and is partly computer-assisted; some cases with very fast unsymmetric relativistic beams remain open there. Beams colder along the drift can be linearly stable at every wavelength in this geometry and still have states that stay magnetized.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/main/lean . All 49 checked statements (Theorems 2, 4, 6, 7, 10, 14, 15, 19 and 22, Proposition 3 with its form for a rectangle, Proposition 18(a), the first statement and the numerical example of Proposition 17, the conservation of energy and of the entropy at each canonical momentum, and the two facts that the uniform beams satisfy the definition of a solution) are proved unconditionally using only Lean's three standard axioms, and checked with lake comparator using nanoda 0.4.32. Lemmas 8, 9, 16 and 23 and Proposition 20 are proved in the form that the theorems need, Lemma 16 (the variance inequality on the circle) and Proposition 20 for continuously differentiable functions. Not formalized: in Proposition 1 the relative entropy term and the equality at time zero, Corollary 5, the remarks after Theorem 10, the second statement of Proposition 17 (electrons at rest between two beams), Propositions 18(b) and 21, in Section 6 the inequality for the barrier, its numerical values and the condition for states of small amplitude, some further remarks in the text, and the simulations. The files in lean/ use the numbers and names of version 2 of the paper: Theorem 24 there is Theorem 14(b) here, and the budget B there is the free energy F here.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000073&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weibel_threshold_every_amplitude/

## Contents

- `paper/weibel_threshold_every_amplitude_v3.pdf`: the paper (v3, 46 pages).
- `paper/weibel_threshold_every_amplitude_v3.tex`: its LaTeX source.
- `paper/figures/threshold_map.pdf, paper/figures/colder_beams_map.pdf, paper/figures/beams_landscape.pdf, paper/figures/bound_use.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `programs/`: the two programs that prove two steps of the paper with interval arithmetic (Appendices C and D.7), with their output.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files, the folder `programs/` and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 11:54:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981173** (`2026-12-22 12:41:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:45:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:48:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
