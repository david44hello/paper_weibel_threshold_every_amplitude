# Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/KKVMQ.CRSNT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563816  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25525233

## Abstract

Collisionless plasmas with counter-streaming beams or an anisotropic velocity distribution generate magnetic fields through the Weibel and current-filamentation instabilities, a leading explanation for the fields of astrophysical shocks and laser-produced plasmas. Linear theory gives the threshold, but it cannot say whether large disturbances can do what small ones cannot. We answer this for the nonlinear Vlasov–Maxwell equations with fixed ions and fields that do not vary along the beams. For drifting thermal electron beams without net current that share one temperature T in the frame of the box, the linear threshold is exact at every amplitude: in one dimension for all such beams, nonrelativistic or relativistic, and in two dimensions for all except very fast unsymmetric relativistic beams, which we leave open. In one dimension, if (kc/ω_p)² exceeds m⟨V²⟩/T for the longest wavelength in the box, with ⟨V²⟩ the mean square drift in the distribution of the conserved canonical momentum, then the field energy is at most an explicit multiple of the free energy of the initial disturbance, for as long as the solution exists; for longer waves the linearized equations have growing modes. For drift distributions with a finite exponential moment this multiple cannot be lowered, even for plasmas that start without a magnetic field. In two dimensions a bound that also contains the initial entropy at each canonical momentum has the same threshold, in every rectangular box in the plane across the beams. For unsymmetric relativistic beams its proof is computer-assisted and covers drift speeds up to 0.9 c. For nonrelativistic beams that are colder along the drift than across it, the linear threshold in one dimension remains exact if every beam is fast enough, or if the mean square canonical momentum along the drift is at least (3/2) mT, with T the temperature across it. The number 3/2 is optimal, and below it the threshold can fail: two unequal cold beams can be linearly stable at every wavelength and still have magnetized states whose magnetic energy stays above a positive level for as long as the solution exists. The mechanism is that canonical momentum is conserved along every orbit, so drift energy can be released only by concentrating particles of equal canonical momentum, and that must heat them. The proofs use the Lebedev–Milin inequality, a new entropy inequality on the torus and a new variance inequality on the circle. Simulations with independent codes agree with the bounds; in one of them, specially prepared starts come within 0.03 % of the optimal bound.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000073&version=1). All 49 checked statements (Theorems 2, 4, 6, 7, 10, 14, 15, 19, 22 and 24, Proposition 3 with its form for a rectangle, Proposition 18(a), the first statement and the numerical example of Proposition 17, the conservation of energy and of the entropy at each canonical momentum, and the two facts that the uniform beams satisfy the definition of a solution) are proved unconditionally using only Lean's three standard axioms. The variance inequality on the circle (Lemma 16) is proved in Lean for continuously differentiable functions, as a step in the proof of Theorem 15. The simulations are not formalized in Lean.

## Contents

- `paper/weibel_threshold_every_amplitude_v2.pdf`: the paper (v2, 38 pages).
- `paper/weibel_threshold_every_amplitude_v2.tex`: its LaTeX source.
- `paper/figures/bound_use.pdf, paper/figures/beams_landscape.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 11:54:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981173** (`2026-12-22 12:41:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weibel_threshold_every_amplitude/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:45:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
