# Weibel Instability Threshold Proven Exact at Every Amplitude for Equal-Temperature Plasma Beams

**Author:** Dave Goel
**Version:** v1 (preprint)
**MathPreprints:** https://mathpreprints.org/KKVMQ.CRSNT
**Zenodo DOI (v1):** https://doi.org/10.5281/zenodo.25525234
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25525233
**Timestamp proofs:** https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/main/timestamps

## Abstract

Collisionless plasmas with counter-streaming beams or an anisotropic velocity distribution generate magnetic fields through the Weibel and current-filamentation instabilities, a leading explanation for the fields of astrophysical shocks and laser-produced plasmas. Linear theory gives the threshold, but it cannot say whether large disturbances can do what small ones cannot. We answer this for the nonlinear Vlasov–Maxwell equations with fixed ions and fields that do not vary along the beams. For drifting thermal electron beams without net current that share one temperature $`T`$ in the frame of the box, the linear threshold is exact at every amplitude: in one dimension for all such beams, nonrelativistic or relativistic, and in two dimensions for all except very fast unsymmetric relativistic beams, which we leave open. In one dimension, if $`(kc/\omega_p)^2>m\langle V^2\rangle/T`$ for the longest wavelength in the box, with $`\langle V^2\rangle`$ the mean square drift in the distribution of the conserved canonical momentum, then the field energy is at most an explicit multiple of the free energy of the initial disturbance, for as long as the solution exists; for longer waves the linearized equations have growing modes. For drift distributions with a finite exponential moment this multiple cannot be lowered, even for plasmas that start without a magnetic field. In two dimensions a bound that also contains the initial entropy at each canonical momentum has the same threshold, in every rectangular box in the plane across the beams. For unsymmetric relativistic beams its proof is computer-assisted and covers drift speeds up to $`0.9\,c`$. For nonrelativistic beams that are colder along the drift than across it, the linear threshold in one dimension remains exact if every beam is fast enough, or if the mean square canonical momentum along the drift is at least $`\frac32\,mT`$, with $`T`$ the temperature across it. The number $`\frac32`$ is optimal, and below it the threshold can fail: two unequal cold beams can be linearly stable at every wavelength and still have magnetized states whose field stays above a positive level for as long as the solution exists. The mechanism is that canonical momentum is conserved along every orbit, so drift energy can be released only by concentrating particles of equal canonical momentum, and that must heat them. The proofs use the Lebedev–Milin inequality, a new entropy inequality on the torus and a new variance inequality on the circle. Simulations with independent codes agree with the bounds; in one of them, specially prepared starts come within $`0.03\,\%`$ of the optimal bound.

## Repository Contents

- `paper/weibel_threshold_every_amplitude_v1.pdf`: compiled preprint (38 pages)
- `paper/weibel_threshold_every_amplitude.tex`: LaTeX source (the bibliography is inside the file)
- `paper/figures/`: the two figures of Section 7, as PDF files
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## Build Instructions

```bash
cd paper
pdflatex -interaction=nonstopmode weibel_threshold_every_amplitude.tex
pdflatex -interaction=nonstopmode weibel_threshold_every_amplitude.tex
pdflatex -interaction=nonstopmode weibel_threshold_every_amplitude.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 11:54:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981173** (`2026-12-22 12:41:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Rights

All rights reserved.
