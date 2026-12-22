# Cryptographic Timestamp Proof — paper_weibel_threshold_every_amplitude (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weibel_threshold_every_amplitude (v1)`
- **Proof Package Generated:** `2026-12-22 11:55:00 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cc9cdbdf6a46def2c09cb8c676cc1d03536fbb854ead3af7e97009c0e9981320`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 11:54:54 UTC** (signed by DigiCert, serial `0x0708DCAB40C3D42B9DAEAB643257A0A3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 11:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weibel_threshold_every_amplitude_v1.pdf` | 879,747 | `d4ed8e153a87e0ba9fdba85d7a89bbfce24658320acf5f1c821c2f1419b31fba` |
| `weibel_threshold_every_amplitude.tex` | 163,317 | `e486999f7dc2968a6ea448a73a6fff24b871cdf509d9be57c828f5cedab54f8e` |
| `weibel_threshold_every_amplitude_v1_source.zip` | 101,961 | `47ca72882748a1ca483fd2d7a3049e2329cbac611a6bdccf0827b486dc3292b4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cc9cdbdf6a46def2c09cb8c676cc1d03536fbb854ead3af7e97009c0e9981320`) at **`2026-12-22 11:54:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weibel_threshold_every_amplitude_v1.pdf.tsr` certifies `weibel_threshold_every_amplitude_v1.pdf` (SHA-256 `d4ed8e153a87e0ba9fdba85d7a89bbfce24658320acf5f1c821c2f1419b31fba`) at **`2026-12-22 11:54:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cc9cdbdf6a46def2c09cb8c676cc1d03536fbb854ead3af7e97009c0e9981320`) — **Pending Bitcoin confirmation — submitted 2026-12-22 11:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weibel_threshold_every_amplitude_v1.pdf.ots` certifies `weibel_threshold_every_amplitude_v1.pdf` (SHA-256 `d4ed8e153a87e0ba9fdba85d7a89bbfce24658320acf5f1c821c2f1419b31fba`) — **Pending Bitcoin confirmation — submitted 2026-12-22 11:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25525234
- **GitHub:** https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25525234`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_weibel_threshold_every_amplitude`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_weibel_threshold_every_amplitude (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weibel_threshold_every_amplitude_v1.pdf` and `weibel_threshold_every_amplitude_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
