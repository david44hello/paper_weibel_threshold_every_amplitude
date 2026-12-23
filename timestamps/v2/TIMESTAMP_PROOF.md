# Cryptographic Timestamp Proof — paper_weibel_threshold_every_amplitude (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weibel_threshold_every_amplitude (v2)`
- **Proof Package Generated:** `2026-12-23 11:45:48 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dcd5870a98bbd7d5a19b6cd6ff566d03646809b7d2db90147705211068ce01e5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:45:39 UTC** (signed by DigiCert, serial `0x835CE94A4827CC3F74FF1CBABD12E406`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weibel_threshold_every_amplitude_v2.pdf` | 915,304 | `b8a2e8c5213fb60160c8c727a6fa9662b6fa12419360abd80e7af3a3ad1c2f6a` |
| `weibel_threshold_every_amplitude_v2.tex` | 164,675 | `daeea5f153166d4a49b9fb186b57a3f9249cc02f4f17d8573cdd96dc8ed44001` |
| `weibel_threshold_every_amplitude_v2_source.zip` | 102,361 | `e40e6e504094b15db7107377bc23131fd8b7eadab48da9d45b0caae7f684880b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dcd5870a98bbd7d5a19b6cd6ff566d03646809b7d2db90147705211068ce01e5`) at **`2026-12-23 11:45:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weibel_threshold_every_amplitude_v2.pdf.tsr` certifies `weibel_threshold_every_amplitude_v2.pdf` (SHA-256 `b8a2e8c5213fb60160c8c727a6fa9662b6fa12419360abd80e7af3a3ad1c2f6a`) at **`2026-12-23 11:45:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dcd5870a98bbd7d5a19b6cd6ff566d03646809b7d2db90147705211068ce01e5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weibel_threshold_every_amplitude_v2.pdf.ots` certifies `weibel_threshold_every_amplitude_v2.pdf` (SHA-256 `b8a2e8c5213fb60160c8c727a6fa9662b6fa12419360abd80e7af3a3ad1c2f6a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563816
- **GitHub:** https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563816`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_weibel_threshold_every_amplitude/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_weibel_threshold_every_amplitude`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weibel_threshold_every_amplitude_v2.pdf` and `weibel_threshold_every_amplitude_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
