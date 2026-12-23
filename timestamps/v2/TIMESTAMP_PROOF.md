# Cryptographic Timestamp Proof — paper_isolated-points-curves-uniform-effective (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_isolated-points-curves-uniform-effective (v2)`
- **Proof Package Generated:** `2026-12-23 22:45:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `776fe584ad23012a7e5065042f77261bca04bb2071281c83cf35fd2cd76cac49`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:45:12 UTC** (signed by DigiCert, serial `0x90E91F74A7C0C0DB9F043EB5AC40170F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf` | 1,198,744 | `815bfeb1c2de801b1a9f2f32af89400257f8d3c7e847bde64ff5c814d8130350` |
| `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2_source.zip` | 870,912 | `de84d11462bfb2e73057a5affea8ee6b6c89695e4a0dc78421e0eac266f2cda5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `776fe584ad23012a7e5065042f77261bca04bb2071281c83cf35fd2cd76cac49`) at **`2026-12-23 22:45:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf.tsr` certifies `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf` (SHA-256 `815bfeb1c2de801b1a9f2f32af89400257f8d3c7e847bde64ff5c814d8130350`) at **`2026-12-23 22:45:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `776fe584ad23012a7e5065042f77261bca04bb2071281c83cf35fd2cd76cac49`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf.ots` certifies `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf` (SHA-256 `815bfeb1c2de801b1a9f2f32af89400257f8d3c7e847bde64ff5c814d8130350`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25583047
- **GitHub:** https://github.com/david44hello/paper_isolated-points-curves-uniform-effective/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25583047`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_isolated-points-curves-uniform-effective/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_isolated-points-curves-uniform-effective`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_isolated-points-curves-uniform-effective (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf` and `Goel_Isolated_Points_On_Curves_Uniform_Effective_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
