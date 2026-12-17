# Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores

**Target Venue:** *Vietnam Journal of Computer Science* (VJCS, World Scientific)  
**Authors:** Duc-Hieu Nguyen*, Ba-Sang Nguyen, Quoc-Trung Bui, Van-Thanh Do, Anh-Vu Nguyen, and Nhu-Dat Do  
**Affiliation:** Academy of Cryptography Techniques, Hanoi, Vietnam (`*`Corresponding author: `ndhieu@actvn.edu.vn`)

---

## 1. Repository Structure

| Path | Description |
|---|---|
| `submission_package/` | **Official VJCS submission package (24 files):** 34-page main manuscript (`.pdf` & `.docx`), 23-page Electronic Supplementary Material (`ESM`, Sections S1–S5), standalone Overleaf LaTeX archive (`.zip`), Cover Letter, 16 high-resolution figures, submission guide, and `SHA256SUMS.txt`. |
| `lean4/` | **Lean 4.36.0 mechanization (`Init` only, 0 `sorry`):** 19 proof modules in `CertHier/` covering all 24 formal results of the paper (875 kernel-audited theorems/lemmas using only `{propext, Quot.sound, Classical.choice}`), plus the executable conformance checker `U5Check/` and `LEAN_CATALOG_EN.md`. |
| `verifiers/` | **Cert-Hier Wire Format specifications & cross-language verifiers:** `WIRE_SPEC.md`, production `v22/` verifiers in **Java** (`StandaloneVerifier.java`), **Rust** (`verifier.rs`), and **Python** (`u3_ref_v22.py`) implementing leaf-position binding (`R_POSITION = 30`) and distinct-key witness quorum (`R_QUORUM = 31`), alongside `v21/`. |
| `experiments/` | **Experimental & compiler codebase (`U1`–`U7`) and locked JSON result summaries:**<br>• `u1_theory_and_compiler/`: 10 XACML 3.0 combining-algorithm algebra, hierarchical cut-certificate compiler, WSO2 Balana & OW2 AuthzForce differential profiles, and coNP / NP+APX / $\Sigma_2^P$ gadgets.<br>• `u2_iam_cedar_bitemporal/`: AWS IAM (1,729 identities), Cedar corpus, and UCI / IAMTrail bitemporal stores.<br>• `u3_systems_crypto_pir/`: RFC 9162 Merkle transparency proofs, reader–writer concurrency (`E6`), TLS framing, and SimplePIR.<br>• `u4_azure_wan/`: Wide-area `HYB` round-trip evaluation.<br>• `u5_lean_conformance/` & `u7_verification_and_audit/`: Four-way Lean/Python/Java/Rust parity (2,422 certificates, 0 disagreements) and 13,312-bundle `WIRE v2.2` mutation suite. |
| `manuscript_builder/` | Automated LaTeX, ESM, Word (`.docx`), and matplotlib figure generation scripts driven directly from the JSON result layer (zero hand-typed numbers). |

---

## 2. Quick Verification Guide

### 2.1 Verify Submission Package Checksums (PowerShell)
```powershell
cd submission_package
Get-Content SHA256SUMS.txt | ForEach-Object {
    $exp, $rel = $_ -split '  ', 2
    $got = (Get-FileHash $rel -Algorithm SHA256).Hash.ToLower()
    if ($got -ne $exp) { Write-Error "MISMATCH: $rel" }
}
Write-Host "ALL 23 FILES MATCH SHA256SUMS.txt"
```

### 2.2 Build Lean 4 Proofs from Scratch
Requires Lean `4.36.0` (`leanprover/lean4:v4.36.0` as pinned in `lean4/lean-toolchain`; uses standard `Init` only, no external mathlib download needed):
```bash
cd lean4
lake build
```

### 2.3 Compile Overleaf LaTeX Package
Upload `submission_package/VJCS_Overleaf_Submission.zip` directly to Overleaf (compiler: `pdfLaTeX` or `XeLaTeX`) to reproduce the exact 34-page `ws-vjcs` manuscript.

---

## 3. Ghi chú nhanh cho các thành viên trong nhóm (Tiếng Việt)

- **Đọc bản thảo chính thức:** Mở `submission_package/VJCS_Paper1_Q1_Manuscript.pdf` (34 trang) và phụ lục trực tuyến `submission_package/VJCS_Electronic_Supplementary_Material.pdf` (23 trang).
- **Hướng dẫn nộp trên cổng Editorial Manager & bảng xác nhận ORCID/email của 6 tác giả:** Xem chi tiết tại `submission_package/EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md`.
- **Lưu ý bảo mật:** Giữ repository ở chế độ **Private** trong suốt thời gian chờ phản biện. Sau khi bài báo được chấp nhận đăng (*Accepted*), nhóm có thể chuyển sang *Public* và phát hành DOI trên Zenodo cho bản *Camera-ready*.
