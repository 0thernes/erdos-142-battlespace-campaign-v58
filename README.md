# Erdős 142 Battlespace Campaign v58 — Zero-Mathlib Lean 4.36.0 Formalization

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(Zero%20Mathlib)-2ea44f.svg)](https://lean-lang.org/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Version](https://img.shields.io/badge/version-1.0.0-informational.svg)](VERSION)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
**Toolchain:** `leanprover/lean4:v4.36.0` — **zero external dependencies, zero Mathlib, `autoImplicit = false`, `warningAsError = true`**

---

## Executive Summary

This repository contains the complete, self-contained, zero-Mathlib **Lean 4.36.0** formalization, independent exact-arithmetic verification suite, and research monograph for **Campaign v58** of the Erdős Problem #142 additive-combinatorics program:

- **13,049 lines of Lean 4.36.0** across 6 core modules (`CampaignV58/*.lean`) + root aggregator (`CampaignV58.lean`) + strict axiom audit (`VerifyAxioms.lean`).
- **385 public machine-checked theorems** (`68` headline theorems audited explicitly in `VerifyAxioms.lean`).
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `unsafe`/`implemented_by`.**
- Every single theorem depends strictly on Lean's standard logical kernel axioms subset of `{propext, Classical.choice, Quot.sound}` and passes independent kernel replay via `lake env leanchecker --fresh CampaignV58`.

> **Honest Mathematical Scope (Non-Negotiable):**  
> This repository does **not** solve Erdős Problem #142 (\$10,000), nor does it beat the asymptotic integer upper bounds of Kelley–Meka (2023) / Bloom–Sisask (2023) for $r_3(N)$, Green–Tao (2017) for $r_4(N)$, or Leng–Sah–Sawhney (2024) for $r_k(N)$ ($k \ge 5$), nor does it break Rankin's asymptotic $1/\lceil \log_2 k \rceil$ exponent barrier. Those asymptotic problems remain **OPEN WORLDWIDE**. See [`CLAIMS.md`](CLAIMS.md) and [`LIMITATIONS.md`](LIMITATIONS.md) for exact theorem-by-theorem boundaries.

---

## Companion Tao `optimizationproblems` `#1*` Computational Records (OP-02)

Campaign v58 pairs this formal core with three independently verified, zero-Mathlib Lean 4.36.0 computational lower-bound records on Terence Tao's public `optimizationproblems` leaderboard (`*` denotes unrefereed candidate entries per Tao's convention):

| Table | Problem | Record Value | Repository & Release | Upstream Methods Credited |
| :--- | :--- | :--- | :--- | :--- |
| **`4a`** | Ternary Cap Set ($\mathbb{F}_3^n$) | **$z > 2.230432347$** (`+2.20 × 10⁻⁸` over `[Tir2026-4a-v2]`) | [`erdos142-capset-4a-lu-v2-record`](https://github.com/0thernes/erdos142-capset-4a-lu-v2-record) (`v2.0.0`) | Lu (2024), Tiruviluamala (2026) |
| **`4b`** | Furstenberg–Sárközy ($r_{\mathrm{sq}}$) | **$\alpha \ge 0.7580765968129$** (`+8.58 × 10⁻⁹` over `[Tir2026-4b-v2]`) | [`erdos142-sarkozy-4b-record`](https://github.com/0thernes/erdos142-sarkozy-4b-record) (`v2.0.0`) | Ruzsa (1984), Lewko (2015), Tiruviluamala (2026) |
| **`4c`** | Behrend 3-AP-Free Integer Constant ($C_{4c}$, lower is better) | **$c < 2.505331884734$** (`[Don2026-4c4]`; superseded by `v60`/`v61`/`v63`) | [`erdos142-table4c-f5-4ap-record`](https://github.com/0thernes/erdos142-table4c-f5-4ap-record) | Behrend (1946), Elkin (2011), Green–Wolf (2010), Lewis (2026) |

---

## Module Architecture

| Module | File | Lines | Public Theorems | Core Verified Results |
| :--- | :--- | ---: | ---: | :--- |
| **1. Additive Core** | [`CampaignV58/AdditiveCore.lean`](CampaignV58/AdditiveCore.lean) | 1,882 | 76 | Ruzsa Triangle Inequality, Ruzsa Covering Lemma, Petridis Minimizer & Subset Theorem, Plünnecke–Ruzsa (iterated & mixed), Unconditional Balog–Szemerédi–Gowers (BSG) |
| **2. Gowers Complete** | [`CampaignV58/GowersComplete.lean`](CampaignV58/GowersComplete.lean) | 2,313 | 98 | All-$s$ Gowers–Cauchy–Schwarz, All-$k$ Generalized von Neumann, All-$s$ Degree-$(s-1)$ Polynomial-Phase Invariance, $\mathbb{F}_2^n$ Walsh Orthogonality/Parseval & Unconditional $U^2$ Inverse Theorem |
| **3. M01 Roth & Barriers** | [`CampaignV58/M01RothAndBarriers.lean`](CampaignV58/M01RothAndBarriers.lean) | 2,171 | 104 | Exact Eisenstein $\mathbb{Z}[\omega]$ Fourier Analysis on $\mathbb{F}_3^n$, Unconditional $\mathbb{F}_3^n$ $U^2$ Inverse Theorem, Unconditional Meshulam–Roth $r_3(\mathbb{F}_3^n) \le 2 \cdot 3^n / n$, Lewis Scalar Cost Identity & Exact $83/308 < 27/100$ Obstruction |
| **4. M03 & M04 Deep** | [`CampaignV58/M03M04Deep.lean`](CampaignV58/M03M04Deep.lean) | 2,378 | 43 | $k=4$ GvN, Rank-Regularized Quadratic Gauss Sum Decay $\|S(M)\|^2 = 3^n |\ker(M)|$, Pure-Kernel Exact $r_4^{\mathrm{proper}}((\mathbb{Z}/6\mathbb{Z})^2) = 17$, Composite-Torsion Coset Density Cap, All-$d$/All-$p$ Diagonal Tensor $\operatorname{arank} < \operatorname{prank}$, $s$-Step Nil-Bohr Safe-Interior Finite-Difference Vanishing |
| **5. B06 Rankin All-$k$** | [`CampaignV58/B06RankinAllK.lean`](CampaignV58/B06RankinAllK.lean) | 1,103 | 29 | Discrete Leibniz Rule, Exact Newton Interpolation, Sum-of-Squares Degree Doubling, Carry-Free Base-$B$ Lifting, Unconditional All-Level $m \ge 1$ Rankin Nested-Sphere $(2^m+1)$-AP-Free Theorem, Exact Sphere Pigeonhole Cardinality, and $1/\lceil \log_2 k \rceil$ Exponent-Lock Theorem |
| **6. Singularities S1–S5** | [`CampaignV58/SingularitiesS1toS5.lean`](CampaignV58/SingularitiesS1toS5.lean) | 3,082 | 35 | **S1:** All-$d$ Corners $\to (d+1)$-AP Projection, Exact Fiber Pullback, All-$d$ Chandra–Furst–Lipton NOF Protocol Equivalence, Exact $c_2(\mathbb{Z}/2..5\mathbb{Z}) = \{2,6,8,12\}$ & $c_3(\mathbb{Z}/3\mathbb{Z}) = 18$; **S2:** $\mathbb{F}_2^n$ PFR ($K=1$) vs Integer $|A+A| \ge 2|A|-1$; **S3:** All-Degree-$d$ PET $\Delta_h^d P = d! a_d h^d$, Infinite Prime Theorem $p \equiv 3 \pmod 4 \implies r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z}) = 1$, Exact $r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z})$ for $p \in \{5,7,11,13\}$; **S4:** $U^2$-vs-$U^3$ Quadratic Phase Separation; **S5:** Cleared-Integer Dyadic Reciprocal Convergence |

---

## Quick Verification (Reproducible From Scratch)

```bash
sha256sum --strict -c CHECKSUMS.sha256
python3 -I -B scripts/verify_v58.py
```

See [`REPLICATION.md`](REPLICATION.md) for step-by-step instructions (including paper compilation via Tectonic and clean-room tarball verification).

---

## Documentation & Artifacts

- [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) — Complete research monograph (AMS-LaTeX, compiled cleanly with Tectonic).
- [`CLAIMS.md`](CLAIMS.md) — Exact claim ledger separating Lean-proved theorems, exact finite certificates, and open conjectures.
- [`LIMITATIONS.md`](LIMITATIONS.md) — Explicit verification boundaries and open worldwide barriers.
- [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) — Theorem-by-theorem mapping between Lean signatures and classical textbook/monograph statements.
- [`REPLICATION.md`](REPLICATION.md) — Deterministic local and CI replay instructions.
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) — SHA-256 manifest of all frozen repository files.
- [`CITATION.cff`](CITATION.cff) — Machine-readable citation metadata.

## AI-Assistance Disclosure

Portions of Lean proof engineering, script authoring, and LaTeX drafting were produced with interactive AI assistance under direct human direction and audit. Every mathematical claim in this repository rests strictly on deterministic kernel verification (`leanprover/lean4:v4.36.0` + `leanchecker --fresh`) and independent exact-arithmetic Python replay rather than unverified prose.
