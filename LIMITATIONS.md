# Limitations & Verification Boundaries

**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)

1. **No Asymptotic Breakthrough on Erdős #142 or Integer $r_k(N)$:**  
   All unconditional theorems in `CampaignV58` formalize classical, structural, algebraic, finite-group, or exact finite-domain results. Specifically:
   - `meshulam_roth_f3_unconditional` gives $r_3(\mathbb{F}_3^n) \le 2 \cdot 3^n / n$ (Meshulam 1995), which is weaker than the Ellenberg–Gijswijt (2017) polynomial-method exponential bound $r_3(\mathbb{F}_3^n) \le 2.756^n$ and does not improve integer $r_3(N)$ over Kelley–Meka (2023) / Bloom–Sisask (2023).
   - `b06_rankin_all_m_ap_free` and `b06_exponent_lock_log2_k` formalize Rankin's (1961) all-level nested-sphere construction and its $1/\lceil \log_2 k \rceil$ exponent structure without breaking the Behrend–Rankin asymptotic exponent.
   - Exact finite evaluations ($r_4^{\mathrm{proper}}((\mathbb{Z}/6\mathbb{Z})^2) = 17$, $c_2(\mathbb{Z}/2..5\mathbb{Z}) = \{2, 6, 8, 12\}$, $c_3(\mathbb{Z}/3\mathbb{Z}) = 18$, $r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z})$ for $p \in \{5, 7, 11, 13\}$) certify exact finite extrema and do not by themselves establish new asymptotic density exponents.
2. **Formalization Scope vs. Textbook Generality:**  
   To remain 100% zero-Mathlib and independently checkable in Lean 4.36.0 core, finite sets (`FSet`), finite groups (`AbGroup`), cyclic groups (`Fin N`), and Eisenstein integers (`Eisenstein`) are implemented directly from core Lean types rather than Mathlib's `Finset`/`ZMod`/`Complex`. Every statement's correspondence to standard mathematical definitions is documented explicitly in [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md).
3. **No Peer Review Claimed:**  
   Passing Lean 4.36.0 typechecking, `leanchecker --fresh`, GitHub Actions CI, and exact-arithmetic Python checks verifies internal logical soundness and computational reproducibility; it does **not** constitute journal peer review or establish priority over previously published mathematical results.
4. **Trust Base:**  
   Machine-checked proofs trust the Lean 4.36.0 kernel, the independent `leanchecker --fresh` binary, standard axioms `{propext, Classical.choice, Quot.sound}`, and the underlying OS/hardware executing the verification. Zero `native_decide`, zero `unsafe`, zero `implemented_by`, and zero custom axioms are used.
