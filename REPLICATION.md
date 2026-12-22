# Replication Guide — Erdős 142 Battlespace Campaign v58

**Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib) · Python `>= 3.11` (stdlib only) · Tectonic (optional, for PDF rebuild)

---

## 1. Verify Frozen Checksums

```bash
sha256sum --strict -c CHECKSUMS.sha256
```

## 2. Full Automated OP-20 Verification (Static Audit + 16 Exact Oracles + Lean Build + Axiom Audit + `leanchecker --fresh` + Live Tamper Test)

```bash
python3 -I -B scripts/verify_v58.py
```

Expected final output:
```text
ALL OP-20 CAMPAIGN v58 VERIFICATION CHECKS PASSED (100% GREEN).
```

## 3. Manual Step-by-Step Lean Kernel Verification

```bash
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh CampaignV58
```

Verify that every line printed by `lake env lean VerifyAxioms.lean` lists ONLY axioms in `{propext, Classical.choice, Quot.sound}` (never `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`), and that `lake env leanchecker --fresh CampaignV58` exits with code `0`.

## 4. Independent Exact-Arithmetic Oracle Replay Only (No Lean Required)

```bash
python3 -I -B scripts/verify_v58.py --skip-lean
```

Runs all static Lean source checks, public-hygiene scans, and 16 exact integer/rational (`fractions.Fraction`) mathematical checks without invoking Lean.

## 5. Rebuild Research Monograph PDF (Optional)

```bash
tectonic -X compile paper/main.tex
```

To verify clean-room arXiv tarball self-containment:

```bash
mkdir -p /tmp/arxiv_check && tar -xzf dist/arxiv_submission.tar.gz -C /tmp/arxiv_check
tectonic -X compile /tmp/arxiv_check/main.tex
```
