# Claims Register — Erdős 142 Battlespace Campaign v58

**Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`)  
**Scope:** Exact epistemic classification of every claim in `erdos-142-battlespace-campaign-v58` (`v1.0.0`).

---

## Class A — Unconditional Machine-Checked Lean 4.36.0 Theorems (Zero Mathlib, `leanchecker --fresh`)

Every theorem below is formally verified in Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`), audited by `VerifyAxioms.lean` strictly within `{propext, Classical.choice, Quot.sound}`, and replayed by `lake env leanchecker --fresh CampaignV58`:

1. **Additive Combinatorics Core (`CampaignV58.AdditiveCore`):**
   - `ruzsa_triangle_inequality`, `ruzsa_diff_le_sum_mul_sum`, `ruzsa_diff_le_sum_sq` (for arbitrary finite abelian groups).
   - `ruzsa_covering_lemma`, `petridis_subset_theorem`, `plunnecke_ruzsa_iterated_sum`, `plunnecke_ruzsa_mixed`.
   - `balog_szemeredi_gowers_unconditional` (explicit quantitative polynomial BSG theorem on finite abelian groups).
2. **Higher-Order Gowers & Walsh–Fourier Theory (`CampaignV58.GowersComplete`):**
   - `gowers_cauchy_schwarz_all_s` (all orders $s \ge 1$ on $\mathbb{Z}/N\mathbb{Z}$).
   - `generalized_von_neumann_all_k` (all $k \ge 3$ progressions, controlled by $\|f\|_{U^{k-1}}$).
   - `gowersNormPow_poly_phase_invariant_all_s` (all $s \ge 1$, all degree $\le s-1$ polynomial phases).
   - `walsh_orthogonality`, `walsh_parseval`, `walsh_u2_fourth_moment`, `u2_inverse_f2_unconditional`.
3. **Eisenstein Fourier Analysis, Meshulam–Roth & `M01` Obstruction (`CampaignV58.M01RothAndBarriers`):**
   - `charF3_orthogonality`, `parseval_f3`, `fourier_u2_fourth_moment_f3`, `u2_inverse_f3_unconditional` over exact $\mathbb{Z}[\omega]$.
   - `meshulam_density_increment_step` and `meshulam_roth_f3_unconditional`: every 3-AP-free subset $A \subseteq \mathbb{F}_3^n$ ($n \ge 1$) satisfies $n |A| \le 2 \cdot 3^n$.
   - `m01_lewis_scalar_cost_identity`, `m01_pointwise_obstruction_83_308` ($83/308 < 27/100$), `m01_exponent_hierarchy`.
4. **M03 & M04 Deep Structural Theorems (`CampaignV58.M03M04Deep`):**
   - `m03_k4_generalized_von_neumann`, `m03_quadratic_gauss_sum_bias_decay` ($\|S(M)\|^2 = 3^n |\ker(M)|$), `m03_quadratic_gauss_sum_full_rank`.
   - `m03_r4_proper_z6_sq_exact`: exact proper 4-AP-free maximum $r_4^{\mathrm{proper}}((\mathbb{Z}/6\mathbb{Z})^2) = 17$ (pure kernel, zero `native_decide`).
   - `m04_composite_torsion_fiber_bound`, `m04_composite_torsion_meshulam_z3m`, `m04_composite_torsion_2d_exact_4_9`.
   - `m04_diagonal_tensor_arank_lt_prank_all_d_p`: exact zero-product density separation for all orders $d \ge 2$ and all primes $p \ge 2$.
   - `m04_nilbohr_safe_interior_vanishing`: $s$-step nil-Bohr finite-difference vanishing on safe interiors.
5. **Blindspot B06 — Unconditional All-$k$ Rankin Lower Bounds (`CampaignV58.B06RankinAllK`):**
   - `diff1_mul_leibniz`, `newton_interpolation_exact`, `sum_sq_polySeq_doubling`, `baseEncode_polySeq_coord`, `rankin_sphere_lift_step`.
   - `b06_rankin_all_m_poly_free` and `b06_rankin_all_m_ap_free`: for ALL levels $m \ge 1$, the nested-sphere base-$B$ Rankin construction contains ZERO nontrivial $(2^m + 1)$-term arithmetic progressions.
   - `b06_sphere_pigeonhole_exact` and `b06_exponent_lock_log2_k`: exact pigeonhole cardinality bound and exact $1/\lceil \log_2 k \rceil$ exponent lock across all $k \ge 3$.
6. **Singularities S1–S5 (`CampaignV58.SingularitiesS1toS5`):**
   - **S1:** `s1_corner_to_ap_projection`, `s1_corner_pullback_exact_fiber_density`, `s1_nof_cfl_corner_equivalence` (all dimensions $d \ge 1$), plus exact pure-kernel finite values $c_2(\mathbb{Z}/2\mathbb{Z}) = 2$, $c_2(\mathbb{Z}/3\mathbb{Z}) = 6$, $c_2(\mathbb{Z}/4\mathbb{Z}) = 8$, $c_2(\mathbb{Z}/5\mathbb{Z}) = 12$, $c_3(\mathbb{Z}/3\mathbb{Z}) = 18$.
   - **S2:** `s2_f2_subspace_doubling_one`, `s2_int_sumset_lower_bound` ($|A+A| \ge 2|A|-1$), `s2_pfr_vs_freiman_separation`.
   - **S3:** `s3_poly_pet_all_d` ($\Delta_h^d P = d! a_d h^d$), `s3_sarkozy_p_mod_3_eq_one` (unconditional infinite prime family: $p \equiv 3 \pmod 4 \implies r_{\mathrm{sq}}(\mathbb{Z}/p\mathbb{Z}) = 1$), plus exact pure-kernel values $r_{\mathrm{sq}}(\mathbb{Z}/5\mathbb{Z}) = 2$, $r_{\mathrm{sq}}(\mathbb{Z}/7\mathbb{Z}) = 1$, $r_{\mathrm{sq}}(\mathbb{Z}/11\mathbb{Z}) = 1$, $r_{\mathrm{sq}}(\mathbb{Z}/13\mathbb{Z}) = 3$.
   - **S4:** `s4_u2_vs_u3_quadratic_phase_separation` (degree-2 phase has vanishing 3rd finite difference while maintaining unit magnitude).
   - **S5:** `s5_telescoping_cleared_exact`, `s5_dyadic_reciprocal_convergence` (exact cleared-integer dyadic reciprocal-sum convergence criterion).

---

## Class B — Companion Certified Computational Records (Separate Repositories)

- Tao Table `4a` (`erdos142-capset-4a-lu-v2-record`, `v2.0.0`): $z > 2.230432347$ (building directly on Lu 2024 and Tiruviluamala 2026).
- Tao Table `4b` (`erdos142-sarkozy-4b-record`, `v2.0.0`): $\alpha \ge 0.7580765968129$ (building directly on Ruzsa 1984, Lewko 2015, and Tiruviluamala 2026).
- Tao Table `4c` (`erdos142-table4c-f5-4ap-record`): $c > 2.505331884734$ (`[Don2026-4c4]`).

All three are unrefereed candidate records (`*` status on Tao's `optimizationproblems` leaderboard) supported by deterministic Lean 4.36.0 finite certificates.

---

## Class C — Explicitly NOT Claimed (OPEN WORLDWIDE)

This work makes **zero** claim of solving or asymptotically improving any of the following open problems:
- **Erdős Problem #142** (\$10,000): whether $\sum_{a \in A} 1/a = \infty$ implies $A$ contains arbitrarily long arithmetic progressions.
- **Integer $r_3(N)$ (`M01`):** beating Kelley–Meka (2023) / Bloom–Sisask (2023) $\exp(-c (\log N)^{1/12})$.
- **Integer $r_4(N)$ (`M03`):** beating Green–Tao (2017) $(\log N)^{-c}$ or proving quasipolynomial $U^3$ inverse in $\mathbb{Z}/N\mathbb{Z}$.
- **Integer $r_k(N)$ for $k \ge 5$ (`M04`):** beating Leng–Sah–Sawhney (2024) $\exp(-(\log \log N)^{c_k})$.
- **Asymptotic Rankin Barrier (`M05`/`B06`):** breaking Behrend–Rankin–Elkin–Green–Wolf $r_k(N) \ge N \exp(-c_k (\log N)^{1/\lceil \log_2 k \rceil})$.
- **Asymptotic Singularities (`S1`–`S5`):** beating Shkredov/Jaber–Liu–Lovett–Ostuni–Sawhney for 2D corners, Peluse–Prendiville/Bloom–Maynard for Furstenberg–Sárközy upper bounds, or proving full integer PFR / $U^3$–$U^4$ inverse theorems.
