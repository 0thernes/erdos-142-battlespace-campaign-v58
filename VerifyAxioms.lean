/-
  Erdos 142 Battlespace Campaign v58 — Complete Kernel Axiom Audit
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)

  Audits `#print axioms` on every headline theorem across all 6 modules of CampaignV58.
  Every reported axiom MUST belong strictly to `{propext, Classical.choice, Quot.sound}`
  (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/
import CampaignV58

-- ============================================================================
-- Module 1: CampaignV58.AdditiveCore (OP-10)
-- ============================================================================
#print axioms CampaignV58.AdditiveCore.ruzsa_triangle_inequality
#print axioms CampaignV58.AdditiveCore.ruzsa_diff_le_sum_mul_sum
#print axioms CampaignV58.AdditiveCore.ruzsa_diff_le_sum_sq
#print axioms CampaignV58.AdditiveCore.ruzsa_covering_lemma
#print axioms CampaignV58.AdditiveCore.petridis_subset_theorem
#print axioms CampaignV58.AdditiveCore.plunnecke_ruzsa_iterated_sum
#print axioms CampaignV58.AdditiveCore.plunnecke_ruzsa_mixed
#print axioms CampaignV58.AdditiveCore.bsg_energy_to_dense_graph
#print axioms CampaignV58.AdditiveCore.bsg_dense_graph_small_diff
#print axioms CampaignV58.AdditiveCore.balog_szemeredi_gowers_unconditional

-- ============================================================================
-- Module 2: CampaignV58.GowersComplete (OP-11 / OP-12)
-- ============================================================================
#print axioms CampaignV58.GowersComplete.gowers_cauchy_schwarz_all_s
#print axioms CampaignV58.GowersComplete.generalized_von_neumann_all_k
#print axioms CampaignV58.GowersComplete.gowersNormPow_poly_phase_invariant_all_s
#print axioms CampaignV58.GowersComplete.walsh_orthogonality
#print axioms CampaignV58.GowersComplete.walsh_parseval
#print axioms CampaignV58.GowersComplete.walsh_u2_fourth_moment
#print axioms CampaignV58.GowersComplete.u2_inverse_f2_unconditional

-- ============================================================================
-- Module 3: CampaignV58.M01RothAndBarriers (M01 / M02)
-- ============================================================================
#print axioms CampaignV58.M01RothAndBarriers.charF3_orthogonality
#print axioms CampaignV58.M01RothAndBarriers.parseval_f3
#print axioms CampaignV58.M01RothAndBarriers.fourier_u2_fourth_moment_f3
#print axioms CampaignV58.M01RothAndBarriers.u2_inverse_f3_unconditional
#print axioms CampaignV58.M01RothAndBarriers.meshulam_density_increment_step
#print axioms CampaignV58.M01RothAndBarriers.meshulam_roth_f3_unconditional
#print axioms CampaignV58.M01RothAndBarriers.m01_lewis_scalar_cost_identity
#print axioms CampaignV58.M01RothAndBarriers.m01_pointwise_obstruction_83_308
#print axioms CampaignV58.M01RothAndBarriers.m01_exponent_hierarchy

-- ============================================================================
-- Module 4: CampaignV58.M03M04Deep (OP-13 / OP-14 / OP-15 / M03 / M04)
-- ============================================================================
#print axioms CampaignV58.M03M04Deep.m03_k4_generalized_von_neumann
#print axioms CampaignV58.M03M04Deep.m03_quadratic_gauss_sum_bias_decay
#print axioms CampaignV58.M03M04Deep.m03_quadratic_gauss_sum_full_rank
#print axioms CampaignV58.M03M04Deep.m03_odd_modulus_weyl_kernel_reduction
#print axioms CampaignV58.M03M04Deep.m03_r4_proper_z6_sq_exact
#print axioms CampaignV58.M03M04Deep.m04_composite_torsion_fiber_bound
#print axioms CampaignV58.M03M04Deep.m04_composite_torsion_meshulam_z3m
#print axioms CampaignV58.M03M04Deep.m04_composite_torsion_2d_exact_4_9
#print axioms CampaignV58.M03M04Deep.m04_diagonal_tensor_arank_lt_prank_all_d_p
#print axioms CampaignV58.M03M04Deep.monomialSumF3_exact_z_omega
#print axioms CampaignV58.M03M04Deep.m04_nilbohr_safe_interior_vanishing

-- ============================================================================
-- Module 5: CampaignV58.B06RankinAllK (B06 / M05)
-- ============================================================================
#print axioms CampaignV58.B06RankinAllK.diff1_mul_leibniz
#print axioms CampaignV58.B06RankinAllK.newton_interpolation_exact
#print axioms CampaignV58.B06RankinAllK.sum_sq_polySeq_doubling
#print axioms CampaignV58.B06RankinAllK.baseEncode_polySeq_coord
#print axioms CampaignV58.B06RankinAllK.rankin_sphere_lift_step
#print axioms CampaignV58.B06RankinAllK.b06_rankin_all_m_poly_free
#print axioms CampaignV58.B06RankinAllK.b06_rankin_all_m_ap_free
#print axioms CampaignV58.B06RankinAllK.b06_sphere_pigeonhole_exact
#print axioms CampaignV58.B06RankinAllK.b06_exponent_lock_log2_k

-- ============================================================================
-- Module 6: CampaignV58.SingularitiesS1toS5 (OP-16..19 / OP-21 / S1..S5)
-- ============================================================================
#print axioms CampaignV58.SingularitiesS1toS5.s1_corner_to_ap_projection
#print axioms CampaignV58.SingularitiesS1toS5.s1_corner_pullback_exact_fiber_density
#print axioms CampaignV58.SingularitiesS1toS5.s1_nof_cfl_corner_equivalence
#print axioms CampaignV58.SingularitiesS1toS5.s1_c2_z2_exact
#print axioms CampaignV58.SingularitiesS1toS5.s1_c2_z3_exact
#print axioms CampaignV58.SingularitiesS1toS5.s1_c2_z4_exact
#print axioms CampaignV58.SingularitiesS1toS5.s1_c2_z5_exact
#print axioms CampaignV58.SingularitiesS1toS5.s1_c3_z3_exact
#print axioms CampaignV58.SingularitiesS1toS5.s2_f2_subspace_doubling_one
#print axioms CampaignV58.SingularitiesS1toS5.s2_int_sumset_lower_bound
#print axioms CampaignV58.SingularitiesS1toS5.s2_pfr_vs_freiman_separation
#print axioms CampaignV58.SingularitiesS1toS5.s3_poly_pet_monomial_exact
#print axioms CampaignV58.SingularitiesS1toS5.s3_poly_pet_all_d
#print axioms CampaignV58.SingularitiesS1toS5.s3_neg_one_nonsquare_prime_mod_3
#print axioms CampaignV58.SingularitiesS1toS5.s3_sarkozy_p_mod_3_eq_one
#print axioms CampaignV58.SingularitiesS1toS5.s3_rsq_z5_exact
#print axioms CampaignV58.SingularitiesS1toS5.s3_rsq_z7_exact
#print axioms CampaignV58.SingularitiesS1toS5.s3_rsq_z11_exact
#print axioms CampaignV58.SingularitiesS1toS5.s3_rsq_z13_exact
#print axioms CampaignV58.SingularitiesS1toS5.s4_u2_vs_u3_quadratic_phase_separation
#print axioms CampaignV58.SingularitiesS1toS5.s5_telescoping_cleared_exact
#print axioms CampaignV58.SingularitiesS1toS5.s5_dyadic_reciprocal_convergence
