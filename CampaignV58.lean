/-
  Erdos 142 Battlespace Campaign v58 — Root Aggregator Module
  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Toolchain: Lean 4.36.0 (Zero Mathlib, autoImplicit = false, warningAsError = true)

  Imports all six independent, machine-checked Lean 4.36.0 modules:
    1. CampaignV58.AdditiveCore       (OP-10: Ruzsa, Petridis/Plunnecke-Ruzsa, BSG)
    2. CampaignV58.GowersComplete     (OP-11/12: All-s GCS, All-k GvN, Poly-Phase, F_2^n U^2 Inverse)
    3. CampaignV58.M01RothAndBarriers (M01/M02: Z[omega], F_3^n U^2 Inverse, Meshulam-Roth, 83/308)
    4. CampaignV58.M03M04Deep         (OP-13/14/15, M03/M04: Gauss Decay, r_4((Z/6Z)^2)=17, arank<prank, Nil-Bohr)
    5. CampaignV58.B06RankinAllK      (B06/M05: Unconditional Rankin All-m Nested-Sphere & 1/ceil(log_2 k) Lock)
    6. CampaignV58.SingularitiesS1toS5 (OP-16..19/21, S1..S5: Corners/NOF, PFR-vs-Freiman, PET/Sarkozy, U^2-vs-U^3, Dyadic)
-/
import CampaignV58.AdditiveCore
import CampaignV58.GowersComplete
import CampaignV58.M01RothAndBarriers
import CampaignV58.M03M04Deep
import CampaignV58.B06RankinAllK
import CampaignV58.SingularitiesS1toS5
