import Lake
open Lake DSL

package «erdos-142-battlespace-campaign-v58» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «CampaignV58» where
  roots := #[`CampaignV58]
