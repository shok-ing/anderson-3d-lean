import Lake
open Lake DSL

package Anderson3DPackage where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
    "5e0c4e5239cb0a2d86d68a884bf52cfd963fce22"

lean_lib AndersonTools where
  globs := #[.submodules `AndersonTools]

@[default_target]
lean_lib Anderson3D where
  globs := #[.submodules `Anderson3D]
