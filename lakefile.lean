import Lake
open Lake DSL

package «bsd-389a1-lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.0-rc1"

@[default_target]
lean_lib «BSD389A1Lean» where
  roots := #[`BSD389A1Lean]
