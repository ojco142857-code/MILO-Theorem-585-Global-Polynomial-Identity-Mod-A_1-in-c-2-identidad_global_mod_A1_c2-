import Lake
open Lake DSL

package «Teorema585IdentidadGlobalA1C2» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema585IdentidadGlobalA1C2» where
  roots := #[`Teorema585IdentidadGlobalA1C2, `Teorema585IdentidadGlobalA1C2Verificado]
