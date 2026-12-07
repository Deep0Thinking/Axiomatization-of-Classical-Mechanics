/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
import Lake
open Lake DSL

require aocm from ".."
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint"@"d3f20dc2ffd44fc3e9c2f043091869d7a17aa2b8"
require plausible from git
  "https://github.com/leanprover-community/plausible"@"dfa4f38190d07c37e315953e08b90fe2d95b3c24"
require Cli from git
  "https://github.com/leanprover/lean4-cli"@"c24fe6078c630e89b489bffe59b3e20ac30d12c8"

package AOCMVerso where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib AOCMVerso
