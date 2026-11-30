import Lake
open Lake DSL

require aocm from ".."
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint"@"ae77d94f674f90ef7ca2303fdbeed2aba5e8f859"
require plausible from git
  "https://github.com/leanprover-community/plausible"@"f3c7bd5061bd81b4480295c524d4f245c8b7e4e2"
require Cli from git
  "https://github.com/leanprover/lean4-cli"@"406ebb8c8e2f7e852a1b47764b42494022ce652c"

package AOCMVerso where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib AOCMVerso
