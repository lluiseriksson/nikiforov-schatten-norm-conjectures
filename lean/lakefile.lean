import Lake
open Lake DSL

package «nikiforov_schatten» where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib «NikiforovSchatten» where
  roots := #[`NikiforovSchatten]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
