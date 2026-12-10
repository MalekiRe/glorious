import Lake
open Lake DSL

package glorious where
  version := v!"0.1.0"
  moreLeanArgs := #["-DwarningAsError=true", "-DautoImplicit=false"]

/-- Formal verification library (`Glorious.Formal` + Core IR operational
semantics). The compiler itself is self-hosted in Glorious and bootstrapped
via C99 (`bootstrap/bootstrap.sh`). -/
@[default_target]
lean_lib Glorious where
  globs := #[.submodules `Glorious]
