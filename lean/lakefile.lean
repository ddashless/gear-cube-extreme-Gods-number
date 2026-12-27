import Lake
open Lake DSL

package gearCube where
  -- The searches in `GearCube/Main.lean` run as compiled code.
  precompileModules := true
  moreLeancArgs := #["-O3"]

@[default_target]
lean_lib GearCube
