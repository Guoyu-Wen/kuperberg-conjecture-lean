/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LeanChecker-LICENSE.txt.
Authors: Kim Morrison, Sebastian Ullrich.
Modified for explicit project module inputs and target validation.
-/
import Lean.CoreM
import Lean.Replay

/-!
Standalone verification harness outside the mathematical dependency graph.
Adapted from Lean 4.37.1's LeanChecker.lean (Kim Morrison and Sebastian Ullrich,
Apache 2.0). Only Mathlib is imported into the starting environment. Then the
Lean kernel replays the project modules in the order given by the fresh build.
-/
open Lean

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Pass the project .olean files in build order."
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Mathlib}] {} fun base => do
    let targets := [`DirectionSeven.truncation,`DirectionSeven.positive_liminf,`DirectionSeven.real_cutoff]
    let mut env := base.toKernelEnv
    for name in targets do
      if (env.find? name).isSome then throw <| IO.userError s!"Pre-existing target {name}"
    let mut total := 0
    let mut generated := 0
    for filename in args do
      let parts ← readModuleDataParts #[System.FilePath.mk filename]
      let some (m, _) := parts[0]? | throw <| IO.userError s!"Cannot read {filename}"
      let mut entries := ({} : Std.HashMap Name ConstantInfo)
      for n in m.constNames, ci in m.constants do
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {n}"
        -- Lean.Replay skips unsafe and partial declarations. Allow only compiler
        -- execution helpers, never a proof or an axiom. Print their exact names.
        if ci.isUnsafe || ci.isPartial then
          unless n.toString == "DirectionSeven.Recurrence.quotient._unsafe_rec" do
            throw <| IO.userError s!"Unexpected nonlogical declaration {n}"
          IO.println s!"Compiler execution helper {n}, unsafe={ci.isUnsafe}, partial={ci.isPartial}"
          generated := generated + 1
          continue
        entries := entries.insert n ci
      env ← env.replay entries
      total := total + entries.size
      IO.println s!"{entries.size} replayed in {filename}"
    unless generated == 1 do throw <| IO.userError "Unexpected compiler helper count"
    for name in targets do
      let some (.thmInfo _) := env.find? name | throw <| IO.userError s!"Missing theorem {name}"
      IO.println s!"Replayed {name}"
    IO.println s!"Kernel replay completed, {total} local constants, {args.length} modules."
    IO.println s!"Excluded compiler execution helpers: {generated}"
