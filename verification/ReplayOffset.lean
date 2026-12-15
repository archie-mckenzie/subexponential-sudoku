import Lean.CoreM
import Lean.Replay

/-! An optional second kernel pass, separate from the solver and its proof.
Load the dependencies outside Sudoku.Offset, then check the safe declarations
in the offset solver's import graph again with Lean's kernel.
This uses the same kernel as Lean's bundled leanchecker. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Sudoku.Offset.UniformSolver }] {}
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut replay : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Sudoku.Offset).isPrefixOf mod then
      count := count + 1
      for dep in data.imports do
        if !(`Sudoku.Offset).isPrefixOf dep.module && !seen.contains dep.module then
          seen := seen.insert dep.module
          deps := deps.push dep
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected local axiom {ci.name}"
        replay := replay.insert ci.name ci
  let required := [`Sudoku.Frontier.Offset.solver, `Sudoku.Frontier.Offset.solver_with_cutoff,
    `Sudoku.Frontier.Offset.Exhaust.fast, `Sudoku.Frontier.Offset.cutoff_iff,
    `Sudoku.Frontier.Offset.Programs.Correct.run, `Sudoku.Frontier.Offset.uniform_below_half]
  for endpoint in required do
    unless replay.contains endpoint do
      throw <| IO.userError s!"Missing declaration {endpoint}"
  let base ← importModules deps {}
  for mod in base.header.moduleNames do
    if (`Sudoku.Offset).isPrefixOf mod then
      throw <| IO.userError s!"Local proof imported into base via {mod}"
  let checked ← base.toKernelEnv.replay replay
  for endpoint in required do
    unless (checked.find? endpoint).isSome do
      throw <| IO.userError s!"Missing declaration after replay {endpoint}"
  IO.println s!"Kernel replay passed for {replay.size} constants across {count} Sudoku.Offset modules."
