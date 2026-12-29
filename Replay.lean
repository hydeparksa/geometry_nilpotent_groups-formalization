module

public import Lean
public import Lean.Replay

/-!
Replay the project together with the transitive closure of all types and
proofs it uses in an empty Lean kernel. Group the declarations by module
so that --trace identifies the batch in progress. Unrelated declarations
in imported libraries are outside this check.
-/
open Lean

def closure (env : Environment) (project : Std.HashMap Name ConstantInfo) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen := project
  let mut todo := project.keysArray ++ #[`String.ofList, `Char.ofNat]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    let some ci := env.toKernelEnv.find? name
      | throw <| IO.userError s!"Cannot find {name}"
    seen := seen.insert name ci
    let mut ds := ci.getUsedConstantsAsSet
    if let .inductInfo val := ci then
      for n in val.all do ds := ds.insert n
    for d in ds do
      if !seen.contains d then
        let some info := env.toKernelEnv.find? d
          | throw <| IO.userError s!"Unknown dependency {d} of {name}"
        seen := seen.insert d info
        todo := todo.push d
  return seen

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `QINilpotent}] {}
  let mut project : Std.HashMap Name ConstantInfo := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`QINilpotent).isPrefixOf mod.module do continue
    for ci in data.constants do
      if ci.isUnsafe then
        unless ci.name == ci.name.getPrefix.getPrefix ++ `ctorIdx._impl do
          throw <| IO.userError s!"Unexpected compiler primitive {ci.name}"
        continue
      if ci.isPartial && ci.name == ci.name.getPrefix ++ `_unsafe_rec then continue
      if ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"Untrusted constant {ci.name}"
      project := project.insert ci.name ci
  if project.isEmpty then throw <| IO.userError "No project constants"
  IO.println s!"Collected {project.size} project constants"
  let input ← closure env project
  let base ← mkEmptyEnvironment
  for (n, ci) in input do
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Compiler code reachable from logical declarations: {n}"
    if ci.isAxiom && !#[`propext,`Classical.choice,`Quot.sound].contains n then
      throw <| IO.userError s!"Unexpected assumption {n}"
  IO.println s!"Replaying {input.size} declarations"
  (← IO.getStdout).flush
  let mut checked := base.toKernelEnv
  let mut count := 0
  let mut tick := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if input.contains ci.name then batch := batch.insert ci.name ci
    if batch.isEmpty then continue
    if args.contains "--trace" then
      IO.println s!"{count} checking {mod.module}"
      (← IO.getStdout).flush
    checked ← checked.replay batch
    count := count + batch.size
    if tick + 1000 ≤ count then
      IO.println s!"{count} through {mod.module}"
      (← IO.getStdout).flush
      tick := count
  for (name, _) in input do
    unless (checked.find? name).isSome do
      throw <| IO.userError s!"Missing declaration {name}"
  IO.println s!"Kernel replay succeeded for {input.size} declarations including {project.size} project constants."
