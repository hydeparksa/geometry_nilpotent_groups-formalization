module

import Lean

/-!
Report every project module to check.py, including its imports and any
theorems whose types mention the optional heat input. Inspect the constants stored
in the compiled environment, including private and generated declarations.
-/
open Lean

/-- Check the actual proof dependencies. A file may import both derivations
of the wall estimates for use with a shared diagram argument. -/
private meta def checkRoute (project : NameMap ConstantInfo) (entry : Name)
    (required excluded : Array Name) : Elab.Command.CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut stack := #[entry]
  while let some name := stack.back? do
    stack := stack.pop
    if seen.contains name then continue
    let some ci := project.find? name | throwError "Missing project constant {name}"
    seen := seen.insert name
    for dep in ci.getUsedConstantsAsSet do
      if project.contains dep then stack := stack.push dep
  for dep in required do
    unless seen.contains dep do throwError "{entry} does not depend on {dep}"
  for dep in excluded do
    unless project.contains dep do throwError "Stale exclusion {dep}"
    if seen.contains dep then throwError "Unexpected proof dependency from {entry} to {dep}"
  IO.println s!"{entry} uses {seen.size} project declarations including itself."

/-- Every direct user of an input statement also displays the input in
its type. Checking this on each edge suffices for arbitrary proof chains. -/
private meta def checkHeat (project : NameMap ConstantInfo) (heat : Array Name)
    (reports : NameSet) : Elab.Command.CommandElabM Unit := do
  let explicit := heat.foldl (fun s n => s.insert n) reports
  for (name, ci) in project do
    unless explicit.contains name do
      for dep in ci.getUsedConstantsAsSet do
        if explicit.contains dep then
          throwError "Heat dependency {dep} not explicit in the type of {name}"

set_option maxHeartbeats 0 in
private meta def audit : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut priv : Nat := 0
  let mut used : NameSet := {}
  let mut reports : NameSet := {}
  let mut project : NameMap ConstantInfo := {}
  let requested := (← IO.getEnv "QI_CHECK_STATEMENTS").getD ""
  let index := (requested.splitOn "\n").foldl (fun (t : NameSet) s => t.insert s.toName) {}
  let heat := #[`QINilpotent.PaperI.Estimates.Heat.FischerRuzhansky,
                `QINilpotent.PaperI.Estimates.Heat.Input]
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`QINilpotent).isPrefixOf mod.module do continue
    let imports := data.imports.map (·.module) |>.filter ((`QINilpotent).isPrefixOf ·)
    IO.println s!"module {mod.module} {String.intercalate " " (imports.toList.map toString)}"
    unless data.constNames.size == data.constants.size do
      throwError "Incomplete declaration table in {mod.module}"
    for name in data.constNames, info in data.constants do
      unless name == info.name && env.contains name do
        throwError "Missing declaration {name} in {mod.module}"
      -- The compiler emits a constructor index primitive for enumerations.
      if info.isUnsafe then
        let inductiveName := name.getPrefix.getPrefix
        unless name == inductiveName ++ `ctorIdx._impl &&
            (env.find? inductiveName).any (·.isInductive) do
          throwError "Unexpected compiler primitive {name} in {mod.module}"
      if info.isAxiom || (info.isPartial && name != name.getPrefix ++ `_unsafe_rec) then
        throwError "Untrusted declaration {name} in {mod.module}"
      -- Several imports can generate the same auxiliary theorem. Never let
      -- a second body hide behind a name already checked by the kernel.
      if let some previous := project.find? name then
        unless previous == info do
          throwError "Different declarations named {name} in the project"
      project := project.insert name info
      total := total+1
      if isPrivateName name then priv := priv+1
      if info.isTheorem then
        proofs := proofs+1
        if index.contains mod.module && !isPrivateName name then IO.println s!"theorem {mod.module} {name}"
        if info.type.getUsedConstants.any (heat.contains ·) then
          IO.println s!"heat {mod.module} {name}"
          reports := reports.insert name
  -- Traverse the union of the proof closures once. The freshly imported
  -- environment has no precomputed axiom extension. Repeating the traversal
  -- separately for each theorem would revisit all of Mathlib many times.
  let mut seen : NameSet := {}
  let mut todo := project.toList.toArray.map Prod.fst
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.toKernelEnv.find? name | throwError "Missing dependency {name}"
    if ci.isAxiom then
      unless #[`propext,`Classical.choice,`Quot.sound].contains name do
        throwError "Unexpected axiom {name}"
      used := used.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  checkHeat project heat reports
  for name in reports do
    unless (`QINilpotent.PaperI.Estimates.Heat).isPrefixOf name &&
        !(`QINilpotent.PaperI.Estimates.Heat.Energy).isPrefixOf name do
      throwError "Unexpected heat input outside the supplementary results in {name}"
  for (name, qi) in #[
      (`QINilpotent.PaperI.Main.classification_on_groups, `QINilpotent.PaperI.Main.QuasiIsometryFor),
      (`QINilpotent.PaperI.Main.lie_classification_on_groups, `QINilpotent.PaperI.Main.QuasiIsometryFor),
      (`QINilpotent.PaperI.Main.classification, `QINilpotent.PaperI.Scaling.QuasiIsometry),
      (`QINilpotent.PaperI.Main.lie_classification, `QINilpotent.PaperI.Scaling.QuasiIsometry)] do
    let some info := project.find? name | throwError "Missing {name}"
    let names := info.type.getUsedConstants
    unless info.isTheorem && names.contains qi && names.contains `Iff &&
        names.contains `MulEquiv && names.contains `ContMDiff do
      throwError "Missing classification statement in {name}"
    if reports.contains name then throwError "Unexpected heat hypothesis in {name}"
  for name in #[`QINilpotent.PaperII.Main.first, `QINilpotent.PaperII.Main.second] do
    let some info := env.find? name | throwError "Missing {name}"
    unless info.isTheorem && info.type.getUsedConstants.contains `QINilpotent.PaperII.Audit.Rigid do
      throwError "Missing rigidity conclusion in {name}"
  let some a := project.find? `QINilpotent.PaperII.Main.first
    | throwError "Missing the first proof"
  let some b := project.find? `QINilpotent.PaperII.Main.second
    | throwError "Missing the second proof"
  unless a.type == b.type do throwError "The two affinity statements differ"
  let shared := #[`QINilpotent.PaperII.Higher.Frame.five_diagrams]
  let first := #[`QINilpotent.PaperII.FirstProof.affinity,
                 `QINilpotent.PaperII.Higher.firstWalls,
                 `QINilpotent.PaperII.Quarter.mult_multiple,
                 `QINilpotent.PaperII.WallLine.mult_proper,
                 `QINilpotent.PaperII.Wall.mult_wall,
                 `QINilpotent.PaperII.LinearLaw.mult_projection,
                 `QINilpotent.PaperII.Reduction.red_reduction,
                 `QINilpotent.PaperII.Moments.red_moment,
                 `QINilpotent.PaperII.Higher.Frame.split_volumes]
  let second := #[`QINilpotent.PaperII.SecondProof.affinity,
                  `QINilpotent.PaperII.Higher.secondWalls,
                  `QINilpotent.PaperII.Short.Context.line,
                  `QINilpotent.PaperII.Short.Context.translations,
                  `QINilpotent.PaperII.Short.Context.face,
                  `QINilpotent.PaperII.Short.Context.marks,
                  `QINilpotent.PaperII.SymbolLoss.descent,
                  `QINilpotent.PaperII.Images.no_split]
  checkRoute project `QINilpotent.PaperII.Main.first (shared ++ first) second
  checkRoute project `QINilpotent.PaperII.Main.second (shared ++ second) first
  -- Check that the supplementary results still make the conditional
  -- argument, including the positive Rockland and drift steps.
  let solution := #[`QINilpotent.PaperI.Estimates.Heat.FischerRuzhansky,
                    `QINilpotent.PaperI.Estimates.Heat.solution]
  let rockland := solution ++ #[`QINilpotent.PaperI.Estimates.Heat.Letters.positive_rockland]
  checkRoute project `QINilpotent.PaperI.Estimates.Heat.inversion_positive
    (solution ++ #[`QINilpotent.PaperI.Estimates.Heat.symmetrised_rockland,
                   `QINilpotent.PaperI.Estimates.Heat.inversion_random]) #[]
  checkRoute project `QINilpotent.PaperI.Estimates.Heat.time_letter_random rockland #[]
  checkRoute project `QINilpotent.PaperI.Estimates.Heat.Drift.time_letter_random rockland #[]
  checkRoute project `QINilpotent.PaperI.Estimates.Heat.Drift.time_on_list
    (rockland ++ #[`QINilpotent.PaperI.Estimates.Heat.Drift.invert_twisted]) #[]
  -- Test the proof closures, since modules may import both methods.
  -- No theorem mentioning the external input may occur in these closures.
  let excluded := heat ++ reports.toList.toArray ++
    #[`QINilpotent.PaperI.Estimates.Heat.Letters.positive_rockland]
  let localGain := #[`QINilpotent.PaperI.Estimates.Heat.Energy.time_gain,
                     `QINilpotent.PaperI.Estimates.Heat.Energy.caccioppoli,
                     `QINilpotent.PaperI.Estimates.Heat.Energy.inner_gain,
                     `QINilpotent.PaperI.Estimates.Heat.Energy.nested_decay,
                     `QINilpotent.PaperI.Estimates.Heat.Energy.inner_decay]
  let estimates := localGain ++
    #[`QINilpotent.PaperI.Estimates.Heat.Energy.averaged_centred,
      `QINilpotent.PaperI.Estimates.Heat.Energy.averaged_decay,
      `QINilpotent.PaperI.Estimates.Heat.Energy.interchange_scalarAverage,
      `QINilpotent.PaperI.Estimates.Heat.Energy.regularise_heat,
      `QINilpotent.PaperI.Estimates.Heat.Energy.outer_rows,
      `QINilpotent.PaperI.Estimates.Heat.Energy.localSize_square,
      `QINilpotent.PaperI.Estimates.Heat.Energy.square_absorb,
      `QINilpotent.PaperI.Estimates.Heat.Energy.recover_high]
  checkRoute project `QINilpotent.PaperI.Estimates.Heat.Energy.fixed_rows estimates excluded
  let direct := #[`QINilpotent.PaperI.Estimates.Heat.Energy.fixed_rows]
  let trace := #[`QINilpotent.PaperI.Traces.Plan.positive_gain,
                 `QINilpotent.PaperI.Traces.Plan.zero_gain,
                 `QINilpotent.PaperI.Traces.heat_gain,
                 `QINilpotent.PaperI.Traces.inversion,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.trace_on_list,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.trace_time]
  let drift := #[`QINilpotent.PaperI.Upper.IntegralList.invert,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.drift_on_list,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.drift_time,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.twisted_rows,
                 `QINilpotent.PaperI.Estimates.Heat.Drift.shear_high]
  checkRoute project `QINilpotent.PaperI.Traces.heat_gain
    (direct ++ #[`QINilpotent.PaperI.Estimates.Heat.Energy.trace_on_list,
                 `QINilpotent.PaperI.Estimates.Heat.Energy.trace_time]) excluded
  checkRoute project `QINilpotent.PaperI.Upper.IntegralList.invert (direct ++ drift) excluded
  let analytic := direct ++ estimates ++ trace ++ drift
  let main := #[`QINilpotent.PaperI.Main.classification,
                `QINilpotent.PaperI.Scaling.riemannian_classification]
  for name in #[`QINilpotent.PaperI.Main.classification_on_groups,
                `QINilpotent.PaperI.Main.lie_classification_on_groups,
                `QINilpotent.PaperI.Main.classification,
                `QINilpotent.PaperI.Main.lie_classification] do
    checkRoute project name (first ++ analytic ++ main) (second ++ excluded)
  checkRoute project `QINilpotent.PaperI.Main.marked_rigidity
    (first ++ analytic) (second ++ excluded)
  checkRoute project `QINilpotent.PaperI.Main.regular_hull
    #[`QINilpotent.PaperI.Hull.Family.smooth_limits] (analytic ++ excluded)
  checkRoute project `QINilpotent.PaperI.Main.least_discrepancy
    #[`QINilpotent.PaperI.Hull.RegularHull.least_discrepancy] (second ++ excluded)
  checkRoute project `QINilpotent.PaperI.Main.moving_agreement
    #[`QINilpotent.PaperI.Moving.moving_smoothing,
      `QINilpotent.PaperI.Moving.Samples.change_iff] (second ++ excluded)
  checkRoute project `QINilpotent.PaperI.Main.threshold #[] (analytic ++ excluded)
  IO.println s!"Checked {total} constants including {proofs} theorems and {priv} private constants."
  IO.println s!"These entries have {project.size} distinct names and {total - project.size} identical repetitions."
  IO.println s!"Axioms in use {used.toList}"

-- A normal module import exposes only the public interface of dependencies.
-- Inspect the complete .olean files, including private declarations and proofs.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← importModules #[{module := `QINilpotent}] {}
  withEnv env audit
