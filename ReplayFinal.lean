import Lean
import Lean.Replay

/-! Kernel replay of the full project, alternate presentation and limit proof. -/
open Lean
namespace FinalReplay

def project (n : Name) : Bool :=
  #[`FourCheck520,`FourYes520,`Reject520,`GroupMetric,`GroupAudit,`ExtraContext,`FourLift520,`PinLedger,`ResidualAudit,`NoRaw520,`Corner520,`Supply520,`Budget520,`ReserveAudit,`UniformAudit,`Resolve521,`Reindex521,`Joint521,`Pool521,`Controls521,`Checked521,`Incidence522,`SixExample522,`Color522,`Shift522,`Select522,`Bound541,`Finite522,`Walsh523,`Layout523,`Duplicates523,`ByGate523,`Flip523,`Offset523,`Trade523,`Bound391,`Finite523,`Derivative523,`Sparse524,`Lift524,`Repair524,`Sharp524,`Clash524,`Trade524,`Bound361,`Finite524,`Trace525,`Reach525,`Requests525,`Error525,`Group525,`Price525,`Trade525,`Bound316,`Finite525,`Pad526,`Pins526,`Dag526,`Free526,`Pass526,`Endpoint526,`Exact526,`Length526,`Final526,`Plain526].contains n || (`MCSP613).isPrefixOf n

def targets : Array Name := #[
  `MCSP613.minimum_liminf, `MCSP613.minG_spec, `MCSP613.branchClaim,
  `MCSP613.visibilityClaim, `MCSP613.decision_exists, `Trade525.tradeoff,
  `Select522.direct12, `Bound316.core, `Bound316.minimum_liminf,
  `Bound316.mcsp316, `Bound316.family_liminf, `Finite525.all112,
  `Finite525.all1792, `Pad526.earlier, `Pad526.settled,
  `Pad526.solve_iff, `Pad526.unique_solution, `Pad526.eval_iff,
  `Pad526.earlier_extend, `Pad526.read_extend, `Pad526.pad_ordered,
  `Pad526.restrict, `Pad526.pad_eval, `Pad526.yes_iff,
  `Pins526.pin_order, `Pins526.subst_order, `Pins526.pin_read,
  `Pins526.subst_run, `Pins526.subst_eval, `Pins526.signed,
  `Pins526.rename, `Pins526.fix, `Dag526.ordered_acyclic,
  `Dag526.grow, `Dag526.key_lt, `Dag526.key_injective,
  `Dag526.sort_gates, `Dag526.ordered_rename, `Dag526.read_wire,
  `Dag526.solve_rename, `Dag526.acyclic_unique, `Dag526.normalise,
  `Dag526.iff_ordered, `Dag526.generator, `Free526.cost_le,
  `Free526.unary, `Free526.earlier, `Free526.later,
  `Free526.represent, `Free526.exact_cost, `Free526.compress,
  `Pass526.eliminate, `Pass526.minimum, `Pass526.ratio,
  `Pass526.small_description, `Pass526.floor_tend, `Pass526.eventually_below,
  `Pass526.floor_strict, `Pass526.family_liminf, `Pass526.minimum_liminf,
  `Endpoint526.range, `Endpoint526.strictly_below, `Endpoint526.finite_bound,
  `Endpoint526.covers_floor, `Endpoint526.squeeze, `Endpoint526.gap351,
  `Endpoint526.gap513, `Exact526.small_iff, `Exact526.free_iff,
  `Exact526.slice, `Exact526.injective_code, `Exact526.code_room,
  `Exact526.has_slice, `Exact526.restrict, `Exact526.transfer,
  `Exact526.paid, `Exact526.full_exists, `Exact526.least_spec,
  `Exact526.compare, `Exact526.relabel, `Length526.scale_tend,
  `Length526.small_field, `Length526.scale_le, `Length526.paid_ratio,
  `Length526.paid_code, `Length526.full_uniform, `Length526.family,
  `Length526.variable_liminf, `Length526.fixed_uniform, `Final526.fixed,
  `Final526.full, `Final526.realised, `Final526.pointwise,
  `Final526.rejects, `Final526.accepts, `Final526.finite317,
  `Final526.full317, `Final526.toy317, `Plain526.pin,
  `Plain526.decode_read, `Plain526.selected, `Plain526.literal,
  `Plain526.positive, `Plain526.zero_difference, `Plain526.full]

-- Compare the actual declarations, including proof and definition bodies.
def sameInfo : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | .inductInfo a, .inductInfo b =>
    a.toConstantVal == b.toConstantVal && a.numParams == b.numParams &&
    a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
    a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | _, _ => false

def checkRoutes (env : Environment) : IO Unit := do
  for n in targets do
    unless (env.toKernelEnv.find? n).isSome do throw (IO.userError s!"Missing target {n}")
  let (_, orig) := ((CollectAxioms.collect `Bound316.minimum_liminf).run env).run {}
  let (_, alt) := ((CollectAxioms.collect `Final526.full).run env).run {}
  let (_, fixd) := ((CollectAxioms.collect `Final526.fixed).run env).run {}
  let (_, both) := ((CollectAxioms.collect `Length526.variable_liminf).run env).run {}
  for n in #[`MCSP613.minG_spec, `Trade525.tradeoff, `Select522.direct12,
             `Trade524.nonneg, `MCSP613.blocks_tend] do
    unless orig.visited.contains n && alt.visited.contains n && fixd.visited.contains n &&
           both.visited.contains n do throw (IO.userError s!"Missing common ingredient {n}")
    IO.println s!"Both derivations use {n}."
  for n in #[`Bound316.minimum_liminf, `Bound316.core, `Bound316.floor_tend,
             `Bound316.ratio, `Bound316.family_liminf, `Bound316.mcsp316,
             `Bound361.minimum_liminf, `MCSP613.minimum_liminf, `MCSP613.optimal_tradeoff,
             `MCSP613.exists_optimal, `Endpoint526.toy, `Final526.finite317] do
    if alt.visited.contains n || fixd.visited.contains n || both.visited.contains n then
      throw (IO.userError s!"Unexpected dependency {n}")
    IO.println s!"New asymptotic results bypass {n}."
  for n in #[`Pass526.minimum, `Pass526.eliminate, `Pass526.ratio, `Pass526.floor_tend,
             `Pass526.small_description, `Free526.exact_cost, `Dag526.iff_ordered,
             `Dag526.normalise, `Dag526.sort_gates, `Pad526.pad_eval, `Pad526.solve_iff] do
    unless alt.visited.contains n && fixd.visited.contains n do
      throw (IO.userError s!"Missing DAG or limit dependency {n}")
    IO.println s!"Both new uniform theorems use {n}."
  for n in #[`Exact526.has_slice, `Exact526.slice, `Pins526.fix, `Length526.small_field,
             `Length526.scale_le, `Length526.scale_tend] do
    unless alt.visited.contains n && both.visited.contains n do
      throw (IO.userError s!"Missing threshold dependency {n}")
    IO.println s!"Both variable-threshold proofs use {n}."
  unless both.visited.contains `Exact526.full_exists && both.visited.contains `Exact526.injective_code do
    throw (IO.userError "Missing existence or encoding proof")
  IO.println "Verified dependencies for the DAG, threshold and asymptotic statements."

def check : IO Unit := do
  initSearchPath (← findSysroot)
  unless Lean.versionString == "4.19.0" do
    throw (IO.userError s!"Expected Lean 4.19.0, found {Lean.versionString}")
  searchPathRef.modify fun paths => paths ++ [System.FilePath.mk "."]
  let full ← importModules #[{module := `Plain526}] {} 0
  let names := full.header.moduleNames
  unless names.contains `MCSP613.Selection do throw (IO.userError "Missing the Selection module")
  let data := full.header.moduleData
  unless names.size == data.size do throw (IO.userError "Inconsistent module metadata")
  let mut deps : Array Import := #[]
  let mut work : Array (Name × ModuleData) := #[]
  for name in names, m in data do
    if project name then
      work := work.push (name, m)
      for dep in m.imports do
        if !project dep.module && !deps.any (fun d => d.module == dep.module) then
          deps := deps.push dep
  let base ← importModules deps {} 0
  if base.header.moduleNames.any project then
    throw (IO.userError "The starting environment already imports part of the project")
  -- Only this checked kernel state is carried between project modules.
  let mut kernel := base.toKernelEnv
  let mut modules : NameSet := {}
  let mut seen : NameSet := {}
  let mut nm := 0
  let mut count := 0
  let mut repeats := 0
  let mut ignoredUnsafe := 0
  let mut ignoredPartial := 0
  IO.println "Replaying the audit modules and all imported MCSP613 modules."
  for (name, m) in work do
    if modules.contains name then throw (IO.userError s!"Module repeated: {name}")
    for dep in m.imports do
      if project dep.module && !modules.contains dep.module then
        throw (IO.userError s!"{name} precedes its dependency {dep.module}")
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut normalized : NameSet := {}
    for ci in m.constants do
      if ci.isUnsafe then
        ignoredUnsafe := ignoredUnsafe + 1
        continue
      if ci.isPartial then
        ignoredPartial := ignoredPartial + 1
        continue
      let n := ci.name
      if ci.isAxiom then throw (IO.userError s!"Unexpected project axiom: {n}")
      if ci.type.hasSorry || (ci.value? true).any (fun e => e.hasSorry) then
        throw (IO.userError s!"Placeholder in {n}")
      if let some prior := kernel.find? n then
        -- Some modules emit the same equation theorem under the same full
        -- name. Compare both type and proof with the previously checked entry.
        unless seen.contains n do throw (IO.userError s!"External name collision: {n}")
        match ci, prior with
        | .thmInfo a, .thmInfo b =>
          unless a == b do throw (IO.userError s!"Different proof for repeated {n}")
        | _, _ => throw (IO.userError s!"Repeated non-theorem: {n}")
        repeats := repeats + 1
        continue
      if seen.contains n || batch.contains n then
        throw (IO.userError s!"Unexpected duplicate in {name}: {n}")
      let key := privateToUserName n
      if normalized.contains key then
        throw (IO.userError s!"Intra-module private name collision in {name}: {key}")
      normalized := normalized.insert key
      batch := batch.insert n ci
    -- Lean 4.19.0 keeps an elaborator index keyed by privateToUserName.
    -- Starting a fresh elaborator view per module prevents cross-module key
    -- collisions. Every declaration retains its full name and all kernel checks.
    let replayed ← (Environment.ofKernelEnv kernel).replay batch
    kernel := replayed.toKernelEnv
    for (n, ci) in batch.toList do
      let some got := kernel.find? n
        | throw (IO.userError s!"Kernel is missing {n} after replaying {name}")
      unless sameInfo ci got do throw (IO.userError s!"Changed declaration: {n}")
      seen := seen.insert n
      count := count + 1
    modules := modules.insert name
    nm := nm + 1
  unless modules.contains `GroupMetric && modules.contains `GroupAudit &&
         modules.contains `Budget520 && modules.contains `MCSP613.Selection &&
         nm == work.size && nm == 127 && count > 0 do
    throw (IO.userError s!"Unexpected replay coverage: {nm} modules, {count} declarations")
  IO.println s!"Repeated theorem entries compared with kernel proofs: {repeats}."
  IO.println s!"Excluded by Lean replay: {ignoredUnsafe} unsafe, {ignoredPartial} partial."
  -- Share one dependency traversal across all safe, total project declarations.
  let checked := Environment.ofKernelEnv kernel
  checkRoutes checked
  let action : CollectAxioms.M Unit := do
    for n in seen do CollectAxioms.collect n
  let (_, ax) := (action.run checked).run {}
  for a in ax.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throw (IO.userError s!"Unexpected transitive axiom: {a}")
  IO.println s!"Transitive axioms: {ax.axioms.toList}."
  for n in targets do
    unless seen.contains n do throw (IO.userError s!"Target was not replayed: {n}")
    let some (.thmInfo _) := kernel.find? n
      | throw (IO.userError s!"Missing theorem: {n}")
  for n in targets do IO.println s!"Kernel replay passed for {n}"
  IO.println s!"PASS - {nm} modules, {count} distinct safe total declarations, {targets.size} target theorems."

end FinalReplay

def main : IO Unit := FinalReplay.check
