/-
Closure totality, axiom, and full-export coverage gate for exported Lean product entries.

1. `assertCleanClosure` walks the kernel terms of every constant reachable from
   a root inside the project's module prefixes, also following `@[implemented_by]`
   targets, `_unsafe_rec` definitions, and `@[csimp]` replacement targets AND
   equivalence theorems (`Lean.Compiler.CSimp.ext`), and the code that Lean has
   compiled (LCNF), where all replacements are made. Fails elaboration if any
   reachable constant:
   - calls a panic-family constant (`panic`, `outOfBounds`, `sorryAx`, ...) or
     an external `!`-suffixed default-returning accessor (`getElem!`, `set!`, ...);
   - calls an external `unsafe` constant, or a `partial` one (`repeatM`, ...);
   - uses `Lean.Loop.mk` (`while` / `repeat`) or `Lean.Order.fix` (`partial_fixpoint`);
   - is `opaque` / `partial` / `unsafe` or carries `@[implemented_by]` or `@[extern]`
     (unless explicitly listed in `allowedExterns`, or Lean's own `T.ctorIdx`, which reads the tag);
   - is in a module of neither the prefixes nor the toolchain;
   - has no compiled code to read where compiled code calls it;
   - has a reachable `@[csimp]` target or proof depending on non-standard axioms.
   So does an axiom in a module of the prefixes, reachable or not.
2. `assertCleanAxioms` checks via `Lean.collectAxioms` that every root depends
   only on standard Lean well-founded axioms (`propext`, `Classical.choice`,
   `Quot.sound`) — never `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
   or custom axioms.
3. `#assert_all_exports_covered [r1, r2, ...]` / `assertAllExportsCovered` scans
   every constant in the current `Lean.Environment` via `Lean.getExportNameFor?`,
   filters out Lean toolchain modules (`Init`, `Std`, `Lean`, `Lake`), and fails
   elaboration if ANY repository `@[export]` declaration is omitted from the
   audited root list (or if any listed root lacks `@[export]`).

Audits and this file have no `module`, so that Lean loads what all imports keep private (v4.34.1, Lean/Environment.lean:2182).
-/
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.LCNF.PhaseExt

namespace CheckTotal
open Lean

def ownModule (env : Environment) (prefixes : List Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => prefixes.any fun p => p.isPrefixOf m
    | none => false
  | none => true

def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

def isToolchainModule (env : Environment) (roots : List Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => roots.contains m.getRoot
    | none => false
  | none => false

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def lastEndsBang (n : Name) : Bool :=
  match n with
  | .str _ s => s.endsWith "!" || s.endsWith "!Internal"
  | _ => false

def panicFamily : List Name :=
  [``panic, ``panicCore, ``panicWithPos, ``panicWithPosWithDecl, ``outOfBounds, ``sorryAx]

def loopFamily : List Name :=
  [``Lean.Loop.mk, ``Lean.Order.fix, ``Lean.Order.lfp, ``Lean.Order.lfp_monotone,
   ``WellFounded.partialExtrinsicFix, ``WellFounded.partialExtrinsicFix₂, ``WellFounded.partialExtrinsicFix₃]

def extrinsicFamily : List Name :=
  [``WellFounded.extrinsicFix, ``WellFounded.extrinsicFix₂, ``WellFounded.extrinsicFix₃]

structure Audit where
  env : Environment
  prefixes : List Name
  allowedExterns : List Name
  replacements : NameMap (Array Compiler.CSimp.Entry)
  tagImpls : NameSet

structure Scan where
  seen : NameSet := {}
  work : Array Name := #[]
  compiled : NameSet := {}
  code : Array Name := #[]
  sites : Array (Name × Name) := #[]
  opaqueOrUnsafe : Array (Name × String) := #[]
  csimpDecls : Array (Name × Name) := #[]

private abbrev AuditM := ReaderT Audit (StateM Scan)

private def enqueue (n : Name) : AuditM Unit := do
  if !(← get).seen.contains n then
    modify fun s => { s with seen := s.seen.insert n, work := s.work.push n }

private def enqueueCode (n : Name) : AuditM Unit := do
  if !(← get).compiled.contains n then
    modify fun s => { s with compiled := s.compiled.insert n, code := s.code.push n }

private def flag (n : Name) (why : String) : AuditM Unit :=
  modify fun s => if s.opaqueOrUnsafe.contains (n, why) then s else { s with opaqueOrUnsafe := s.opaqueOrUnsafe.push (n, why) }

private def flagCall (n c : Name) : AuditM Unit :=
  modify fun s => if s.sites.contains (n, c) then s else { s with sites := s.sites.push (n, c) }

private def auditedEnv : CoreM Environment := do
  let env ← getEnv
  if env.header.isModule then
    throwError "CheckTotal: {env.mainModule} is a `module` and does not see what its imports keep private. Audit from a file without `module`."
  return env

/-- The replacement that a constant would make as a `csimp` theorem (v4.34.1, Lean/Compiler/CSimpAttr.lean:43). -/
private def replacement? (n : Name) (type : Expr) : Option Compiler.CSimp.Entry :=
  match type.eq? with
  | some (_, .const f us, .const g vs) => if us == vs then some ⟨f, g, n⟩ else none
  | _ => none

/-- Lean writes no `@[local csimp]` into the .olean, so each constant of that form in the audited modules counts as one. -/
private def replacements (env : Environment) (prefixes : List Name) : NameMap (Array Compiler.CSimp.Entry) := Id.run do
  let add (found : NameMap (Array Compiler.CSimp.Entry)) (e : Compiler.CSimp.Entry) :=
    let known := (found.find? e.fromDeclName).getD #[]
    if isToolchainModule env toolchainRoots e.thmName || known.any (·.thmName == e.thmName) then found
    else found.insert e.fromDeclName (known.push e)
  let state := Compiler.CSimp.ext.ext.getState env
  let mut found := (Compiler.CSimp.ext.getState env).map.fold (fun found _ e => add found e) {}
  found := state.scopedEntries.map.fold (fun found _ es => es.foldl add found) found
  return env.constants.fold (init := found) fun found n ci =>
    match replacement? n ci.type with
    | some e => if ownModule env prefixes n then add found e else found
    | none => found

private def binders (n : Nat) : Array Expr :=
  (Array.range n).map fun i => .bvar (n - 1 - i)

/-- The type whose tag `impl` reads, if the tag is the number of the constructor (v4.37.1, Lean/Meta/Constructions/CtorIdx.lean:86-139). -/
private def tagOf? (env : Environment) (impl : Name) : Option InductiveVal := do
  let .defnInfo d ← env.find? impl | none
  let .app (.app (.const ``getObjTagNat _) type) value := d.value.getLambdaBody | none
  let .inductInfo t ← env.find? (← type.getAppFn.constName?) | none
  let arity := t.numParams + t.numIndices + 1
  guard (d.value.getNumHeadLambdas == arity && type.getAppArgs.push value == binders arity)
  guard (t.numCtors > 1 && !t.isUnsafe && !Compiler.LCNF.isRuntimeBuiltinType t.name)
  guard ((← env.find? (mkCasesOnName t.name)).levelParams.length > t.levelParams.length)
  guard (!isExtern env impl && (Compiler.getImplementedBy? env impl).isNone && (getExportNameFor? env impl).isNone)
  return t

private def numbersCtorsOf (env : Environment) (n : Name) (t : InductiveVal) : Bool :=
  match env.find? n with
  | some (.defnInfo d) =>
    let arity := t.numParams + t.numIndices + 1
    let body := d.value.getLambdaBody
    let args := body.getAppArgs
    let fields (c : Name) := match env.find? c with
      | some (.ctorInfo v) => some v.numFields
      | _ => none
    d.safety == .safe && d.value.getNumHeadLambdas == arity && body.getAppFn.isConstOf (mkCasesOnName t.name) &&
      args.extract 0 t.numParams ++ args.extract (t.numParams + 1) (arity + 1) == binders arity &&
      (args.extract (arity + 1)).toList.map (fun b => (some b.getNumHeadLambdas, b.getLambdaBody)) ==
        t.ctors.zipIdx.map fun (c, i) => (fields c, mkRawNatLit i)
  | _ => false

private def isCtorIdx (env : Environment) (n impl : Name) : Bool :=
  (tagOf? env impl).any (numbersCtorsOf env n)

private def tagImpls (env : Environment) (prefixes : List Name) : NameSet :=
  env.constants.fold (init := {}) fun found n _ =>
    match Compiler.getImplementedBy? env n with
    | some impl => if ownModule env prefixes n && isCtorIdx env n impl then found.insert impl else found
    | none => found

private def runsPartial (env : Environment) (n : Name) : Bool :=
  let target := (Compiler.getImplementedBy? env n).getD n
  (env.find? target matches some (.opaqueInfo _)) && env.contains (Compiler.mkUnsafeRecName target)

private def uses (n c : Name) : AuditM Unit := do
  let { env, prefixes, replacements, .. } ← read
  let toolchain := isToolchainModule env toolchainRoots c
  if panicFamily.contains c || loopFamily.contains c || (lastEndsBang c && !ownModule env prefixes c)
      || (toolchain && (runsPartial env c || (env.find? c).any (·.isUnsafe))) then
    flagCall n c
  if !toolchain || replacements.contains c then
    enqueue c

private def stepOne (n : Name) : AuditM Unit := do
  let { env, prefixes, allowedExterns, replacements, tagImpls } ← read
  for e in (replacements.find? n).getD #[] do
    modify fun s => { s with csimpDecls := s.csimpDecls.push (n, e.toDeclName) |>.push (n, e.thmName) }
    uses n e.toDeclName
    enqueue e.thmName
  if isToolchainModule env toolchainRoots n then return
  if !ownModule env prefixes n then
    flag n "outside the audited modules"
    return
  if tagImpls.contains n then return
  let some ci := env.find? n | flag n "not in the environment"
  if Lean.isExtern env n && !allowedExterns.contains n then
    flag n "extern"
  if ci matches .opaqueInfo _ then
    if !(Lean.isExtern env n && allowedExterns.contains n) then
      flag n "opaque/partial"
  else if ci.isUnsafe then
    flag n "unsafe"
  if let some impl := Compiler.getImplementedBy? env n then
    unless isCtorIdx env n impl do
      flag n s!"implemented_by {impl}"
      enqueue impl
  for c in ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    uses n c
  let rec_ := Compiler.mkUnsafeRecName n
  if env.contains rec_ then
    enqueue rec_

/-- The constant that a name of the compiler's was made from: `f` of `f._at_.g.spec_0._redArg`. -/
private def source? (env : Environment) : Name → Option Name
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => if env.contains n then some n else source? env p

private def stepCode (n : Name) : AuditM Unit := do
  let { env, prefixes, .. } ← read
  if !ownModule env prefixes n then
    flag n "outside the audited modules"
    return
  if (env.find? n matches some (.ctorInfo _)) || Lean.isExtern env n then return
  let some { value := .code code, .. } := Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt n
    | flag n "no compiled code"
  let calls := (code.forM (m := StateM NameSet) fun
    | .let { value := .const c .., .. } _ => modify (·.insert c)
    | _ => pure ()).run {} |>.2
  for c in calls do
    if let some source := source? env c then
      if !isToolchainModule env toolchainRoots source then
        enqueue source
      -- The toolchain runs its ranges and `String.contains` on what implements `extrinsicFix`.
      else if panicFamily.contains source || (runsPartial env source && !extrinsicFamily.any (Compiler.getImplementedBy? env · == some source)) then
        flagCall n source
    if !isToolchainModule env toolchainRoots c then
      enqueueCode c

private partial def drain : AuditM Unit := do
  if let some n := (← get).code.back? then
    modify fun s => { s with code := s.code.pop }
    stepCode n
    drain
  else if let some n := (← get).work.back? then
    modify fun s => { s with work := s.work.pop }
    stepOne n
    drain

def assertCleanAxioms (roots : List Name) (allowed : List Name := standardAxioms) : CoreM Unit := do
  let env ← auditedEnv
  let mut bad : Array String := #[]
  for r in roots do
    if (env.find? r).isNone then
      throwError s!"CheckTotal: root constant `{r}` not found"
    let axs ← Lean.collectAxioms r
    let illegal := axs.toList.filter (!allowed.contains ·)
    if !illegal.isEmpty then
      bad := bad.push s!"  {r}: disallowed axioms {illegal}"
  if !bad.isEmpty then
    throwError ("CheckTotal axiom check failed:\n" ++ "\n".intercalate bad.toList)

def assertCleanClosure (roots : List Name) (prefixes : List Name)
    (allowedExterns : List Name := []) (allowedAxioms : List Name := standardAxioms) : CoreM Unit := do
  let env ← auditedEnv
  for r in roots do
    if (env.find? r).isNone then
      throwError s!"CheckTotal: root constant `{r}` not found"
  let audit : Audit := { env, prefixes, allowedExterns, replacements := replacements env prefixes, tagImpls := tagImpls env prefixes }
  let begin : AuditM Unit := do
    env.constants.forM fun n ci => do
      if (ci matches .axiomInfo _) && ownModule env prefixes n then
        flag n "axiom"
    -- An unfolding in the compiler can bring up a toolchain constant that no term names.
    for (f, _) in audit.replacements do
      if isToolchainModule env toolchainRoots f then enqueue f
    for r in roots do
      enqueue r
      enqueueCode r
    drain
  let finalSt := ((begin.run audit).run {}).2
  let mut badCsimp : Array String := #[]
  let mut checkedCsimp : NameSet := {}
  for (orig, target) in finalSt.csimpDecls do
    if !checkedCsimp.contains target then
      checkedCsimp := checkedCsimp.insert target
      let axs ← Lean.collectAxioms target
      let illegal := axs.toList.filter (!allowedAxioms.contains ·)
      if !illegal.isEmpty then
        badCsimp := badCsimp.push s!"  csimp ({orig} -> {target}): disallowed axioms {illegal}"
  if !finalSt.opaqueOrUnsafe.isEmpty || !finalSt.sites.isEmpty || !badCsimp.isEmpty then
    let mut lines : Array String := #[s!"CheckTotal failed for roots {roots}:"]
    for (n, k) in finalSt.opaqueOrUnsafe do
      lines := lines.push s!"  non-total/unsafe declaration: {n} ({k})"
    for (n, c) in finalSt.sites do
      lines := lines.push s!"  banned call site: {n} -> {c}"
    for line in badCsimp do
      lines := lines.push line
    throwError ("\n".intercalate lines.toList)
  assertCleanAxioms roots allowedAxioms

def assertAllExportsCovered (roots : List Name) (toolchain : List Name := toolchainRoots) : CoreM Unit := do
  let env ← auditedEnv
  let rootSet : NameSet := roots.foldl (init := {}) fun s n => s.insert n
  let mut missing : Array String := #[]
  let mut badRoots : Array String := #[]
  for r in roots do
    if (env.find? r).isNone then
      badRoots := badRoots.push s!"  root `{r}` does not exist in environment"
    else if (Lean.getExportNameFor? env r).isNone then
      badRoots := badRoots.push s!"  root `{r}` does not carry @[export]"
  let repoExports := env.constants.fold (init := #[]) fun acc declName _ =>
    match Lean.getExportNameFor? env declName with
    | some expName =>
      if isToolchainModule env toolchain declName then acc
      else acc.push (declName, expName)
    | none => acc
  for (declName, expName) in repoExports do
    if !rootSet.contains declName then
      let modName := (env.getModuleIdxFor? declName).bind (env.header.moduleNames[·.toNat]?)
      missing := missing.push s!"  {declName} (@[export {expName}], module {modName.getD `current})"
  if !missing.isEmpty || !badRoots.isEmpty then
    let mut lines : Array String := #["CheckTotal export coverage failed:"]
    if !missing.isEmpty then
      lines := lines.push "  Uncovered repository @[export] declarations (add them to AdmitGate):"
      lines := lines ++ missing
    if !badRoots.isEmpty then
      lines := lines.push "  Invalid entries in audited export root list:"
      lines := lines ++ badRoots
    throwError ("\n".intercalate lines.toList)

elab "#assert_all_exports_covered" "[" roots:ident,* "]" : command => do
  let resolved ← roots.getElems.toList.mapM fun id =>
    Lean.Elab.Command.liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo id.raw
  Lean.Elab.Command.liftCoreM <| assertAllExportsCovered resolved

end CheckTotal
