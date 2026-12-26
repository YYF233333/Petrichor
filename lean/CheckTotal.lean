/-
Closure totality, axiom, and full-export coverage gate for exported Lean product entries.

1. `assertCleanClosure` walks the kernel terms of every constant reachable from
   a root inside the project's module prefixes, also following `@[implemented_by]`
   targets, `_unsafe_rec` definitions, and `@[csimp]` replacement targets AND
   equivalence theorems (`Lean.Compiler.CSimp.ext`). Fails elaboration if any
   reachable constant:
   - calls a panic-family constant (`panic`, `outOfBounds`, `sorryAx`, ...) or
     an external `!`-suffixed default-returning accessor (`getElem!`, `set!`, ...);
   - calls an external `unsafe` constant;
   - uses `Lean.Loop.mk` (`while` / `repeat` without termination proof);
   - is `opaque` / `partial` / `unsafe` or carries `@[implemented_by]` or `@[extern]`
     (unless explicitly listed in `allowedExterns`);
   - is in a module of neither the prefixes nor the toolchain;
   - has a reachable `@[csimp]` target or proof depending on non-standard axioms.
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

def loopFamily : List Name := [``Lean.Loop.mk]

structure Scan where
  seen : NameSet := {}
  work : Array Name := #[]
  sites : Array (Name × Name) := #[]
  opaqueOrUnsafe : Array (Name × String) := #[]
  csimpDecls : Array (Name × Name) := #[]

private def enqueue (n : Name) : StateM Scan Unit := do
  let st ← get
  if !st.seen.contains n then
    set { st with seen := st.seen.insert n, work := st.work.push n }

private def flag (n : Name) (why : String) : StateM Scan Unit :=
  modify fun s => { s with opaqueOrUnsafe := s.opaqueOrUnsafe.push (n, why) }

private def auditedEnv : CoreM Environment := do
  let env ← getEnv
  if env.header.isModule then
    throwError "CheckTotal: {env.mainModule} is a `module` and does not see what its imports keep private. Audit from a file without `module`."
  return env

private def stepOne (env : Environment) (prefixes : List Name) (allowedExterns : List Name)
    (n : Name) : StateM Scan Unit := do
  if isToolchainModule env toolchainRoots n then return
  if !ownModule env prefixes n then
    flag n "outside the audited modules"
    return
  let some ci := env.find? n | flag n "not in the environment"
  if Lean.isExtern env n && !allowedExterns.contains n then
    flag n "extern"
  let kind : Option String :=
    match ci with
    | .opaqueInfo _ => if Lean.isExtern env n && allowedExterns.contains n then none else some "opaque/partial"
    | .axiomInfo _ => some "axiom"
    | _ => if ci.isUnsafe then some "unsafe" else none
  if let some k := kind then
    flag n k
  if let some impl := Compiler.getImplementedBy? env n then
    flag n s!"implemented_by {impl}"
    enqueue impl
  if let some cs := (Lean.Compiler.CSimp.ext.getState env).map.find? n then
    modify fun s => { s with csimpDecls := s.csimpDecls.push (n, cs.toDeclName) |>.push (n, cs.thmName) }
    if panicFamily.contains cs.toDeclName || loopFamily.contains cs.toDeclName then
      modify fun s => { s with sites := s.sites.push (n, cs.toDeclName) }
    if let some cci := env.find? cs.toDeclName then
      if cci.isUnsafe then
        flag cs.toDeclName s!"unsafe csimp target of {n}"
    enqueue cs.toDeclName
    enqueue cs.thmName
  let body? : Option Expr :=
    match ci with
    | .defnInfo d => some d.value
    | .opaqueInfo d => some d.value
    | .thmInfo d => some d.value
    | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => none
  if let some body := body? then
    for c in body.getUsedConstants do
      if panicFamily.contains c || loopFamily.contains c || (lastEndsBang c && !ownModule env prefixes c) then
        modify fun s => { s with sites := s.sites.push (n, c) }
      if !isToolchainModule env toolchainRoots c then
        enqueue c
      else if (env.find? c).any (·.isUnsafe) then
        modify fun s => { s with sites := s.sites.push (n, c) }
  let rec_ := Name.str n "_unsafe_rec"
  if (env.find? rec_).isSome then
    enqueue rec_

private def drain (env : Environment) (prefixes : List Name) (allowedExterns : List Name) :
    Nat → StateM Scan Bool
  | 0 => do return (← get).work.isEmpty
  | fuel + 1 => do
    let st ← get
    if h : st.work.size = 0 then
      return true
    else
      let n := st.work[st.work.size - 1]
      set { st with work := st.work.pop }
      stepOne env prefixes allowedExterns n
      drain env prefixes allowedExterns fuel

def assertCleanAxioms (roots : List Name) (allowed : List Name := standardAxioms) : CoreM Unit := do
  let env ← getEnv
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
  let mut st : Scan := {}
  for r in roots do
    if (env.find? r).isNone then
      throwError s!"CheckTotal: root constant `{r}` not found"
    let ((), st') := (enqueue r).run st
    st := st'
  let maxSteps := env.constants.fold (init := 1) fun acc _ _ => acc + 1
  let (finished, finalSt) := (drain env prefixes allowedExterns maxSteps).run st
  if !finished then
    throwError "CheckTotal: internal traversal fuel exhausted"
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
