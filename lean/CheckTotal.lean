/-
Closure totality and axiom gate for exported Lean product entries.

Walks the kernel terms of every constant reachable from a root inside the
project's module prefixes, also following `@[implemented_by]` targets,
`_unsafe_rec` definitions, and `@[csimp]` replacement targets AND equivalence
theorems (`Lean.Compiler.CSimp.ext`). Fails elaboration if any reachable
constant:
- calls a panic-family constant (`panic`, `outOfBounds`, `sorryAx`, ...) or
  an external `!`-suffixed default-returning accessor (`getElem!`, `set!`, ...);
- uses `Lean.Loop.mk` (`while` / `repeat` without termination proof);
- is `opaque` / `partial` / `unsafe` or carries `@[implemented_by]` or `@[extern]`
  (unless explicitly listed in `allowedExterns`).
-/
import Lean

namespace CheckTotal
open Lean

def ownModule (env : Environment) (prefixes : List Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => prefixes.any fun p => p.isPrefixOf m
    | none => false
  | none => true

def lastEndsBang (n : Name) : Bool :=
  match n with
  | .str _ s => s.endsWith "!" || s.endsWith "!Internal"
  | _ => false

def panicFamily : List Name :=
  [``panic, ``panicCore, ``panicWithPos, ``panicWithPosWithDecl, ``outOfBounds, ``sorryAx]

def loopFamily : List Name := [``Lean.Loop.mk]

structure Scan where
  seen : NameSet := {}
  sites : Array (Name × Name) := #[]
  opaqueOrUnsafe : Array (Name × String) := #[]

partial def walk (env : Environment) (prefixes : List Name) (allowedExterns : List Name)
    (n : Name) : StateM Scan Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let some ci := env.find? n | return
  if !ownModule env prefixes n then return
  if Lean.isExtern env n && !allowedExterns.contains n then
    modify fun s => { s with opaqueOrUnsafe := s.opaqueOrUnsafe.push (n, "extern") }
  let kind : Option String :=
    match ci with
    | .opaqueInfo _ => if Lean.isExtern env n && allowedExterns.contains n then none else some "opaque/partial"
    | .axiomInfo _ => some "axiom"
    | _ => if ci.isUnsafe then some "unsafe" else none
  if let some k := kind then
    modify fun s => { s with opaqueOrUnsafe := s.opaqueOrUnsafe.push (n, k) }
  if let some impl := Compiler.getImplementedBy? env n then
    modify fun s => { s with opaqueOrUnsafe := s.opaqueOrUnsafe.push (n, s!"implemented_by {impl}") }
    walk env prefixes allowedExterns impl
  if let some cs := (Lean.Compiler.CSimp.ext.getState env).map.find? n then
    walk env prefixes allowedExterns cs.toDeclName
    walk env prefixes allowedExterns cs.thmName
  let body? : Option Expr :=
    match ci with
    | .defnInfo d => some d.value
    | .opaqueInfo d => some d.value
    | .thmInfo d => some d.value
    | _ => none
  if let some body := body? then
    for c in body.getUsedConstants do
      if panicFamily.contains c || loopFamily.contains c || (lastEndsBang c && !ownModule env prefixes c) then
        modify fun s => { s with sites := s.sites.push (n, c) }
      walk env prefixes allowedExterns c
  let rec_ := Name.str n "_unsafe_rec"
  if (env.find? rec_).isSome then
    walk env prefixes allowedExterns rec_

def assertCleanClosure (roots : List Name) (prefixes : List Name)
    (allowedExterns : List Name := []) : CoreM Unit := do
  let env ← getEnv
  let mut st : Scan := {}
  for r in roots do
    if (env.find? r).isNone then
      throwError s!"CheckTotal: root constant `{r}` not found"
    let ((), st') := (walk env prefixes allowedExterns r).run st
    st := st'
  if !st.opaqueOrUnsafe.isEmpty || !st.sites.isEmpty then
    let mut lines : Array String := #[s!"CheckTotal failed for roots {roots}:"]
    for (n, k) in st.opaqueOrUnsafe do
      lines := lines.push s!"  non-total/unsafe declaration: {n} ({k})"
    for (n, c) in st.sites do
      lines := lines.push s!"  banned call site: {n} -> {c}"
    throwError ("\n".intercalate lines.toList)

end CheckTotal
