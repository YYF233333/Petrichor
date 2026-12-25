import CoreE.Lower
import CoreE.Types
import Front.Build.Emit.Code
import Front.Build.Emit.Lines

/-
The program of one file, from its class and what its bodies do.

Its entries are the functions of the class, the initial values of its variables, `C.class.attach`,
which gives these to a new instance, and one for each thing that the host may enter: `C.extends.m`
for a function, `C.extends.x.get` and `C.extends.x.set` for a variable. What the source keeps from
the host has none.

Nothing in a class runs in a task yet. So each entry takes the context `sync` alone, has no `stop`
exit and needs no check for a planned one (§8.2.3 point 5).
-/

namespace Front.Build.Emit
open Types

/-- An entry that takes the parameters `params` behind its context and `self`. -/
def entry (what : Of) (host : Bool) (params : List (String × CoreK.TyId)) (outputs : List CoreK.TyId)
    (code : Locals → M CoreE.Expr) : M CoreE.EEntry := do
  modify ({ · with vars := #[], labels := #[] })
  let name ← symbol what
  let ctx ← fresh "ctx"
  let self ← fresh "self"
  let xs ← params.mapM fun (x, _) => fresh x
  let params := (ctx, ← type (.named "Ctx" #[])) :: (self, ← selfType) :: xs.zip (params.map (·.2))
  let body ← code { ctx, self, vars := xs.zipIdx.map fun (x, i) => (i, .var x) }
  addContract {
    name, typeParams := #[], inputs := (params.map (·.2)).toArray, outputs := outputs.toArray, ctxs := [.sync], final := host
    delta := if host then none else some true, version := none, exits := #[{ kind := .ok }, { kind := .fault }] }
  let s ← get
  return { name, params, outputs, body, vars := s.vars, labels := s.labels }

def bodyOf (d : DeclId) (role : CoreK.Role) : M (Option Body) :=
  return (← read).checked.bodies.find? fun b => b.id.owner == d && b.id.role == role

def function (f : Func) : M CoreE.EEntry := standing ⟨.decl f.decl, .name 0⟩ do
  let some { vars, code := .block result body, .. } ← bodyOf f.decl .func | stop s!"{f.name} has no body"
  unless result == f.result && f.params.length ≤ vars.length do stop s!"the body of {f.name} is for another function"
  let params ← ((vars.map (·.name)).zip f.params).mapM fun (x, t) => return (x, ← coreType t)
  entry (.code (.func f.name)) false params (← coreResult f.result) fun env =>
    stms vars body env fun _ => return .values []

/-- What a variable without an initial value starts with (§2.2 point 3). -/
def default : Ty → M CoreK.Lit
  | .builtin .bool => return .bool false
  | .builtin .int => return .int 0
  | .builtin .float => return .float 0
  | .builtin .string => return .str ""
  | .builtin .stringName => return .name ""
  | .builtin .nodePath => return .path ""
  | _ => stop "a variable of this type without an initial value is not supported yet"

/-- The initial value of a variable by itself, which counts as a layer of calls (§4.1.3 point 2).
None where the source writes none. -/
def initial (m : Member) : M (Option CoreE.EEntry) := standing ⟨.decl m.decl, .name 0⟩ do
  let some b ← bodyOf m.decl .init | return none
  let .value e := b.code | stop s!"the initial value of {m.name} is no value"
  unless e.type == m.type do stop s!"the initial value of {m.name} has another type"
  return some (← entry (.code (.init m.name)) false [] [← coreType m.type] fun env => kept env e)

/-- Enters the entry with the number `i` on `self`. -/
def enter (env : Locals) (i : Nat) (args : List CoreE.Expr) : M CoreE.Expr :=
  return .op (.direct (.ofNat i)) (.atom (.var env.ctx) :: .atom (.var env.self) :: args) (← here)

/-- Gives each variable its first value, in the order of the source (§5.1.1): that of its entry, which has the
number that stands with it. No expression of the source stands for these steps, so they are at its
declaration (§4.1.3 point 1). -/
def attach (members : List (Member × Option Nat)) : M CoreE.EEntry :=
  entry .attach true [] [] fun env => do
    let codes ← members.mapM fun (m, i) => standing ⟨.decl m.decl, .name 0⟩ do
      let code ← match i with
        | some i => enter env i []
        | none => do owned m.type (.lit (← default m.type))
      assign env (← memberStorage m) code
    return codes.foldr .seq (.values [])

/-- The host calls the `i`-th function. -/
def hostedFunction (f : Func) (i : Nat) : M CoreE.EEntry := do
  let params ← f.params.zipIdx.mapM fun (t, j) => return (s!"a{j}", ← coreType t)
  entry (.host (.call f.name)) true params (← coreResult f.result) fun env => do
    enter env i (← env.exprs (List.range f.params.length))

/-- The host reads and writes the variable. -/
def hostedMember (m : Member) : M (List CoreE.EEntry) := standing ⟨.decl m.decl, .name 0⟩ do
  let t ← coreType m.type
  let get ← entry (.host (.get m.name)) true [] [t] fun env => do
    owned m.type { code := .op (.load (← memberStorage m)) [.atom (.var env.self)] (← here), lent := true }
  let set ← entry (.host (.set m.name)) true [("to", t)] [] fun env => do
    let [to] ← env.exprs [0] | stop "a value to write is missing"
    assign env (← memberStorage m) to
  return [get, set]

/-- The classes, from the class of the file up to `Object`. -/
def classes (name : String) (bases : List String) : List CoreK.TypeDecl :=
  .cls name bases.head? #[] true #[] #[] ::
    (bases.zipIdx.map fun (b, i) => .cls b bases[i + 1]? #[] false #[] #[])

def program : M CoreE.EProgram := do
  let cls := (← read).checked.cls
  if cls.bases.isEmpty then stop "the class extends no class of the engine"
  let decls := classes (← symbol .self) cls.bases
  modify fun s => { s with sigma := { s.sigma with typeDecls := decls.toArray } }
  let callPres ← (← read).library.callPres.mapM (copyPre {})
  modify fun s => { s with sigma := { s.sigma with callPres } }
  -- The run time lays the slots of an instance out in this order.
  for m in cls.members do discard <| standing ⟨.decl m.decl, .name 0⟩ (memberStorage m)
  -- `funcAt` numbers the entries of the functions, which come first.
  let functions ← cls.funcs.mapM function
  let mut initials := []
  let mut numbered := []
  for m in cls.members do
    match ← initial m with
    | some e =>
      numbered := numbered ++ [(m, some (functions.length + initials.length))]
      initials := initials ++ [e]
    | none => numbered := numbered ++ [(m, none)]
  let attach ← attach numbered
  let hosted ← (cls.funcs.zipIdx.filter (·.1.hosted)).mapM fun (f, i) => hostedFunction f i
  let members ← (cls.members.filter (·.reflect)).mapM hostedMember
  return { sigma := (← get).sigma, entries := (functions ++ initials ++ attach :: hosted ++ members.flatten).toArray }

end Emit

/-- The program of a checked file, which Core-K admission has accepted. -/
def emit (c : Checked) : Except Stop Emitted := do
  let wrong {α : Type} (step : String) (x : Except String α) : Except Stop α :=
    x.mapError fun why => { at_ := none, text := s!"{step}: {why}" }
  let library ← wrong "src/ops/library.e" Emit.library.get
  let (p, s) ← (Emit.program.run { checked := c, library }).run {}
  let k ← wrong "Core-E" (CoreE.lowerChecked p.complete)
  wrong "admission" ((CoreK.check k).mapError (·.show))
  let artifact ← wrong "the artifact" (KArtifact.encode k true)
  return { artifact, lines := if c.debug then Emit.Lines.table (KArtifact.u64At artifact 16) s.lines else .empty }

end Front.Build
