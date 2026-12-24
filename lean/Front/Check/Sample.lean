import Front.Check.Form
import Front.Check.Fit
import Language.Words

/-
`LibraryCheck` builds one entry for each operation and checks it with `Check.Fit`.
-/

namespace Check.Sample
open Types CoreK Out

def builtinName : Builtin → String
  | .bool => "bool" | .int => "int" | .float => "float" | .string => "String" | .stringName => "StringName" | .nodePath => "NodePath"
  | .bareArray => "Array" | .bareDict => "Dictionary" | .bareSignal => "Signal" | .bareCallable => "Callable"
  | .aabb => "AABB" | .rid => "RID"
  | b => (reprStr b).replace "Types.Builtin." "" |>.capitalize

mutual

/-- A class of a script counts as one that nobody has to release, one of the engine as a
RefCounted, and a struct as one of plain values. -/
def weight : Ty → Emit.Weight
  | .builtin b =>
    if [.string, .stringName, .nodePath].contains b || (b.elem?).isSome then { owns := true }
    else if [.bareArray, .bareDict, .bareSignal, .bareCallable].contains b then .handle
    else {}
  | .variant | .func .. | .task _ | .param _ => .handle
  | .signal .. => { owns := true }
  | .cls (.engine _) _ | .iface .. | .packedScene _ => { owns := true, object := true, seen := true }
  | .array t | .settled t => { owns := true, seen := (weight t).seen }
  | .dict a b => { owns := true, seen := (weight a).seen || (weight b).seen }
  | .option t => weight t
  | .result a b => (weight a).with (weight b)
  | .record _ ts => weights ts
  | _ => {}

/-- Of a value with these parts. -/
def weights : List Ty → Emit.Weight
  | [] => {}
  | t :: ts => (weight t).with (weights ts)

end

def names : Names where
  host c := match c with | .engine n => Front.words.getD n.toNat s!"Engine{n}" | .script d => s!"Script{d.file}_{d.path}"
  decl d := if d == Front.conversionError then "ConversionError" else s!"Script{d.file}_{d.path}"
  enum d := s!"Enum{d.file}_{d.path}"
  param p := s!"X{p.idx}"
  builtin := builtinName
  -- A class of the engine has its name here too, as its requests are called by it.
  field n := match Front.words[n.toNat]? with | some x => if x.front.isUpper then x else s!"x{n}" | none => s!"x{n}"
  own what d := s!"{what}.Script{d.file}_{d.path}"
  weight
  parts _ := []

#guard ((names.ids [.builtin .string, .builtin .int, .builtin .bool]).run {}).1 == [2, Emit.intId, Emit.boolId]

/-- Parameters of the types, with their names. -/
def inputs : (ts : List Ty) → W (List (CoreE.EVar × TyId) × Vals ts)
  | [] => pure ([], .nil)
  | t :: ts => do
    let i ← names.id t
    let x ← modifyGet (·.fresh "x" i)
    let (ps, vs) ← inputs ts
    return ((x, i) :: ps, .cons (.ofVar t x i) vs)

/-- The entry that gives back what `m` makes of its parameters, and any failure of `Check.Fit`. -/
def written {ps : List Ty} {t : Ty} (m : Vals ps → W (Val t)) :
    CoreE.EProgram × Option String :=
  let act : W (List (CoreE.EVar × TyId) × TyId × Code) := do
    let c ← modifyGet fun w => let (c, tables) := w.tables.named "Ctx"; (c, { w with tables })
    let ctx ← modifyGet (·.fresh "ctx" c)
    modify ({ · with ctx })
    let (xs, vs) ← inputs ps
    let j ← names.id t
    let outer ← modifyGet (·.start)
    let b ← (← m vs).give outer .none
    return ((ctx, c) :: xs, j, b.code)
  let ((xs, j, code), w) := act {}
  let outputs := if t = .void then [] else [j]
  let d : DraftEntry := { name := "f", params := xs, outputs, body := w.finish (if t = .void then .seq code (.ret []) else .ret [code])
                          vars := w.vars.mapIdx fun i n => s!"{n}_{i}", labels := w.labels }
  let (a, T) := w.tables.named "T"
  let (b, T) := T.named "E"
  let (sum, T) := T.type (.sum #[("Ok", #[("", a)]), ("Err", #[("", b)])]) {}
  let (_, T) := T.raiser "SlotEmpty"
  let k : Contract := { name := "f", typeParams := #[], inputs := (xs.map (·.2)).toArray, outputs := outputs.toArray, delta := some false
                        version := none, exits := #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩] }
  let sigma : Program := { types := T.types, typeDecls := #[.data "Result" #["T", "E"] sum], storages := T.storages.rows
                           prims := T.prims.rows, requests := T.requests.rows, contracts := T.contracts.rows.push k
                           insts := T.insts.rows, entries := #[] }
  match d.entry? with
  | none => ({ sigma, entries := #[] }, some "the code has a gap")
  | some e =>
    match T.entries.toList.mapM (·.entry?) with
    | none => ({ sigma, entries := #[e] }, some "the code of a lambda has a gap")
    | some inner =>
      let p : CoreE.EProgram := { sigma, entries := #[e] ++ inner }
      match Fit.program p fun _ i => (T.weight i).owns with
      | .ok _ => (p, none)
      | .error why => (p, some why)

end Check.Sample
