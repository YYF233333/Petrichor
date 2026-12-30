module

public import Front.BuiltinNames
public import Front.Build.Generic.Subst
public import Front.Build.Generic.Needs

public section

/-
Generic classes and functions (§2.7.3).

`expanded` gives each instance that a project needs a declaration and a name. A class with type arguments is then a class like
any other, in the script of the generic one. So each has its own static variables (§2.7.3 point 3).
-/

namespace Front.Build.Generic
open Front.Check.Program
open Types

/-! ## The names of instances

A name has the whole identity of each type argument, also where Core-E has one type for two of them, as for an `int` and an
enum of the engine. -/

section
variable (x : Externals) (cs : Classes)

private def declText (d : DeclId) : Option String :=
  match x.libraryType d, cs.all.get? d, cs.enums.get? d, cs.values.get? d with
  | some n, _, _, _ => some n
  | _, some c, _, _ => some (Sym.of c.name .self).text
  | _, _, some (_, e), _ => some e.name
  | _, _, _, some (_, v) => some (Sym.of v.name .self).text
  | _, _, _, _ => none

mutual

/-- Different types have different texts: the names in it are those of `Sym.text`, and none has a bracket. -/
private def typeText : Ty → Option String
  | .void => some "void"
  | .variant => some "Variant"
  | .builtin b => some (builtinText b)
  | .cls (.engine n) ts => return (Sym.engine (x.text n)).text ++ (← argsText ts)
  | .cls (.script d) ts | .iface d ts | .struct_ d ts | .enum_ (.script d) ts => return (← declText x cs d) ++ (← argsText ts)
  | .enum_ (.engine o n) ts => return (Sym.engineEnum (o.map x.text) (x.text n)).text ++ (← argsText ts)
  | .packedScene t => return "PackedScene[" ++ (← typeText t) ++ "]"
  | .option t => return "Option[" ++ (← typeText t) ++ "]"
  | .result a e => return "Result[" ++ (← typeText a) ++ "," ++ (← typeText e) ++ "]"
  | .task t => return "Task[" ++ (← typeText t) ++ "]"
  | .settled t => return "Settled[" ++ (← typeText t) ++ "]"
  | .array t => return "Array[" ++ (← typeText t) ++ "]"
  | .dict k t => return "Dictionary[" ++ (← typeText k) ++ "," ++ (← typeText t) ++ "]"
  | .func async ps qs none r =>
    return (if async then "async" else "func") ++ "[" ++ (← argsText ps) ++ ";" ++ (← argsText qs) ++ ";;" ++ (← typeText r) ++ "]"
  | .func async ps qs (some t) r =>
    return (if async then "async" else "func") ++ "[" ++ (← argsText ps) ++ ";" ++ (← argsText qs) ++ ";" ++ (← typeText t) ++ ";" ++
      (← typeText r) ++ "]"
  | .signal _ ts => return "Signal[" ++ (← argsText ts) ++ "]"
  | .record ns ts => return "record[" ++ ",".intercalate (ns.map x.text) ++ ";" ++ (← argsText ts) ++ "]"
  | .param _ => none

private def argsText : List Ty → Option String
  | [] => some ""
  | t :: ts => return "[" ++ (← typeText t) ++ "]" ++ (← argsText ts)

end

/-- The segment of a name that stands for type arguments, behind `is`. No name of a declaration goes on with a hard keyword
(`Front.Naming`), so the two cannot be taken for a part of one. -/
private def segment (args : List Ty) : Option String :=
  return String.ofList (escape (← argsText x cs args).toList)

end

/-! ## Declarations at type arguments

By the numbers in `Classes.atArgs`. None if something that they rest on is not listed there. -/

section
variable (cs : Classes)

/-- `f`, which is the declaration `decl` where its class or struct has the type arguments `args`. -/
private def funcAt (σ : Subst Unit) (args : List Ty) (f : Func) (decl : DeclId) : Func :=
  { f with decl, toFuncSig := f.toFuncSig.subst σ, typeParams := f.typeParams.drop args.length }

/-- The struct or payload enum `v`, which is the declaration `own` there. -/
private def valueAt (v : DataType) (own : DeclId) (args : List Ty) (name : TypeName) : Option DataType := do
  let σ : Subst Unit := v.typeParams.zip args
  let field (f : ValueField) : Option ValueField := do
    let decl ← cs.at_? f.decl args
    return { f with decl, type := Ty.subst σ f.type }
  match v.layout with
  | .record fs =>
    let fields ← fs.mapM field
    let funcs ← v.funcs.mapM fun f => (cs.at_? f.decl args).map (funcAt σ args f)
    return { type := .struct_ own [], name, layout := .record fields, funcs }
  | .sum cases =>
    let cases ← cases.mapM fun (tag, fs) => do return (tag, ← fs.mapM field)
    return { type := .enum_ (.script own) [], name, layout := .sum cases }

/-- Or what it rests on that is not listed. `names` has those of the classes at type arguments. -/
private def classAt (names : Std.HashMap DeclId TypeName) (c : Class) (args : List Ty) (name : TypeName) : Except Need Class := do
  let σ : Subst Unit := c.typeParams.zip args
  let text (k : TypeName) : String := (Sym.of k .self).text
  let at_ (d : DeclId) (ts : List Ty) : Except Need DeclId :=
    if ts.isEmpty then .ok d else match cs.at_? d ts with
      | some e => .ok e
      | none => .error (d, ts)
  let there (d : DeclId) (ts : List Ty) : Except Need DeclId := at_ d (ts.map (Ty.subst σ))
  let here (d : DeclId) : Except Need DeclId := at_ d args
  let field (m : Check.Program.Member) : Except Need Check.Program.Member := do
    let first := match m.first with
      | .constant e => Initial.constant (exp cs σ e)
      | x => x
    let decl ← here m.decl
    return { m with decl, type := Ty.subst σ m.type, first }
  let fill (f : Fill) : Except Need Fill := do
    let asked ← there f.asked f.askedArgs
    let runs ← there f.runs f.runsArgs
    return { asked, runs, adapt := f.adapt.map (adapt cs σ) }
  let serve (s : Serve) : Except Need Serve := do
    let some (_, ts) := (cs.ifacesAt c).find? fun (i, _) => i.asks.any (·.decl == s.asked) | throw (s.asked, [])
    let s := { s with asked := ← there s.asked ts, read := s.read.map (op cs σ), write := s.write.map (op cs σ) }
    let .member f := s.by_ | return s
    let some (_, ts) := (cs.lineAt c).find? (·.1.decl == f.owner) | throw (f.owner, [])
    let owner ← there f.owner ts
    let decl ← there f.decl ts
    let row := match names.get? owner, cs.items.get? f.decl with
      | some k, some (_, m) => (Sym.of k (.member m.name)).text
      | _, _ => s.rows.1
    return { s with by_ := .member { f with owner, decl, ownerArgs := [] }, rows := (row, row) }
  let decl ← here c.decl
  let outer ← match c.outer with
    | some o => pure (some (← there o (outerArgs cs c)))
    | none => pure none
  let parent ← match c.parent with
    | some (.script b) => pure (some (ClassRef.script (← there b c.parentArgs)))
    | p => pure p
  let implements : List (DeclId × List Ty) ← c.implements.mapM fun (d, ts) => return (← there d ts, [])
  let initializer ← match c.initializer with
    | some d => pure (some (← there d c.initArgs))
    | none => pure none
  let startup ← match c.startup with
    | some d => pure (some (← here d))
    | none => pure none
  let members ← c.members.mapM field
  let statics ← c.statics.mapM field
  let needs ← c.needs.mapM fun d => do
    let some (owner, _) := cs.items.get? d | throw (d, [])
    let some (_, ts) := (cs.lineAt c).find? (·.1.decl == owner) | throw (d, [])
    there d ts
  let funcs ← c.funcs.mapM fun f => return funcAt σ args f (← here f.decl)
  let fills ← c.fills.mapM fill
  let properties := c.properties.map fun r => { r.subst σ with owner := text name }
  let rpcs := c.rpcs.map ({ · with owner := text name })
  let signals ← c.signals.mapM fun s => return { s with decl := ← here s.decl, type := Ty.subst σ s.type }
  let enums ← c.enums.mapM fun e => do
    let own := ((e.name.dropPrefix? (text c.name)).map fun rest => text name ++ rest.toString).getD e.name
    return { e with decl := ← here e.decl, name := own }
  let asks ← c.asks.mapM fun a => return { a with decl := ← here a.decl, type := Ty.subst σ a.type }
  let serves ← c.serves.mapM serve
  return { c with decl, name, outer, parent, implements, initializer, startup, members, statics, needs, funcs, fills
                  properties, signals, rpcs, enums, asks, serves, typeParams := [], parentArgs := [], initArgs := [] }

/-- What stays of a generic class that is the class of its file. The program of a file has to have a class of that name. -/
private def shell (c : Class) : Class :=
  { c with
    parent := (cs.line c).getLast?.bind (·.parent), isAbstract := true, initializer := none, startup := none, implements := []
    members := [], statics := [], enums := [], values := [], signals := [], needs := [], funcs := [], fills := [], serves := []
    properties := [], rpcs := [], typeParams := [], parentArgs := [], initArgs := [] }

end

/-! ## The project -/

/-- The scripts with an own class for each class with type arguments, in place of the generic one. -/
structure Expanded where
  scripts : List Checked
  /-- The declaration in the source for each one of such a class, and the type arguments of the class. -/
  source  : Std.HashMap DeclId Need
  /-- Why nothing stands for a declaration at type arguments (`Listed.why`). -/
  lacks   : DeclId → List Ty → Option String := fun _ _ => none

def Expanded.place (e : Expanded) (p : Out.Place) : Out.Place :=
  let written (d : DeclId) : DeclId := ((e.source.get? d).map (·.1)).getD d
  { p with piece := match p.piece with
    | .decl d => .decl (written d)
    | .body b => .body { b with owner := written b.owner } }

/-- A class or struct at type arguments, and the declarations in it. -/
private structure Placed where
  decl  : DeclId
  args  : List Ty
  name  : TypeName
  parts : List DeclId

/-- `deep` is that of `listed`. -/
def expanded (x : Externals) (deep : Nat) (ready : List Checked) : Expanded :=
  match ready with
  | [] => { scripts := [], source := {} }
  | first :: _ =>
    let cs := first.classes
    let all := listed cs deep (ready.flatMap fun c => c.cls :: c.inner) (ready.flatMap (·.bodies))
    let found : List Need := all.found.toList.flatMap fun (d, args) => args.map (d, ·)
    let plain (c : Class) : Bool := c.typeParams.isEmpty && c.values.all (·.2.typeParams.isEmpty)
    if found.isEmpty && cs.all.values.all plain then
      { scripts := ready, source := {}, lacks := fun d args => all.why cs (within cs d args) } else
    let placed : List Placed := found.filterMap fun (d, args) => do
      let is ← segment x cs args
      match cs.find? d, cs.values.get? d with
      | some c, _ =>
        -- The table of an enum is a static variable with the declaration of the enum.
        let parts := ((c.members ++ c.statics).map (·.decl) ++ c.funcs.map (·.decl) ++ c.signals.map (·.decl) ++
          c.enums.map (·.decl) ++ c.asks.map (·.decl)).eraseDups
        return { decl := d, args, name := { c.name with inner := c.name.inner ++ ["is", is] }, parts }
      | none, some (_, v) =>
        -- The last part of the name is what the run time shows of a struct.
        let inner := v.name.inner.dropLast ++ ["is", is] ++ v.name.inner.getLast?.toList
        return { decl := d, args, name := { v.name with inner }, parts := v.fields.map (·.decl) ++ v.funcs.map (·.decl) }
      | none, none => none
    -- The order of the uses is no part of an artifact.
    let text (p : Placed) : String := (Sym.of p.name .self).text
    let placed := placed.mergeSort fun a b => decide (text a ≤ text b)
    let parts : List ((DeclId × List Ty) × DeclId) := (placed.flatMap fun p => (p.decl :: p.parts).map (·, p.args)).zipIdx.map
      fun (part, i) => (part, { part.1 with path := 0xFFFFFFFF - UInt32.ofNat i })
    let atArgs : Std.HashMap DeclId (List (List Ty × DeclId)) := parts.foldl (init := {}) fun m ((d, args), own) =>
      m.insert d ((args, own) :: m.getD d [])
    let source : Std.HashMap DeclId Need := parts.foldl (init := {}) fun m (part, own) => m.insert own part
    let cs := { cs with atArgs }
    let names : Std.HashMap DeclId TypeName := placed.foldl (init := {}) fun m p =>
      ((cs.at_? p.decl p.args).map (m.insert · p.name)).getD m
    let functions : List (DeclId × Instance) := found.filterMap fun (d, args) => do
      let some (_, .func _) := cs.items.get? d | none
      let n := outerCount cs d
      let decl ← if n == 0 then some d else cs.at_? d (args.take n)
      let is ← segment x cs (args.drop n)
      return (decl, { args := args.drop n, mark := ".is." ++ is })
    let instances : Std.HashMap DeclId (List Instance) :=
      (functions.mergeSort fun a b => decide (a.2.mark ≤ b.2.mark)).foldr (init := {}) fun (d, i) m => m.insert d (i :: m.getD d [])
    let structs : List (DeclId × List Ty × DeclId × DataType) := placed.filterMap fun p => do
      let (home, v) ← cs.values.get? p.decl
      let own ← cs.at_? p.decl p.args
      return (home, p.args, own, ← valueAt cs v own p.args p.name)
    -- A class declares those structs whose type arguments begin with its own.
    let withStructs (c : Class) (args : List Ty) : Class :=
      let own := structs.filterMap fun (home, as, v) => if home == c.decl && args.isPrefixOf as then some v else none
      { c with values := c.values.filter (·.2.typeParams.isEmpty) ++ own }
    let closed (c : Class) : Class × Option Need :=
      if !c.typeParams.isEmpty then (shell cs c, none) else
      let c := withStructs c []
      -- With a base or an interface that is not listed it keeps their type arguments, which `Emit.scriptClass` refuses.
      match classAt cs names c [] c.name with
      | .ok k => (k, none)
      | .error lack => (c, some lack)
    let kept := (cs.all.values.filter fun c => c.typeParams.isEmpty || c.outer.isNone).map closed
    let tried : List (Need × Except Need Class) := placed.filterMap fun p => do
      return ((p.decl, p.args), classAt cs names (withStructs (← cs.find? p.decl) p.args) p.args p.name)
    let made : List Class := tried.filterMap (·.2.toOption)
    -- The classes that could not be made, and what each of them lacks.
    let unmade : List (Need × Need) :=
      kept.filterMap (fun (c, lack) => lack.map fun n => (((c.decl, []) : Need), n)) ++
      tried.filterMap fun
        | (n, .error lack) => some (n, lack)
        | _ => none
    let lacks (d : DeclId) (args : List Ty) : Option String :=
      let (d, args) := ((source.get? d).map fun (from_, outer) => (from_, outer ++ args)).getD (d, args)
      let needs := within cs d args
      all.why cs (needs ++ (unmade.filter (needs.contains ·.1)).flatMap fun (_, d, args) => within cs d args)
    let classes : Classes := { Classes.of (kept.map (·.1) ++ made) with defaults := cs.defaults, instances, atArgs }
    let scripts := ready.map fun c =>
      let own := made.filter (·.decl.file == c.cls.decl.file)
      let bodies := (c.bodies.filter fun b => outerCount cs b.id.owner == 0).map (body classes [])
      let more := (placed.filter (·.decl.file == c.cls.decl.file)).flatMap fun p => c.bodies.filterMap fun b => do
        let (o, _) ← cs.items.get? b.id.owner
        if o != p.decl then none
        let owner ← cs.at_? b.id.owner p.args
        let b := body classes ((scopeOf cs p.decl).zip p.args) b
        return { b with id := { b.id with owner } }
      let e : Expanded := { scripts := [], source }
      { c with
        cls := (closed c.cls).1, inner := (c.inner.filter (·.typeParams.isEmpty)).map (fun k => (closed k).1) ++ own, classes
        bodies := bodies ++ more, uses := c.uses.filter fun d => (classes.find? d).isSome
        loc := fun p => c.loc (e.place p), line := fun p => c.line (e.place p) }
    { scripts, source, lacks }

end Front.Build.Generic
