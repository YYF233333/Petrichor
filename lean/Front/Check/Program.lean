module

public import Ops.Engine
public import Ops.IntBounds
public import Front.Check.Program.Body.Named
public import Front.Check.Program.Early
public import Front.Check.Program.Loads

public section

/- Whole-project checking ends here. A caller that needs diagnostics can stop
before emitting Core-E or linking programs. -/

namespace Front.Check.Program
open Types Out

/-- Why there is no code of a body. -/
def Project.refused (p : Project) (f : File) (r : Refused) : List Problem :=
  match r.diags.filter Diag.isError, r.because with
  | [], some why => [p.rests f.id why]
  | [], none => [{ unsupported := true, at_ := none, text := "The compiler has no code for a part of this script, and no reason." }]
  | ds, _ => ds.map p.problem

/-- The bodies that have an interpretation and the diagnostics of all bodies of one file. -/
structure FileBodies where
  file : File
  bodies : List BodyResult := []
  failed : List Problem := []
  said : List Diag := []

/-- A constructor or accessor can already have been checked for its summary. -/
def Project.inspect (p : Project) (b : BodyId) (t : b.role.Tree) : Check.Inspection b :=
  let known : Option (Check.Inspection b) := (p.inspected.getD b.owner []).findSome? fun ⟨k, run⟩ =>
    if h : k = b then some (h ▸ run) else none
  match known with
  | some run => run
  | none => Check.inspectBody p.view b t

/-- Missing code for a default prevents emission of its file. The field is still
declared, so other scripts can check uses of that field and report their own errors. -/
def Project.defaults (p : Project) (f : File) : Except (List Problem) (List BodyResult) :=
  let fields := (f.cls :: f.inner).flatMap fun c => c.members ++ c.statics
  (fields.filter (·.first matches .default)).mapM fun m => do
    let at_ : Place := ⟨.decl m.decl, .name 0⟩
    let some e := defaultOf (some p.classes) at_ m.type
      | .error [{ unsupported := true, at_ := p.position at_, text := "the default value of this type is not supported yet" }]
    return { id := ⟨m.decl, .init⟩, vars := [], code := .value e, uses := [], said := [] }

def Project.bodies (p : Project) (debug : Bool) (f : File) : FileBodies :=
  let bodies := (f.bodies.map fun b => body p.view b.1 (p.inspect b.1 b.2) (some p.classes) debug) ++ f.named p.view debug
  let initial : FileBodies := match p.defaults f with
    | .ok defaults => { file := f, bodies := defaults }
    | .error errors => { file := f, failed := errors }
  bodies.foldr (init := initial) fun b out =>
    match b with
    | .ok b => { out with bodies := b :: out.bodies, said := b.said ++ out.said }
    | .error r => { out with failed := p.refused f r ++ out.failed, said := r.diags.filter (!·.isError) ++ out.said }

/-- A file is ready for a program if it has no problem. What is said of it beside that decides nothing here (§7.1.2). -/
def Project.checked (p : Project) (selected : FileBodies) (early : List Problem) :
    Except (List Problem) Checked × List Notice :=
  let ⟨f, bodies, failed, said⟩ := selected
  -- That something is not supported is said once at a place, and not where there is an error: a declaration that is not
  -- supported has a body that says so too, and one with an error would not get further without it.
  let among (ps : List Problem) (q : Problem) : Bool := q.unsupported && q.at_.isSome && ps.any (·.at_ == q.at_)
  let problems := failed.filter (!among f.problems ·) ++ early ++ f.problems
  let problems := problems.filter (!among (problems.filter (!·.unsupported)) ·)
  let uses := if problems.isEmpty then f.uses p.view bodies else []
  -- A class without a tree can be named without an error, and it has no program that this one could go by.
  let broken := uses.find? fun d => (p.view.decl? d).any (·.skipped)
  let problems := problems ++ broken.toList.map fun d => p.rests f.id (.syntax d.file)
  let checked := if !problems.isEmpty then .error problems else do
    return { cls := f.cls, inner := f.inner, classes := p.classes, bodies := bodies.map (·.toBody)
             uses, loc := locOf p.view, line := fun at_ => (p.position at_).map (·.line) }
  (checked, heard p.view p.position p.span f.ignored (f.said ++ said) problems)

private def objectType (t : Ty) : Bool :=
  Check.Builtin.Host.isObject (match t with | .option u => u | u => u)

/-- The same rules are applied to the loaded method by the game (§8.2.2). -/
private def methodCall (v : DeclView) (row : Lean.Name) (ps : List Ty) (t : Ty) :
    Except String (Option MethodCall) := do
  let .num (.num way cls) key := row | return none
  unless [`engine.call, `engine.try, `engine.get, `engine.set].contains way do return none
  let (c, x) := (cls.toUInt32, key.toUInt32)
  let (m, ranges) ← match way, v.fact (.hostMember (.cls (.engine c)) x) with
    | `engine.get, some (_, .prop _ _ (some a) _ _) | `engine.set, some (_, .prop _ _ _ (some a) _) =>
      pure (a.name, none :: a.ranges)
    | `engine.call, some (_, .method f) | `engine.try, some (_, .method f) =>
      let receiver := if f.static then [] else [none]
      pure (x, receiver ++ f.params.map (·.range) ++ f.rest.toList.map fun _ => none)
    | _, _ => throw s!"{v.text c} has no binding for {v.text x} that the compiler can call"
  let member := s!"{v.text c}.{v.text m}"
  let tried := way == `engine.try
  unless ps.length == ranges.length do throw s!"{member} is called with other operands than it has"
  let checks := (ps.zip ranges).zipIdx.filterMap fun ((p, range), i) =>
    if Ops.Engine.needsAlive (objectType p) (p matches .option _) then some (i, ArgumentCheck.alive)
    else range.map fun r => (i, .fits r.bounds)
  let failure := if tried then some "failed"
    else if Ops.Engine.nullFault tried (objectType t) (t matches .option _) then some "null" else none
  return some { name := (if tried then "engine.try." else "engine.call.") ++ member, checks, failure }

private def externals (v : DeclView) : Externals where
  text := v.text
  plainEnum := v.hier.isPlainEnum
  engineBase n := do
    let h ← v.fact (.hostClass (.engine n))
    match h.base with
    | none => some none
    | some (.engine b) => some (some b)
    | some (.script _) => none
  methodCall := methodCall v
  libraryType d := do
    if d.file != 0 then none else
    let .library n ← v.typeSym? d | none
    return n

/-- Check the scripts and their scenes against the same snapshot. -/
def check (host : DeclView) (s : Snapshot) : Analysis :=
  let p := project host s
  -- A base in another file can fill a slot before an initializer in this one reads it.
  let selected := p.files.map (·.map (p.bodies s.debug))
  let checked := selected.filterMap (·.toOption)
  let early := p.early (checked.flatMap (·.bodies))
  let cycles := Loads.cycles p (checked.map fun f => (f.file, f.bodies))
  let files : List (String × Except (List Problem) Checked × List Notice) := (s.scripts.zip selected).map fun (source, file) => (source.path, match file with
    | .ok x => p.checked x (early x.file ++ cycles x.file.id)
    -- Of a file without a tree nothing else is known.
    | .error problems => (.error problems, []))
  { externals := externals p.view, debug := s.debug, position := p.position, excerpt := p.excerpt, files, scenes := p.scenes }

end Front.Check.Program
