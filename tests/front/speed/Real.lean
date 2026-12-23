import Front.InputDecode
import Front.Transcript
import Front.Text
import Front.Check.Sample
import Slice

/-!
The slice of `Slice.lean` on the bodies of real projects.

    cd lean && lake exe front-real [--errors] <transcript> ...

A transcript is what C++ answers about a project, and the folder beside it has the trees of
its files (lean/FrontCheck.lean). First every header is worked out, each once and when it is
first asked for, with the types that are not written among them. Then each body goes through
the slice, twenty times, and the least time counts. For each project:

- the headers: how many answers, and the time for all of them;
- the bodies: their nodes, and what the checker found out of them. A node is known if it has a
  type, or stands for a type or a function; of the statements no node counts. The rest is
  what no part does yet, and all that has no type for that reason;
- the nanoseconds a node of all nodes, known or not;
- the errors, and apart from them the places where a part is missing (`--detail` says which);
- how many functions the checker has done whole, so with no part missing, and how many each part
  is still missing in. These go through `Walk.body` alone, and `--errors` has their errors with
  `walk:` before them.

Facts come through the bytes of Front.Wire, as from C++ but without the call; with
`--facts-ready` each is decoded once and remembered, to show what the bytes cost.
-/

open Front Check Types Out
open CoreK (Role)

deriving instance Hashable for CoreK.Role
deriving instance Hashable for HostRef
deriving instance Hashable for Front.Fact
deriving instance Hashable for Front.Part
deriving instance Hashable for BodyId
deriving instance Hashable for Front.Item

@[inline] unsafe def recall {Q : Type} [DecidableEq Q] [Hashable Q] {A : Q → Type} (ref : IO.Ref (Std.HashMap Q (Sigma A))) (q : Q)
    (work : Unit → BaseIO (A q)) : BaseIO (A q) := do
  match (← ref.get)[q]? with
  | some ⟨p, a⟩ => if h : p = q then return h ▸ a else work ()
  | none =>
    let a ← work ()
    ref.modify (·.insert q ⟨q, a⟩)
    return a

/-- The names of Core-E, by the project's own. The text is only put together for a new row. -/
def namesOf (v : DeclView) : Names where
  host
    | .engine n => v.fact (.text n)
    | .script d => s!"script.{d.file}.{d.path}"
  decl d := s!"script.{d.file}.{d.path}"
  enum d := s!"script.{d.file}.{d.path}"
  param p := s!"X{p.idx}"
  builtin := Sample.builtinName
  field n := v.fact (.text n)
  own what d := s!"{what}.script.{d.file}.{d.path}"
  weight := weight 64
  parts _ := []
  conversionError := .void
where
  counted : Nat → ClassRef → Bool
    | 0, _ => false
    | k + 1, c =>
      match v.hier.cls? c with
      | some e => c == .engine (v.fact (.name "RefCounted")) || (match e.base with | some b => counted k b.cls | none => false)
      | none => false
  weight : Nat → Ty → Emit.Weight
    | _, .cls c _ => if counted 64 c then { owns := true, object := true, seen := true } else {}
    | _, .packedScene _ => { owns := true, object := true, seen := true }
    | k + 1, .option t => weight k t
    | _, t => Sample.weight t

structure Body where
  id    : BodyId
  tree  : id.role.Tree
  nodes : Nat

/-- The context of the code of `d`, with its own class as `self`. -/
def contextOf (v : DeclView) (N : Names) (d : DeclId) (piece : Piece) : Cx :=
  let cls := (v.around d).find? fun x => (v.decl? x).any (·.kind == .cls)
  let isStatic := (v.decl? d).any (·.static)
  let view : View := match cls with | some k => .cls (.script k) [] | none => .void
  { N, here := here v { piece, decl := d, self := !isStatic && cls.isSome }, decl := "body", view }

def withSelf (c : Cx) : W Cx := do
  let i ← c.N.id c.view.ty
  let x ← modifyGet (·.fresh "self" i)
  return { c with self := some ⟨c.view.ty, .ofVar _ x i⟩ }

/-- The type of an expression alone. -/
def typeOf (v : DeclView) (d : DeclId) (e : Syntax.Expr) : Option View :=
  let c := contextOf v (namesOf v) d (.body ⟨d, .init⟩)
  let (c, code) := withSelf c {}
  match ((((Walk.expr c e).seq (c.value e.id)).run v { code }).slot e.id).got.type with
  | .ok t => some t
  | .error _ => none

/-- The kinds of questions, for counting. -/
def kindOf : Question → String
  | .inl (.name s) => "name " ++ s
  | .inl f => ((reprStr f).splitOn " ").headD "" |>.replace "Front.Fact." ""
  | .inr i => ((reprStr i).splitOn " ").headD "" |>.replace "Front.Item." "item "

structure Project where
  view   : DeclView
  /-- The same, but every question is counted. -/
  watched : DeclView
  asked  : IO.Ref (Std.HashMap String Nat)
  bodies : Array (Array Body)
  /-- All items of its headers. -/
  items  : Array Front.Item

unsafe def load (t : Transcript) (files : Array FileInput) (ready : Bool) : IO Project := do
  let wire := t.project
  let facts ← IO.mkRef ({} : Std.HashMap Front.Fact (Sigma Front.Fact.Ans))
  let known ← IO.mkRef ({} : Std.HashMap Front.Item (Sigma Front.Item.Ans))
  let busy ← IO.mkRef ({} : Std.HashSet Front.Item)
  let heads : Std.HashMap DeclId Head := files.foldl (fun m f => f.heads.foldl (fun m (d, h) => m.insert d h) m) {}
  let codes : Std.HashMap BodyId Body := files.foldl (init := {}) fun m f => f.bodies.foldl (init := m) fun m ⟨b, tree⟩ =>
    m.insert b { id := b, tree, nodes := (b.role.raws tree).foldl (fun k r => k + r.nodes.length) 0 }
  let fact (f : Front.Fact) : f.Ans := if ready then unsafeBaseIO (recall facts f fun _ => pure (wire.fact f)) else wire.fact f
  let self ← IO.mkRef (⟨fact, fun _ => (inferInstance : Inhabited (Front.Item.Ans _)).default⟩ : DeclView)
  let initOf (b : BodyId) : Option Syntax.Expr := match codes[b]? with
    | some ⟨⟨_, .init⟩, e, _⟩ => some e
    | some ⟨⟨_, .default _⟩, e, _⟩ => some e
    | _ => none
  let work (v : DeclView) (i : Front.Item) : i.Ans :=
    match i with
    | .alias k u => match initOf ⟨k, .init⟩ with | some e => ((v.header? (.alias k u) e).map (·.1)).getD .failed | none => .failed
    | .base c => match heads[c]? with | some h => ((v.header? (.base c) h.extends_).map (·.1)).getD none | none => none
    | .params d => match heads[d]? with | some h => ((v.header? (.params d) h.typeParams).map (·.1)).getD default | none => default
    | .cls c => match heads[c]? with | some h => ((v.header? (.cls c) h.interfaces).map (·.1)).getD default | none => default
    | .iface c => match heads[c]? with | some h => ((v.header? (.iface c) h.interfaces).map (·.1)).getD default | none => default
    | .type d p =>
      let written := (heads[d]?).bind (·.typeOf p)
      match written with
      | some t => ((v.header? (.type d p) (.written t)).map (·.1)).getD none
      | none =>
        let from_ : BodyId := match p with | .param i => ⟨d, .default i⟩ | _ => ⟨d, .init⟩
        match p, initOf from_ with
        | .result, _ => some .void
        | _, some e => typeOf v d e
        | _, none => none
    | .legal _ => true
    | i => (inferInstance : Inhabited i.Ans).default
  let item (i : Front.Item) : i.Ans := unsafeBaseIO do
    if (← busy.get).contains i then return Front.onCycle i
    recall known i fun _ => do
      busy.modify (·.insert i)
      let a := work (← self.get) i
      busy.modify (·.erase i)
      return a
  let view : DeclView := { fact, item }
  self.set view
  let items := files.flatMap fun f => (f.heads.flatMap fun (d, _) => match view.decl? d with
    | none => []
    | some e =>
      (if e.typeParams.isEmpty then [] else [Front.Item.params d]) ++
      (match e.kind with
        | .cls => [.base d, .cls d]
        | .iface => [.iface d]
        | _ => []) ++ e.parts.map (.type d)).toArray
  let asked ← IO.mkRef ({} : Std.HashMap String Nat)
  let count (q : Question) : BaseIO Unit := asked.modify fun m => m.insert (kindOf q) (m.getD (kindOf q) 0 + 1)
  let watched : DeclView :=
    { fact := fun f => unsafeBaseIO (do count (.inl f); return view.fact f), item := fun i => unsafeBaseIO (do count (.inr i); return view.item i) }
  return { view, watched, asked, items, bodies := files.map fun f => (f.bodies.filterMap fun ⟨b, _⟩ => codes[b]?).toArray }

/-- One body, from the writer that its file has come to. -/
def runBody (v : DeclView) (N : Names) (b : Body) (code : Emit.Writer) : St :=
  let c := contextOf v N b.id.owner (.body b.id)
  let (c, code) := withSelf c { code with frames := [], holes := #[], vars := #[], types := #[], labels := #[], spent := {} }
  let s : St := { code }
  let params (s : St) : St := match v.decl? b.id.owner with
    | none => s
    | some e => e.params.zipIdx.foldl (init := s) fun s (p, i) => match p.name with
      | none => s
      | some x => match v.item (.type b.id.owner (.param i)) with
        | some t =>
          let (y, s) := s.emit fun w => let (i, w) := c.N.id t.ty w; let (y, w) := w.fresh "p" i; (Val.ofVar t.ty y i, w)
          s.named x 0 .param (.ok t) (some ⟨t.ty, y⟩)
        | none => s.named x 0 .param (.error (.syntax later)) none
  match b.id, b.tree with
  | ⟨_, .func⟩, t | ⟨_, .getter⟩, t => suite c v t (params s)
  | ⟨_, .setter⟩, (_, t) => suite c v t s
  | ⟨_, .init⟩, e | ⟨_, .default _⟩, e => (Walk.expr c e).run v s
  | ⟨_, .annotation _⟩, _ => s

/-- One body as `Walk` has it, by itself. `runBody` differs where a part is not written yet: it goes
over loops and assignments to members roughly, so that the time for them is known. -/
def walkBody (v : DeclView) (N : Names) (b : Body) : St :=
  let d := b.id.owner
  let c := contextOf v N d (.body b.id)
  let (c, code) := withSelf c {}
  let s : St := { code }
  let param (block : UInt32) (s : St) (x : NameId) (t : Option View) : St :=
    let (val, s) : Option Any × St := match t with
      | some t => s.emit fun w => let (i, w) := c.N.id t.ty w; let (y, w) := w.fresh "p" i; (some ⟨t.ty, Val.ofVar t.ty y i⟩, w)
      | none => (none, s)
    let type : Known View := match t with | some t => .ok t | none => .error (.item (.type d .result))
    s.declare { decl := { name := x, kind := .param, node := block, block }, type, constant := .error (.syntax block), alias := .ok none }
      { empty := .ok false, held := .ok {} } val
  let params (block : UInt32) : St := match v.decl? d with
    | none => s
    | some e => e.params.zipIdx.foldl (init := s) fun s (p, i) => match p.name with
      | none => s
      | some x => param block s x (v.item (.type d (.param i)))
  let end_ : Out.Place := declPlace v d
  match b.id, b.tree with
  | ⟨_, .func⟩, t => (Walk.body c (some (Read.typeAt d .result [])) end_ t).run v (params (Walk.root t))
  | ⟨_, .getter⟩, t => (Walk.body c (some (Read.typeAt d .value [])) end_ t).run v s
  | ⟨_, .setter⟩, (ps, t) => (Walk.body c (some (pure .void)) end_ t).run v (match ps with
    | .present _ ps => (ps.filterMap fun | .mk _ _ x .. => x).foldl (init := s) fun s x => param (Walk.root t) s x.name (v.item (.type d .value))
    | .missing _ => s)
  | ⟨_, .init⟩, e | ⟨_, .default _⟩, e => (Walk.expr c e).run v s
  | ⟨_, .annotation _⟩, _ => s

/-- The least time of ten runs of `walkBody`. -/
def walkTime (v : DeclView) (N : Names) (b : Body) : IO Nat := do
  let mut least := 0
  for i in List.range 10 do
    let t0 ← IO.monoNanosNow
    let s ← IO.lazyPure fun _ => if i = 100 then {} else walkBody v N b
    let t1 ← IO.monoNanosNow
    if s.slots.size == 0xFFFFFFFF then IO.println "?"
    if i == 0 || t1 - t0 < least then least := t1 - t0
  return least

/-- The part that is missing, if the report says that. -/
def missingPart (d : Diag) : Option String :=
  match d.issue with
  | .internal m => if m.endsWith ": not written yet" then (m.splitOn ":").head? else none
  | _ => none

mutual

/-- How many operations in the code are one of `which`. -/
def asks (which : UInt32 → Bool) : Code → Nat
  | .atom _ => 0
  | .values es | .jump _ es | .ret es => asksIn which es
  | .op o es _ => (match o with | .ask r => if which r then 1 else 0 | _ => 0) + asksIn which es
  | .let_ _ a b | .seq a b => asks which a + asks which b
  | .scope _ e | .await e _ | .fail _ e | .replace _ e => asks which e
  | .case e arms => asks which e + asksArms which arms
  | .join defs e => asksDefs which defs + asks which e
  | .gap _ parts => asksIn which parts

def asksIn (which : UInt32 → Bool) : List Code → Nat
  | [] => 0
  | e :: es => asks which e + asksIn which es

def asksArms (which : UInt32 → Bool) : List (String × List CoreE.EVar × Code) → Nat
  | [] => 0
  | (_, _, e) :: rest => asks which e + asksArms which rest

def asksDefs (which : UInt32 → Bool) : List (CoreE.Label × List CoreE.JParam × Code) → Nat
  | [] => 0
  | (_, _, e) :: rest => asks which e + asksDefs which rest

end

/-- The copies of values that keep something alive, which the code makes. -/
def copiesIn (s : St) : Nat :=
  asks (fun r => (s.code.tables.requests.rows[r.toNat]?).any (·.name == "value.copy")) (s.code.fold (.values []))

def knownIn (s : St) : Nat :=
  s.slots.foldl (fun k x => match x with | { got := .val _, .. } | { thing := .ok _, .. } => k + 1 | _ => k) 0

/-- What is done for each body whatever is in it. -/
@[noinline] def runEmpty (v : DeclView) (N : Names) (files : Array (Array Body)) : Nat :=
  files.foldl (init := 0) fun k f => (f.foldl (init := (k, ({} : Emit.Writer))) fun (k, w) b =>
    let c := contextOf v N b.id.owner (.body b.id)
    let (c, code) := withSelf c { w with frames := [], holes := #[], vars := #[], types := #[], labels := #[], spent := {} }
    (k + code.vars.size + (if c.self.isSome then 1 else 0), code)).1

@[noinline] def runFiles (v : DeclView) (N : Names) (files : Array (Array Body)) : Nat × Nat × List Diag :=
  files.foldl (init := (0, 0, [])) fun (k, size, ds) f =>
    let (k, ds, w) := f.foldl (init := (k, ds, ({} : Emit.Writer))) fun (k, ds, w) b =>
      let s := runBody v N b w
      (k + knownIn s, s.reports ++ ds, s.code)
    (k, size + w.tables.types.size, ds)

/-- Each body by itself, from empty tables, as after a change in it: its nodes and the least
time of ten rounds. -/
def eachBody (v : DeclView) (files : Array (Array Body)) : IO (Array (Nat × Nat)) := do
  let N := namesOf v
  let mut out := #[]
  for f in files do for b in f do
    let mut least := 0
    for i in List.range 10 do
      let t0 ← IO.monoNanosNow
      let s ← IO.lazyPure fun _ => runBody v N b { epoch := i / 100 }
      let t1 ← IO.monoNanosNow
      if s.slots.size == 0xFFFFFFFF then IO.println "?"
      if i == 0 || t1 - t0 < least then least := t1 - t0
    out := out.push (b.nodes, least)
  return out

def pad (n : Nat) (k : Nat) : String := let t := toString n; "".pushn ' ' (k - t.length) ++ t

/-- What stands where, for a report. -/
def shown (v : DeclView) (d : Diag) : String :=
  let at_ : Out.Place := match d.at_ with | .code p => p | _ => default
  let args : String := match d.issue with
    | .mismatch a b => s!"{v.shownTy none a} for {v.shownTy none b}"
    | .noMember n t => s!"{v.fact (.text n)} of {(t.map (v.shownTy none)).getD "-"}"
    | .undeclared n | .notPub n => v.fact (.text n)
    | .overload ts _ => s!"{ts.map (v.shownTy none)}"
    | .argCount a b c => s!"{a} to {b}, got {c}"
    | .noOperator _ a b => s!"{v.shownTy none a}, {v.shownTy none b}"
    | .noUnary _ a | .notIterable a => v.shownTy none a
    | _ => ""
  let (of_, role) : String × String := match at_.piece with
    | .body b => (nameOf v b.owner, (reprStr b.role).replace "CoreK.Role." "")
    | _ => ("", "head")
  let spot := (reprStr at_.spot).replace "CoreK.Spot." ""
  s!"{d.issue.code} {args}   at {of_} {role} {spot}"
where
  nameOf (v : DeclView) (d : DeclId) : String :=
    s!"{v.fact (.path d.file)}:{(((v.fact (.decl d)).bind (·.name)).map fun n => v.fact (.text n)).getD "-"}"

unsafe def main (args : List String) : IO UInt32 := do
  let errors := args.contains "--errors"
  let ready := args.contains "--facts-ready"
  IO.println "project     headers       ms | bodies    nodes   known | ns a node, allocations | reports"
  for a in args.filter (!·.startsWith "--") do
    let path : System.FilePath := a
    let bytes ← IO.FS.readBinFile path
    let t ← match Transcript.ofFile bytes with
      | .ok t => pure t
      | .error why => throw <| .userError s!"{a}: {why}"
    let folder := path.withExtension ""
    let mut files := #[]
    for entry in ← folder.readDir do
      match InputWire.read InputWire.Get.file (← IO.FS.readBinFile entry.path) with
      | .ok (_, f) => files := files.push f
      | .error _ => throw <| .userError s!"{entry.path}: not the input of a file"
    let p ← load t files ready
    let start ← IO.monoNanosNow
    let mut good := 0
    for i in p.items do
      unless i.failed (p.view.item i) do good := good + 1
    let headers := (← IO.monoNanosNow) - start
    let nodes := p.bodies.foldl (fun k f => f.foldl (fun k b => k + b.nodes) k) 0
    let count := p.bodies.foldl (fun k f => k + f.size) 0
    let mut least := 0
    let mut found := (0, 0, [])
    let mut allocs := 0
    for i in List.range 20 do
      let h0 ← IO.getNumHeartbeats
      let t0 ← IO.monoNanosNow
      let r ← IO.lazyPure fun _ => runFiles p.view (namesOf p.view) p.bodies
      let t1 ← IO.monoNanosNow
      allocs := (← IO.getNumHeartbeats) - h0
      if i == 0 || t1 - t0 < least then least := t1 - t0
      found := r
    let e0 ← IO.monoNanosNow
    let empty ← IO.lazyPure fun _ => runEmpty p.view (namesOf p.view) p.bodies
    let e1 ← IO.monoNanosNow
    let _ ← IO.lazyPure fun _ => runFiles p.watched (namesOf p.watched) p.bodies
    let rows ← IO.lazyPure fun _ => runFiles p.view (namesOf p.view) p.bodies
    let name := path.fileStem.getD a
    IO.println s!"{name}{"".pushn ' ' (10 - name.length)}{pad good 5} of {pad p.items.size 5}{pad (headers / 1000000) 5} |{pad count 7}{pad nodes 9}{pad (100 * found.1 / nodes) 6} % |{pad (least / nodes) 6}{pad (allocs / nodes) 6} |{pad (found.2.2.filter (missingPart · |>.isNone)).length 5}"
    let questions := (← p.asked.get).fold (fun k _ n => k + n) 0
    let alone := (← eachBody p.view p.bodies).filter (·.1 > 1) |>.qsort fun a b => a.2 < b.2
    let (mn, mt) := alone[alone.size / 2]?.getD (0, 0)
    let (sn, st) := alone.back?.getD (0, 0)
    let copies := p.bodies.foldl (fun k f => f.foldl (fun k b => k + copiesIn (runBody p.view (namesOf p.view) b {})) k) 0
    let (gaps, faults) := found.2.2.partition fun d => (missingPart d).isSome
    IO.println s!"            {least / 1000000} ms for all; one body: {mt / 1000} µs the median ({mn} nodes), {st / 1000} µs the slowest ({sn} nodes); {100 * questions / nodes} questions for 100 nodes; {100 * copies / nodes} copies for 100 nodes; {gaps.length} places without their part"
    -- Whole functions, as the checker has them today.
    let mut whole := 0
    let mut functions := 0
    let mut without : Std.HashMap String (Nat × Nat) := {}
    let mut wrong := []
    let mut time := 0
    let mut size := 0
    let mut worst := (0, 0, "")
    for f in p.bodies do for b in f do
      if b.id.role matches .func | .getter | .setter then
        functions := functions + 1
        let s := walkBody p.view (namesOf p.view) b
        let t ← walkTime p.view (namesOf p.view) b
        time := time + t
        size := size + b.nodes
        if t > worst.1 then worst := (t, b.nodes, p.view.fact (.text (((p.view.decl? b.id.owner).bind (·.name)).getD 0)))
        let missing := (s.reports.filterMap missingPart).eraseDups
        if missing.isEmpty then whole := whole + 1
        -- How many it is missing in, and in how many of them alone.
        for m in missing do
          let (k, only) := without.getD m (0, 0)
          without := without.insert m (k + 1, if missing.length == 1 then only + 1 else only)
        wrong := wrong ++ (s.reports.filter fun d => (missingPart d).isNone).reverse
    IO.println s!"            {whole} of {functions} functions have no gap. In how many a part is missing, and it alone: {", ".intercalate ((without.toArray.qsort fun a b => a.2.1 > b.2.1).toList.map fun (m, k, only) => s!"{m} {k} ({only})")}"
    IO.println s!"            {time / 1000000} ms for them, {time / size} ns a node; the slowest: {worst.1 / 1000} µs for the {worst.2.1} nodes of {worst.2.2}"
    if errors then for d in wrong.take 400 do IO.println s!"    walk: {shown p.view d}"
    if args.contains "--detail" then
      let mut why : Std.HashMap Nat Nat := {}
      for f in p.bodies do for b in f do
        for x in (runBody p.view (namesOf p.view) b {}).slots do
          if let .error r := x.got.type then
            if let .error _ := x.thing then
              let k := match r with
                | .syntax n => if n == 0xFFFFFFFF then 0 else 2
                | .item _ => 3 | .here _ => 4 | _ => 5
              why := why.insert k (why.getD k 0 + 1)
      for (k, n) in (why.toArray.qsort fun a b => a.2 > b.2).toList.take 24 do
        let what := match k with
          | 0 => "never looked at" | 2 => "syntax" | 3 => "a header or type failed" | 4 => "at an error or a missing part, or behind it" | _ => "?"
        IO.println s!"    {pad (1000 * n / nodes) 5} of 1000 nodes: {what}"
      IO.println s!"    of that {(e1 - e0) / nodes} ns for the start of a body ({empty} names), {rows.2.1} types in Σ"
      let asked := (← p.asked.get).toArray.qsort fun a b => a.2 > b.2
      for (k, n) in asked.toList.take 24 do IO.println s!"    {pad (100 * n / nodes) 6} per 100 nodes: {k}"
      let mut parts : Std.HashMap String Nat := {}
      for d in gaps do
        let k := (missingPart d).getD ""
        parts := parts.insert k (parts.getD k 0 + 1)
      for (k, n) in parts.toArray.qsort (fun a b => a.2 > b.2) do IO.println s!"    {pad n 6} places need the part {k}"
    if errors then
      for d in faults.reverse.take 2000 do IO.println s!"    {shown p.view d}"
  return 0
