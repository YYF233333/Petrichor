import Front.ProgramWire
import Front.SceneSample
import Front.Text
import Front.Transcript

/-
Works the sample projects out as C++ does: one item at a time, each call on the
answers there are, the first missing one before the call again. Given a folder, it
writes the transcript of each project there, from which the tests of C++ play the
calls back.

Every question is recorded. It has to follow the order (`mayAsk`), and the call
has to need it: with an error for an answer it must come out differently. No
theorem sees a question asked too much, since the results are the same. This
does, on the compiled code: a function that takes both scopes as arguments, for
example, asks in the second even when the first has the name.
-/

open Types Front Front.Sample

abbrev Known := List ((i : Item) × i.Ans)

def Known.find (known : Known) (i : Item) : Option i.Ans :=
  known.findSome? fun ⟨j, a⟩ => if h : j = i then some (h ▸ a) else none

/-- A project: its declarations, the types it writes, and what stands in for the
inference of the types it leaves out, which is the checker's. -/
structure Project where
  /-- Its folder in tests/front/projects. -/
  name    : String
  paths   : List String := ["", "res://base.pet", "res://main.pet"]
  decls   : List (DeclId × Decl)
  /-- What C++ answers, beside `headless`. -/
  answers : (f : Fact) → f.Ans := Sample.facts decls
  seen    : Seen := Sample.seen decls
  /-- Facts to write down that neither `seen` has nor a call asks for. -/
  further : List Fact := [.hostEnum (some (nameOf "Node")) (nameOf "ProcessMode")]
  extends_ : List (DeclId × Written)
  lists   : List (DeclId × List Written)
  bounds  : List (DeclId × List (List Written))
  aliases : List (DeclId × Written)
  written : List ((DeclId × Part) × Written)
  infer   : List ((DeclId × Part) × (DeclView → Option View))
  constants : List (DeclId × Int64) := []
  /-- The items that wait for each other, in the order of the waiting. -/
  cycles  : List (List Item) := []
  /-- A file whose `class_name` could not be read. -/
  headless : Option UInt32 := none
  /-- The classes whose `extends` goes through an alias that names something
  else elsewhere, and the alias. -/
  twice   : List (DeclId × Out.Reason) := []
  /-- Types as messages show them, none for one with an error. -/
  shows   : List ((DeclId × Part) × Option String) := []

/-- In place of the checker's call: it asks for what decides `Front.Legal`, but
for the constraints, which the type layer's functions will tell. -/
def Project.isLegal (p : Project) (v : DeclView) (d : DeclId) : Bool :=
  (v.decl? d).any fun e => !v.faulty d e && (v.legalParts d).all (fun m => v.item (.legal m)) &&
    (e.kind != .cls || (v.twoMeanings d (p.extends_.lookup d)).isNone)

def Project.facts (p : Project) : (f : Fact) → f.Ans
  | .headless => p.headless
  | f => p.answers f

/-- The call that works out an item, with the errors it reports. -/
def Project.work (p : Project) (v : DeclView) : (i : Item) → i.Ans × DeclView.Report
  | .alias k u => v.solveAlias k u ((p.aliases.lookup k).getD (.value 0))
  | .base c => v.solveBase c (p.extends_.lookup c)
  | .params d => v.solveParams d ((p.bounds.lookup d).getD [])
  | .cls c => v.solveCls c ((p.lists.lookup c).getD [])
  | .iface i => v.solveIface i ((p.lists.lookup i).getD [])
  | .type d q =>
    match p.written.lookup (d, q) with
    | some w => v.solveType d q w
    | none => (((p.infer.lookup (d, q)).map (· v)).getD none, {})
  -- No case here writes a number.
  | .const d => (match (v.casesBefore d).getLast? with
      | none => .value (.int 0)
      | some c => match v.item (.const c) with
        | .value (.int n) => .value (.int (n + 1))
        | _ => .failed, {})
  | .legal d => (p.isLegal v d, {})
  | i => ((inferInstance : Inhabited i.Ans).default, {})

def placeholder (i : Item) : i.Ans := (inferInstance : Inhabited i.Ans).default

/-- What the bytes of an answer give back. -/
def crossed (q : Question) (a : q.Ans) : Option q.Ans :=
  if Wire.question.decode (Wire.question.encode q) = some q then (Wire.answerTo q).decode ((Wire.answerTo q).encode a)
  else none

/-- Runs a call and gives what it asked, in order. Its answers cross as bytes. -/
@[noinline] unsafe def watch {α : Type} (p : Project) (known : Known) (call : DeclView → α) :
    IO (α × List Question) := do
  let log ← IO.mkRef #[]
  let view : DeclView :=
    { fact := fun f => unsafeBaseIO do
        log.modify (·.push (.inl f))
        return (crossed (.inl f) (p.facts f)).getD default
      item := fun i => unsafeBaseIO do
        log.modify (·.push (.inr i))
        return (crossed (.inr i) ((known.find i).getD (placeholder i))).getD default }
  let a ← IO.lazyPure fun _ => call view
  return (a, (← log.get).toList)

def itemsOf (qs : List Question) : List Item := qs.filterMap (·.getRight?)

def same : (i : Item) → i.Ans → i.Ans → Bool
  | .alias .., a, b => a == b
  | .base _, a, b => a == b
  | .params _, a, b => a == b
  | .cls _, a, b => a == b
  | .iface _, a, b => a == b
  | .type .., a, b => a == b
  | .legal _, a, b => a == b
  | .const _, .value (.int a), .value (.int b) => a == b
  | .const _, .failed, .failed | .const _, .loose, .loose => true
  | .const _, _, _ => false
  | _, _, _ => true

structure State where
  known  : Known := []
  calls  : List Call := []
  errors : List (Item × DeclView.Report) := []
  reasons : List (Item × List Out.Reason) := []
  cycles : List (List Item) := []
  asked  : Nat := 0

def order (p : Project) : DeclView := ⟨p.facts, items⟩

unsafe def check (p : Project) (i : Item) (asked : List Question) : IO Unit := do
  for q in asked do
    unless (order p).inOrder i q do
      throw <| .userError s!"{p.name}: {repr i} asked for {repr q}"

/-- A call as a transcript has it, with the answers that it got. -/
def recorded (p : Project) (known : Known) (i : Item) (asked : List Question) (waits : Option Item) : Call where
  item := i
  asked := asked.map fun
    | .inl f => ⟨.inl f, p.facts f⟩
    | .inr j => ⟨.inr j, (known.find j).getD (placeholder j)⟩
  waits := waits

/-- Every item in `asked` has a part in the call for `i`: without its answer the
call gives something else. An answer or a result that is an error itself shows
nothing. -/
def needed (p : Project) (known : Known) (i : Item) (a : i.Ans) (es : DeclView.Report)
    (asked : List Item) : IO Unit := do
  if same i a (placeholder i) then return
  let view (known : Known) : DeclView := ⟨p.facts, fun j => (known.find j).getD (placeholder j)⟩
  for j in asked do
    let ofError := match known.find j with
      | some b => same j b (placeholder j)
      | none => true
    -- To `faulty`, a constant that is no alias is the same as one with an error: then
    -- its type counts.
    let ofValue := i matches .legal _ && match j with
      | .alias d u => (known.find (.alias d u)).any fun a : AliasAns => a == .value
      | _ => false
    unless ofError || ofValue do
      let (b, fs) := p.work (view (known.filter (·.1 != j))) i
      if same i a b && es == fs then
        throw <| .userError s!"{p.name}: {repr i} does not need {repr j}"

/-- `Front.Resolve` has its call. -/
def header (p : Project) : Item → Bool
  | .alias .. | .base _ | .params _ | .cls _ | .iface _ => true
  | .type d q => (order p).written d q
  | _ => false

/-- The reason names an answer that failed, or a file with something skipped. -/
def holds (p : Project) (known : Known) : Out.Reason → Bool
  | .item j => (known.find j).any j.failed
  | .syntax f => p.headless == some f || p.decls.any fun (d, e) => d.file == f && e.skipped
  | .here _ | .internal _ => false

/-- Works out `i`, and first whatever it waits for. `waiting` are the items that
wait, the last one first. -/
unsafe def solve (p : Project) (i : Item) (waiting : List Item) (st : State) : IO State := do
  if (st.known.find i).isSome then return st
  let ((a, es), asked) ← watch p st.known (p.work · i)
  let there : Question → Bool | .inl _ => true | .inr j => (st.known.find j).isSome
  -- What follows the first missing answer was asked after a placeholder.
  let sure := asked.takeWhile there
  match (asked.drop sure.length).head?.bind (·.getRight?) with
  | none =>
    check p i asked
    needed p st.known i a es (itemsOf asked)
    if header p i && i.failed a && es.errors.isEmpty && es.because.isEmpty then
      throw <| .userError s!"{p.name}: {repr i} failed and does not say why"
    return { st with known := ⟨i, a⟩ :: st.known, asked := st.asked + (itemsOf asked).length
                     calls := recorded p st.known i asked none :: st.calls
                     errors := if es.errors.isEmpty then st.errors else (i, es) :: st.errors
                     reasons := (i, es.because) :: st.reasons }
  | some j =>
    check p i (sure ++ [.inr j])
    let chain := i :: waiting
    if chain.contains j then
      -- `j` and all that wait for it, up to `i`, wait for one another.
      let cycle := (chain.takeWhile (· != j) ++ [j]).reverse
      let mut st := st
      -- The others got as far as the item that comes after them.
      for (k, next) in cycle.zip (cycle.drop 1 ++ [j]) do
        let (_, asked) ← watch p st.known (p.work · k)
        let sure := asked.takeWhile fun | .inl _ => true | .inr j => (st.known.find j).isSome
        st := { st with calls := recorded p st.known k sure (some next) :: st.calls }
      return { st with known := cycle.map (fun k => ⟨k, onCycle k⟩) ++ st.known
                       cycles := cycle :: st.cycles }
    solve p i waiting (← solve p j chain st)

/-- The items of a project's own declarations. -/
def Project.items (p : Project) : List Item :=
  p.decls.flatMap fun (d, e) =>
    (if e.typeParams.isEmpty then [] else [.params d]) ++
    (match e.kind with
    | .cls => [.base d, .cls d]
    | .iface => [.iface d]
    | .func => .type d .result :: (List.range e.params.length).map fun i => .type d (.param i)
    | .var | .field => [.type d .value]
    | .const => if e.typed then [.type d .value] else [.alias d none]
    -- Where cases have fields, none has a number (§2.1.4).
    | .case => if (e.parent.bind fun x => p.decls.lookup x).any (·.payload) then [] else [.const d]
    | _ => []) ++ [.legal d]

/-- Everything the type relations can look up about `d`. -/
def lookups (v : DeclView) (d : DeclId) : Nat :=
  let H := v.hier
  let ofOwner (o : OwnerRef) := (H.memberNames o).countP fun n => (H.member? o n).isSome
  (H.cls? (.script d)).elim 0 (·.depth) + (H.iface? d).elim 0 (·.depth) +
  ((H.struct? d).elim 0 fun e => e.fields.countP fun f => (H.fieldTy? d f.name).isSome) +
  ((H.enum? d).elim 0 fun e =>
    match e.cases with
    | .plain cs => cs.countP fun c => (H.caseNumber? d c).isSome
    | .payload cs => cs.length) +
  ofOwner (.cls (.script d)) + ofOwner (.iface d) + (nativeBase H (.script d)).toNat

/-- The declarations of a file, each one before those in it. -/
partial def Project.within (p : Project) (d : DeclId) : List DeclId :=
  d :: (p.facts (.members d)).flatMap p.within

/-- All that C++ answers about the project. -/
def Project.transcript (p : Project) (st : State) : Transcript :=
  let s := p.seen
  let facts : List Fact :=
    [.counts, .headless] ++ s.decls.flatMap (fun d => [.decl d, .members d]) ++ s.named.map (fun (d, n) => .named d n) ++
    s.globals.map .global ++ s.hosts.map .hostClass ++ s.members.map (fun (h, n) => .hostMember h n) ++
    s.resources.map (fun (w, f) => .resource w f) ++ p.further
  { numbers :=
      { names := names.eraseDups.map fun s => (nameOf s, s)
        files := p.paths.zipIdx.map fun (s, i) => (i.toUInt32, s)
        decls := p.paths.zipIdx.filterMap fun (_, i) =>
          if (p.facts (.decl ⟨i.toUInt32, 0⟩)).isSome then some (i.toUInt32, p.within ⟨i.toUInt32, 0⟩) else none }
    items := st.known.reverse.map (fun ⟨i, a⟩ => ⟨.inr i, a⟩) ++
      p.constants.map (fun (d, n) => ⟨.inr (.const d), .value (.int n)⟩)
    calls := st.calls.reverse
    cycles := st.cycles.reverse
    facts := facts.map fun f => ⟨.inl f, p.facts f⟩ }

/-- The numbers are those that the tables of C++ give, if they get the names and
paths in this order: from 0 on without a gap, a path the same in every file. -/
def numbered (p : Project) : IO Unit := do
  unless names.Nodup do throw <| .userError "a name of the samples is there twice"
  -- What tells a path from others (base::DeclStep).
  let step (d : DeclId) (e : Decl) :=
    let twins := e.parent.elim [] fun q => (p.facts (.members q)).filter fun m =>
      (p.facts (.decl m)).any fun o => o.kind == e.kind && o.name == e.name
    -- The name of a file's class is no part of it.
    (e.parent.map (·.path), if e.parent.isNone then none else e.name, e.kind, twins.idxOf d)
  let mut steps := []
  for (d, e) in p.decls.mergeSort fun a b => a.1.path ≤ b.1.path do
    match steps[d.path.toNat]? with
    | some known => unless known == step d e do throw <| .userError s!"{p.name}: {repr d} has the path of another"
    | none =>
      unless d.path.toNat == steps.length && !steps.contains (step d e) do
        throw <| .userError s!"{p.name}: {repr d} has not the next number"
      steps := steps ++ [step d e]

unsafe def run (folder : Option System.FilePath) (p : Project) (expected : Option DeclView) (errors : List Item) :
    IO Unit := do
  numbered p
  let mut st : State := {}
  for i in p.items do
    st ← solve p i [] st
  unless st.cycles.reverse == p.cycles do
    throw <| .userError s!"{p.name}: cycles {repr st.cycles.reverse}, not {repr p.cycles}"
  unless st.errors.map (·.1) == errors do
    throw <| .userError s!"{p.name}: errors at {repr (st.errors.map (·.1))}, not {repr errors}"
  for (i, ws) in st.reasons do
    for w in ws do
      unless holds p st.known w do
        throw <| .userError s!"{p.name}: {repr i} gives a reason that does not hold: {repr w}"
  let v : DeclView := ⟨p.facts, fun i => (st.known.find i).getD (placeholder i)⟩
  let twice := p.decls.filterMap fun (d, e) =>
    if e.kind == .cls && !(v.item (.cls d)).fault then (v.twoMeanings d (p.extends_.lookup d)).map (d, ·) else none
  unless twice == p.twice do
    throw <| .userError s!"{p.name}: two meanings at {repr twice}, not {repr p.twice}"
  for ((d, q), t) in p.shows do
    let is := (v.item (.type d q)).map (v.shown none)
    unless is == t do
      throw <| .userError s!"{p.name}: {repr (Item.type d q)} is {is}, not {t}"
  if let some v := expected then
    for ⟨i, a⟩ in st.known do
      unless same i a (v.item i) do
        throw <| .userError s!"{p.name}: another answer to {repr i}"
  -- Constraints are checked after every type is known.
  let mut n := st.asked
  for (d, _) in p.decls do
    let (_, asked) ← watch p st.known (lookups · d)
    check p (.legal d) asked
    n := n + (itemsOf asked).length
  let bytes := (p.transcript st).toFile
  let t ← match Transcript.ofFile bytes with
    | .ok t => pure t
    | .error why => throw <| .userError s!"{p.name}: its transcript is not read back: {why}"
  unless t.wrong.isEmpty do throw <| .userError s!"{p.name}: {repr t.wrong}"
  if let some folder := folder then IO.FS.writeBinFile (folder / s!"{p.name}.transcript") bytes
  IO.println s!"{p.name}: {t.items.length} items, {st.cycles.length} cycles, {n} questions in order"

def n (s : String) : Written := .name 0 (nameOf s)
def ap (s : String) (args : List String) : Written := .apply 0 (n s) (args.map n)

/-- `c ≤ b` for classes without type arguments, as far as the walk needs. -/
def below (H : Hier) (b : ClassRef) : Nat → ClassRef → Bool
  | 0, c => c == b
  | k + 1, c => c == b || ((H.cls? c).bind (·.base)).any fun a => below H b k a.cls

/-- `(D.new() as Base).n` (§3.1.3): the cast gives `Base`, and not `Base?`, if
`D ≤ Base`. -/
def castThenN (v : DeclView) : Option View :=
  match v.meaning { decl := sA } .all (nameOf "D"), v.meaning { decl := sA } .types (nameOf "Base") with
  | some (.named (.decl d []) _), some (.named (.decl b []) _) =>
    if below v.hier (.script b) 8 (.script d) then v.item (.type baseN .value) else none
  | _, _ => none

def legalProject : Project where
  name := "legal"
  decls := shared
  extends_ := [(main, n "Node"), (d, n "Base"), (broken, n "Nowhere"), (child, n "Ints"), (x, n "Inner"),
    (inner, n "Node")]
  lists := [(d, [.apply 0 (n "Holder") [n "S"]])]
  bounds := [(holder, [[n "Ord"]]), (stack, [[]])]
  aliases := [(ints, .apply 0 (n "Stack") [n "int"])]
  written := [((message, .value), n "String"), ((baseN, .value), n "int"), ((holderGet, .result), n "T"),
    ((dGet, .result), n "S"), ((itemValue, .value), n "T"), ((circleR, .value), n "float")]
  infer := [((sA, .value), castThenN)]

/-- The same files with other declarations. -/
def Project.of (p : Project) (name : String) (decls : List (DeclId × Decl) := p.decls) : Project :=
  { p with name, decls, answers := Sample.facts decls, seen := Sample.seen decls }

/-- `S.a := D.new().m` and `D.m := S().a`. -/
def cyclicProject : Project :=
{ legalProject.of "cyclic" (shared ++ [(dM, { decl .var d "m" with init := true })]) with
  infer := [((sA, .value), fun v => v.item (.type dM .value)), ((dM, .value), fun v => v.item (.type sA .value))]
  cycles := [[.type sA .value, .type dM .value]] }

/-- `class A extends B` and `class B extends A` (§2.1.1), found through the depth,
and `const P = Q` with `const Q = P` (§2.3). -/
def loops : Project :=
{ legalProject.of "loops" with
  extends_ := [(main, n "Node"), (d, n "Child"), (broken, n "Nowhere"), (child, n "D"), (x, n "Inner"),
    (inner, n "Node")]
  aliases := [(ints, n "Ints")]
  infer := []
  cycles := [[.cls d, .cls child], [.alias ints none]] }

/-- The same way as to `d`, in another file. -/
def baseD : DeclId := ⟨1, d.path⟩
def childInts : DeclId := ⟨2, 26⟩

/-- The parser has skipped a line among the members of `Main`, which may have
declared `Nowhere`. So nobody reports that there is none. -/
def skippedProject : Project :=
  legalProject.of "skipped" (shared.map fun (d, e) => (d, { e with skipped := d == main }))

/-- Another file's `class_name` line cannot be read. It may be `Nowhere`. -/
def headlessProject : Project := { legalProject.of "headless" (shared ++ [(⟨3, 0⟩, { kind := .cls, parent := none, name := none })]) with
  paths := legalProject.paths ++ ["res://odd.pet"], headless := some 3 }

/-- `class Child extends Ints` has `const Ints = D` and inherits a `D` from
`Base`, above the `D` of `Main` that `extends` finds (§2.3). -/
def twiceProject : Project :=
{ legalProject.of "twice" (shared ++
    [(baseD, decl .cls base "D"), (childInts, { decl .const child "Ints" with init := true })]) with
  aliases := legalProject.aliases ++ [(childInts, n "D")]
  twice := [(child, .item (.alias childInts (some child)))] }

namespace Scene
open SceneSample

/-- What the checker makes of `$path`: the script's class, or else the node's. -/
def atPath (d : DeclId) (path : String) (v : DeclView) : Option View :=
  match v.fact (.nodes (.script d) path) with
  | ⟨[c], [], false⟩ => some (.cls (c.script.getD (.engine c.native)) [])
  | _ => some (.cls (engine "Node") [])

def project : Project where
  name := "scene"
  paths := SceneSample.paths
  decls := SceneSample.decls
  answers := SceneSample.facts
  seen := SceneSample.seen
  further := SceneSample.further
  extends_ := [(game, n "Node"), (SceneSample.main, n "Node2D"), (myCtrl, n "Control")]
  lists := []
  bounds := []
  aliases := [(hud, .preload 0 "hud.tscn")]
  written := [((message, .value), n "String"), ((⟨1, 7⟩, .value), n "int"), ((⟨2, 10⟩, .result), n "void"),
    ((⟨2, 10⟩, .param 0), n "int"), ((SceneSample.text, .value), n "int"), ((skin, .value), .option 0 (n "StyleBox")),
    ((align, .value), .member 0 (n "BoxContainer") (nameOf "AlignmentMode")), ((side, .value), n "Side")]
  infer := [((hud, .value), fun v => match v.fact (.resource (some 2) "hud.tscn") with
      | .scene (some c) => some (.packedScene (.cls c []))
      | _ => none),
    ((start, .value), atPath SceneSample.main "Menu/Start")]
  shows := [((hud, .value), some "PackedScene[VBoxContainer]"), ((start, .value), some "MyCtrl"),
    ((skin, .value), some "StyleBox?"), ((align, .value), some "BoxContainer.AlignmentMode"), ((side, .value), some "Side")]

/-- In the main scene, a scene that is not there. -/
def gaps : Project where
  name := "gaps"
  paths := Gaps.paths
  decls := Gaps.decls
  answers := Gaps.facts
  seen := Gaps.seen
  further := Gaps.further
  extends_ := [(Gaps.main, n "Node")]
  lists := []
  bounds := []
  aliases := []
  written := [((message, .value), n "String")]
  infer := [((Gaps.gone, .value), atPath Gaps.main "Gone")]
  shows := [((Gaps.gone, .value), some "Node")]

end Scene

/-! Each name that the language and the engine both have, alone, with type arguments
and through an alias (§2.3). And constants with the name of a type parameter: of the
parameter and a value in one class, the value counts. -/
namespace Names

/-- The `i`-th of the file, after the six paths of the prelude. -/
def decl (i : Nat) : DeclId := ⟨1, if i = 0 then 0 else (6 + i).toUInt32⟩

def aliases : List (String × Written) :=
  [("Scene", n "PackedScene"), ("NodeScene", ap "PackedScene" ["Node"]), ("List", n "Array"), ("Ints", ap "Array" ["int"]),
   ("Table", n "Dictionary"), ("Ages", ap "Dictionary" ["String", "int"]), ("Outcome", n "Result"),
   ("Loaded", ap "Result" ["int", "String"]), ("Job", n "Task"), ("Wait", ap "Task" ["void"]), ("Settle", n "Settled"),
   ("Ended", ap "Settled" ["void"]), ("Call", n "Callable"), ("Sig", n "Signal"), ("Any", n "Variant")]

def right : List (Written × String) :=
  [(n "PackedScene", "PackedScene"), (ap "PackedScene" ["Node"], "PackedScene[Node]"), (n "Scene", "PackedScene"),
   (ap "Scene" ["Node"], "PackedScene[Node]"), (n "NodeScene", "PackedScene[Node]"),
   (.option 0 (n "PackedScene"), "PackedScene?"),
   (n "Array", "Array"), (ap "Array" ["int"], "Array[int]"), (n "List", "Array"), (ap "List" ["int"], "Array[int]"),
   (n "Ints", "Array[int]"),
   (n "Dictionary", "Dictionary"), (ap "Dictionary" ["String", "int"], "Dictionary[String, int]"), (n "Table", "Dictionary"),
   (ap "Table" ["String", "int"], "Dictionary[String, int]"), (n "Ages", "Dictionary[String, int]"),
   (ap "Result" ["int", "String"], "Result[int, String]"), (ap "Outcome" ["int", "String"], "Result[int, String]"),
   (n "Loaded", "Result[int, String]"),
   (ap "Task" ["void"], "Task[void]"), (ap "Job" ["void"], "Task[void]"), (n "Wait", "Task[void]"),
   (ap "Settled" ["void"], "Settled[void]"), (ap "Settle" ["void"], "Settled[void]"), (n "Ended", "Settled[void]"),
   (n "Callable", "Callable"), (n "Call", "Callable"), (n "Signal", "Signal"), (n "Sig", "Signal"),
   (n "Variant", "Variant"), (n "Any", "Variant"),
   (.func 0 false [n "int"] [] none (some (n "void")), "func(int) -> void")]

def wrong : List Written :=
  [n "Result", n "Outcome", n "Task", n "Settled", ap "Callable" ["int"], ap "Signal" ["int"], ap "Any" ["int"],
   ap "Node" ["int"], ap "PackedScene" ["Node", "Node"], ap "Array" ["int", "int"], n "void"]

def types : List (Written × Option String) := right.map (fun (w, t) => (w, some t)) ++ wrong.map (·, none)

def main : DeclId := decl 0
/-- The first of the variables, which come after the aliases. -/
def vars : Nat := 1 + aliases.length
def stack : DeclId := decl (vars + types.length)
def rest (i : Nat) : DeclId := decl (vars + types.length + i)

def cls (name : String) : Decl := { Sample.decl .cls main name with typeParams := [nameOf "E"] }

def decls : List (DeclId × Decl) :=
  SceneSample.prelude_ ++
  (main, { kind := .cls, parent := none, name := some (nameOf "Main") }) ::
  aliases.zipIdx.map (fun ((a, _), i) => (decl (1 + i), { Sample.decl .const main a with init := true })) ++
  types.zipIdx.map (fun (_, i) => (decl (vars + i), { Sample.decl .var main s!"v{i}" with typed := true })) ++
  [(stack, cls "Stack"),
   (rest 1, { Sample.decl .const stack "E" with typed := true, init := true }),
   (rest 2, { Sample.decl .const stack "g" with init := true }),
   (rest 3, cls "Plain"),
   (rest 4, { Sample.decl .const (rest 3) "g" with init := true }),
   (rest 5, { Sample.decl .var (rest 3) "x" with typed := true }),
   (rest 6, cls "Under"),
   (rest 7, { Sample.decl .const (rest 6) "h" with init := true }),
   (rest 8, cls "Typed"),
   (rest 9, { Sample.decl .var (rest 8) "y" with typed := true }),
   (rest 10, cls "Stock"),
   (rest 11, { Sample.decl .const (rest 10) "Item" with init := true }),
   (rest 12, { cls "Holds" with typeParams := [nameOf "T"] }),
   (rest 13, { Sample.decl .const (rest 12) "E" with typed := true, init := true }),
   (rest 14, cls "Twin"),
   (rest 15, { Sample.decl .const (rest 14) "Item" with init := true })]

def project : Project where
  name := "names"
  paths := ["", "res://main.pet"]
  decls := decls
  answers := fun
    -- The prelude, `Main` and seven classes in it.
    | .counts => ⟨16, 4⟩
    | .global m => if m = nameOf "Main" then [.decl main] else if m = nameOf "Base" then [] else Sample.facts decls (.global m)
    | f => Sample.facts decls f
  extends_ := [(main, n "PackedScene"), (rest 6, ap "Stack" ["E"]), (rest 8, ap "Plain" ["E"]),
    -- By a constant that the class declares itself. In `Twin` it means `E` here, and
    -- elsewhere the constant that `Holds` has under that name.
    (rest 10, ap "Plain" ["Item"]), (rest 14, ap "Holds" ["Item"])]
  lists := []
  bounds := [stack, rest 3, rest 6, rest 8, rest 10, rest 12, rest 14].map (·, [[]])
  aliases := aliases.zipIdx.map (fun ((_, w), i) => (decl (1 + i), w)) ++
    [rest 2, rest 4, rest 7, rest 11, rest 15].map (·, n "E")
  written := [((message, .value), n "String"), ((rest 1, .value), n "int"), ((rest 13, .value), n "int"), ((rest 5, .value), n "g"),
      ((rest 9, .value), n "g")] ++
    types.zipIdx.map fun ((w, _), i) => ((decl (vars + i), .value), w)
  -- The real checker reads both the type and value of E to infer the types of g, h and Item.
  constants := [(rest 1, 1), (rest 13, 1)]
  infer := [(rest 2, rest 1), (rest 7, rest 1), (rest 15, rest 13)].map fun (d, e) =>
    ((d, .value), fun v => match v.item (.alias d none) with
      | .value => v.item (.type e .value)
      | _ => none)
  twice := [(rest 14, .item (.alias (rest 15) (some (rest 14))))]
  shows := [((rest 2, .value), some "int"), ((rest 5, .value), some "E"), ((rest 7, .value), some "int"),
      ((rest 9, .value), some "E")] ++
    types.zipIdx.map fun ((_, t), i) => ((decl (vars + i), .value), t)

/-- The variables whose types are errors, the last first. -/
def errors : List Item :=
  (types.zipIdx.filterMap fun ((_, t), i) => if t.isNone then some (.type (decl (vars + i)) .value) else none).reverse

end Names

/-- C++ constructs this input independently and reads the answer with the production decoder. -/
private def buildSample (folder : System.FilePath) : IO Unit := do
  let path := "res://café.pet"
  let layer : Front.Scene.Layer :=
    { externals := [], subs := [], nodes := [], connections := [], broken := none
      own := some { id := "", type := "Resource", props := [
        { name := "values", value := .array none [.int (-7), .string "家"] }] } }
  let world : Front.Scene.World :=
    { files := [⟨"res://a.tres", "Resource", .layer layer⟩,
                ⟨"res://b.gd", "Script", .script ⟨some "B", some (.engine "Node"), [path]⟩⟩,
                ⟨"res://c.scn", "PackedScene", .unread .notAsked⟩,
                ⟨"res://d.png", "", .other⟩]
      skipped := ["res://skip/"], uids := [("uid://a", path)], main := some "res://c.scn"
      autoloads := [⟨"Game", path, true⟩] }
  let input := Front.ProgramWire.snapshot.encode ⟨true, [⟨path, "extends Node\n".toUTF8⟩], some world⟩
  let output := Front.ProgramWire.answer
    [⟨path, .unsupported, ⟨.empty, .empty⟩, ["missing"], [⟨true, "unused", "家"⟩]⟩]
    (some [⟨"res://a.tres", [⟨"broken", "line 3"⟩], [], [⟨false, "file"⟩]⟩])
  IO.FS.writeBinFile (folder / "build.input") input
  IO.FS.writeBinFile (folder / "build.answer") output

unsafe def main (args : List String) : IO Unit := do
  let folder : Option System.FilePath := args.head?.map (·)
  if let some folder := folder then
    IO.FS.createDirAll folder
    buildSample folder
  let run := run folder
  run legalProject (some legal) [.base broken]
  run cyclicProject none [.base broken]
  run loops none [.base broken]
  run skippedProject none []
  run headlessProject none []
  run twiceProject none [.base broken]
  run Scene.project none []
  run Scene.gaps none []
  run Names.project none Names.errors
  IO.println "9 projects passed"
