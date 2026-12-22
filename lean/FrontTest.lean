import Front.Sample
import Front.Wire

/-
Works the sample projects out as C++ does: one item at a time, each call on the
answers there are, the first missing one before the call again.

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
  name    : String
  decls   : List (DeclId × Decl)
  extends_ : List (DeclId × Written)
  lists   : List (DeclId × List Written)
  bounds  : List (DeclId × List (List Written))
  aliases : List (DeclId × Written)
  written : List ((DeclId × Part) × Written)
  infer   : List ((DeclId × Part) × (DeclView → Option View))
  /-- The items that wait for each other, in the order of the waiting. -/
  cycles  : List (List Item) := []
  /-- A file whose `class_name` could not be read. -/
  headless : Option UInt32 := none
  /-- The classes whose `extends` goes through an alias that names something
  else elsewhere, and the alias. -/
  twice   : List (DeclId × Out.Reason) := []

/-- In place of the checker's call: it asks for what decides `Front.Legal`, but
for the constraints, which the type layer's functions will tell. -/
def Project.isLegal (p : Project) (v : DeclView) (d : DeclId) : Bool :=
  (v.decl? d).any fun e => !v.faulty d e && (v.legalParts d).all (fun m => v.item (.legal m)) &&
    (e.kind != .cls || (v.twoMeanings d (p.extends_.lookup d)).isNone)

def Project.facts (p : Project) : (f : Fact) → f.Ans
  | .headless => p.headless
  | f => Sample.facts p.decls f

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
def crossed (i : Item) (a : i.Ans) : i.Ans :=
  let q := (Wire.question.encode (.inr i))
  match Wire.question.decode q with
  | some (.inr j) => if j = i then ((Wire.result i).decode ((Wire.result i).encode a)).getD (placeholder i) else placeholder i
  | _ => placeholder i

/-- Runs a call and gives the items it asked for, in order. Its answers cross as
bytes. -/
@[noinline] unsafe def watch {α : Type} (p : Project) (known : Known) (call : DeclView → α) :
    IO (α × Array Item) := do
  let log ← IO.mkRef #[]
  let view : DeclView :=
    { fact := fun f => ((Wire.answer f).decode ((Wire.answer f).encode (p.facts f))).getD default
      item := fun i => unsafeBaseIO do
        log.modify (·.push i)
        return crossed i ((known.find i).getD (placeholder i)) }
  let a ← IO.lazyPure fun _ => call view
  return (a, ← log.get)

def same : (i : Item) → i.Ans → i.Ans → Bool
  | .alias .., a, b => a == b
  | .base _, a, b => a == b
  | .params _, a, b => a == b
  | .cls _, a, b => a == b
  | .iface _, a, b => a == b
  | .type .., a, b => a == b
  | .legal _, a, b => a == b
  | .const _, .value (.int a), .value (.int b) => a == b
  | .const _, .failed, .failed => true
  | .const _, _, _ => false
  | _, _, _ => true

structure State where
  known  : Known := []
  errors : List (Item × DeclView.Report) := []
  reasons : List (Item × List Out.Reason) := []
  cycles : List (List Item) := []
  asked  : Nat := 0

def order (p : Project) : DeclView := ⟨p.facts, items⟩

unsafe def check (p : Project) (i : Item) (asked : Array Item) : IO Unit := do
  for j in asked do
    unless (order p).mayAsk i j do
      throw <| .userError s!"{p.name}: {repr i} asked for {repr j}"

/-- Every item in `asked` has a part in the call for `i`: without its answer the
call gives something else. An answer or a result that is an error itself shows
nothing. -/
def needed (p : Project) (known : Known) (i : Item) (a : i.Ans) (es : DeclView.Report)
    (asked : Array Item) : IO Unit := do
  if same i a (placeholder i) then return
  let view (known : Known) : DeclView := ⟨p.facts, fun j => (known.find j).getD (placeholder j)⟩
  for j in asked do
    let ofError := match known.find j with
      | some b => same j b (placeholder j)
      | none => true
    unless ofError do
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
  -- What follows the first missing answer was asked after a placeholder.
  let sure := asked.toList.takeWhile fun j => (st.known.find j).isSome
  match asked.toList[sure.length]? with
  | none =>
    check p i asked
    needed p st.known i a es asked
    if header p i && i.failed a && es.errors.isEmpty && es.because.isEmpty then
      throw <| .userError s!"{p.name}: {repr i} failed and does not say why"
    return { st with known := ⟨i, a⟩ :: st.known, asked := st.asked + asked.size
                     errors := if es.errors.isEmpty then st.errors else (i, es) :: st.errors
                     reasons := (i, es.because) :: st.reasons }
  | some j =>
    check p i (sure ++ [j]).toArray
    let chain := i :: waiting
    if chain.contains j then
      -- `j` and all that wait for it, up to `i`, wait for one another.
      let cycle := (chain.takeWhile (· != j) ++ [j]).reverse
      let v := order p
      return { st with known := cycle.map (fun k => ⟨k, v.onCycle k⟩) ++ st.known
                       cycles := cycle :: st.cycles }
    solve p i waiting (← solve p j chain st)

/-- The items of a project's own declarations. -/
def Project.items (p : Project) : List Item :=
  p.decls.flatMap fun (d, e) =>
    (if e.typeParams.isEmpty then [] else [.params d]) ++
    (match e.kind with
    | .cls => [.base d, .cls d]
    | .iface => [.iface d]
    | .func => [.type d .result]
    | .var | .field => [.type d .value]
    | .const => [.alias d none]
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

unsafe def run (p : Project) (expected : Option DeclView) (errors : List Item) : IO Unit := do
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
  if let some v := expected then
    for ⟨i, a⟩ in st.known do
      unless same i a (v.item i) do
        throw <| .userError s!"{p.name}: another answer to {repr i}"
  -- Constraints are checked after every type is known.
  let mut n := st.asked
  for (d, _) in p.decls do
    let (_, asked) ← watch p st.known (lookups · d)
    check p (.legal d) asked
    n := n + asked.size
  IO.println s!"{p.name}: {st.known.length} items, {st.cycles.length} cycles, {n} questions in order"

def n (s : String) : Written := .name 0 (nameOf s)

/-- `c ≤ b` for classes without type arguments, as far as the walk needs. -/
def below (H : Hier) (b : ClassRef) : Nat → ClassRef → Bool
  | 0, c => c == b
  | k + 1, c => c == b || ((H.cls? c).bind (·.base)).any fun a => below H b k a.cls

/-- `(D.new() as Base).n` (§3.1.3): the cast gives `Base`, and not `Base?`, if
`D ≤ Base`. -/
def castThenN (v : DeclView) : Option View :=
  match v.meaning { decl := sA } .all (nameOf "D"), v.meaning { decl := sA } .types (nameOf "Base") with
  | some (.named (.decl d [])), some (.named (.decl b [])) =>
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

/-- `S.a := D.new().m` and `D.m := S().a`. -/
def cyclicProject : Project :=
{ legalProject with
  name := "cyclic"
  decls := shared ++ [(dM, { decl .var d "m" with init := true })]
  infer := [((sA, .value), fun v => v.item (.type dM .value)), ((dM, .value), fun v => v.item (.type sA .value))]
  cycles := [[.type sA .value, .type dM .value]] }

/-- `class A extends B` and `class B extends A` (§2.1.1), found through the depth,
and `const P = Q` with `const Q = P` (§2.3). -/
def loops : Project :=
{ legalProject with
  name := "loops"
  extends_ := [(main, n "Node"), (d, n "Child"), (child, n "D"), (inner, n "Node")]
  aliases := [(ints, n "Ints")]
  infer := []
  cycles := [[.cls d, .cls child], [.alias ints none]] }

def baseD : DeclId := ⟨1, 2⟩
def childInts : DeclId := ⟨2, 20⟩

/-- The parser has skipped a line among the members of `Main`, which may have
declared `Nowhere`. So nobody reports that there is none. -/
def skippedProject : Project :=
{ legalProject with
  name := "skipped"
  decls := shared.map fun (d, e) => (d, { e with skipped := d == main }) }

/-- Another file's `class_name` line cannot be read. It may be `Nowhere`. -/
def headlessProject : Project := { legalProject with name := "headless", headless := some 9 }

/-- `class Child extends Ints` has `const Ints = D` and inherits a `D` from
`Base`, above the `D` of `Main` that `extends` finds (§2.3). -/
def twiceProject : Project :=
{ legalProject with
  name := "twice"
  decls := shared ++ [(baseD, decl .cls base "D"), (childInts, { decl .const child "Ints" with init := true })]
  aliases := legalProject.aliases ++ [(childInts, n "D")]
  twice := [(child, .item (.alias childInts (some child)))] }

unsafe def main : IO Unit := do
  run legalProject (some legal) [.base broken]
  run cyclicProject none [.base broken]
  run loops none []
  run skippedProject none []
  run headlessProject none []
  run twiceProject none [.base broken]
  IO.println "6 projects passed"
