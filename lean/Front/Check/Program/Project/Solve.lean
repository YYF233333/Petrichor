module

public import Front.Check.Program.Context
public import Front.Check.Program.Project.Facts
public import Front.Work

public section

/-
Works out the items of a project (`Front.Item`): what the names in the heads mean, what stands above
each class, and the types and values that nothing writes.

A missing input initially has the same representation as a failed one. In each stratum
the solver retries failed items while they make progress. It uses the first successful
answer for the rest of that stratum. Diagnostics are collected against the final view.

Of a class or interface with a fault the answer counts too (`Front.Header`). It has how far up the walk goes, which
grows without an end on a circle. So the circles of these are found by what each names, and have the
answer of `onCycle`.
-/

namespace Front.Check.Program
open Types Out

/-! ## Answers -/

/-- By the declaration that each item is of. -/
abbrev Known := Std.HashMap DeclId (List ((i : Item) × Answer i))

def Known.find? (known : Known) (i : Item) : Option (Answer i) :=
  (known.getD i.owner []).findSome? fun ⟨j, a⟩ => if h : j = i then some (h ▸ a) else none

def Known.put (known : Known) (i : Item) (a : Answer i) : Known :=
  known.insert i.owner (⟨i, a⟩ :: (known.getD i.owner []).filter (·.1 != i))

/-- None for a body that nobody has worked out. -/
def Known.body? (known : Known) (b : BodyId) : Option (Answer (.body b)) := known.find? (.body b)

namespace Scripts
variable (s : Scripts)

def view (known : Known) : DeclView where
  fact := s.fact
  item i := match known.find? i with
    | some a => a.ans
    | none => (inferInstance : Inhabited i.Ans).default

/-! ## The trees of an item -/

/-- How the declaration comes to the type of a part. -/
def typing (m : Made) (p : Part) : Option Typing :=
  let value (role : Role) (loc : Option Syntax.Loc) : Typing := match role, m.body? role with
    | .init, some e | .default _, some e => .inferred e
    | _, _ => .omitted loc
  match p with
  | .parent | .owner => do
    let n : NameId := s.host (.name (if p == .parent then "parent" else "owner"))
    guard (m.decl.annotations.contains n)
    return ((m.related.lookup n).map .written).getD (.omitted none)
  | p => match m.head.typeOf p, p with
    | some t, _ => some (.written t)
    | none, .param i => (m.head.params[i]?).map fun q => value (.default i) (some q.loc)
    | none, _ => some (value .init none)

/-- None for a file that could not be read. -/
def source : (i : Item) → Option i.Source
  | .alias k _ => (s.made.get? k).bind (·.init?)
  | .const d => (s.made.get? d).map (·.init?)
  | .base d => (readable d).map (·.head.extends_)
  | .params d => (readable d).map (·.head.typeParams)
  | .cls d | .iface d => (readable d).map (·.head.interfaces)
  | .legal d => (readable d).map (·.head)
  | .type d p => (s.made.get? d).bind (s.typing · p)
  | .body b => (s.made.get? b.owner).bind (·.body? b.role)
  | .required _ | .loaded _ => some ()
where
  readable (d : DeclId) : Option Made := (s.made.get? d).filter (!·.decl.skipped)

/-- The errors of the declarations with the name of `d` in its scope, if it is not the only one (§2.2.1). Nothing says
which of them a use means. -/
def twins (v : DeclView) (d : DeclId) : List Diag :=
  match s.made.get? d with
  | some m => match m.decl.name with
    | some n => (scopesOf s.made m).flatMap fun scope => (s.named.getD (scope, n) []).flatMap fun twin =>
        (v.decl? twin).elim [] fun e => ((Check.unique_2_2_1 twin e : Judge Unit Unit).run v ()).2
    | none => []
  | none => []

/-- What is wrong with the item `i` of a file without trees. Its `class_name` can be known all the same
(`Text.odd`), and that something else has it is the error of `legal` (`Front.disputed`). -/
def ofName (v : DeclView) (i : Item) : List Diag :=
  match i with
  | .legal d => (v.decl? d).elim [] fun e => ((Check.taken_2_1_1_2 d e : Judge Unit Unit).run v ()).2
  | _ => []

/-- One call for an item. -/
def work (known : Known) (i : Item) : Answer i :=
  let failed : i.Ans := (inferInstance : Inhabited i.Ans).default
  let v := s.view known
  match s.source i with
  | none => { ans := failed, diags := ofName v i, because := [.syntax i.owner.file] }
  | some source => match (if i matches .type .. | .const _ | .alias .. then s.twins v i.owner else []) with
    | [] => match i, source with
      -- With why the summary of a body is not certain, which the view does not tell.
      | .required c, _ => Check.requiredItem v known.body? c
      | i, source => v.workItem i source
    | diags => { ans := failed, diags }

/-! ## Rounds -/

/-- Works each of them out, and gives those that failed. -/
def round (known : Known) (items : List Item) : Known × List Item :=
  let (known, failed) := items.foldl (init := (known, [])) fun (known, failed) i =>
    let a := s.work known i
    (known.put i a, if i.failed a.ans then i :: failed else failed)
  (known, failed.reverse)

/-- Up to `n` rounds, as long as one more succeeds. -/
def rounds : Nat → Known → List Item → Known × List Item
  | 0, known, items => (known, items)
  | n + 1, known, items =>
    let (known, failed) := s.round known items
    if failed.isEmpty || failed.length = items.length then (known, failed) else rounds n known failed

/-- Each round but the last has one item less. -/
def settle (known : Known) (items : List Item) : Known × List Item := s.rounds (items.length + 1) known items

/-! ## Circles of classes and interfaces -/

/-- The scripts' classes and interfaces that the head of `i` names. -/
def heads (v : DeclView) : Item → List Item
  | .cls c =>
    let up := (v.item (.cls c)).says
    (match up.base.cls with | .script b => [.cls b] | .engine _ => []) ++ up.implements.map (.iface ·.iface)
  | .iface i => (v.item (.iface i)).says.parents.map (.iface ·.iface)
  | _ => []

/-- What `n` steps upwards from `at_` reach, beside `seen`. -/
def reached (v : DeclView) : Nat → (at_ seen : List Item) → List Item
  | 0, _, seen => seen
  | n + 1, at_, seen =>
    let next := (at_.flatMap (heads v)).eraseDups.filter (!seen.contains ·)
    if next.isEmpty then seen else reached v n next (seen ++ next)

/-- Those of `failed` that stand above themselves get their answers, and then those below them. -/
def faulty (known : Known) (failed : List Item) : Known :=
  let v := s.view known
  let (circle, below) := failed.partition fun i => (reached v failed.length [i] []).contains i
  let known := circle.foldl (init := known) fun known i =>
    known.put i { ans := onCycle i, because := ((known.find? i).map (·.because)).getD [] }
  -- A round is one step further down, at least.
  below.foldl (init := known) fun known _ => (s.round known below).1

/-! ## The items there are -/

/-- The names in the tree of an initializer or of a head. -/
def namesIn (r : Syntax.Raw) : List NameId :=
  r.nodes.filterMap fun r => match r.data with
    | .root n => n
    | .segment n => some n
    | .name n => n.map (·.name)
    | _ => none

/-- The constants that the `extends` with the names `names` can go through: those with one of these names, and with one that
the initializer of such a constant has. `consts` are by their names. -/
def aliasesFrom (consts : Std.HashMap NameId (List (DeclId × List NameId))) :
    Nat → (names : List NameId) → (seen : List DeclId) → List DeclId
  | 0, _, seen => seen
  | n + 1, names, seen =>
    let next := (names.eraseDups.flatMap (consts.getD · [])).filter fun k => !seen.contains k.1
    if next.isEmpty then seen else aliasesFrom consts n (next.flatMap (·.2)) (seen ++ next.map (·.1))

/-- The constants whose initializers may name a type. -/
def untyped (made : List Made) : List Made := made.filter fun m => m.decl.kind == .const && !m.decl.typed

/-- What the names in the heads mean. -/
def names (made : List Made) : List Item :=
  let aliases := untyped made
  let consts := aliases.foldl (init := {}) fun consts m => match m.decl.name, m.init? with
    | some n, some e => consts.insert n ((m.id, namesIn e.raw) :: consts.getD n [])
    | _, _ => consts
  aliases.map (.alias ·.id none) ++ (made.filter (·.decl.kind == .cls)).flatMap fun c =>
    let through := match c.head.extends_ with
      | some e => aliasesFrom consts (aliases.length + 1) (namesIn e.raw) []
      | none => []
    through.map (.alias · (some c.id)) ++ [.base c.id]

/-- The constant names no type, so it has one itself (§2.3). -/
def isValue (v : DeclView) (m : Made) : Bool := v.item (.alias m.id none) matches .value

/-- The types that are written, or those that are not. -/
def types (v : DeclView) (written : Bool) (made : List Made) : List Item :=
  made.flatMap fun m =>
    let parts : List Part := match m.decl.kind with
      | .const => if m.decl.typed || isValue v m then [.value] else []
      | .cls => [.parent, .owner].filter fun p => (s.typing m p).isSome
      | _ => m.decl.parts
    (parts.filter fun p => v.written m.id p == written).map (.type m.id)

def values (v : DeclView) (made : List Made) : List Item :=
  (made.filter fun m => match m.decl.kind with
    | .const => m.decl.typed || isValue v m
    | .case => !(m.decl.parent.bind v.decl?).any (·.payload)
    -- Only a constant that builds the struct asks for it.
    | .field => m.decl.init
    | _ => false).map (.const ·.id)

/-- What the class of a script extends, or none where its `extends` has an error. -/
def baseOf (known : Known) (d : DeclId) : Option ClassRef := ((s.view known).item (.base d)).map (·.cls)

/-- With which nodes run each class. `known` has the `base` of them all, so these answers are final, and they are there before
the first item that may ask for `Fact.nodes`: no `alias` and no `base` does. -/
def mount (known : Known) : Scripts := { s with scenes := s.scenes.map (·.withBases (s.baseOf known)) }

/-- Every item, without the errors of circles, and the scripts with which they were worked out. Of the bodies there are only
those by which the variables are known that still need a value: each `_init`, and the accessors that can ask for one. -/
def solved : Scripts × Known × Inspections :=
  let made := s.all.flatMap (·.made)
  let of (kind : DeclKind) (item : DeclId → Item) := (made.filter (·.decl.kind == kind)).map (item ·.id)
  let known := (s.settle {} (names made)).1
  let s := s.mount known
  let v := s.view known
  let known := (s.settle known ((made.filter (!·.decl.typeParams.isEmpty)).map (.params ·.id) ++ s.types v true made)).1
  let (known, failed) := s.settle known (of .cls .cls ++ of .iface .iface)
  let known := s.faulty known failed
  let v := s.view known
  let known := (s.settle known (s.types v false made ++ values v made)).1
  let known := (s.settle known (made.reverse.map (.legal ·.id))).1
  let v := s.view known
  let inits := (made.filter (·.decl.isInit)).map fun m => (⟨m.id, .func⟩ : BodyId)
  let accessors := (made.filter (·.decl.kind == .cls)).flatMap fun m => Check.askedBodies v m.id
  -- Only construction checks need these summaries now. Keep the same decisions
  -- for selection, which runs once every class has its required fields.
  let (known, inspected) := (inits ++ accessors).eraseDups.foldl (init := (known, ({} : Inspections))) fun (known, inspected) b =>
    match s.source (.body b) with
    | none => (known.put (.body b) (s.work known (.body b)), inspected)
    | some t =>
      let run := Check.inspectBody v b t
      let a := Check.summaryOf v b run
      (known.put (.body b) a, inspected.insert b.owner (⟨b, run⟩ :: inspected.getD b.owner []))
  (s, (s.round known (of .cls .required)).1, inspected)

/-! ## Items that wait for each other -/

/-- The item that `i` failed for, if it has no error of its own. -/
def waits (known : Known) (i : Item) : Option Item :=
  (known.find? i).bind fun a =>
    if !i.failed a.ans || a.diags.any Diag.isError then none
    else a.because.findSome? fun | .item j => some j | _ => none

/-- The items from `i` on, each of which waits for the next, if the last one waits for `i`. -/
def circleOf (known : Known) (i : Item) : Nat → (last : Item) → (found : List Item) → Option (List Item)
  | 0, _, _ => none
  | n + 1, last, found => match waits known last with
    | none => none
    | some j => if j = i then some found.reverse else if found.contains j then none else circleOf known i n j (j :: found)

/-- The same with the errors of circles. Whatever asks further needs the scripts that this gives. -/
def solve : Scripts × Known × Inspections :=
  let (s, known, inspected) := s.solved
  let v := s.view known
  let items : List Item := s.made.toList.flatMap fun (d, _) => (known.getD d []).map (·.1)
  let circles := items.filterMap fun i => (circleOf known i (items.length + 1) i [i]).map fun circle =>
    (i, (cycleDiags v v.bodiesIn circle).filter fun d => d.at_ == Stand.code (declPlace v i.owner))
  let known := circles.foldl (init := known) fun known (i, diags) => match known.find? i with
    | some a => known.put i { a with diags }
    | none => known
  (s, known, inspected)

end Scripts

/-- Where the reason leads: to an item with an error of its own, or to a place without one. -/
def origin (known : Known) : Nat → Reason → Reason
  | 0, why => why
  | n + 1, .item i => match known.find? i with
    | some a =>
      if a.diags.any Diag.isError then .item i
      else match a.because with
        | why :: _ => origin known n why
        | [] => .item i
    | none => .item i
  | _ + 1, why => why

/-- The file of an `origin`, and whether nothing is wrong there but that the compiler does not support it yet. -/
def Scripts.blame (s : Scripts) (known : Known) : Reason → UInt32 × Bool
  | .item i => (i.owner.file, (known.find? i).any (·.diags.all fun d => !d.isError || isGap d))
  | .syntax file => (file, (s.files.get? file).any fun f => f.text matches .odd)
  | .here p => (p.piece.file, false)
  | .internal p => (p.piece.file, true)

end Front.Check.Program
