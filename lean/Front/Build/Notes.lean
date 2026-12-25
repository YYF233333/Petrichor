import Front.Build.Project.Solve
import Front.Message

/-
The annotations of a file (§2.5): whether each is one of the language and can stand where it does, what
is wrong with its arguments, and which warnings are ignored where.

Those of a declaration are checked with it, their arguments as code of the class around (`argued`). What
is about warnings can stand in front of a statement or of a branch of a `match` too, or alone, and so can
an export group. `Script.notes` has every annotation as the grammar has read it, wherever it stands, so
none is left out, and `Script.about` what each is about. One rule says of all what their arguments have to
be (`Check.args_2_5`).

A warning or a hint never becomes a `Problem`, and an error is never ignored: `heard` gets the first and
gives them back as `Notice`s, and only looks at the errors.
-/

namespace Front.Build
open Types Out Syntax SyntaxKinds

/-! ## What a report becomes -/

def problemOf (v : DeclView) (position : Place → Option Position) (span : Place → Option Span) (d : Diag) : Problem :=
  let of {α : Type} (f : Place → Option α) : Option α := match d.at_ with
    | .code at_ => f at_
    | _ => none
  { unsupported := d.issue matches .internal _
    at_ := of position
    text := match d.issue with
      | .internal what => s!"The compiler does not support this yet ({what})."
      | _ => d.text v
    span := of span }

def notYet (at_ : Option Position) (what : String) (span : Option Span := none) : Problem :=
  { unsupported := true, at_, text := s!"The compiler does not support {what} yet.", span }

/-! ## How far a `@warning_ignore` reaches

§2.5: it is about the head of what has a block, and about all of anything else. A body in the line of its
`:` belongs to the head, up to the end of that line. -/

section
variable (words : Array Grammar.Word)

/-- The first word from `i` on that begins a line, or `stop`. Where a bracket is open, a line goes on (§1.1 item 3). `n` words
are looked at, at most. -/
def lineStop (stop : Nat) : (n i depth : Nat) → Nat
  | 0, _, _ => stop
  | n + 1, i, depth =>
    match words[i]? with
    | none => stop
    | some w =>
      if stop ≤ i || depth == 0 && w.start.isSome then min i stop
      else lineStop stop n (i + 1) <| match w.token with
        | .sign "(" | .sign "[" | .sign "{" => depth + 1
        | .sign ")" | .sign "]" | .sign "}" => depth - 1
        | _ => depth

/-- The word behind the last one that an annotation in front of `r` is about. -/
def reachOf (r : Raw) : UInt32 :=
  match blockOf r with
  | none => r.loc.stop
  | some b => (lineStop words r.loc.stop.toNat words.size b.loc.first.toNat 0).toUInt32

/-- By the first word of each annotation, what a `@warning_ignore` there covers. -/
def reaches (script : Script) (nodes : Array Raw) : Std.HashMap UInt32 Span :=
  let covered (first : UInt32) (r : Raw) : Span :=
    if r.kind != .file then ⟨min first r.loc.first, reachOf words r⟩ else
    let head := r.items.filter (·.kind matches .classNameClause | .extendsClause | .implementsClause)
    ⟨0, head.foldl (fun stop clause => max stop clause.loc.stop) 0⟩
  let all := script.about.foldl (init := {}) fun all (note, r) => all.insert note.loc.first (covered note.loc.first r)
  -- Between the first word of a branch and its patterns there are only its annotations, and no node has them.
  nodes.foldl (init := all) fun all r =>
    if r.kind != .matchBranch then all else
    let first := r.loc.first.toNat
    let stop := (r.part Slot.MatchBranch.patterns).elim first (·.loc.first.toNat)
    (List.range (stop - first)).foldl (init := all) fun all i => all.insert (first + i).toUInt32 (covered r.loc.first r)

end

/-! ## Annotations of declarations -/

/-- §2.5: whether an annotation can stand on the declaration `e`, which is in one of the kind `around`. None if the language
has no such annotation. -/
def stands (name : String) (e : Decl) (around : Option DeclKind) : Option Bool :=
  let ofObject := around == some .cls && !e.static
  match name with
  | "warning_ignore" => some true
  | "tool" | "icon" | "static_unload" | "parent" | "owner" => some e.parent.isNone
  | "abstract" => some (e.kind == .cls || e.kind == .func && ofObject)
  | "readonly" => some (e.kind == .var && around == some .iface)
  | "late" => some (e.kind == .var && around == some .cls)
  | "onready" => some (e.kind == .var && ofObject)
  | "reflect" => some ((e.kind matches .var | .func | .signal) && ofObject)
  | "rpc" => some (e.kind == .func && ofObject)
  | _ =>
    if (Check.exports.lookup name).isSome then some (e.kind == .var && ofObject)
    -- These have a line of their own.
    else if Check.groups.contains name then some false
    else none

/-- What the annotations of the class of a file take, of which `Check.args_2_5` knows nothing, with an example. -/
def ofClass : List (String × String) :=
  [("icon", "the path of an image, as in \"@icon(\"res://icon.svg\")\""), ("parent", "a class, as in \"@parent(Node2D)\""),
   ("owner", "a class, as in \"@owner(Node2D)\"")]

/-- The values of the arguments of an annotation on `d`, its `i`-th, and what is wrong with them (§2.5, §3.6.3). They are
checked by themselves, as an initial value is (`Check.constantValue`), and names in them mean what they do in the class
around. -/
def argued (v : DeclView) (d : DeclId) (i : Nat) (n : NameId) (args : List Expr) : Except Reason (List ConstVal) × List Diag :=
  let args := args.map (·.grouped)
  Check.inside v ⟨d, .annotation i⟩
    (fun c => .each <| args.map fun e =>
      (c.valueFor e.id (pure none) (Check.Walk.expr c e)).seq (.worth e.id (Check.Constant.worth c e)))
    fun c => do
      let value (e : Expr) : Judge Check.St ConstVal := do
        if (← Check.look (.worth e.id)) matches .uncomputed .. then Check.unwritten "constants" (c.at_ e.id)
        Check.constant c.site.piece e.id
      Check.args_2_5 (Check.noteAt d i) n args value
      args.mapM value

def constOf : Literal → Option ConstVal
  | .int n => some (.int n)
  | .twoTo63 => none
  | .float x => some (.float x)
  | .string s => some (.string s)
  | .stringName s => some (.stringName s)
  | .nodePath s => some (.nodePath s)
  | .bool b => some (.bool b)
  | .null | .none => some .none

/-- The value of an argument that is written as a literal. -/
def literal : Expr → Option ConstVal
  | .literal _ x => constOf x
  | .paren _ e => literal e
  | .unary _ .negate (.literal _ (.int n)) => some (.int (-n))
  | .unary _ .negate (.literal _ (.float x)) => some (.float (x ^^^ 0x8000000000000000))
  | _ => none

/-- What the check of the annotations of a file gives. -/
structure Notes where
  problems  : List Problem := []
  /-- Those that cannot stand where they do. Nothing else has to be said of them. -/
  misplaced : List Stand := []
  ignored   : List Ignored := []

namespace Scripts
variable (s : Scripts)

/-- The words of a place. A name and an operator are one, and so is what stands for the class of a file. -/
def span (p : Place) : Option Span := do
  let (d, role) := match p.piece with
    | .decl d => (d, none)
    | .body b => (b.owner, some b.role)
  let m ← s.made.get? d
  let base ← match role with
    | none => some m.node
    | some role => (m.bodies.find? (·.role = role)).map (·.node)
  let .read _ nodes := (← s.files.get? d.file).text | none
  let at_ ← word nodes base p.spot
  let one : Span := ⟨at_, at_ + 1⟩
  let .node id := p.spot | return one
  let r ← nodes[(base + id).toNat]?
  return if r.kind == .file then one else ⟨r.loc.first, r.loc.stop⟩

/-- The annotations of the declaration `m`: what is wrong with them, those that are misplaced, and by the number of its node
the values that the arguments of each have. -/
def annotated (v : DeclView) (m : Made) : List Problem × List Stand × List (UInt32 × Option (List ConstVal)) :=
  let around := (m.decl.parent.bind v.decl?).map (·.kind)
  let all : List (Nat × NameId × List Expr × UInt32) := m.bodies.filterMap fun
    | { role := .annotation i, tree := .mk _ (some n) _ args, node } => some (i, n.name, args, node)
    | _ => none
  all.foldr (init := ([], [], [])) fun (i, n, args, node) (problems, misplaced, values) =>
    let at_ := Check.noteAt m.id i
    let name := v.text n
    let said (ds : List Diag) : List Problem := (ds.filter (·.isError)).map (problemOf v s.position s.span)
    let takes : List Problem := match ofClass.lookup name with
      | some what => [{ unsupported := false, at_ := s.position at_, text := s!"@{name} takes {what}.", span := s.span at_ }]
      | none => []
    match stands name m.decl around with
    -- `Check.fits_2_5` says it of an export.
    | none => (if name.startsWith "export" then problems else said [⟨.undeclared n, .code at_, []⟩] ++ problems, misplaced, values)
    | some false => (said [⟨.annotation n .kind, .code at_, []⟩] ++ problems, .code at_ :: misplaced, values)
    | some true =>
      if name == "parent" || name == "owner" then
        let wrong := match args with
          | [x] => said ((Check.nodeOf_2_5 (σ := Unit) m.id i (if name == "parent" then .parent else .owner) name x).run v ()).2
          | _ => takes
        (wrong ++ problems, misplaced, values)
      else
        let (found, ds) := argued v m.id i n args
        let wrong := match name, found with
          | "icon", .ok [.string path] => if path == "" then takes else []
          | "icon", .ok _ => takes
          | _, _ => []
        (said ds ++ wrong ++ problems, misplaced, (node, found.toOption) :: values)

/-- Which warnings are ignored where in the file, and what is wrong with what says so, and with export groups. `known` has the
values of the arguments of the annotations that `annotated` has checked, by the first word of each. Of any other an argument
that is no literal is not worked out: what its names mean depends on where in a function it stands. -/
def ignoredIn (v : DeclView) (script : Script) (words : Array Grammar.Word) (nodes : Array Raw)
    (known : Std.HashMap UInt32 (Option (List ConstVal))) : List Ignored × List Problem := Id.run do
  let place (i : UInt32) : Option Position := (words[i.toNat]?).map fun w => positionOf script w.place
  let wrong (at_ : Span) (text : String) : Problem := { unsupported := false, at_ := place at_.first, text, span := some at_ }
  let spanOf (l : Loc) : Span := ⟨l.first, l.stop⟩
  let reach := reaches words script nodes
  let mut ignored : Array Ignored := #[]
  -- The regions without an end so far, by their places in `ignored`.
  let mut opened : List (String × Nat) := []
  let mut problems : List Problem := []
  for .mk loc n _ args in script.notes do
    let some n := n | continue
    let name := v.text n.name
    let aboutWarnings := name == "warning_ignore" || Grammar.regions.contains name
    if !aboutWarnings && !Grammar.exportGroups.contains name then continue
    let values := match known.get? loc.first with
      | some (some values) => values.map some
      | _ => args.map literal
    if !known.contains loc.first then
      let found := (Check.args_2_5 (σ := Unit) ⟨.decl ⟨script.id, 0⟩, .name 0⟩ n.name args fun e => pure ((literal e).getD .later)).run v ()
      problems := problems ++ found.2.map fun d => wrong ⟨n.token, n.token + 1⟩ (d.text v)
      -- A group is not supported in any case (`Scripts.limits`).
      if aboutWarnings then
        for (e, value) in args.zip values do
          if value.isNone then
            let at_ := spanOf e.raw.loc
            problems := problems ++ [notYet (place at_.first) "the name of a warning that is not written as a string here" (some at_)]
    if !aboutWarnings then continue
    for (e, value) in args.zip values do
      let some (.string code) := value | continue
      let at_ := spanOf e.raw.loc
      let one (over : Span) : Ignored := { code, word := at_.first, at_ := place at_.first, over }
      if name == "warning_ignore" then
        match reach.get? loc.first with
        | some over => ignored := ignored.push (one over)
        | none => problems := problems ++ [notYet (place loc.first) "@warning_ignore in this place" (some (spanOf loc))]
      else if name == "warning_ignore_start" then
        if (opened.lookup code).isSome then problems := problems ++ [wrong at_ s!"{quoted code} is ignored here already."]
        else
          opened := (code, ignored.size) :: opened
          ignored := ignored.push (one ⟨loc.stop, words.size.toUInt32⟩)
      else match opened.lookup code with
        | none => problems := problems ++ [wrong at_ s!"{quoted code} is not ignored here, so there is nothing to restore."]
        | some i =>
          opened := opened.filter (·.1 != code)
          ignored := ignored.modify i fun x => { x with over := { x.over with stop := loc.first } }
  return (ignored.toList, problems)

/-- The annotations of a file, those of all its declarations and statements. -/
def notes (v : DeclView) (script : Script) : Notes :=
  match script.text with
  | .read words nodes =>
    let each := script.made.map (s.annotated v)
    let values : List (UInt32 × Option (List ConstVal)) := each.flatMap (·.2.2)
    let known : Std.HashMap UInt32 (Option (List ConstVal)) := values.foldl (init := {}) fun known (node, found) =>
      match nodes[node.toNat]? with
      | some r => known.insert r.loc.first found
      | none => known
    let (ignored, problems) := ignoredIn v script words nodes known
    { problems := each.flatMap (·.1) ++ problems, misplaced := each.flatMap (·.2.1), ignored }
  | _ => {}

end Scripts

/-! ## What the user hears -/

def Span.meets (a b : Span) : Bool := a.first < b.stop && b.first < a.stop

/-- The names of warnings that nothing in the compiler looks for yet. Nobody knows whether such a name is of use. -/
def unasked : List String := ["shared_resource", "text_conversion"]

/-- By which the hint about a name that is of no use is known itself. -/
def unusedIgnore : String := "unused_ignore"

/-- What is left of the warnings and hints `said` of a file, in the order of the text, with a hint at each name that ignores
none. Whether one does is known only if all of the file has been checked, and if no error where it reaches can have kept a
warning back (`Front.Quiet`). -/
def heard (v : DeclView) (position : Place → Option Position) (span : Place → Option Span) (ignored : List Ignored) (said : List Diag)
    (problems : List Problem) : List Notice :=
  let covers (i : Ignored) (code : String) (word : UInt32) : Bool := i.code == code && i.over.first ≤ word && word < i.over.stop
  let found : List (Notice × Option UInt32) := (Judge.firsts (said.filter (!·.isError))).map fun d =>
    let of {α : Type} (f : Place → Option α) : Option α := match d.at_ with
      | .code at_ => f at_
      | _ => none
    ({ hint := d.issue.severity == .hint, code := d.issue.code, at_ := of position, text := d.text v }, (of span).map (·.first))
  let useless := ignored.filter fun i =>
    i.code != unusedIgnore && !unasked.contains i.code && !found.any (fun (n, word) => word.any (covers i n.code)) &&
      problems.all fun p => !p.unsupported && p.span.any (!i.over.meets ·)
  let hints : List (Notice × Option UInt32) := useless.map fun i =>
    ({ hint := true, code := unusedIgnore, at_ := i.at_, text := s!"Nothing here is reported as {quoted i.code}, so there is nothing to ignore." },
      some i.word)
  let left := (found ++ hints).filter fun (n, word) => !word.any fun word => ignored.any (covers · n.code word)
  let place (n : Notice) : Nat × Nat := (n.at_.map fun p => (p.line.toNat, p.column.toNat)).getD (0, 0)
  (left.map (·.1)).mergeSort fun a b =>
    let (l, c) := place a
    let (m, d) := place b
    l < m || l == m && c ≤ d

end Front.Build
