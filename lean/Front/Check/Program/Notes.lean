import Front.Check.Program.Given
import Front.Check.Program.Project.Facts
import Front.Check.Program.Context
import Front.Check.Decl.Arguments
import Front.Message

/-
The annotations of a file (§2.5): whether each is one of the language and can stand where it does, what
is wrong with its arguments, and which warnings are ignored where.

Those of a declaration are checked with it (`Scripts.annotated`). What is about warnings can stand in front of a statement or of a
branch of a `match` too, or alone, and so can an export group. `Script.notes` has every annotation as the grammar has read it,
wherever it stands, so none is left out, and `Script.about` what each is about. An argument is a constant where it
stands (`Front.Check.Program.Given`). One rule says of all what their arguments have to be (`Check.args_2_5`), but each name of a warning is
looked at by itself, so that an error stands at the one that is wrong.

A warning or a hint never becomes a `Problem`, and an error is never ignored: `heard` gets the first and
gives them back as `Notice`s, and only looks at the errors.
-/

namespace Front.Check.Program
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
  -- The head of a file has its annotations, also where nothing else is in it.
  let ofFile := (script.about.filter (·.2.kind == .file)).map (·.1)
  let covered (first : UInt32) (r : Raw) : Span :=
    if r.kind != .file then ⟨min first r.loc.first, reachOf words r⟩ else
    let head := ofFile ++ r.items.filter (·.kind matches .classNameClause | .extendsClause | .implementsClause)
    ⟨0, head.foldl (fun stop part => max stop part.loc.stop) 0⟩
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

/-- The values of the arguments of the annotation `n`, whose root is that of `b`, and what is wrong with them (§2.5, §3.6.3). -/
def argued (v : DeclView) (b : BodyId) (n : NameId) (args : List Expr) : Except Reason (List ConstVal) × List Diag :=
  arguments v b args fun c => do
    Check.args_2_5 ⟨.body b, .name 0⟩ n args fun e => given c e.id
    args.mapM fun e => given c e.id

/-- What the check of the annotations of a file gives. -/
structure Notes where
  problems  : List Problem := []
  /-- Those that cannot stand where they do. Nothing else has to be said of them. -/
  misplaced : List Stand := []
  ignored   : List Ignored := []

/-- By which the hint about a name that is of no use is known itself. -/
def unusedIgnore : String := "unused_ignore"

namespace Scripts
variable (s : Scripts)

/-- The words of a spot. A name and an operator are one, and so is what stands for the class of a file. `base` is the number of
the node from which the ids of the piece count. -/
def spanIn (nodes : Array Raw) (spot : CoreK.Spot) (base : UInt32) : Option Span := do
  let at_ ← word nodes base spot
  let one : Span := ⟨at_, at_ + 1⟩
  let .node id := spot | return one
  let r ← nodes[(base + id).toNat]?
  return if r.kind == .file then one else ⟨r.loc.first, r.loc.stop⟩

def span (p : Place) : Option Span := do
  let (d, role) := match p.piece with
    | .decl d => (d, none)
    | .body b => (b.owner, some b.role)
  let m ← s.made.get? d
  let base ← match role with
    | none => some m.node
    | some role => (m.bodies.find? (·.role = role)).map (·.node)
  let .read _ nodes := (← s.files.get? d.file).text | none
  spanIn nodes p.spot base

/-- What a report in the file `home` says, with the places in other files that it is about, as the scene that lacks a node
(§6.6.2 point 2). -/
def textOf (v : DeclView) (home : String) (d : Diag) : String :=
  let others := ((d.pointsTo v).map s.standing).eraseDups.filter fun (path, _) => path != home && path != ""
  others.foldl (init := d.text v) fun text (path, at_) => s!"{text} {(d.alsoText.dropSuffix ".").toString} ({placeText path at_})."

/-- What becomes of a report in a script. -/
def problem (v : DeclView) (d : Diag) : Problem :=
  let p := problemOf v s.position s.span d
  if p.unsupported then p else { p with text := s.textOf v (s.standing d.at_).1 d }

/-- What is wrong with the annotations of the declaration `m`, and those that are misplaced. Not every `@warning_ignore` of `m`
is among `Decl.annotations`, so `directives` looks at all of these. -/
def annotated (v : DeclView) (m : Made) : List Problem × List Stand :=
  let around := (m.decl.parent.bind v.decl?).map (·.kind)
  let all : List (Nat × NameId × List Expr) := m.bodies.filterMap fun
    | { role := .annotation i, tree := .mk _ (some n) _ args, .. } => some (i, n.name, args)
    | _ => none
  all.foldr (init := ([], [])) fun (i, n, args) (problems, misplaced) =>
    let at_ := Check.noteAt m.id i
    let name := v.text n
    let said (ds : List Diag) : List Problem := (ds.filter (·.isError)).map (s.problem v)
    let takes : List Problem := match ofClass.lookup name with
      | some what => [{ unsupported := false, at_ := s.position at_, text := s!"@{name} takes {what}.", span := s.span at_ }]
      | none => []
    if name == "warning_ignore" then (problems, misplaced) else
    match stands name m.decl around with
    -- `Check.fits_2_5` says it of an export.
    | none => (if name.startsWith "export" then problems else said [⟨.undeclared n, .code at_, []⟩] ++ problems, misplaced)
    | some false => (said [⟨.annotation n .kind, .code at_, []⟩] ++ problems, .code at_ :: misplaced)
    | some true =>
      if name == "parent" || name == "owner" then
        let wrong := match args with
          | [x] => said ((Check.nodeOf_2_5 (σ := Unit) m.id i (if name == "parent" then .parent else .owner) name x).run v ()).2
          | _ => takes
        (wrong ++ problems, misplaced)
      else
        let (found, ds) := argued v ⟨m.id, .annotation i⟩ n args
        let wrong := match name, found with
          | "icon", .ok [.string path] => if path == "" then takes else []
          | "icon", .ok _ => takes
          | _, _ => []
        (said ds ++ wrong ++ problems, misplaced)

/-! ## Directives about warnings, and export groups -/

/-- Those that are not in the code of a function, each with the declaration in whose scope its arguments stand. A `@warning_ignore`
is about the next declaration, also over a directive (§1.4.1 item 1). A directive and a group are about none, so theirs is the class
around them. -/
def amongMembers (v : DeclView) (script : Script) (nodes : Array Raw) : List (DeclId × NameId × Raw) :=
  let made : Std.HashMap UInt32 DeclId := script.made.foldl (init := {}) fun made m => made.insert m.node m.id
  let named (names : List String) (d : DeclId) (note : Raw) : Option (DeclId × NameId × Raw) :=
    (nameOf note).bind fun n => if names.contains (v.text n) then some (d, n, note) else none
  let own := script.about.filterMap fun (note, of) => (made.get? of.loc.id).bind (named ["warning_ignore"] · note)
  let between := nodes.toList.flatMap fun r => match linesUnder r, made.get? r.loc.id with
    | (lines, true), some d => lines.filterMap fun line =>
        if line.kind == .annotation then named (Grammar.regions ++ Grammar.exportGroups) d line else none
    | _, _ => []
  own ++ between

/-- What their arguments are worth that are no literals and name warnings, those in functions too, or what is wrong with them, by the
first word of each. One that no check goes through is not there. The problems are those of the groups, and of a second
`@warning_ignore` on one declaration, which §2.5 has for every annotation (`Check.clash_2_5`). -/
def directives (v : DeclView) (script : Script) (words : Array Grammar.Word) (nodes : Array Raw) :
    Std.HashMap UInt32 (Except (List Problem) ConstVal) × List Problem := Id.run do
  let mut found : Std.HashMap UInt32 (Except (List Problem) ConstVal) := {}
  let mut problems : List Problem := []
  let mut seen : Std.HashSet DeclId := {}
  -- `said` makes problems of the reports.
  let settled (a : Argued) (said : List Diag → List Problem) : Option (Except (List Problem) ConstVal) :=
    match said a.diags, a.value with
    | [], .ok x => some (.ok x)
    | [], .error (.item i) =>
      -- If it is in this file, its error is one of the file.
      if i.owner.file == script.id then some (.error []) else
      let path := (s.files.get? i.owner.file).elim "" (·.path)
      let at_ := (words[a.word.toNat]?).map fun w => positionOf script w.place
      some (.error [{ unsupported := true, at_, text := s!"This rests on a declaration in \"{path}\" that has no answer."
                      span := some ⟨a.word, a.word + 1⟩ }])
    | [], .error _ => none
    | ps, _ => some (.error ps)
  for (d, n, note) in amongMembers v script nodes do
    -- Its places count from its own root, wherever the declaration has its annotations.
    let b : BodyId := ⟨d, .annotation 0⟩
    let here {α : Type} (in_ : CoreK.Spot → Option α) (other : Place → Option α) (p : Place) : Option α :=
      if p.piece == .body b then in_ p.spot else other p
    let said (ds : List Diag) : List Problem := (ds.filter (·.isError)).map fun d =>
      let p := problemOf v (here (positionIn script · note.loc.id) s.position) (here (spanIn nodes · note.loc.id) s.span) d
      if p.unsupported then p else { p with text := s.textOf v script.path d }
    let some (.mk _ _ _ args) := Annotation.ofRaw? note.alone | continue
    let name := v.text n
    if Grammar.exportGroups.contains name then
      problems := problems ++ said (argued v b n args).2
      continue
    if name == "warning_ignore" then
      if seen.contains d then problems := problems ++ said [⟨.annotation n .clash, .code ⟨.body b, .name 0⟩, []⟩]
      seen := seen.insert d
    for e in args do
      if (literal e).isSome then continue
      let (value, diags) := arguments v b [e] (given · e.id)
      let a : Argued := { word := note.loc.first + e.raw.loc.first, value, diags }
      if let some x := settled a said then found := found.insert a.word x
  for m in script.made do
    for c in m.bodies do
      if c.role matches .annotation _ then continue
      let some code := nodes[c.node.toNat]? | continue
      for a in arguedIn v m.id c.role code do
        if let some x := settled a fun ds => (ds.filter (·.isError)).map (s.problem v) then found := found.insert a.word x
  return (found, problems)

/-- Which warnings are ignored where in the file, and what is wrong with what says so. `known` has what `directives` finds of
arguments that are no literals. -/
def ignoredIn (v : DeclView) (script : Script) (words : Array Grammar.Word) (nodes : Array Raw)
    (known : Std.HashMap UInt32 (Except (List Problem) ConstVal)) : List Ignored × List Problem := Id.run do
  let place (i : UInt32) : Option Position := (words[i.toNat]?).map fun w => positionOf script w.place
  let wrong (at_ : Span) (text : String) : Problem := { unsupported := false, at_ := place at_.first, text, span := some at_ }
  let spanOf (l : Loc) : Span := ⟨l.first, l.stop⟩
  let textOf (i : Issue) : String := Diag.text v ⟨i, .code ⟨.decl ⟨script.id, 0⟩, .node 0⟩, []⟩
  let reach := reaches words script nodes
  let mut ignored : Array Ignored := #[]
  -- The regions without an end so far, by their places in `ignored`.
  let mut opened : List (String × Nat) := []
  let mut problems : List Problem := []
  for .mk loc n _ args in script.notes do
    let some n := n | continue
    let name := v.text n.name
    if name != "warning_ignore" && !Grammar.regions.contains name then continue
    for e in args do
      let at_ := spanOf e.raw.loc
      let value : Except (List Problem) ConstVal := match literal e, known.get? at_.first with
        | some x, _ => .ok x
        | none, some x => x
        | none, none => .error [notYet (place at_.first) "the name of a warning that is not written as a string here" (some at_)]
      match value with
      | .error ps => problems := problems ++ ps
      -- What ignores a warning has to be known before the script is loaded (§3.6.3 point 2).
      | .ok .later => problems := problems ++ [wrong at_ (textOf .notConst)]
      | .ok (.string code) =>
        let one (over : Span) : Ignored := { code, word := at_.first, at_ := place at_.first, over }
        if name == "warning_ignore" then
          match reach.get? loc.first with
          -- A hint about a directive before this one is no matter of what this one stands on.
          | some over => ignored := ignored.push (one (if code == unusedIgnore then { over with first := max over.first loc.first } else over))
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
      | .ok _ => problems := problems ++ [wrong at_ (textOf (.annotation n.name .args))]
  return (ignored.toList, problems)

/-- The annotations of a file, those of all its declarations and statements. -/
def notes (v : DeclView) (script : Script) : Notes :=
  match script.text with
  | .read words nodes =>
    let each := script.made.map (s.annotated v)
    let (known, wrong) := s.directives v script words nodes
    let (ignored, problems) := ignoredIn v script words nodes known
    { problems := each.flatMap (·.1) ++ wrong ++ problems, misplaced := each.flatMap (·.2), ignored }
  | _ => {}

end Scripts

/-! ## What the user hears -/

def Span.meets (a b : Span) : Bool := a.first < b.stop && b.first < a.stop

/-- The names of all warnings and hints. -/
def warnings : List String :=
  ["onready_export", "shared_resource", "orphan_fields", "animation_target", "text_conversion", "node_nowhere", "root_path", unusedIgnore]

theorem warnings_all (i : Issue) (h : i.severity ≠ .error) : warnings.contains i.code := by
  cases i <;> first | exact absurd rfl h | simp [warnings, Issue.code]

/-- The names of warnings that nothing in the compiler looks for yet. Nobody knows whether such a name is of use. -/
def unasked : List String := ["shared_resource", "text_conversion"]

/-- What is left of the warnings and hints `said` of a file, in the order of the text, with a hint at each name that ignores
none. A name that no warning has never does. Whether another one does is known only if all of the file has been checked, and if no
error where it reaches can have kept a warning back. -/
def heard (v : DeclView) (position : Place → Option Position) (span : Place → Option Span) (ignored : List Ignored) (said : List Diag)
    (problems : List Problem) : List Notice :=
  let covers (i : Ignored) (code : String) (word : UInt32) : Bool := i.code == code && i.over.first ≤ word && word < i.over.stop
  let found : List (Notice × Option UInt32) := (Judge.firsts (said.filter (!·.isError))).map fun d =>
    let of {α : Type} (f : Place → Option α) : Option α := match d.at_ with
      | .code at_ => f at_
      | _ => none
    ({ hint := d.issue.severity == .hint, code := d.issue.code, at_ := of position, text := d.text v }, (of span).map (·.first))
  let useless := ignored.filter fun i => !warnings.contains i.code ||
    i.code != unusedIgnore && !unasked.contains i.code && !found.any (fun (n, word) => word.any (covers i n.code)) &&
      problems.all fun p => !p.unsupported && p.span.any (!i.over.meets ·)
  let hints : List (Notice × Option UInt32) := useless.map fun i =>
    let text := if warnings.contains i.code then s!"Nothing here is reported as {quoted i.code}, so there is nothing to ignore."
      else s!"There is no warning {quoted i.code}, so there is nothing to ignore."
    ({ hint := true, code := unusedIgnore, at_ := i.at_, text }, some i.word)
  let left := (found ++ hints).filter fun (n, word) => !word.any fun word => ignored.any (covers · n.code word)
  let place (n : Notice) : Nat × Nat := (n.at_.map fun p => (p.line.toNat, p.column.toNat)).getD (0, 0)
  (left.map (·.1)).mergeSort fun a b =>
    let (l, c) := place a
    let (m, d) := place b
    l < m || l == m && c ≤ d

end Front.Check.Program
