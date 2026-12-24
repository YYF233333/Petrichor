/-
The claims of a reading, held against a program: what their names and types stand for among its declarations (`resolve`), and whether
the trees say the same as every claim (`disagreements`).

A claim is found by its first word that is no `(` and its last one that is no `)`, as parentheses only group.
-/
import Meaning.Judge.File
import Meaning.Reading

namespace Meaning.Judge
open Types (Ty NameId DeclId ClassRef)
open Reading (Typ Way Step Decl Root Attached)

/-! ## What names and types stand for -/

/-- §2.3.4 What a way leads to, or why not. `true`: the rules do not have it yet. -/
abbrev Found' := Except (Bool × String)

/-- §2.3.4 -/
structure Scope where
  P : Program
  id : String → NameId
  /-- The class of the file, and what it declares. -/
  own : Class
  names : List String

/-- §2.3.3c §2.3.4 A type with a name in the class `c`. -/
def Scope.nested (s : Scope) (c : Class) (x : String) : Option TypeName := ((s.P.nested c).find? fun (n, _) => s.P.text n == x).map (·.2.means)

/-- §2.3.4 `x` behind something. -/
def Scope.step (s : Scope) (x : String) : Meant → Found' Meant
  | .type (.cls (.script d)) => match s.P.class? d with
    | some c => .ok (match s.nested c x with | some t => .type t | none => .member ⟨d, s.id x⟩)
    | none => .error (false, "a class that is not there")
  | .type (.struct_ d) => .ok (.member ⟨d, s.id x⟩)
  | .type (.cls (.engine n)) => .ok (.engine (s.P.text n) x)
  | .type (.builtin b) => match builtinNames.find? (·.2 == b) with
    | some (owner, _) => .ok (.engine owner x)
    | none => .error (true, "a member of a value of the engine")
  | _ => .error (true, s!"`{x}` of something that the rules do not have yet")

/-- §2.3.3c What every file sees. -/
def Scope.global (s : Scope) (x : String) : Found' Meant :=
  match s.P.global x with
  | some t => .ok (.type t)
  | none =>
    if engineHas "classes" x then .ok (.type (.cls (.engine (s.id x))))
    else if isPreset x then .ok (.function x)
    else if engineHas "builtins" x || reservedNames.contains x then .error (true, s!"`{x}`")
    else .error (false, s!"nothing is called `{x}`")

/-- §2.3.4 -/
def Scope.way (s : Scope) : Way → Found' Meant
  | .mk root args names => do
    unless args.isEmpty && names.all (fun | .mk _ args => args.isEmpty) do throw (true, "type arguments")
    let first ← match root with
      | .global x => s.global x
      | .name x => match s.nested s.own x with
        | some t => pure (.type t)
        | none => if s.names.contains x then pure (.member ⟨s.own.id, s.id x⟩) else s.global x
      | .file p => match s.P.files.findSome? fun f => f.classes.head?.filter (·.key == s!"script.{(p.dropPrefix "res://").toString}") with
        | some c => pure (.type (.cls (.script c.id)))
        | none => throw (false, s!"there is no file {p}")
      | _ => throw (true, "a member of `T?`, a function or a signal")
    names.foldlM (fun m (.mk x _) => s.step x m) first

/-- §2.6.1 -/
def Scope.type (s : Scope) : Typ → Found' Ty
  | .nullable t => return .option (← s.type t)
  | .way (.mk (.name "Array") [t] []) => return .array (← s.type t)
  | .way (.mk (.name "Dictionary") [k, v] []) => return .dict (← s.type k) (← s.type v)
  | .way w => do match ← s.way w with
    | .type .void => return .void
    | .type .variant => return .variant
    | .type (.builtin b) => return .builtin b
    | .type (.cls c) => return .cls c []
    | .type (.struct_ d) => return .struct_ d []
    | _ => throw (false, "a type is missing")
  | _ => throw (true, "a type that the rules do not have yet")

/-- §2.3.3c The name that a type begins with. -/
def headOf : Ty → Option TypeName
  | .void => some .void
  | .variant => some .variant
  | .builtin b => some (.builtin b)
  | .array _ => some (.builtin .bareArray)
  | .dict _ _ => some (.builtin .bareDict)
  | .cls c _ => some (.cls c)
  | .struct_ d _ => some (.struct_ d)
  | _ => none

/-- §2.3.4 A claim with what it stands for. -/
inductive Resolved where
  | value (means : Option (Meant × Option (String × Nat × Option Nat))) (type : Option (Ty × Option Ty))
  | isType (t : Ty)
  | gives (t : Ty)

/-- §2.3.4 -/
def Scope.says (s : Scope) : Reading.Says → Found' Resolved
  | .value d t => do
    let d ← match d with
      | none => pure none
      | some (.at_ x l n) => pure (some (.local, some (x, l, n)))
      | some (.key _) => pure (some (.key, none))
      | some (.way w types) => do
        if types.isSome then throw (true, "one of several by a name")
        pure (some (← s.way w, none))
    let t ← match t with
      | none => pure none
      | some (a, b) => pure (some (← s.type a, ← b.mapM s.type))
    return .value d t
  | .isType t => return .isType (← s.type t)
  | .gives t => return .gives (← s.type t)
  | .holds .. => throw (true, "what holds at the head of a loop")
  | .takes _ => throw (true, "interfaces")

/-- §2.3.4 One claim by the words that it is about, and its line in the reading. -/
structure Told where
  words : UInt32 × UInt32
  line : Nat
  says : Resolved

/-- §2.3.4 The claims of a file: what they stand for, or the first that stands for nothing. -/
def Scope.claims (s : Scope) (parens : Array Char) (all : List Attached) : Except (Attached × Bool × String) (List Told) :=
  all.mapM fun a => match s.says a.says with
    | .ok r => .ok ⟨bareWords parens a.first a.stop, a.line, r⟩
    | .error e => .error (a, e)

/-- §2.3.4 The line of the first claim about a part that has one already. One claim says all that is said of a part. -/
def again : List Told → Option Nat
  | [] => none
  | t :: ts => ((ts.find? (·.words == t.words)).map (·.line)).or (again ts)

/-- §2.3.4 What the functions ask a reading for. -/
def said (parens : Array Char) (all : List Told) : Said where
  parens
  means := all.filterMap fun t => match t.says with
    | .value (some (m, _)) _ => some (t.words.1, t.words.2, m)
    | .isType u => (headOf u).map (t.words.1, t.words.2, .type ·)
    | _ => none
  types := all.filterMap fun t => match t.says with | .value none (some (u, _)) => some (t.words.1, t.words.2, u) | _ => none
  gives := all.filterMap fun t => match t.says with | .gives u => some (t.words.1, t.words.2, u) | _ => none

/-! ## What the trees say -/

/-- §2.3.4 What the last name of a part stands for in a tree. -/
inductive Stands where
  | nothing
  /-- `declared`: the node that declares a variable of the function. -/
  | decl (m : Meant) (declared : Option UInt32 := none)
  /-- What a type of the engine or the language has, by the type of the value before it. -/
  | engine (of : Ty) (name : NameId)
  | function (name : NameId)

/-- §1.4.2 What a tree says of one part: the numbers of the nodes at which it begins and ends, both of the file. -/
inductive Shows where
  /-- `type`: none where the part is only named, as what is called, or a variable that gets a value. -/
  | value (means : Stands) (type : Option Ty) (to : Option Ty)
  | isType (t : TypeName) (whole : Option Ty)
  /-- §2.3.5a2 The class that a static member is named through: that of the member or one below it. -/
  | through (m : Member)
  /-- A name that is declared in the node, with its type or the one of its result. -/
  | declares (x : NameId) (type : Ty)
  | gives (x : NameId) (type : Ty)
  /-- §4.1.3.1a An operator, by the number of its chain and its place in it. The part ends where its right side begins. -/
  | operator (i : UInt32)

/-- §1.4.2 -/
abbrev Shown := List (UInt32 × UInt32 × Shows)

section
variable (root : UInt32) (locals : List UInt32)

/-- §1.4.2 -/
def nodeOf : At → UInt32
  | .node i | .operator i _ | .name i => root + i

/-- §2.3.5a2 The number at which a way to a class begins, or that of the name behind it. -/
def pathStart (loc : At) (p : Path) : UInt32 := nodeOf root ((p.head?.map (·.loc)).getD loc)   -- A bare name has no way.

mutual

/-- §1.4.2 Where an expression begins. Behind an object that is not written, `loc` begins it. -/
def begins (loc : At) : Expr → UInt32
  | .here _ => nodeOf root loc
  | .lit l .. | .self l _ | .array l .. | .dict l .. | .unary l .. => nodeOf root l
  | .const l o .. => ownerBegins l o
  | .field l e .. => begins l e
  | .binary _ _ (.mk l _ _) .. | .logic _ _ l _ => begins loc l
  | .call _ f .. => match f with
    | .static l o _ => ownerBegins l o
    | .method l e _ => begins l e
    | .super l _ _ => nodeOf root l
  | .await l .. => nodeOf root l
  | .method _ e link .. => begins link.loc e
  | .change _ (.mk s _ _) .. => slotBegins s
  | .new _ p link .. => pathStart root link.loc p
  | .make l p .. => pathStart root l p
  | .print _ n _ | .text _ n .. | .packed _ n .. => nodeOf root n.loc
  | .read s _ => slotBegins s

/-- §1.4.2 -/
def slotBegins : Slot → UInt32
  | .local l .. => nodeOf root l
  | .static l o _ => ownerBegins l o
  | .member l e _ | .prop l e _ | .item l e _ | .entry l e _ | .key l e .. => begins l e

/-- §2.3.5a2 -/
def ownerBegins (loc : At) : Owner → UInt32
  | .bare => nodeOf root loc
  | .named p => pathStart root loc p
  | .through e => begins loc e

end

/-- §2.3.4 What the last name of an expression stands for. -/
def lastName : Expr → Stands
  | .read (.local _ x _) _ => .decl .local locals[x]?
  | .read (.member _ _ m) _ | .read (.static _ _ m) _ | .const _ _ m _ => .decl (.member m)
  | .read (.key ..) _ => .decl .key
  | .read (.prop _ e x) _ => .engine e.ty x
  | .field _ e x _ => match e.ty with
    | .struct_ d _ => .decl (.member ⟨d, x⟩)
    | _ => .nothing   -- `Expr.check` refuses it.
  | _ => .nothing

/-- §1.4.2 Where an expression ends: its own node, or for an operator its last operand. -/
def ends : Expr → UInt32
  | .binary _ _ _ (.mk r _ _) _ | .logic _ _ _ r => ends r
  | .read s _ => nodeOf root s.loc
  | e => nodeOf root e.loc

/-- §2.3.5a2 -/
def pathShows (loc : At) (p : Path) (what : Shows) : Shown :=
  (p.getLast?.map fun n => (pathStart root loc p, nodeOf root n.loc, what)).toList

/-- §4.1.3.1a -/
def operatorShows (o : At) (r : Expr) : UInt32 × UInt32 × Shows :=
  (nodeOf root o, begins root r.loc r, .operator (match o with | .operator _ i => i | _ => 0))   -- An operator has no other place.

mutual

/-- §1.4.2 What an expression and its parts say, where the place asks for `to` or for nothing. -/
def Expr.shows (to : Option Ty) (e : Expr) : Shown :=
  (begins root e.loc e, ends root e, .value (lastName locals e) (some e.ty) to) :: match e with
    | .lit .. | .here _ | .self .. | .await .. => []
    | .read s _ => Slot.shows s
    | .const l o m _ => Owner.shows l m o
    | .field _ e _ _ => Expr.shows none e
    | .array _ es _ => Into.showsAll es
    | .dict _ es _ => Entry.showsAll es
    | .unary _ _ (.mk e _ t) _ => Expr.shows (some t) e
    | .binary o op (.mk l _ s) (.mk r _ t) _ =>
      -- §3.5.1e2 A comparison names no type that one of its sides would go to.
      let compares := op matches .equal | .notEqual | .less | .lessEqual | .greater | .greaterEqual
      operatorShows root o r :: Expr.shows (if compares then none else some s) l ++ Expr.shows (if compares then none else some t) r
    | .logic o _ l r => operatorShows root o r :: Expr.shows none l ++ Expr.shows none r
    | .call _ f es _ => Callee.shows f ++ Into.showsAll es
    | .method _ e link es _ => (begins root link.loc e, nodeOf root link.loc, .value (.engine e.ty link.id) none none) :: Expr.shows none e ++ Into.showsAll es
    | .change _ (.mk s t steps) link es _ => (slotBegins root s, nodeOf root s.loc, .value (lastName locals (.read s t)) (some t) none)
        :: (slotBegins root s, nodeOf root link.loc, .value (.engine t link.id) none none) :: Slot.shows s ++ Step.shows steps ++ Into.showsAll es
    | .new _ p link of es config _ => pathShows root link.loc p (.isType (.cls of) none) ++ Into.showsAll es ++ Named.showsAll config
    | .make l p of fields _ => pathShows root l p (.isType (.struct_ of) none) ++ Named.showsAll fields
    | .print _ f es | .text _ f _ es => (nodeOf root f.loc, nodeOf root f.loc, .value (.function f.id) none none) :: Expr.showsAll es
    | .packed l f e t => pathShows root l [f] (.isType ((headOf t).getD .variant) none) ++ Expr.shows (some t) e   -- `Expr.check` has it that `t` is a packed array.

/-- §1.4.2 -/
def Expr.showsAll : List Expr → Shown
  | [] => []
  | e :: es => Expr.shows none e ++ Expr.showsAll es

/-- §1.4.2 -/
def Into.showsAll : List Into → Shown
  | [] => []
  | .mk e _ t :: es => Expr.shows (some t) e ++ Into.showsAll es

/-- §1.4.2 -/
def Entry.showsAll : List Entry → Shown
  | [] => []
  | .pair _ (.mk k _ s) (.mk v _ t) :: es => Expr.shows (some s) k ++ Expr.shows (some t) v ++ Entry.showsAll es
  | .named _ _ _ _ (.mk v _ t) :: es => Expr.shows (some t) v ++ Entry.showsAll es

/-- §1.4.2 -/
def Named.showsAll : List Named → Shown
  | [] => []
  | .mk _ _ (.mk e _ t) :: es => Expr.shows (some t) e ++ Named.showsAll es

/-- §2.3.5d -/
def Owner.shows (l : At) (m : Member) : Owner → Shown
  | .bare => []
  | .named p => pathShows root l p (.through m)
  | .through e => Expr.shows none e

/-- §2.3.4 -/
def Callee.shows : Callee → Shown
  | .static l o m => (ownerBegins root l o, nodeOf root l, .value (.decl (.member m)) none none) :: Owner.shows l m o
  | .method l e m => (begins root l e, nodeOf root l, .value (.decl (.member m)) none none) :: Expr.shows none e
  | .super l link m => [(nodeOf root l, nodeOf root (link.getD l), .value (.decl (.member m)) none none)]   -- `super(...)` has no name of its own.

/-- §1.4.2 -/
def Slot.shows : Slot → Shown
  | .local .. => []
  | .static l o m => Owner.shows l m o
  | .member _ e _ | .prop _ e _ | .key _ e .. => Expr.shows none e
  | .item _ e (.mk i _ t) | .entry _ e (.mk i _ t) => Expr.shows none e ++ Expr.shows (some t) i

/-- §1.4.2 -/
def Step.shows : List Step → Shown
  | [] => []
  | .field .. :: ss => Step.shows ss
  | .index _ (.mk i _ t) _ :: ss => Expr.shows (some t) i ++ Step.shows ss

end

mutual

/-- §1.4.1.4 -/
def Written.shows : Written → Shown
  | .path l part members _ => Part.shows1 (nodeOf root l) part ++ Part.shows (nodeOf root l) members
  | .paren _ w _ => Written.shows w

/-- §1.4.1.4 -/
def Written.showsAll : List Written → Shown
  | [] => []
  | w :: ws => Written.shows w ++ Written.showsAll ws

/-- §1.4.1.4c `first`: where the path begins. -/
def Part.shows1 (first : UInt32) : Part → Shown
  | .mk l n args means => (first, nodeOf root l, .isType means (Part.ty (.mk l n args means))) :: Written.showsAll args

/-- §1.4.1.4c -/
def Part.shows (first : UInt32) : List Part → Shown
  | [] => []
  | p :: ps => Part.shows1 first p ++ Part.shows first ps

end

/-- §4.3 What a statement says, and the variables that the next one sees, by the nodes that declare them. -/
def Stmt.shows : Stmt → Shown × List UInt32
  | .var l _ x type t init =>
    ((nodeOf root l, nodeOf root l, .declares x t) :: (type.map (Written.shows root)).toList.flatten
      ++ (init.map fun (.mk e _ t) => Expr.shows root locals (some t) e).toList.flatten, locals ++ [nodeOf root l])
  | .assign _ (.mk s t steps) (.mk e _ u) =>
    -- The place itself is not read, so it has no type, and an item has no name either.
    ((match s, steps with
      | .item .., [] | .entry .., [] => Slot.shows root locals s
      | _, _ => placeShows s t steps !steps.isEmpty) ++ Expr.shows root locals (some u) e, locals)
  | .update _ _ (.mk s t steps) _ _ (.mk e _ u) _ _ => (placeShows s t steps true ++ Expr.shows root locals (some u) e, locals)
  | .expr _ e => (Expr.shows root locals none e, locals)
  | .ret _ (some (.mk e _ t)) => (Expr.shows root locals (some t) e, locals)
  | .ret _ none | .pass _ | .loop .. => ([], locals)
where
  /-- §4.3.2.2 -/
  placeShows (s : Slot) (t : Ty) (steps : List Step) (read : Bool) : Shown :=
    (slotBegins root s, nodeOf root s.loc, .value (lastName locals (.read s t)) (if read then some t else none) none) :: Slot.shows root locals s ++ Step.shows root locals steps

end

/-- §4.3 -/
def bodyShows (root : UInt32) : List UInt32 → List Stmt → Shown
  | _, [] => []
  | locals, s :: ss => (Stmt.shows root locals s).1 ++ bodyShows root (Stmt.shows root locals s).2 ss

/-- §1.4.1 -/
def File.shows (f : File) : Shown :=
  let var (v : Var) : Shown :=
    (placed 0 v.head.loc, placed 0 v.head.loc, .declares v.head.name v.ty) :: (v.type.map (Written.shows 0)).toList.flatten
      ++ (v.init.map fun (root, .mk e _ t) => Expr.shows root [] (some t) e).toList.flatten
  f.classes.flatMap (fun c => (c.extends_.map (Written.shows 0 ·.type)).toList.flatten ++ (c.vars ++ c.statics ++ c.consts).flatMap var
      ++ c.funcs.flatMap fun g =>
        (placed 0 g.head.loc, placed 0 g.head.loc, .gives g.head.name g.ret) :: (g.type.map (Written.shows 0)).toList.flatten
          ++ g.params.flatMap (fun p => (placed 0 p.loc, placed 0 p.loc, .declares p.name p.ty) :: (p.type.map (Written.shows 0)).toList.flatten)
          ++ bodyShows g.root (g.params.map fun p => placed 0 p.loc) g.body)
    ++ f.structs.flatMap fun s => s.fields.flatMap var

/-! ## Both together -/

/-- §1.4.2 The words of a file, for the claims and the places of errors. -/
structure Places where
  words : Array Grammar.Word
  /-- The first word of each node and the one behind its last, by its number. -/
  firsts : Array UInt32
  stops : Array UInt32
  parens : Array Char
  lineOf : Nat → Nat

/-- §1.4.2 -/
def Places.of (bytes : ByteArray) (s : Grammar.Source) : Places :=
  let lines := Reading.Lines.of bytes s
  { words := s.words, firsts := s.firsts, stops := s.stops, lineOf := lines.lineOf
    parens := s.words.map fun w => if w.token == .sign "(" then '(' else if w.token == .sign ")" then ')' else ' ' }

/-- §1.4.2 The word that declares `x` in the node: the first of the name behind the word that says what is declared. -/
def Places.nameIn (p : Places) (node : UInt32) (x : String) : Option UInt32 := do
  let first ← p.firsts[node.toNat]?
  let stop ← p.stops[node.toNat]?
  let words := (List.range (stop.toNat - first.toNat)).map (first.toNat + ·)
  let word (i : Nat) := (p.words[i]?.bind (·.token.text?)).getD ""   -- A number or a text is no name.
  let behind := words.dropWhile fun i => !["var", "const", "func"].contains (word i)
  return .ofNat (← (if behind.isEmpty then words else behind).find? fun i => word i == x)

/-- §1.4.2 -/
def Places.line (p : Places) (word : UInt32) : Option Nat := (p.words[word.toNat]?).map (p.lineOf ·.place)

/-- §2.3.2 Whether the variable that the node `declared` declares is `x at line#n`. -/
def isAt (P : Program) (p : Places) (keyed : List ((UInt32 × UInt32) × Shows)) (declared : Option UInt32) (x : String) (line : Nat) (n : Option Nat) : Bool :=
  let same := (keyed.filterMap fun (k, s) => match s with
    | .declares y _ => if P.text y == x && p.line k.1 == some line then some k.1.toNat else none
    | _ => none).eraseDups.mergeSort
  (declared.bind (p.nameIn · x)).any fun w => match n with
    | none => same == [w.toNat]
    | some n => 0 < n && same[n - 1]? == some w.toNat

/-- §3.5.2.2 §3.5.5.2 Whether `name` is declared by the type `owner` of the engine or the language, and values of the type `of` have it from there. -/
def owns (P : Program) (of : Ty) (owner name : String) : Bool :=
  match of with
  | .cls c _ => engineProperties.any (fun (o, x, _) => o == owner && x == name) && (P.native c).any fun n => (engineChain engineClasses.length n).contains owner
  | .array _ => owner == "Array"
  | .dict _ _ => owner == "Dictionary"
  | .builtin b => builtinNames.lookup owner == some b
  | _ => false

/-- §2.3.4 The lines of a reading that say something else than the trees of its file, with why. -/
def disagreements (P : Program) (p : Places) (shown : Shown) (all : List Told) : List (Nat × String) :=
  let keyed := shown.filterMap fun (a, b, s) => match s with
    | .declares x _ | .gives x _ => (p.nameIn a (P.text x)).map fun w => ((w, w + 1), s)
    | .operator _ => none
    | _ => do return (bareWords p.parens (← p.firsts[a.toNat]?) (← p.stops[b.toNat]?), s)
  all.filterMap fun t =>
    let here := keyed.filter (·.1 == t.words)
    let fits := here.any fun (_, s) => match t.says, s with
      | .value means type, .value m u to =>
        (means.all fun (a, line) => match m with
          | .nothing => false
          | .function x => a == .function (P.text x)
          | .engine of x => match a with
            | .engine owner name => name == P.text x && owns P of owner name
            | _ => false
          | .decl b declared => a == b && line.all fun (x, l, n) => isAt P p keyed declared x l n)
          && type.all fun (a, b) => u == some a && (if to == u then none else to) == b
      | .value none (some (a, _)), .declares _ u => a == u
      | .isType a, .isType b whole => headOf a == some b && (whole.all (· == a) || whole.isNone)
      | .isType a, .through m => match headOf a with
        | some (.cls (.script d)) => (P.class? d).any fun k => (P.supers k).any (·.id == m.of)
        | _ => false
      | .gives a, .gives _ b => a == b
      | _, _ => false
    if fits then none else some (t.line, if here.isEmpty then "this is about no part that the trees have" else "the trees say something else")

end Meaning.Judge
