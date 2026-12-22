import Front.Issue
import Types.Spec

/-
What tools read of a checked declaration or body, by node: what each name stands
for and its type there, and the types of what the code declares.

A table holds what a tool asks about many places at once. A question about one
place is answered by a call that checks its piece again with that node to watch
(`Probe`), so there is no table of the types of all nodes. In the lists below,
`uses`, `same` and `locals` are the tables of `Front.Out`, "decl" is what the view
has of a declaration (`Decl`, `HostFunc`, `Item.type`, `Item.const`), and "tree" is
C++'s own, with the comments.

Many places at once, all from tables:

    errors, warnings   `Diag`, and the text that the one module for texts makes of it
    semantic colours   the `symbol` of each use, and decl: a constant, static, a parameter
    inlay types        `locals`; of members, parameters and results without a written
                       type, decl
    references         the uses of the symbol in all files, `SavedName` in scenes and
                       resources; with `same`, of all members that keep one name with it
    rename             the same places, with `cut` in strings and in `hit/damage`. The new
                       text is checked as any other before it is written: every place has
                       to have the symbol it had
    moving a node      the uses with `nodes`: the path, and the class whose nodes it starts
                       from (§7.1.3)

One place:

    hover              on a name `type`, decl and its comment; elsewhere `Probe.type`
    go to              `symbol`: the name in the tree of the declaration, the file, the nodes
    go to its type     the declaration that `type` or `Probe.type` names
    signature help     `type` of the name that is called, else `Probe.type` of what is; decl
                       has the parameters' names, tree the argument with the cursor
    completion         after a dot `Probe.type` of what stands before it; for a value
                       `Probe.locals`, and `Probe.wants` puts what fits first. What members and
                       outer names there are is looked up as a name written there would be, so
                       only names that resolve are offered. Node paths, files and signals'
                       names in strings: the view's facts
    quick fixes        the arguments of the `Diag`, `also` and tree (§7.1.3): the cases missing in
                       a `match`, a conversion between the two types, `get_node_or_null`,
                       `@reflect`. For a missing type `locals` or decl. A type is written so
                       that it resolves to itself at that place

Not from here:

    outline, folding, format     tree
    debugger                     the `CoreK.Loc` of each step and the names of the
                                 variables, which the artifact has; an expression to watch
                                 is a piece of its own
    migration                    what it asks stays in Lean (`Migrate.Fact`)

Nothing asks for the conversions that were put in, for the scopes, or for what flow
has shown at a place without a name, so they are not kept.
-/

namespace Out
open Syntax SyntaxKinds Types
open Front (DeclView DeclKind HostRef)

/-! ## What a name stands for -/

inductive Symbol where
  /-- A declaration of a script of this language. -/
  | decl (d : DeclId)
  /-- A parameter in the header of a function or signal. -/
  | param (d : DeclId) (i : UInt32)
  | typeParam (p : TypeParamId)
  /-- What a node of the same piece declares: a local, a loop's variable, a
  name that a pattern binds, a lambda or a parameter of one or of a setter. -/
  | local (node : UInt32)
  /-- A class of the engine or of an external script. -/
  | hostClass (c : ClassRef)
  /-- A member that `owner` itself declares. -/
  | hostMember (owner : HostRef) (name : NameId)
  /-- A meaning outside every class that no script of this language declares: an
  autoload, or an enum, constant or function of the engine. -/
  | global (name : NameId)
  /-- What the language itself names: `Some`, `len`, `unwrap`. -/
  | language (name : NameId)
  /-- A key of a dictionary, written as a name: `d.hp`, `{hp = 1}`. -/
  | key
  /-- The file that a string names, which is there. -/
  | file (path : UInt32)
  /-- What a node path leads to from the nodes that run the class `c`. -/
  | nodes (c : ClassRef) (path : String)
  deriving DecidableEq, Repr, Inhabited

/-- A name in the sources: all of the name that the node writes, or a part of
the text of a string or node path, in bytes of its value (`hp` in
`"stats/hp"`). -/
structure Mark where
  node : UInt32
  cut  : Option (UInt32 × UInt32) := none
  deriving DecidableEq, Repr, Inhabited

/-- Where one name stands. `type` is that of the value which the name gives or
takes there, with narrowing (§3.7.1); for a function that is called, its
signature with the type arguments of the call. None where the name stands for
no value, or where its type has an error. -/
structure Use where
  mark   : Mark
  symbol : Symbol
  type   : Option View := none
  deriving DecidableEq, Inhabited

/-- Where a name stands in a scene or resource file: what is stored for it is
found by its name, so it is renamed with what it names. -/
structure SavedName where
  spot   : SavedSpot
  /-- `damage` in `hit/damage`. -/
  cut    : Option (UInt32 × UInt32) := none
  symbol : Symbol
  deriving DecidableEq, Repr, Inhabited

/-- What the code declares, and its type: a local that is assigned another type
through narrowing keeps this one. A lambda's is its signature. It is not listed
if its type has an error. -/
structure Local where
  node : UInt32
  type : View
  deriving DecidableEq, Inhabited

/-- What holds at one node, for a tool that asks there. -/
structure Probe where
  /-- The type of its value. -/
  type   : Option View := none
  /-- The type that the place wants, as far as what stands around it tells. -/
  wants  : Option View := none
  /-- What the code around has declared, nearest first, with its type there. -/
  locals : List (Symbol × View) := []
  deriving Inhabited

/-! ## Order of the tables

A table is sorted, so that C++ finds a node's row by halving, and has one row for
each name. -/

def Mark.key (m : Mark) : Nat × Nat :=
  (m.node.toNat, (m.cut.elim 0 (·.1.toNat + 1)))

def Mark.lt (a b : Mark) : Bool :=
  a.key.1 < b.key.1 || (a.key.1 == b.key.1 && a.key.2 < b.key.2)

/-- Each is before the next. -/
def sorted {α : Type} (lt : α → α → Bool) : List α → Bool
  | a :: b :: rest => lt a b && sorted lt (b :: rest)
  | _ => true

/-! ## What the tables say is so -/

/-- The kinds that declare something in code. -/
def declares (kind : NodeKind) : Bool :=
  kind matches .varDecl | .constDecl | .forStmt | .bindPattern | .param | .lambda

/-- The kinds that name something declared elsewhere. -/
def refers (kind : NodeKind) : Bool :=
  kind matches .name | .typeSegment | .memberLink | .namedArg | .fieldPattern | .namedAccessor

/-- The value of a string, a `StringName` or a node path, in bytes. -/
def _root_.Syntax.Raw.text? : Raw → Option Bytes
  | .node .literal _ _ _ data _ _ _ =>
    if data.head?.any fun c => c == ValueToken.string.code || c == ValueToken.stringName.code ||
        c == ValueToken.nodePath.code then some (data.drop 5) else none
  | .node .getNode _ _ _ data _ _ _ => if data.head? == some 1 then some (data.drop 5) else none
  | _ => none

/-- The name of what a symbol stands for, where one name has to be written to
mean it. -/
def Symbol.name? (v : DeclView) (rs : List Raw) : Symbol → Option NameId
  | .decl d => (v.decl? d).bind (·.name)
  | .param d i => ((v.decl? d).bind (·.params[i.toNat]?)).bind (·.name)
  | .typeParam p => (v.decl? p.owner).bind (·.typeParams[p.idx]?)
  | .local id => (Raw.find rs id).bind Raw.name?
  | .hostClass (.engine n) | .hostMember _ n | .global n | .language n => some n
  | .hostClass (.script _) | .key | .file _ | .nodes .. => none

/-- What the symbol stands for is there. -/
def Symbol.exists_ (v : DeclView) (rs : List Raw) : Symbol → Bool
  | .decl d => (v.decl? d).isSome
  | .param d i => (v.decl? d).any fun e => i.toNat < e.params.length
  | .typeParam p => (v.decl? p.owner).any fun e => p.idx < e.typeParams.length
  | .local id => ((Raw.find rs id).bind Raw.kind?).any declares
  | .hostClass c => (v.fact (.hostClass c)).isSome
  | .hostMember h n => (v.fact (.hostMember h n)).any fun (o, _) =>
      match h with | .cls c => o == some c | .builtin _ => true
  | .global n => (v.fact (.global n)).any fun g => !(g matches .decl _)
  | .language _ | .key | .file _ | .nodes .. => true

/-- The place writes the name of what it stands for, as far as both have one. The
language writes `new` for `_init`. -/
def Mark.names (v : DeclView) (rs : List Raw) (m : Mark) (s : Symbol) : Bool :=
  match Raw.find rs m.node, m.cut with
  | some n, none =>
    match n.name?, s.name? v rs with
    | some a, some b => a == b || a == v.name "new" && b == v.name "_init"
    | _, _ => n.kind?.any refers || n.text?.isSome
  | some n, some (a, b) =>
    n.text?.any fun t => a < b && b.toNat ≤ t.length &&
      match s.name? v rs with
      | some name => (t.drop a.toNat).take (b.toNat - a.toNat) == (v.fact (.text name)).toUTF8.toList
      | none => true
  | none, _ => false

/-! ### Types -/

def _root_.Front.HostFunc.view (f : Front.HostFunc) : View :=
  let (opt, req) := f.params.partition (·.optional)
  .func false (req.map (·.type)) (opt.map (·.type)) f.rest f.result

/-- The types that what `s` stands for has by its declaration: one, or for a
property of the host one for reading and one for writing. `none` for what has no
type of its own, such as a class. A type that has an error gives the empty
list. -/
def Symbol.views (v : DeclView) (locals : List Local) : Symbol → Option (List View)
  | .decl d =>
    match (v.decl? d).map fun e : Front.Decl => e.kind with
    | some .var | some .const | some .field => some (v.item (.type d .value)).toList
    | some .func => some ((v.sigView? d).map (·.view)).toList
    | some .signal => some (v.signalView? d).toList
    | _ => none
  | .param d i => some (v.item (.type d (.param i.toNat))).toList
  | .local id => some ((locals.filter (·.node == id)).map (·.type))
  | .hostMember h n =>
    match v.fact (.hostMember h n) with
    | some (_, .method f) => some [f.view]
    | some (_, .prop get set _ _ _ _) => some (get :: set.toList)
    | some (_, .signal t) | some (_, .const t _) => some [t]
    | _ => none
  | _ => none

/-- A value of type `s` may be read as a `t` where tests have narrowed it
(§3.7.1): `!= None` takes a layer of `Option` off, and `is` gives the type
it names, or keeps what is below that. -/
inductive Shows (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | refl (t : Ty) : Shows H Δ t t
  | some {s t : Ty} : Shows H Δ s t → Shows H Δ (.option s) t
  | is_ {s t r u : Ty} : CastsTo H Δ s t r → Shows H Δ t u → Shows H Δ s u

/-- What a row says of its name. -/
structure Use.True_ (v : DeclView) (Δ : Env) (rs : List Raw) (locals : List Local) (u : Use) : Prop where
  exists_ : u.symbol.exists_ v rs = true
  named   : u.mark.names v rs u.symbol = true
  /-- The type is one of the language, and `void` only of a call's result, which
  is no value (§3.1.1). -/
  shaped  : ∀ t, u.type = some t → ShapedTy v.hier Δ t.ty
  /-- It is the declared type, with some type arguments for the parameters of
  the declarations around it, and narrowed. -/
  declared : ∀ t, u.type = some t → ∀ ss, u.symbol.views v locals = some ss →
    ∃ s ∈ ss, ∃ σ, Shows v.hier Δ (Ty.subst σ s.ty) t.ty

structure Local.True_ (v : DeclView) (Δ : Env) (rs : List Raw) (l : Local) : Prop where
  node   : ((Raw.find rs l.node).bind Raw.kind?).any declares = true
  shaped : ShapedTy v.hier Δ l.type.ty

/-- Every name in the trees has its row, so that a tool that renames a
declaration finds all its places. Those in strings have rows too, but nothing in
the tree tells them from other text. -/
def covers (rs : List Raw) (uses : List Use) : Bool :=
  (Raw.allNodes rs).all fun (id, n) =>
    !(n.kind?.any refers && n.name?.isSome) || uses.any (·.mark == ⟨id, none⟩)

end Out
