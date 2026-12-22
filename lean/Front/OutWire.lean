import Front.Message
import Front.Out
import Front.Wire

/-
The bytes of what a call gives back (src/admit/front.h), by the rules of
Front.Wire.

C++ gets no `Issue`. The call that finds one makes its text, so the names and types
in it are among what the call has asked for, and the report is made again when one
of them changes.
-/

namespace Out
open Front (DeclView BodyId Summary)
open Types

/-! ## What crosses -/

/-- A report for a user. Two with the same `code` and `at_` are one
(`Diag.key`). -/
structure Shown where
  severity : Severity
  /-- By which `@warning_ignore` names it. -/
  code : String
  at_  : Stand
  text : String
  also : List Stand
  /-- What stands at each place of `also`. -/
  note : String
  deriving Inhabited

def Diag.shown (v : DeclView) (d : Diag) : Shown where
  severity := d.issue.severity
  code := d.issue.code
  at_ := d.at_
  text := d.issue.text v
  also := d.also
  note := if d.also.isEmpty then "" else d.issue.alsoText

/-- Beside the answer to an item, or the substitutes for a cycle. -/
structure ItemSaid where
  reports : List Shown
  because : List Reason
  deriving Inhabited

def Answer.said (v : DeclView) {i : Front.Item} (a : Answer i) : ItemSaid := ⟨a.diags.map (·.shown v), a.because⟩

structure DeclSaid where
  reports : List Shown
  uses    : List Use
  same    : List (Symbol × Symbol)
  because : List Reason
  deriving Inhabited

structure BodySaid where
  reports : List Shown
  uses    : List Use
  locals  : List Local
  /-- C++ stores it as the answer to `Item.body`. -/
  summary : Summary
  deriving Inhabited

/-- Beside the artifact of a file. -/
structure FileSaid where
  decls   : List (DeclId × DeclSaid)
  bodies  : List (BodyId × BodySaid)
  reports : List Shown
  /-- Why there is no artifact. -/
  why     : List Reason
  deriving Inhabited

def FileOut.said (v : DeclView) (o : FileOut) : FileSaid where
  decls := o.decls.map fun (d, x) => (d, ⟨x.diags.map (·.shown v), x.uses, x.same, x.because⟩)
  bodies := o.bodies.map fun (b, x) => (b, ⟨x.diags.map (·.shown v), x.uses, x.locals, x.summary⟩)
  reports := o.diags.map (·.shown v)
  why := match o.program with | .ok _ => [] | .error why => why

/-- Of a scene or resource file, or the autoloads. -/
structure SavedSaid where
  reports : List Shown
  uses    : List SavedName
  deriving Inhabited

def SavedOut.said (v : DeclView) (o : SavedOut) : SavedSaid := ⟨o.diags.map (·.shown v), o.uses⟩

/-- The types as messages show them, or as they can be written in the declaration
`at_`: none for one that has no name there. -/
def texts (v : DeclView) (at_ : Option DeclId) (ts : List View) : List (Option String) :=
  ts.map fun t => match at_ with
    | none => some (v.shown t)
    | some d => (v.writeAt { decl := d } t.ty).map v.source

end Out

namespace Front.Wire
open Codec Types Out

/-! ## Places and reasons -/

def spot : Codec CoreK.Spot :=
  sum [⟨word, .node⟩, ⟨word, .name⟩, ⟨word.pair word, fun (a, b) => .operator a b⟩]
    (fun | .node a => ⟨0, a⟩ | .name a => ⟨1, a⟩ | .operator a b => ⟨2, (a, b)⟩)
    (by intro a; cases a <;> rfl) (by decide)

def piece : Codec Piece :=
  sum [⟨declId, .decl⟩, ⟨bodyId, .body⟩] (fun | .decl d => ⟨0, d⟩ | .body b => ⟨1, b⟩)
    (by intro a; cases a <;> rfl) (by decide)

def place : Codec Place := (piece.pair spot).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.piece, x.spot)) (fun _ => rfl)

def savedSpot : Codec SavedSpot :=
  sum [⟨word, .object⟩, ⟨word.pair string, fun (a, b) => .given a b⟩, ⟨word, .signal⟩, ⟨word, .method⟩, ⟨word, .use⟩]
    (fun | .object a => ⟨0, a⟩ | .given a b => ⟨1, (a, b)⟩ | .signal a => ⟨2, a⟩ | .method a => ⟨3, a⟩ | .use a => ⟨4, a⟩)
    (by intro a; cases a <;> rfl) (by decide)

def stand : Codec Stand :=
  sum [⟨place, .code⟩, ⟨word.pair savedSpot, fun (a, b) => .saved a b⟩, ⟨word, .autoload⟩]
    (fun | .code a => ⟨0, a⟩ | .saved a b => ⟨1, (a, b)⟩ | .autoload a => ⟨2, a⟩)
    (by intro a; cases a <;> rfl) (by decide)

def reason : Codec Reason :=
  sum [⟨place, .here⟩, ⟨item, .item⟩, ⟨word, .syntax⟩, ⟨place, .internal⟩]
    (fun | .here a => ⟨0, a⟩ | .item a => ⟨1, a⟩ | .syntax a => ⟨2, a⟩ | .internal a => ⟨3, a⟩)
    (by intro a; cases a <;> rfl) (by decide)

/-! ## Reports -/

def severity : Codec Severity := enum [.error, .warning, .hint] (by intro b; cases b <;> decide) (by decide)

def shown : Codec Shown :=
  (severity.pair (string.pair (stand.pair (string.pair ((list stand).pair string))))).iso
    (fun (a, b, c, d, e, f) => ⟨a, b, c, d, e, f⟩) (fun x => (x.severity, x.code, x.at_, x.text, x.also, x.note))
    (fun _ => rfl)

/-! ## Tables for tools -/

def symbol : Codec Symbol :=
  sum
    [⟨declId, .decl⟩, ⟨declId.pair word, fun (a, b) => .param a b⟩, ⟨paramId, .typeParam⟩, ⟨word, .local⟩,
     ⟨classRef, .hostClass⟩, ⟨hostRef.pair word, fun (a, b) => .hostMember a b⟩, ⟨word, .global⟩, ⟨word, .language⟩,
     ⟨unit, fun _ => .key⟩, ⟨word, .file⟩, ⟨classRef.pair string, fun (a, b) => .nodes a b⟩]
    (fun
      | .decl a => ⟨0, a⟩
      | .param a b => ⟨1, (a, b)⟩
      | .typeParam a => ⟨2, a⟩
      | .local a => ⟨3, a⟩
      | .hostClass a => ⟨4, a⟩
      | .hostMember a b => ⟨5, (a, b)⟩
      | .global a => ⟨6, a⟩
      | .language a => ⟨7, a⟩
      | .key => ⟨8, ()⟩
      | .file a => ⟨9, a⟩
      | .nodes a b => ⟨10, (a, b)⟩)
    (by intro a; cases a <;> rfl) (by decide)

def cut : Codec (Option (UInt32 × UInt32)) := option (word.pair word)

def mark : Codec Mark := (word.pair cut).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.node, x.cut)) (fun _ => rfl)

def use : Codec Use :=
  (mark.pair (symbol.pair (option view))).iso (fun (a, b, c) => ⟨a, b, c⟩)
    (fun x => (x.mark, x.symbol, x.type)) (fun _ => rfl)

def savedName : Codec SavedName :=
  (savedSpot.pair (cut.pair symbol)).iso (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.spot, x.cut, x.symbol)) (fun _ => rfl)

def local_ : Codec Local := (word.pair view).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.node, x.type)) (fun _ => rfl)

/-! ## The results -/

def itemSaid : Codec ItemSaid :=
  ((list shown).pair (list reason)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.reports, x.because)) (fun _ => rfl)

def declSaid : Codec DeclSaid :=
  ((list shown).pair ((list use).pair ((list (symbol.pair symbol)).pair (list reason)))).iso
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.reports, x.uses, x.same, x.because)) (fun _ => rfl)

def bodySaid : Codec BodySaid :=
  ((list shown).pair ((list use).pair ((list local_).pair summary))).iso
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.reports, x.uses, x.locals, x.summary)) (fun _ => rfl)

def fileSaid : Codec FileSaid :=
  ((list (declId.pair declSaid)).pair ((list (bodyId.pair bodySaid)).pair ((list shown).pair (list reason)))).iso
    (fun (a, b, c, d) => ⟨a, b, c, d⟩) (fun x => (x.decls, x.bodies, x.reports, x.why)) (fun _ => rfl)

def savedSaid : Codec SavedSaid :=
  ((list shown).pair (list savedName)).iso (fun (a, b) => ⟨a, b⟩) (fun x => (x.reports, x.uses)) (fun _ => rfl)

/-- For `PETRICHOR_FRONT_PROBE`. -/
def probe : Codec Probe :=
  ((option view).pair ((option view).pair (list (symbol.pair view)))).iso
    (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.type, x.wants, x.locals)) (fun _ => rfl)

/-- For `PETRICHOR_FRONT_TEXTS`: the declaration in which the types are to be
written, or none for how messages show them. -/
def texts : Codec (Option DeclId × List View) := (option declId).pair (list view)

/-- For `PETRICHOR_FRONT_SAVED`: a scene or resource file, or none for the
autoloads. -/
def savedInput : Codec (Option UInt32) := option word

/-- What stands in the place of the items of a cycle, in their order, each `sized`:
C++ stores it without looking into it. -/
def substitutes : (is : List Item) → ((i : Item) → i.Ans) → ByteArray → ByteArray
  | [], _, b => b
  | i :: is, of, b => substitutes is of ((sized (result i)).put (of i) b)

end Front.Wire
