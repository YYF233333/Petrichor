module

public import Front.Ok
public import Types.Dec.Shape

public section

/-
`FactsOk` as a program, for the sample projects. The theorems of the front end rest
on that premise. Of the engine's facts it is about code that Lean does not see, and
tests/compiler/front/test_host_facts.cpp holds the real ones to the same conditions.

It goes over what the project has (`Seen`) and names each condition that does not
hold, with what it does not hold of. Where it finds nothing the premise holds
(`Front.Proof.Facts`), if there is nothing but what it has seen.
-/

namespace Front
open Types

/-- What there is an answer about. Every other question gets "nothing there"
(`Seen.Covers`). -/
structure Seen where
  /-- Each once, or `counts` seems too small. -/
  decls     : List DeclId := []
  /-- Those that have members. -/
  outer     : List DeclId := []
  named     : List (DeclId × NameId) := []
  globals   : List NameId := []
  hosts     : List ClassRef := []
  /-- Of a class only what it declares itself. -/
  members   : List (HostRef × NameId) := []
  resources : List (Option UInt32 × String) := []
  deriving Inhabited

/-- A member of `h` is there under `h` itself, or of a class under one that has the very
same: the one that declares it. -/
def HostRef.covers : HostRef → HostRef → Prop
  | .cls _, .cls _ => True
  | h, k => h = k

structure Seen.Covers (s : Seen) (v : DeclView) : Prop where
  decls     : ∀ d, v.fact (.decl d) ≠ none → d ∈ s.decls
  outer     : ∀ d, v.fact (.members d) ≠ [] → d ∈ s.outer
  named     : ∀ d n, v.fact (.named d n) ≠ [] → (d, n) ∈ s.named
  globals   : ∀ n, v.fact (.global n) ≠ [] → n ∈ s.globals
  hosts     : ∀ c, v.fact (.hostClass c) ≠ none → c ∈ s.hosts
  members   : ∀ h n, v.fact (.hostMember h n) ≠ none →
    ∃ k, (k, n) ∈ s.members ∧ k.covers h ∧ v.fact (.hostMember k n) = v.fact (.hostMember h n)
  resources : ∀ w p, v.fact (.resource w p) ≠ .missing → (w, p) ∈ s.resources

/-- A condition that does not hold, by its name in `FactsOk`, and what it does
not hold of. -/
structure Wrong where
  condition : String
  of : String
  deriving DecidableEq, Repr, Inhabited

/-- Of which of `as` the condition does not hold. -/
def Wrong.among {α : Type} [Repr α] (condition : String) (as : List α) (holds : α → Bool) : List Wrong :=
  (as.filter (!holds ·)).map fun a => ⟨condition, reprStr a⟩

namespace DeclView
variable (v : DeclView)

/-- `m` belongs among the declarations named `n` in `d`. -/
def isNamed (d : DeclId) (n : NameId) (m : DeclId) : Bool :=
  (v.decl? m).any fun e => e.name == some n && e.parent.any fun p => p == d || e.kind == .case &&
    (v.decl? p).any fun pe => pe.kind == .enum_ && pe.name.isNone && pe.parent == some d

/-- Where `isNamed` holds of `d`: its parent, and around an anonymous enum the
class. -/
def namedIn (d : DeclId) : List (DeclId × NameId) :=
  match v.decl? d with
  | some { kind, name := some n, parent := some p, .. } => (p, n) ::
    if kind == .case then
      match v.decl? p with
      | some { kind := .enum_, name := none, parent := some c, .. } => [(c, n)]
      | _ => []
    else []
  | _ => []

def isDeclared (c : ClassRef) : Bool := (v.cls? c).isSome

def isTopClass (c : ClassRef) : Bool :=
  v.isDeclared c && match c with
    | .script d => (v.decl? d).isNone || (v.around d).all fun a => a == d || v.arity a == 0
    | .engine _ => true

def isOpenEnum (o : Option NameId) (n : NameId) : Bool := (v.fact (.hostEnum o n)).any (!·.bitfield)

def globalOk (n : NameId) : Global → Bool
  | .decl d => (v.decl? d).any (·.kind.isType) && (v.around d).all fun a => a == d || v.arity a == 0
  | .autoload (some c) | .host c => v.isTopClass c
  | .enum_ bitfield => bitfield || v.isOpenEnum none n
  | .const t _ => shapedTy v.hier [] t.ty
  | .utility f => f.tys.all (shapedTy v.hier [])
  | .autoload none | .unsupplied _ => true

def hostMemberOk (h : HostRef) (n : NameId) : Option (Option ClassRef × HostMember) → Bool
  | none => true
  | some (o, m) => m.tys.all (shapedTy v.hier []) &&
    match m, h, o with
    | .enum_ false, .builtin b, _ => v.isOpenEnum (some (builtinName b)) n
    | .enum_ false, _, some (.engine c) => v.isOpenEnum (some c) n
    | .cls c, _, _ => (v.fact (.hostClass c)).isSome
    | _, _, _ => true

/-- The conditions of `FactsOk` that do not hold, but for `words` and `positional`. -/
def wrongFacts (s : Seen) : List Wrong :=
  let ofDecl (name : String) (ok : DeclId → Decl → Bool) :=
    Wrong.among name s.decls fun d => (v.decl? d).all (ok d)
  let ofHost (name : String) (ok : ClassRef → HostClass → Bool) :=
    Wrong.among name s.hosts fun c => (v.fact (.hostClass c)).all (ok c)
  let count (k : DeclKind → Bool) := (s.decls.filter fun d => (v.decl? d).any fun e => k e.kind).length
  let cases := v.enum? cancelReason
  [ofDecl "names" fun _ e => e.name.all fun n => v.name (v.fact (.text n)) == n,
   ofDecl "parent" fun d e => e.parent.all fun p =>
     p.file == d.file && p.path < d.path && (v.decl? p).any fun pe => e.kind.inside pe.kind,
   ofDecl "top" fun _ e => e.parent.isSome || e.kind == .cls,
   ofDecl "generic" fun _ e => e.kind.isGeneric || e.typeParams.isEmpty,
   Wrong.among "members" s.outer fun d => (v.fact (.members d)).all fun m => (v.decl? m).any (·.parent == some d),
   ofDecl "members" fun d e => e.parent.all fun p => (v.fact (.members p)).contains d,
   Wrong.among "named" s.named fun (d, n) => (v.fact (.named d n)).all (v.isNamed d n),
   Wrong.among "named" s.decls fun m => (v.namedIn m).all fun (d, n) => (v.fact (.named d n)).contains m,
   Wrong.among "order" (s.named ++ s.decls.flatMap v.namedIn) fun (d, n) =>
     (v.fact (.named d n)).filter (fun m => (v.decl? m).any (·.parent == some d)) ==
       (v.fact (.members d)).filter fun m => (v.decl? m).any (·.name == some n),
   ofDecl "payload" fun d e => e.kind != .enum_ || e.payload ||
     (v.fact (.members d)).all fun c => (v.fact (.members c)).isEmpty,
   ofHost "hostUp" fun _ h => h.base.all fun b => (v.fact (.hostClass b)).any (·.depth < h.depth),
   ofHost "hostRoot" fun c h => h.base.isNone == (c == object.cls),
   ofHost "hostEngine" fun c h => match c, h.base with
     | .engine _, some (.script _) => false
     | _, _ => true,
   ofHost "hostScript" fun c _ => match c with
     | .script d => (v.decl? d).isNone
     | _ => true,
   Wrong.among "object" [object.cls] fun c => (v.fact (.hostClass c)).any (·.depth == 0),
   Wrong.among "core" [(Word.RefCounted, Word.Object), (Word.Node, Word.Object), (Word.Resource, Word.RefCounted),
     (Word.PackedScene, Word.Resource)] fun (c, b) =>
       (v.fact (.hostClass (.engine c))).any (·.base == some (.engine b)),
   Wrong.among "global" s.globals fun n => (v.fact (.global n)).all (v.globalOk n),
   Wrong.among "hostMember" s.members fun (h, n) => v.hostMemberOk h n (v.fact (.hostMember h n)),
   Wrong.among "resource" s.resources fun (w, p) => match v.fact (.resource w p) with
     | .script c => v.isTopClass c
     | _ => true,
   Wrong.among "prelude" [(Word.ConversionError, conversionError), (Word.CancelReason, cancelReason)] fun (n, d) =>
     (v.fact (.global n)).head? == some (.decl d),
   Wrong.among "conversionError" [conversionError] fun d => match v.struct? d with
     | some ⟨[], [⟨n, false⟩]⟩ => (v.firstOf .field (v.fact (.named d n))).any fun f =>
         v.item (.type f .value) == some (.builtin .string)
     | _ => false,
   Wrong.among "cancelReason" [cancelReason] fun d => match cases with
     | some ⟨[], .plain [a, b, c]⟩ => [a, b, c].map (v.caseNumber? d) == [some 0, some 1, some 2]
     | _ => false,
   Wrong.among "classes" [v.fact .counts] fun c => count (· == .cls) ≤ c.classes,
   Wrong.among "datas" [v.fact .counts] fun c => count (fun k => k == .struct_ || k == .enum_) ≤ c.datas].flatten

/-- `FactsOk.words` and `FactsOk.positional`, which are said of many names. -/
def wrongNames : List Wrong :=
  Wrong.among "words" words.toList.zipIdx (fun (s, i) => v.fact (.text (.ofNat i)) == s && v.name s == .ofNat i) ++
  Wrong.among "positional" (List.range 65536) fun i => v.fact (.text (v.hier.positional i)) == s!"_{i}"

end DeclView

/-- What the program is for. -/
def FactsCheckGoal : Prop :=
  ∀ (v : DeclView) (s : Seen), s.Covers v → v.wrongFacts s = [] → v.wrongNames = [] → FactsOk v

end Front
