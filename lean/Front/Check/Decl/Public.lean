module

public import Front.Check.Decl.Interface
public import Front.Check.Legal

public section

/-
What the names in the head of a declaration stand for, and what follows from that: who can
name the types that a public declaration gives away (§2.4 point 3), and an alias that is one
thing in the `extends` of its class and another elsewhere (§2.3 point 7).
-/

namespace Check
open Out Types
open Front (DeclView Decl DeclKind Head Item Written Named HostMember)

section
variable {σ : Type}

/-! ## Aliases with two meanings -/

/-- §2.3.7: an alias that `extends` names is there what it is elsewhere. What the class inherits is
not searched for its base, so `const A = Kind` can mean two things in it. -/
def meanings_2_3_7 (d : DeclId) (e : Decl) (h : Head) : J σ Unit :=
  .each <| (writtenBase d e h).map fun (at_, w) => do
    for (_, s) in ← symbolsOf at_ w do
      if let .decl k := s then
        let some e ← decl? k | return
        if e.kind == .const then
          if (← .item (.alias k (some d))) != (← .item (.alias k none)) then
            let some n := e.name | return
            .refuse (.twoMeanings n) (← placeOf k)

/-! ## Visibility -/

/-- What a type names of the scripts' declarations. -/
def declsIn : Ty → List DeclId
  | .cls (.script d) ts | .iface d ts | .struct_ d ts | .enum_ (.script d) ts => d :: declsAll ts
  | .cls (.engine _) ts | .enum_ (.engine ..) ts | .signal _ ts | .record _ ts => declsAll ts
  | .packedScene t | .option t | .task t | .settled t | .array t => declsIn t
  | .result s t | .dict s t => declsIn s ++ declsIn t
  | .func _ ps qs r t => declsAll ps ++ declsAll qs ++ declsAt r ++ declsIn t
  | .void | .variant | .builtin _ | .param _ => []
where
  declsAll : List Ty → List DeclId
    | [] => []
    | t :: ts => declsIn t ++ declsAll ts
  declsAt : Option Ty → List DeclId
    | none => []
    | some t => declsIn t

/-- §2.4.1, §2.4.2: of `d` and the declarations around it those that not everyone can use, each
with the class whose member it is. What belongs to a struct, an interface or an enum is as public
as that is, and the class of a file is there for all. -/
def privates (d : DeclId) : J σ (List (DeclId × DeclId)) := do
  let mut found := []
  let ds ← around d
  for (x, p) in ds.zip (ds.drop 1) do
    let some e ← decl? x | continue
    if (← decl? p).any (·.kind == .cls) then
      if !(← isPublic e) then found := found ++ [(x, p)]
  return found

/-- Whoever can use the first can use the second: the same file and every class below (§2.4.1). -/
def within (x y : DeclId × DeclId) : J σ Bool := do
  if x.1 == y.1 then return true
  if x.1.file != y.1.file then return false
  climb (fun c => pure (c == y.2)) (← walkBound) x.2

/-- What keeps someone who can use a declaration that is private up to `mine` from using the type
`t`. -/
def hiddenPart (mine : List (DeclId × DeclId)) (t : DeclId) : J σ (Option DeclId) := do
  for y in ← privates t do
    let mut fits := false
    for x in mine do
      if ← within x y then fits := true
    if !fits then return some y.1
  return none

/-- The declaration `x` may not be named where the one with the type can be used. -/
def leak (x : DeclId) (at_ : Place) : J σ Unit := do
  .report ⟨.leaks (((← decl? x).bind (·.name)).getD 0), .code at_, [.code (← placeOf x)]⟩

/-- §2.4.3, §2.3.7: whoever can use a public declaration can name all types in it. The error stands
at the name in the type that leads to the hidden one. It gives what the type names, so that a path
does not repeat the error of its first part. -/
def leaksIn (mine : List (DeclId × DeclId)) (at_ : Spelt) : Written → J σ (List DeclId)
  | .name a n => blame [] a (.name a n)
  | .member a of n => do blame (← leaksIn mine at_ of) a (.member a of n)
  | .option _ of => leaksIn mine at_ of
  | .apply _ of args => do return (← leaksIn mine at_ of) ++ (← all args)
  | .func _ _ req opt rest ret => do return (← all req) ++ (← all opt) ++ (← one rest) ++ (← one ret)
  | .preload .. | .value _ | .hole _ => pure []
where
  blame (seen : List DeclId) (a : UInt32) (w : Written) : J σ (List DeclId) := do
    let found := match ← namedBy at_.why at_.scope at_.find w with
      | .decl d _ => [d]
      | .type t => declsIn t
      | _ => []
    for d in found do
      if !seen.contains d then
        if let some x ← hiddenPart mine d then
          -- `Priv.Inner` is hidden by `Priv`, which has its error already.
          if !seen.contains x then leak x ⟨at_.piece, .name a⟩
          return seen ++ found
    return seen ++ found
  all : List Written → J σ (List DeclId)
    | [] => pure []
    | w :: ws => do return (← leaksIn mine { at_ with find := .types } w) ++ (← all ws)
  one : Option Written → J σ (List DeclId)
    | none => pure []
    | some w => leaksIn mine { at_ with find := .types } w

/-- §2.4.3: for a declaration that is public. A type that comes from a value or from the method above
stands nowhere, so its error stands at the name of the declaration. -/
def leaks_2_4_3 (d : DeclId) (e : Decl) (s : Head) : J σ Unit := do
  let some p := e.parent | return
  let some o ← decl? p | return
  let isShown ← (match o.kind with
    | .cls => isPublic e
    | .struct_ | .iface => pure o.pub
    -- A field of a case, whose enum is around it.
    | .case => do match o.parent with
      | some x => return (← decl? x).any (·.pub)
      | none => return false
    | _ => pure false : J σ Bool)
  let ifaceIs := e.kind == .iface && isShown
  if !isShown then return
  let mine ← privates d
  let named ← isAlias d e
  let trees := (if e.kind == .func then writtenBounds d e s else []) ++
    (if ifaceIs then writtenIfaces d e s else []) ++
    writtenParts d e s Front.Word.preload named
  .each <|
    (trees.map fun (at_, w) => do discard (leaksIn mine at_ w)) ++
    (if named then [] else e.parts.filter fun q => (s.typeOf q).isNone).map fun q => do
      match ← .item (.type d q) with
      | none => .stop (.item (.type d q))
      | some t =>
        for x in declsIn t.ty do
          if let some y ← hiddenPart mine x then
            leak y (← placeOf d)
            return

end

end Check
