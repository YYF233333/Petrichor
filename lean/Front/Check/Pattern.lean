module

public import Front.Check.Pattern.Cover
public import Front.Check.Flow
public import Front.Check.Operator
public import Front.Check.Brackets

public section

/- Patterns (§1.6, §3.8). Check all alternatives in the outer scope. The
matrix decides which branch first closes the fallthrough. Only then check
each guard and body, once, with the bindings of all its alternatives. -/

namespace Check.Matching
open Types Out
open Syntax (Expr)
open Test (Exits exits)
open Types.Match (Pat Tag)

local infixr:60 " ≫ " => Step.seq

/-- The site that introduces a name. It is local to one attempt until the
whole alternative has matched. -/
structure Binding where
  name : NameId
  node : UInt32

/-- What to check with the type of a position, and what the matrix can use
once all the types are known. -/
structure Part where
  node : UInt32
  check : Step := .stay
  binds : List Binding := []
  row : Evidence := fun _ => pure .any

def Part.atPosition (p : Part) (t : Judge St View) (trace : Judge St Trace := pure {}) : Step :=
  .typed p.node t ≫ .trace p.node trace ≫ p.check

def select (n : UInt32) (j : Judge St PatternTest) : Step :=
  .put j fun r s => s.put n { s.slot n with pattern := r }

def bad {α : Type} (c : Cx) (n : UInt32) : Judge St α := do
  let t ← look (.type n)
  .refuse (.badPattern t.ty) (c.at_ n)

/-- A value in parentheses is compared at its own type. In particular
`(Some(1.0))` can be compared with an `int?` without a float-to-int
assignment. Only a form in need of a target asks the position for one. -/
def needsType : Shape → Bool
  | .val .. => false
  | .some _ s => needsType s
  | .cond _ a b => isLiteral a && isLiteral b
  | _ => true
where
  isLiteral (s : Shape) : Bool := !(s matches .none _) && needsType s

/-- A name or an access chain can be read at run time. All other value
patterns must be constants, even if the type has no coverage requirement. -/
def value (c : Cx) (n : UInt32) (e : Expr) (m : Step) : Part :=
  let t := look (.type n)
  let rhs := e.id
  let preTarget : Judge St (Option View) := do
    match e with
    | .postfix _ _ ls =>
      if ls.getLast? matches some (.member _ (some _)) then
        match ← t with
        | u@(.enum_ (.script d) (_ :: _)) =>
          if (← decl? d).any (·.payload) then return some u else return none
        | _ => return none
      else return none
    | _ => return none
  let target : Judge St (Option View) := do
    let s ← Step.shape rhs
    if needsType s then return some (← t)
    if Operator.writesNone s then return some (← Operator.beside c s (← t).ty).unnamed
    return none
  let compare : Judge St PatternTest := do
    let a ← t
    let b ← look (.type rhs)
    let x ← Step.shape n
    let y ← Step.shape rhs
    if Operator.isHidden x a.ty b.ty || Operator.isHidden y b.ty a.ty then bad c n
    let some op ← Operator.equal c (c.at_ n) a.ty b.ty | bad c n
    return .equal op
  let constantHere := if (Test.names e).isSome then Step.stay else Step.report do
    let _ ← look (.type rhs)
    let _ ← constant c.site.piece rhs
  { node := n
    check := .want rhs preTarget ≫ m ≫ .want rhs target ≫ c.value rhs ≫ .worth rhs (Test.worthOf c e) ≫ constantHere ≫ select n compare
    row := fun cs => do
      let .equal op ← look (.pattern n) | .stop (.syntax n)
      let some v := (← look (.worth rhs)).now? | return .other
      let domain ← Constant.enumDomain
      return compared cs (← t) (← look (.type rhs)) v fun w => op.fold domain [w, v] matches .known (.bool true) }

/-- A null pattern inspects the outer tag only. No equality on the payload
is needed. On a Variant it compares against NIL. -/
def empty (c : Cx) (n : UInt32) : Part :=
  { node := n
    check := select n do
      let some op := Operator.isNone (← look (.type n)).ty | bad c n
      return .empty op
    row := fun _ => do
      let _ ← look (.pattern n)
      return if (← look (.type n)) matches .option _ then .tag .none [] else .other }

/-- A constructor that was resolved to a built-in name. The payload and the
coverage column come from the same list of cases. -/
def builtIn (x : NameId) : Option Tag :=
  match x with
  | Front.Word.Some => some .some
  | Front.Word.Ok => some .ok
  | Front.Word.Err => some .err
  | Front.Word.Finished => some .finished
  | Front.Word.Cancelled => some .cancelled
  | _ => none

def constructor (c : Cx) (n : UInt32) (tag : Tag) (ts : List Syntax.TypeExpr)
    (ps : List Part) (malformed : Bool) (parens : Bool) : Step :=
  let check : Judge St PatternTest := do
    let t ← look (.type n)
    let some parts := (cases t).bind (·.lookup tag) | bad c n
    if malformed || parts.length != ps.length || parens == parts.isEmpty then bad c n
    if !ts.isEmpty then
      let written ← ts.mapM fun a => do return (← c.written a).ty
      let args := match t.ty with
        | .option a | .settled a => [a]
        | .result a b => [a,b]
        | _ => []
      if written != args then bad c n
    return .tag tag parts.head?
  let inner : Judge St View := do
    let .tag _ (some u) ← look (.pattern n) | .stop (.syntax n)
    return u
  select n check ≫ .each (ps.map fun p => p.atPosition inner)

/-- A field written as `var x` means `x = var x` (§3.8.1). -/
def fieldName : Syntax.ConstructorPart → Option (NameId × UInt32)
  | .field l x _ | .pattern (.bind l (some x)) => some (x.name, l.id)
  | _ => none

def product (c : Cx) (n : UInt32) (tag : Tag) (d : DeclId) (args : List View)
    (parts : List Syntax.ConstructorPart) (ps : List Part) (rest : Bool) : Step :=
  let check : Judge St PatternTest := do
    let fs ← Read.fields d args
    let names := fs.map (·.1)
    let mut given : List (Nat × UInt32) := []
    for (part, p) in parts.zip ps do
      let some (x, at_) := fieldName part | .refuse (.unnamedField names) (c.at_ p.node)
      let here : Place := ⟨c.site.piece, .name at_⟩
      let some i := names.findIdx? (· == x) | .refuse (.noMember x (some (← look (.type n)).ty)) here
      if let some first := given.lookup i then
        .refuse (.duplicate x) here [.code ⟨c.site.piece, .name first⟩]
      given := given ++ [(i, at_)]
    let indices := given.map (·.1)
    if !rest && indices.length != fs.length then
      let missing := names.zipIdx.filterMap fun (x, i) => if indices.contains i then none else some x
      .refuse (.missingFields missing) (c.at_ n)
    return .fields tag (fs.map (·.2)) indices
  let inner (i : Nat) : Judge St View := do
    let .fields _ ts indices ← look (.pattern n) | .stop (.syntax n)
    let some t := indices[i]?.bind (ts[·]?) | .stop (.syntax n)
    return t
  select n check ≫ .each (ps.mapIdx fun i p => p.atPosition (inner i))

/-- Resolve the head before consulting its arguments (§1.6.3). A name
that denotes a value leaves any following method call to the expression
checker. A struct or a case with fields has no call reading here. -/
def head (c : Cx) (n : UInt32) (ps : List Part) (parts : List Syntax.ConstructorPart)
    (rest parens : Bool) : Syntax.TypePath → Judge St (Option Step)
  | .mk _ (.mk k x ts) ms none => do
    let root ← Read.meaning c k.id x (ms.isEmpty && ts.isEmpty)
    match ← follow (← appliedTo root k.id ts) ms with
    | some (.language y) =>
      if !ms.isEmpty then return none
      let malformed := rest || parts.any (· matches .field ..)
      return (builtIn y).map fun g => constructor c n g ts ps malformed parens
    | some (.type (.type (.struct_ d args))) => struct_ d args
    | some (.type (.decl d outer)) =>
      if (← decl? d).any (·.kind == .struct_) then struct_ d outer else return none
    | some (.decl d fixed) =>
      let some { kind := .case, parent := some owner, .. } ← decl? d | return none
      if (← .fact (.members d)).isEmpty then return none
      if ms.getLast?.any (fun | .mk _ _ as => !as.isEmpty) then bad c n
      let .enum_ (.script e) args ← look (.type n) | bad c n
      if owner != e || fixed.map TyN.ty != args.map TyN.ty then bad c n
      return some (product c n (.case d) d args parts ps rest)
    | _ => return none
  | _ => .stop (.syntax n)
where
  struct_ (d : DeclId) (fixed : List Ty) : Judge St (Option Step) := do
    let .struct_ s args ← look (.type n) | bad c n
    if s != d || fixed != args.map TyN.ty then bad c n
    return some (product c n .fields d args parts ps rest)
  appliedTo (t : Thing) (k : UInt32) (ts : List Syntax.TypeExpr) : Judge St Thing := do
    let .type x := t | return t
    if !ts.isEmpty then return ← Brackets.onType c k x (ts.map Front.Written.ofType)
    let .decl d _ := x | return t
    let some e ← decl? d | return t
    if e.typeParams.isEmpty then return t
    let target ← look (.type n)
    let (s, args) := match target with
      | .struct_ s args | .enum_ (.script s) args => (s, args)
      | _ => (d, [])
    if args.isEmpty then return t
    let own := ((← paramsAt s).zip args).filterMap fun (p, a) => if p.owner == d then some a.ty else none
    if own.isEmpty then
      if e.kind == .cls then unwritten "omitted arguments of an inherited pattern" (c.at_ n)
      return t
    return .type (.type (← Written.put c.site.piece k x own))
  follow : Thing → List Syntax.TypeSegment → Judge St (Option Thing)
    | t, [] => return some t
    | .type t, .mk l x ts :: ms => do
      if ← Read.tableMember t x then return none
      follow (← appliedTo (← static c.site l.id t x) l.id ts) ms
    | _, _ :: _ => return none

/-- A failed head still introduces its names. There is no fact about
their types, so a use of them cannot by itself justify another error. -/
def applied (c : Cx) (n : UInt32) (path : Syntax.TypePath) (ps : List Part)
    (parts : List Syntax.ConstructorPart) (rest parens : Bool) (other : Option Part) : Part :=
  let .mk _ (.mk _ _ ts) _ _ := path
  let binds : List Binding := ps.flatMap (·.binds)
  let choose : Judge St Step := do
    if let some step ← head c n ps parts rest parens path then return step
    if let some p := other then return p.check
    if !ts.isEmpty then unwritten "generic calls in patterns" (c.at_ n)
    bad c n
  let check : Step := ⟨fun v s =>
    let (result, ds) := choose.run v s
    let m := match result with
      | .ok step => step
      | .error r => select n (.stop r) ≫ .each (binds.map fun (x : Binding) => Step.typed x.node (.stop r))
    m.run v (s.say ds)⟩
  { node := n, check, binds
    row := fun cs => do
      match ← look (.pattern n) with
      | .tag g _ => return .tag g (← ps.mapM (·.row cs))
      | .fields g ts indices =>
        let written := indices.zip (← ps.mapM (·.row cs))
        return .tag g (ts.mapIdx fun i _ => (written.lookup i).getD .any)
      | _ => match other with | some p => p.row cs | none => .stop (.syntax n) }

/-- Only Finished on Settled[void] can omit the payload. A nearer
declaration can still make the name a value. -/
def bareName (c : Cx) (l k : Syntax.Loc) (x : NameId) (other : Part) : Part :=
  if (builtIn x).isSome then applied c l.id (.mk k (.mk k x []) [] none) [] [] false false (some other)
  else other

/-- Only `[..]` and `{..}` are whole columns, and only at a known container
type. A Variant must still pass the kind test. -/
def containerRow (n : UInt32) (all : Bool) : Evidence := fun _ => do
  let _ ← look (.pattern n)
  return if all && (← look (.type n)) != .variant then .any else .other

def sequence (c : Cx) (n : UInt32) (ps : List Part) (rest : Bool) : Part :=
  let check : Judge St PatternTest := do
    match ← look (.type n) with
    | .array item => return .array item
    | .variant | .builtin .bareArray => return .array .variant
    | .builtin b =>
      let some u := b.elem? | bad c n
      return .array (.builtin u)
    | _ => bad c n
  let inner : Judge St View := do
    let .array u ← look (.pattern n) | .stop (.syntax n)
    return u
  { node := n
    check := select n check ≫ .each (ps.map fun p => p.atPosition inner)
    binds := ps.flatMap (·.binds)
    row := containerRow n (ps.isEmpty && rest) }

structure Entry where
  key : Expr
  check : Step
  part : Option Part

def dictionary (c : Cx) (n : UInt32) (es : List Entry) (rest : Bool) : Part :=
  let check : Judge St PatternTest := do
    match ← look (.type n) with
    | .dict k v => return .dict k v
    | .variant | .builtin .bareDict => return .dict .variant .variant
    | _ => bad c n
  let types : Judge St (View × View) := do
    let .dict k v ← look (.pattern n) | .stop (.syntax n)
    return (k,v)
  let one (e : Entry) : Step :=
    let k := e.key.id
    c.valueFor k (do return some (← types).1) e.check ≫ .worth k (Test.worthOf c e.key)
      ≫ .report (do let _ ← look (.type k); let _ ← constant c.site.piece k)
      ≫ (match e.part with | none => .stay | some p => p.atPosition (Prod.snd <$> types))
  { node := n
    check := select n check ≫ .each (es.map one)
    binds := es.flatMap fun e => e.part.toList.flatMap (·.binds)
    row := containerRow n (es.isEmpty && rest) }

/-! ## Alternative bindings -/

def duplicates (c : Cx) (bs : List Binding) : Judge St Unit := do
  let mut seen := []
  for b in bs do
    if let some y := seen.lookup b.name then
      .refuse (.duplicate b.name) ⟨c.site.piece, .name b.node⟩ [.code ⟨c.site.piece, .name y⟩]
    seen := (b.name, b.node) :: seen

def sameNames (c : Cx) (first next : Part) : Judge St Unit := do
  for b in first.binds do
    let some x := next.binds.find? (·.name == b.name) | wrong b.name
    if (← look (.type x.node)).ty != (← look (.type b.node)).ty then wrong b.name
  for x in next.binds do
    if !first.binds.any (·.name == x.name) then wrong x.name
where
  wrong (x : NameId) : Judge St Unit := .refuse (.alternatives x) (c.at_ next.node) [.code (c.at_ first.node)]

/-- Each name is one local in the branch. Its declarations in the alternatives
give it a common type and only the call evidence that survives every input. -/
def declare (block : UInt32) (ps : List Part) (b : Binding) : Step :=
  let nodes := (ps.flatMap (·.binds)).filterMap fun x => if x.name == b.name then some x.node else none
  let type : Judge St View := do
    let mut t ← look (.type b.node)
    for k in nodes.tail do
      let u ← look (.type k)
      if t.ty == u.ty then t := t.agree u
    return t
  let trace : Judge St Trace := do
    let mut a ← look (.trace b.node)
    for k in nodes.tail do a := Meet.Trace.meet a (← look (.trace k))
    return a
  .counted fun x =>
    .declare { name := b.name, node := b.node, block, kind := .pattern } b.node type (.trace b.node trace)
      ≫ .each (nodes.map fun k => Step.means k (pure (.local x)))

structure Arm where
  node : UInt32
  block : UInt32
  patterns : List Part
  guard : Option (UInt32 × (Exits → Step))
  body : Step

def Arm.prepare (a : Arm) (c : Cx) (e : UInt32) : Step :=
  let checks := a.patterns.map fun p =>
    p.atPosition (look (.type e)) (look (.trace e)) ≫ Step.report (duplicates c p.binds)
  .each checks ≫ match a.patterns with
    | [] => .stay
    | p :: ps => .each (ps.map fun q => Step.report (sameNames c p q))

/-- Failure of a guard jumps to the next branch. It does not retry another
alternative. Only the true exit supplies refinements to the body. -/
def Arm.enter (a : Arm) (c : Cx) : Step :=
  let names := (a.patterns.flatMap (·.binds)).eraseDupsBy (fun a b => a.name == b.name)
  .scope <| .each (names.map (declare a.block a.patterns)) ≫
    (match a.guard with
    | none => .stay
    | some (g, test) =>
      let to := exits g
      c.region to.1 (c.region to.2 (test to ≫ .outcome g to.1 to.2) ≫ .leave ⟨a.node, .no⟩)) ≫ a.body

def check (c : Cx) (n e : UInt32) (subject : Step) (arms : List Arm) : Step :=
  let rows := arms.zipIdx.flatMap fun (a, i) =>
    if a.guard.isSome then [] else a.patterns.map fun p => (i, p.row)
  c.valueFor e (pure none) subject ≫ .each (arms.map (·.prepare c e)) ≫ {
    run := fun v s =>
      let (last, ds) := (lastBranch c e rows).run v s
      let branches := arms.mapIdx fun i a =>
        let missed : Judge St Bool := .look fun _ => last.map (· != some i)
        (a.node, fun to : Exits => Step.asked to.1 to.2 (pure true) missed, a.enter c)
      (c.branches n branches .stay).run v (s.say ds) }

end Check.Matching
