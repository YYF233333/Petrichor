import Front.Check.Cx
import Front.Check.Lookup
import Front.Check.Engine

/-
Reading what has a name: a local, a member, a static variable, an object with a global name.

`Step.means` finds what a name or a link stands for (`Thing`), and `Read.step` behind it reads
the value, if it is one. A type or a function is none here, and whoever wants to call it or look
into it asks for the thing.
-/

namespace Check

section
open Types Out

/-- Another value with another trace leaves the rest of a slot as it is. -/
theorem _root_.Check.Slot.Le.value {x y : Slot} (k : Slot.Le x y) {a b : Got} {p q : Known View} {i j : Known Trace}
    (h : Got.Le a b) (r : ∀ t, p = .ok t → q = .ok t) (g : ∀ t, i = .ok t → j = .ok t) :
    Slot.Le { x with got := a, read := p, trace := i } { y with got := b, read := q, trace := j } :=
  { k with got := h, read := r, trace := g }

/-- With less known of one node, a state knows less. -/
theorem _root_.Check.St.Le.less {s t : St} (l : St.Le s t) (n : UInt32) {x : Slot} (h : Slot.Le x (t.slot n)) :
    St.Le (s.put n x) t :=
  (l.put n h).trans' {
    at_ := fun k a e => by
      cases k with
      | type m | got m | worth m | trace m | path m | goal m | thing m | callee m | read m | outcome m =>
        simp only [St.at_, St.slot_put] at e ⊢
        split at e
        · rename_i c; subst c; exact e
        · exact e
      | _ => exact e
    reports := .refl _ }

/-- If the name stands for a value, record its type and trace together. A name
that stands only for a type or a callable keeps its `Thing`. The type also stays as `Key.read`:
whoever goes through the tree again needs what was read, and not only what its place made of it. -/
def Step.maybe (n : UInt32) (j : Judge St (Option (View × Trace))) : Step :=
  put j (fun x s => match x with
    | .ok none => s
    | .ok (some (t, trace)) => s.put n { s.slot n with got := .val t, read := .ok t, trace := .ok trace }
    | .error r => s.put n { s.slot n with got := .no r, read := .error r, trace := .error r }) fun {x y s t} h l => by
      have k := l.slot n
      cases x with
      | error r =>
        cases y with
        | error => exact l.put n (k.value .none (by simp) (by simp))
        | ok b => cases b with
          | none => exact l.less n (k.value (b := (t.slot n).got) (q := (t.slot n).read) (j := (t.slot n).trace) .none (by simp) (by simp))
          | some => exact l.put n (k.value .none (by simp) (by simp))
      | ok a =>
        rw [h a rfl]
        cases a with
        | none => exact l
        | some => exact l.put n (k.value (.refl _) (fun _ h => h) fun _ h => h)

end

namespace Read
open Types CoreK Out Syntax
open Front (HostMember ConstVal)

/-- What constant evaluation knows about a read. A property may return a copy
of a packed array, which matters when checking an assignment through it. -/
inductive Source : View → Type where
  | runtime {t : View} : Source t
  | property {t : View} : Source t
  | local_ {t : View} (x : LocalId) : Source t
  | field {t : View} (s : DeclId) (x : NameId) : Source t
  | case {t : View} : Source t
  | constant {t : View} (v : ConstVal) : Source t
  | free {t : View} (f : Form [] t.ty) : Source t
  | of {t : View} {R : Ty} (f : Form [R] t.ty) : Source t

structure Found where
  type  : View
  source : Source type := .runtime
  trace : Trace := {}

/-! ## What stands under a name -/

/-- The type of a part of `d` at the arguments `args` for the scopes around it. -/
def typeAt (d : DeclId) (p : Front.Part) (args : List View) : Judge St View := do
  match ← .item (.type d p) with
  | none => .stop (.item (.type d p))
  | some t => if args.isEmpty then return t else return t.subst ((← paramsAt d).zip args)

/-- What the parameters of the function `d` take, at the arguments `args` for the scopes around
it: those that have to be given, how many, and the tail. -/
def takes (d : DeclId) (args : List View) : List Front.ParamDecl → Nat → Judge St (List View × Nat × Option View)
  | [], _ => pure ([], 0, none)
  | p :: ps, i => do
    let t ← typeAt d (.param i) args
    if p.rest then return ([], 0, some (match t with | .array t => t | _ => .variant))
    let (ts, least, rest) ← takes d args ps (i + 1)
    return (t :: ts, if p.optional then 0 else least + 1, rest)

/-- The value of a script member. -/
def ofDecl (c : Cx) (n : UInt32) (d : DeclId) (args : List View) : Judge St (Option Found) := do
  let some e ← decl? d | return none
  let some p := e.parent | return none
  let some o ← decl? p | return none
  match e.kind with
  | .var | .const =>
    let t ← typeAt d .value args
    let trace : Trace := { const := e.kind == .const }
    if e.kind == .const then if !(e.typed || e.init) then return none
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    if e.kind == .const then
      let .value v ← .item (.const d) | .stop (.item (.const d))
      return some { type := t, source := .constant v, trace }
    return some { type := t, source := if o.kind == .iface then .property else .runtime, trace }
  | .field =>
    if o.kind != .struct_ then return none
    let some x := e.name | return none
    return some { type := ← typeAt d .value args, source := .field p x }
  | .case =>
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    -- One with fields is built by a call.
    if !(← .fact (.members d)).isEmpty then return none
    if e.name.isNone then return none
    if !(← tagged p) then
      let .value (.int _) ← .item (.const d) | .stop (.item (.const d))
    return some { type := .enum_ (.script p) args, source := .case }
  | .signal =>
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    let ts ← params d e.params 0
    let open_ := e.annotations.contains (← .fact (.name "reflect"))
    return some { type := .signal (← names e.params) ts
                  trace := { origin := { signal := if open_ then .host else .hidden } } }
  | _ => return none
where
  /-- No case of the enum `p` has a number written, so no two have the same (§2.1.4). -/
  tagged (p : DeclId) : Judge St Bool := do
    for d in ← .fact (.members p) do
      if (← decl? d).any (·.init) then return false
    return true
  params (d : DeclId) : List Front.ParamDecl → Nat → Judge St (List View)
    | [], _ => pure []
    | _ :: ps, i => do return (← typeAt d (.param i) args) :: (← params d ps (i + 1))
  names (ps : List Front.ParamDecl) : Judge St (Option (List NameId)) := return ps.mapM (·.name)

/-- The value that `t` stands for; none for a type or what can only be called. `on` is the node
before the dot. -/
def valueOf (c : Cx) (n : UInt32) (t : Thing) (on : Option UInt32) : Judge St (Option Found) := do
  let host (x : Types.Origin) : Trace := { origin := x }
  match t with
  -- What is known of its value beside the type, `Cx.see` says: that can be unknown by itself.
  | .local x => return some { type := ← look (.declared x), source := .local_ x }
  | .decl d args => ofDecl c n d args
  | .host (.cls (.engine _)) _ (.signal t) =>
    return some { type := t, trace := host { signal := .host } }
  | .host (.cls (.engine k)) x (.prop t ..) =>
    let type ← Engine.property k x t (← Engine.receiver c on)
    return some { type, source := .property }
  | .host (.builtin b) x (.prop t ..) =>
    return some { type := t, source := .of (Builtin.Host.member b (← .fact (.text x)) t.ty) }
  -- A value of the engine's type, as `Vector2.ZERO`. An `int` of one is known below.
  | .host (.builtin b) x (.const t none) =>
    return some { type := t, source := .free (Builtin.Host.constant b (← .fact (.text x)) t.ty) }
  | .host _ _ (.const t v) | .global _ (.const t v) =>
    match h : t, v with
    | .builtin .int, some v => return some { type := t, source := .free (by subst h; exact .int v) }
    | .enum_ (.engine o x) [], some v => return some { type := t, source := .free (by subst h; exact .openEnum (.int v)) }
    | _, _ => Check.unwritten "constants" (c.at_ n)
  | .host _ _ (.method _) | .host _ _ (.enum_ _) | .host _ _ (.cls _) => return none
  -- Of a script in another language (§7.3.1).
  | .host _ _ _ => Check.unwritten "engine" (c.at_ n)
  -- Of a scene that cannot be read nobody knows more than that its root is a node.
  | .autoload _ k => return some { type := .cls (k.getD (.engine Front.Word.Node)) [] }
  | .singleton (.engine k) => return some { type := .cls (.engine k) [] }
  | .language x => match Builtin.constant x with
    | some f => return some { type := .builtin .float, source := .free f }
    | none => return none
  | .part .. => Check.unwritten "tasks" (c.at_ n)
  | .key _ => Check.unwritten "calls" (c.at_ n)
  | .type _ | .new _ | .singleton _ | .global .. | .value => return none

/-! ## A function as a value (§3.3 point 3) -/

/-- The function `d` of a script, at the arguments `args` for the scopes around it. -/
def function (c : Cx) (n : UInt32) (d : DeclId) (e : Front.Decl) (args : List View) : Judge St Found := do
  if e.async then Check.unwritten "tasks" (c.at_ n)
  if !args.isEmpty || !e.typeParams.isEmpty then Check.unwritten "calls" (c.at_ n)
  let (params, least, rest) ← takes d args e.params 0
  let result ← typeAt d .result args
  let some p := e.parent | .stop (.syntax n)
  let some o ← decl? p | .stop (.syntax n)
  let (req, opt) := (params.take least, params.drop least)
  let type := View.mkFunc false req opt rest result
  if e.static then
    -- Who calls the value does not know the class, which has to be initialized first (§5.2.1).
    if !(o.kind matches .struct_) then if !(← around c.site.decl).contains p then Check.unwritten "classes" (c.at_ n)
    return { type }
  match o.kind with
  | .struct_ => Check.unwritten "functions" (c.at_ n)
  | _ => return { type }

/-! ## The name of an enum

It is a type, and as a value a read-only dictionary of its cases, by their names in the order of
the source (§2.1.4 point 1); an enum of the engine too. -/

/-- The enum is one without fields: its type, and the names of its cases. -/
def casesOf (t : Front.Named) : Judge St (Option (View × List NameId)) := do
  match t with
  | .decl d [] =>
    match ← decl? d with
    | some { kind := .enum_, payload := false, .. } =>
      let mut names := []
      for m in ← .fact (.members d) do
        if let some { kind := .case, name := some x, .. } ← decl? m then names := names ++ [x]
      return some (.enum_ (.script d) [], names)
    | _ => return none
  | .type (.enum_ (.engine o x) []) =>
    return (← .fact (.hostEnum o x)).map fun e => (.enum_ (.engine o x) [], e.cases.map (·.1))
  | _ => return none

/-- `x` behind the enum is a method of the dictionary, and no case. -/
def ofTable (t : Front.Named) (names : List NameId) (x : NameId) : Judge St Bool := do
  if names.contains x || Builtin.hasStatic t x then return false
  if Builtin.hasMethod (.dict (.builtin .string) .variant) x then return true
  return (← .fact (.hostMember (.builtin .bareDict) x)).isSome

/-- The dictionary, where the links behind the name take it for a value. -/
def table (t : Thing) (next : List Link) : Judge St (Option Found) := do
  let .type t := t | return none
  let some (type, names) ← casesOf t | return none
  let isValue ← match next with
    | [] | .subscript .. :: _ => pure true
    | .member _ (some x) :: _ => ofTable t names x.name
    | _ => pure false
  if !isValue then return none
  return some { type := .dict (.builtin .string) type }

/-- What `t` is as a value though it has none of its own: a function, or an enum. In front of
arguments it is what the call goes to. -/
def asValue (c : Cx) (n : UInt32) (t : Thing) (next : List Link) : Judge St (Option Found) := do
  match next with
  | .call .. :: _ | .typeArgs .. :: _ => return none
  | _ => match t with
    | .decl d args => match ← decl? d with
      | some e => if e.kind == .func then some <$> function c n d e args else return none
      | none => return none
    | .host (.cls (.engine _)) _ (.method f) =>
      if f.static then Check.unwritten "functions" (c.at_ n)
      let (req, opt) := f.params.partition (·.default.isNone)
      let type := View.mkFunc false (req.map (·.type)) (opt.map (·.type)) f.rest f.result
      return some { type }
    | .host _ _ (.method _) | .global _ (.utility _) | .language _ => Check.unwritten "functions" (c.at_ n)
    | .new _ => Check.unwritten "classes" (c.at_ n)
    | .type (.decl d []) =>
      -- The class of a file is its script (§2.3 point 5).
      if next.isEmpty && (← decl? d).any (fun e => e.kind == .cls && e.parent.isNone) then
        let script : View := .cls (.engine Front.Word.Script) []
        return some { type := script }
      else table t next
    | t => table t next

/-! ## The steps -/

/-- What `t` is where a value is wanted and it is none. -/
def noValue (c : Cx) (n : UInt32) (t : Thing) : Judge St Empty := do
  match t with
  | .decl .. => .refuse .noValue (c.at_ n)
  | .type (.decl d []) => match ← decl? d with
    -- A class in a file is a script too (§2.3 point 5).
    | some { kind := .cls, .. } => Check.unwritten "classes" (c.at_ n)
    | _ => .refuse .noValue (c.at_ n)
  | .type (.decl d (_ :: _)) => match ← decl? d with
    -- In a class with type parameters.
    | some { kind := .enum_, payload := false, .. } => Check.unwritten "calls" (c.at_ n)
    | _ => .refuse .noValue (c.at_ n)
  | .type _ => .refuse .noValue (c.at_ n)
  | _ => Check.unwritten "functions" (c.at_ n)

/-- A name or link must denote a value at the end of the chain. -/
def step (c : Cx) (n : UInt32) (on : Option UInt32) (next : List Link) : Step :=
  Step.maybe n do
    let t ← look (.thing n)
    match ← valueOf c n t on with
    | some f => return some (f.type, f.trace)
    | none => match ← asValue c n t next with
      | some f => return some (f.type, f.trace)
      | none => if next.isEmpty then nomatch ← noValue c n t else return none

/-- What the name `x` alone stands for (§2.3). `called`: arguments stand behind it. -/
def name (c : Cx) (n : UInt32) (x : NameId) (called : Bool := false) : Step :=
  Step.means n do
    if let some j := c.unlessType then j
    if called then if let some t ← calledByName x then return t
    match (← look (.named x)).head? with
    | some y => match ← look (.alias y) with
      | some t => return .type t
      | none => return .local y
    | none => bareIn c.here n x

/-- What the member `x` of `base` stands for. `thing`: `base` is a name or a member itself, and
can stand for a type. Else it is a value, and the state says so. -/
def member (c : Cx) (n base : UInt32) (thing : Bool) (x : NameId) : Step :=
  (if thing then Step.stay else Step.means base (pure .value)).seq <| Step.means n do
    if thing then
      match ← look (.thing base) with
      | .type t =>
        let isTable ← (do
          match ← casesOf t with
          | some (_, names) => ofTable t names x
          | none => return false)
        if !isTable then return ← static c.site n t x
      | .global _ (.enum_ _) => Check.unwritten "names" (c.at_ n)
      | _ => pure ()
    let on ← look (.type base)
    let m ← Check.member c.site n on x
    if let (.signal _ ps, .host ..) := (on, m) then
      if !(ofSource.contains (← .fact (.text x))) then
        if (← look (.trace base)).origin.signal != .host then .refuse (.mismatch on.ty (.builtin .bareSignal)) ⟨c.site.piece, .name n⟩
        handedOver (ps.map TyN.ty)
    -- `call_deferred` drops the result.
    if let (.func _ req opt rest _, .host ..) := (on, m) then
      handedOver (if (← .fact (.text x)) = "call_deferred" then (req ++ opt ++ rest.toList).map TyN.ty else [on.ty])
    return m
where
  /-- What a signal tells of itself, for which nobody looks into the engine's table (§3.4.1). -/
  ofSource : List String := ["get_name", "get_object", "get_object_id", "is_null"]
  /-- The function or the signal goes to the engine, which can hold it only if it can hold what goes
  through it. -/
  handedOver (ts : List Ty) : Judge St Unit :=
    .each <| ts.map fun t =>
      .demand (Front.mayHave c.Δ .native t) (Front.mayHave_no · ·) (.lacks t .native) ⟨c.site.piece, .name n⟩

/-- `self` as a value. -/
def self (c : Cx) (n : UInt32) : Step :=
  .typed n (if c.site.self then pure c.view else .refuse .noSelf (c.at_ n))

/-- `$Path` and `%Unique`. -/
def path (c : Cx) (n : UInt32) (path : Option String) : Step :=
  (Step.typed n (Engine.written c n path)).seq
    (Step.trace n (pure { node := path }))

end Read

end Check
