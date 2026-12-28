module

public import Front.Check.Backing
public import Front.Check.Lookup
public import Front.Check.Engine
public import Front.Check.Infer

public section

/-
Reading what has a name: a local, a member, a static variable, an object with a global name.

`Step.means` finds what a name or a link stands for (`Thing`), and `Read.step` behind it reads
the value, if it is one. A type or a function is none here, and whoever wants to call it or look
into it asks for the thing.
-/

namespace Check

section
open Types Out

/-- If the name stands for a value, record its type and trace together. A name
that stands only for a type or a callable keeps its `Thing`. The type also stays as `Key.read`:
whoever goes through the tree again needs what was read, and not only what its place made of it. -/
def Step.maybe (n : UInt32) (j : Judge St (Option (View × Trace))) : Step :=
  put j (fun x s => match x with
    | .ok none => s
    | .ok (some (t, trace)) => s.put n { s.slot n with got := .val t, read := .ok t, trace := .ok trace }
    | .error r => s.put n { s.slot n with got := .no r, read := .error r, trace := .error r })

/-- What the read of the name `n` finds, which is its value so far. -/
def Step.finds (n : UInt32) (j : Judge St (Option Read.Found)) : Step :=
  (put j fun x s => s.put n { s.slot n with found := x }).seq <|
    Step.maybe n do return (← look (.found n)).map fun f => (f.type, f.trace)
end

namespace Read
open Types CoreK Out Syntax
open Front (HostMember ConstVal)

/-! ## What stands under a name -/

/-- The type of a part of `d` at the arguments `args` for the scopes around it. -/
def typeAt (d : DeclId) (p : Front.Part) (args : List View) : Judge St View := do
  match ← .item (.type d p) with
  | none => .stop (.item (.type d p))
  | some t => if args.isEmpty then return t else return t.subst ((← paramsAt d).zip args)

/-- Field types of a struct or a payload case in declaration order. -/
def fields (d : DeclId) (args : List View := []) : Judge St (List (NameId × View)) := do
  let names ← Judge.walk fun v => .ok (v.membersOf d .field)
  names.mapM fun (x, f) => do return (x, ← typeAt f .value args)

/-- What the parameters of the function `d` take, at the arguments `args` for the scopes around
it: those that have to be given, how many, and the tail. -/
def takes (d : DeclId) (args : List View) : List Front.ParamDecl → Nat → Judge St (List View × Nat × Option View)
  | [], _ => pure ([], 0, none)
  | p :: ps, i => do
    let t ← typeAt d (.param i) args
    if p.rest then return ([], 0, some (match t with | .array t => t | _ => .variant))
    let (ts, least, rest) ← takes d args ps (i + 1)
    return (t :: ts, if p.optional then 0 else least + 1, rest)

/-- The node `on` before a dot is a generic class without its type arguments. Only for `new` something finds them yet (§3.5.4). -/
def omits (on : Option UInt32) : Judge St Bool := do
  let some m := on | return false
  match ← look (.thing m) with
  | .type (.decl d _) => return (← decl? d).any fun e => !e.typeParams.isEmpty
  | _ => return false

/-- The value of a script member. -/
def ofDecl (c : Cx) (n : UInt32) (d : DeclId) (args : List View) (on : Option UInt32) (reads : Bool) : Judge St (Option Found) := do
  let some e ← decl? d | return none
  let some p := e.parent | return none
  let some o ← decl? p | return none
  match e.kind with
  | .var | .const =>
    let t ← typeAt d .value args
    let trace : Trace := { const := e.kind == .const }
    if e.kind == .const then if !(e.typed || e.init) then return none
    if (o.kind == .iface && !args.isEmpty) || (← omits on) then Check.unwritten "calls" (c.at_ n)
    if e.kind == .const then
      let .value v ← .item (.const d) | .stop (.item (.const d))
      return some { type := t, source := .constant v, trace }
    let direct ← usesBacking c p d e on
    let ownerArgs := args.map TyN.ty
    let field : Front.Check.Program.ScriptField :=
      if direct then { owner := p, decl := d, ownerArgs } else .outside p d e.getter e.setter ownerArgs
    let ref : FieldRef := if e.static then .static field else .of (objectSlot field (o.kind == .iface))
    return some { type := t, source := .variable_ ref, trace, backingRead := if reads && direct then some d else none }
  | .field =>
    if o.kind != .struct_ then return none
    let some x := e.name | return none
    return some { type := ← typeAt d .value args, source := .field p x }
  | .case =>
    -- One with fields is built by a call.
    if !(← .fact (.members d)).isEmpty then return none
    if e.name.isNone then return none
    if !o.payload then
      if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
      let .value (.int k) ← .item (.const d) | .stop (.item (.const d))
      return some { type := .enum_ (.script p) args, source := .constant (.enum_ (.script p) k) }
    let args ← if ← omits on then do
      let own := o.typeParams.length
      let outer := args.take (args.length - own)
      let opened := outer ++ (List.range own).map fun i => (Infer.opened n i).unnamed
      let goal ← look (.goal n)
      let place := match goal with
        | some t => if Infer.settled t.ty then Infer.outward n (.enum_ (.script p) (opened.map TyN.ty)) t.ty else []
        | none => []
      let ts ← Infer.decided c.where_ n p o.typeParams (outer.map TyN.ty) [] place
      pure (outer ++ ts.map Ty.unnamed)
    else pure args
    return some { type := .enum_ (.script p) args, source := .case }
  | .signal =>
    if o.kind != .cls && !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    let ts ← params d e.params 0
    let open_ := e.annotations.contains (← .fact (.name "reflect"))
    return some { type := .signal (← names e.params) ts
                  trace := { origin := { signal := if open_ then .host else .hidden } } }
  | _ => return none
where
  params (d : DeclId) : List Front.ParamDecl → Nat → Judge St (List View)
    | [], _ => pure []
    | _ :: ps, i => do return (← typeAt d (.param i) args) :: (← params d ps (i + 1))
  names (ps : List Front.ParamDecl) : Judge St (Option (List NameId)) := return ps.mapM (·.name)

/-- The value that `t` stands for; none for a type or what can only be called. `on` is the node
before the dot. -/
def valueOf (c : Cx) (n : UInt32) (t : Thing) (on : Option UInt32) (reads : Bool := true) : Judge St (Option Found) := do
  let host (x : Types.Origin) : Trace := { origin := x }
  match t with
  -- What is known of its value beside the type, `Cx.see` says: that can be unknown by itself.
  | .local x => return some { type := ← look (.declared x), source := .local_ x }
  | .decl d args => ofDecl c n d args on reads
  | .host (.cls (.engine _)) _ (.signal t) =>
    return some { type := t, trace := host { signal := .host } }
  | .host (.cls (.engine k)) x (.prop t w get set i) =>
    let p := Engine.propertyInfo k x t w get set i
    return some (← Engine.property p t (← Engine.receiver c on))
  | .host (.builtin b) x (.prop t ..) =>
    let (read, write) := Builtin.Host.component b (← .fact (.text x)) t.ty
    return some { type := t, source := .component read write }
  | .host _ _ (.const t (some (.int v))) | .global _ (.const t (some v)) =>
    match h : t with
    | .builtin .int => return some { type := t, source := .free (by subst h; exact .int v) }
    | .enum_ (.engine o x) [] => return some { type := t, source := .free (by subst h; exact .openEnum (.int v)) }
    | _ => Check.unwritten "constants" (c.at_ n)
  | .host (.builtin b) x (.const t v) =>
    return some { type := t, source := .free (Builtin.Host.constant b (← .fact (.text x)) t.ty) v }
  | .host _ _ (.const ..) | .global _ (.const ..) => Check.unwritten "constants" (c.at_ n)
  | .host _ _ (.method _) | .host _ _ (.enum_ _) | .host _ _ (.cls _) => return none
  -- Of a script in another language (§7.3.1).
  | .host _ _ _ => Check.unwritten "engine" (c.at_ n)
  -- Of a scene that cannot be read nobody knows more than that its root is a node.
  | .autoload _ k => return some { type := .cls (k.getD (.engine Front.Word.Node)) [] }
  | .singleton (.engine k) => return some { type := .cls (.engine k) [] }
  | .language x => match Builtin.constant x with
    | some f => return some { type := .builtin .float, source := .free f }
    | none => return none
  | .part _ t => return some { type := t }
  | .key _ => Check.unwritten "calls" (c.at_ n)
  | .type _ | .new _ | .singleton _ | .global .. | .value => return none

/-! ## A function as a value (§3.3 point 3) -/

def scriptFunction (d : DeclId) (e : Front.Decl) (args : List View) : Judge St (Front.SigView × Front.FuncUse) := do
  let (ps, least, rest) ← takes d args e.params 0
  let s : Front.SigView := { async := e.async, req := ps.take least, opt := ps.drop least, rest, ret := ← typeAt d .result args }
  return (s, ⟨d, args.map TyN.ty, s.sig⟩)

/-- `args` for the scopes around the generic function `d` and those that its place tells, where a function is wanted. What is done
with the value tells nothing (§2.7.2 point 4). -/
def placed (c : Cx) (n : UInt32) (d : DeclId) (e : Front.Decl) (args : List View) : Judge St (List View) := do
  let (s, _) ← scriptFunction d e (args ++ (List.range e.typeParams.length).map fun i => (Infer.opened n i).unnamed)
  let goal := (← look (.goal n)).map (·.ty.peel.2)
  let told := match goal with
    | some (.func _ req opt tail r) => Infer.ofFunction n s.sig (req ++ opt) tail r
    | _ => []
  let waits := goal.any fun f => (f matches .func ..) && !Infer.settled f
  return args ++ (← Infer.decided c.where_ n d e.typeParams (args.map TyN.ty) [] told waits).map Ty.unnamed

def function (c : Cx) (n : UInt32) (d : DeclId) (e : Front.Decl) (args : List View) : Judge St Found := do
  let some p := e.parent | .stop (.syntax n)
  let some o ← decl? p | .stop (.syntax n)
  let args ← if args.length == (← paramsAt d).length then pure args else placed c n d e args
  if !(o.kind matches .cls | .iface) && !args.isEmpty then Check.unwritten "calls" (c.at_ n)
  let (s, fn) ← scriptFunction d e args
  if e.static then
    -- A later call through the value cannot initialize the declaring class (§5.2.1).
    if !(o.kind matches .struct_) then if !(← around c.site.decl).contains p then Check.unwritten "classes" (c.at_ n)
  else if o.kind == .struct_ then Check.unwritten "functions" (c.at_ n)
  return { type := s.view, source := .function fn, trace := { bound := e.async && !e.static } }

private def rowName {Γ : List Ty} {t : Ty} : Form Γ t → Option Lean.Name
  | .row r _ => some r.name
  | _ => none

def ofEngine {t : View} (k x : NameId) (f : Front.HostFunc) : Option (Source t) := do
  guard f.rest.isNone
  let e ← Builtin.Host.ofClass k x f
  let least := (f.params.filter (·.default.isNone)).length
  let calls ← (List.range' least (f.params.length + 1 - least)).mapM fun n => do
    let call ← e.form [] n
    guard (rowName call == some (Builtin.Host.call k x))
    return ({ wants := _, gives := _, form := call } : Choice.Candidate)
  return .method k x calls

/-! ## The name of an enum

It is a type, and as a value a read-only dictionary of its cases, by their names in the order of
the source (§2.1.4 point 1); an enum of the engine too. -/

/-- A plain enum, including aliases, in the order of its declaration. -/
def numbers {σ : Type} (d : DeclId) : Judge σ (List (String × Int64)) := do
  let mut entries := []
  for k in ← .fact (.members d) do
    if let some { kind := .case, name := some x, .. } ← decl? k then
      let .value (.int i) ← .item (.const k) | .stop (.item (.const k))
      entries := (← .fact (.text x), i) :: entries
  return entries.reverse

def enumTable (d : DeclId) (entries : List (String × Int64)) : ConstVal :=
  .dict (some (.builtin .string, .enum_ (.script d) []))
    (entries.map fun (name, i) => (.string name, .enum_ (.script d) i))

/-- The enum is one without fields: its type, and the names of its cases. -/
def casesOf (t : Front.Named) : Judge St (Option (View × List NameId)) := do
  match t with
  | .decl d [] | .type (.enum_ (.script d) []) =>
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

/-- A member selected from the enum as a table, rather than as a type. -/
def tableMember (t : Front.Named) (x : NameId) : Judge St Bool := do
  let some (_, names) ← casesOf t | return false
  ofTable t names x

/-- The dictionary, where the links behind the name take it for a value. -/
def table (t : Thing) (next : List Link) : Judge St (Option Found) := do
  let .type t := t | return none
  let some (type, names) ← casesOf t | return none
  let isValue ← match next with
    | [] | .subscript .. :: _ => pure true
    | .member _ (some x) :: _ => ofTable t names x.name
    | _ => pure false
  if !isValue then return none
  if let .enum_ (.script d) [] := type then
    let e : View := .enum_ (.script d) []
    let t : View := .dict (.builtin .string) e
    let known := enumTable d (← numbers d)
    -- The prelude has no script class. Its tables live with the library instead.
    let source : Source t := if d.file == 0 then .free (.row (Library.enum_table e.ty) .nil) (some known)
      else .constant known
    return some { type := t, source, trace := { const := true } }
  return some { type := .dict (.builtin .string) type, trace := { const := true } }

/-- What `t` is as a value though it has none of its own: a function, or an enum. In front of
arguments it is what the call goes to. `on` is the node before the dot. -/
def asValue (c : Cx) (n : UInt32) (t : Thing) (on : Option UInt32) (next : List Link) : Judge St (Option Found) := do
  match next with
  | .call .. :: _ | .typeArgs .. :: _ => return none
  | _ => match t with
    | .decl d args => match ← decl? d with
      | some e =>
        -- Brackets behind a generic function have its type arguments, and are no subscript of a value.
        if e.kind != .func || (next matches .subscript .. :: _) && !e.typeParams.isEmpty && args.length != (← paramsAt d).length then
          return none
        if ← omits on then Check.unwritten "calls" (c.at_ n)
        some <$> function c n d e args
      | none => return none
    | .host (.cls (.engine k)) x (.method f) =>
      if f.static then Check.unwritten "functions" (c.at_ n)
      let (req, opt) := f.params.partition (·.default.isNone)
      let type := View.mkFunc false (req.map (·.type)) (opt.map (·.type)) f.rest f.result
      return some { type, source := (ofEngine k x f).getD .runtime }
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
  | .decl d _ =>
    if (← decl? d).any (·.kind == .case) then
      let fields ← (← .fact (.members d)).filterMapM fun f => return (← decl? f).bind (·.name)
      .refuse (.missingFields fields) (c.at_ n)
    .refuse .noValue (c.at_ n)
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
  Step.finds n do
    let t ← look (.thing n)
    match ← valueOf c n t on with
    | some f => return some f
    | none => match ← asValue c n t on next with
      | some f => return some (if f.source matches .runtime then { f with source := .itself } else f)
      | none => if next.isEmpty then nomatch ← noValue c n t else return none

/-- What the name `x` alone stands for (§2.3). `called`: arguments stand behind it. -/
def meaning (c : Cx) (n : UInt32) (x : NameId) (called : Bool := false) : Judge St Thing := do
  if let some j := c.unlessType then j
  if called then if let some t ← calledByName x then return t
  match (← look (.named x)).head? with
  | some y => match ← look (.alias y) with
    | some t => return .type t
    | none => return .local y
  | none => bare c.here n x

def name (c : Cx) (n : UInt32) (x : NameId) (called : Bool := false) : Step :=
  Step.means n (meaning c n x called)

/-- These queries are about the signal itself, including one that the host cannot see (§3.4.1). -/
def ofSource : List String := ["get_name", "get_object", "get_object_id", "is_null"]

/-- What the member `x` of `base` stands for. `thing`: `base` is a name or a member itself, and
can stand for a type. Else it is a value, and the state says so. -/
def member (c : Cx) (n base : UInt32) (thing : Bool) (x : NameId) : Step :=
  (if thing then Step.stay else Step.means base (pure .value)).seq <| Step.means n do
    if thing then
      match ← look (.thing base) with
      | .type t =>
        if !(← tableMember t x) then
          let m ← static c.site n t x
          -- `Cache.Entry` leaves out those of `Cache`.
          if m matches .type (.decl _ (_ :: _)) then
            if ← omits base then Check.unwritten "names" (c.at_ n)
          return m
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
  /-- The function or the signal goes to the engine, which can hold it only if it can hold what goes
  through it. -/
  handedOver (ts : List Ty) : Judge St Unit :=
    .each <| ts.map fun t =>
      .demand (Front.mayHave c.Δ .native t) (.lacks t .native) ⟨c.site.piece, .name n⟩

/-- `self` as a value. -/
def self (c : Cx) (n : UInt32) : Step :=
  .finds n (if c.site.self then pure (some { type := c.view, source := .self }) else .refuse .noSelf (c.at_ n))

/-- `$Path` and `%Unique`. -/
def path (c : Cx) (n : UInt32) (path : Option String) : Step :=
  (Step.typed n (Engine.written c n path)).seq
    (Step.trace n (pure { node := path }))

end Read

end Check
