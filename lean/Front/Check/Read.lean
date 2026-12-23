import Front.Check.Cx
import Front.Check.Rows
import Front.Check.Inline
import Front.Check.Lookup
import Front.Check.Engine

/-
Reading what has a name: a local, a member, a static variable, an object with a global name.

`Step.means` finds what a name or a link stands for (`Thing`), and `Read.step` behind it reads
the value, if it is one. A type or a function is none here, and whoever wants to call it or look
into it asks for the thing.

A class with type parameters comes with the third commit of `calls`, and a constant that is
computed with `constants`; both say so.
-/

namespace Check

section
open Types Out

/-- Another value with another trace leaves the rest of a slot as it is. -/
theorem _root_.Check.Slot.Le.value {x y : Slot} (k : Slot.Le x y) {a b : Got} {p : Made a} {q : Made b} {i j : Known Trace}
    (h : Got.Le a b) (g : ∀ t, i = .ok t → j = .ok t) :
    Slot.Le { x with got := a, made := p, trace := i } { y with got := b, made := q, trace := j } :=
  ⟨h, k.worth, g, k.path, k.goal, k.thing, k.callee⟩

/-- With less known of one node, a state knows less. -/
theorem _root_.Check.St.Le.less {s t : St} (l : St.Le s t) (n : UInt32) {x : Slot} (h : Slot.Le x (t.slot n)) :
    St.Le (s.put n x) t :=
  (l.put n h).trans' {
    at_ := fun k a e => by
      cases k with
      | type m | got m | worth m | trace m | path m | goal m | thing m | callee m =>
        simp only [St.at_, St.slot_put] at e ⊢
        split at e
        · rename_i c; subst c; exact e
        · exact e
      | _ => exact e
    reports := .refl _ }

/-- What `Step.maybe` leaves of `n`, once a judge has answered for it. -/
@[inline] def Step.found (n : UInt32) (s : St) {α : View → Type} (x : Known (Option ((t : View) × Trace × α t)) × List Diag)
    (code : (t : View) → α t → W (Option (Val t.ty))) : St :=
  match x with
  | (.ok none, ds) => s.say ds
  | (.ok (some ⟨t, trace, a⟩), ds) =>
    let (made, s) := s.emit (code t a)
    (s.put n { s.slot n with got := .val t, made, trace := .ok trace }).say ds
  | (.error r, ds) => (s.put n { s.slot n with got := .no r, made := (), trace := .error r }).say ds

theorem Step.found_le {s t : St} (l : St.Le s t) (n : UInt32) {α : View → Type}
    {x y : Known (Option ((t : View) × Trace × α t)) × List Diag} (c d : (t : View) → α t → W (Option (Val t.ty)))
    (h : ∀ a, x.1 = .ok a → y.1 = .ok a) (q : fewer x.2 y.2) : St.Le (found n s x c) (found n t y d) := by
  obtain ⟨x, ds⟩ := x
  obtain ⟨y, es⟩ := y
  have k := l.slot n
  cases x with
  | error r =>
    cases y with
    | error r' => exact (l.put n (k.value .none (by simp))).say q
    | ok b => cases b with
      | none => exact (l.less n (k.value (b := (t.slot n).got) (q := (t.slot n).made) (j := (t.slot n).trace) .none (by simp))).say q
      | some b => exact ((l.put n (k.value .none (by simp))).withCode s.code _).say q
  | ok a =>
    obtain rfl := by simpa using h a rfl
    cases a with
    | none => exact l.say q
    | some a => exact ((l.put n (k.value (.refl _) fun _ h => h)).withCode _ _).say q

/-- `n` may be a value, made of the operands `ns`, with a trace. If it is none, nothing is said
of it: what it stands for is under another key. `k` has to look at the operands that it needs,
so that one that is not known leaves `n` unknown. -/
@[inline] def Step.maybe (n : UInt32) (ns : List UInt32) {α : View → Type} (k : Judge St (Option ((t : View) × Trace × α t)))
    (code : (t : View) → α t → List (Option Any) → Array (Option Any) → W (Option (Val t.ty))) : Step where
  run v s :=
    let xs := s.anys ns
    let vals := s.flow.vals
    found n s (k.run v s) fun t a => code t a xs vals
  keeps m l := found_le l n _ _ (fun _ e => k.known m l e) (k.quiet m l)

end

namespace Read
open Types CoreK Out Syntax
open Front (HostMember ConstVal)

/-- How a value that has a name is read. `on` in these is the object or value before the dot,
or `self`. -/
inductive Load : View → Type where
  | local_ {t : View} (x : LocalId) : Load t
  /-- The slot of the variable `x` of the class `c`, which `C` is. -/
  | member {t : View} (x c : DeclId) (C : Ty) : Load t
  /-- What its `get` gives, for the class that the object has. -/
  | getter {t : View} (x c : DeclId) (C : Ty) : Load t
  /-- `ensure`: the class has to be initialized first. -/
  | static {t : View} (x : DeclId) (ensure : Option Ty) : Load t
  /-- What the `get` of a static property gives, the function `f` entered by `way`. -/
  | staticGet {t : View} (f : DeclId) (way : Rows.Way) (ensure : Option Ty) : Load t
  /-- The cases of the plain enum `x`, for which no class has to be initialized (§5.2.1). -/
  | table {t : View} (x : DeclId) : Load t
  | field {t : View} (S : Ty) (x : NameId) : Load t
  | case {t : View} (tag : NameId) : Load t
  | signal {t : View} (s : DeclId) (C : Ty) : Load t
  /-- The function `d` itself, which `way` reaches: with an `R`, a method of it. -/
  | function {t : View} (d : DeclId) (s : Rows.Sig) : Load t
  | method {t : View} (d c : DeclId) (C : Ty) (s : Rows.Sig) : Load t
  | autoload {t : View} (name : NameId) : Load t
  /-- The constant `x`, and what is known of its value. Without `code` it stands in the storage of
  its class, which with `ensure` has to be initialized first. -/
  | constant {t : View} (v : ConstVal) (code : Option (Form [] t.ty)) (x : DeclId) (ensure : Option Ty) : Load t
  /-- What the language or the engine has, with nothing before the dot, or with an `R`. -/
  | free {t : View} (f : Form [] t.ty) : Load t
  | of {t : View} {R : Ty} (f : Form [R] t.ty) : Load t

/-- A value, how it is read, and what else is known of it. -/
structure Found where
  type  : View
  load  : Load type
  trace : Trace := {}

/-! ## What stands under a name -/

/-- The code is that of an accessor of the property `x`, or of a method that is one by name in
the class `c` or below. There, `x` alone and `self.x` are the slot itself (§2.2.4). -/
def isAccessor (p : Site) (x c : DeclId) (e : Front.Decl) : Judge St Bool := do
  match p.piece with
  | .body ⟨d, .getter⟩ | .body ⟨d, .setter⟩ => if d = x then return true
  | _ => pure ()
  let some me ← decl? p.decl | return false
  let named (a : Option Front.Accessor) : Bool := match a with | some (.named m) => me.name == some m | _ => false
  if !(named e.getter || named e.setter) then return false
  match ← classAt p with
  | some k => climb (fun x => pure (x == c)) (← walkBound) k
  | none => return false

/-- Behind the class itself, in whose accessor the code stands, a static property is the storage too:
`C.x` as `x` alone (§2.2.4). -/
def isOwn (t : Thing) (on : Option UInt32) (own : Bool) : Judge St Bool := do
  if own then return true
  let (.decl d args, some on) := (t, on) | return false
  let some e ← decl? d | return false
  if !e.static then return false
  let .type (.decl k ks) ← look (.thing on) | return false
  return e.parent == some k && ks == args.map TyN.ty

/-- How the static property `d` of the class `c` is read, or with `set` written: the function and the
way into it. `none`: there is no accessor. -/
def staticAccessor (d c : DeclId) (args : List View) (e : Front.Decl) (set : Bool) : Judge St (Option (DeclId × Rows.Way)) := do
  match if set then e.setter else e.getter with
  | none => return none
  | some .inline => return some (d, .accessor (if set then `setter else `getter))
  | some (.named m) =>
    let some (.script f ..) ← inherited m (← walkBound) (.script c) args | .stop (.item (.type d .value))
    return some (f, .entry)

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

/-- The value of the member `d` of a script. `own`: the name stands alone, or behind `self`. -/
def ofDecl (c : Cx) (n : UInt32) (d : DeclId) (args : List View) (own : Bool) : Judge St (Option Found) := do
  let some e ← decl? d | return none
  let some p := e.parent | return none
  let some o ← decl? p | return none
  let C : Ty := if o.kind == .iface then .iface p (args.map TyN.ty) else .cls (.script p) (args.map TyN.ty)
  match e.kind with
  | .var | .const =>
    let t ← typeAt d .value args
    let trace : Trace := { const := e.kind == .const }
    if e.kind == .const then if !(e.typed || e.init) then return none
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    let ensure := if ← c.runsIn p then none else some C
    if e.kind == .const then
      let .value v ← .item (.const d) | .stop (.item (.const d))
      return some { type := t, load := .constant v (← Inline.form v t) d ensure, trace }
    let direct ← if e.getter.isSome && own then isAccessor c.site d p e else pure false
    if e.static then
      if !direct then if let some (f, way) ← staticAccessor d p args e false then return some { type := t, load := .staticGet f way ensure, trace }
      return some { type := t, load := .static d ensure, trace }
    if o.kind == .iface || e.getter.isSome && !direct then return some { type := t, load := .getter d p C, trace }
    return some { type := t, load := .member d p C, trace }
  | .field =>
    if o.kind != .struct_ then return none
    let some x := e.name | return none
    return some { type := ← typeAt d .value args, load := .field (.struct_ p (args.map TyN.ty)) x }
  | .case =>
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    -- One with fields is built by a call.
    if !(← .fact (.members d)).isEmpty then return none
    let some x := e.name | return none
    -- Two cases with one number are one value, that of the first (§2.1.4).
    let first ← if ← tagged p then pure x else do
      let .value (.int k) ← .item (.const d) | .stop (.item (.const d))
      pure ((← Inline.caseWith k (← .fact (.members p))).getD x)
    return some { type := .enum_ (.script p) args, load := .case first }
  | .signal =>
    if !args.isEmpty then Check.unwritten "calls" (c.at_ n)
    let ts ← params d e.params 0
    let open_ := e.annotations.contains (← .fact (.name "reflect"))
    return some { type := .signal (← names e.params) ts, load := .signal d C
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
def valueOf (c : Cx) (n : UInt32) (t : Thing) (on : Option UInt32) (own : Bool) : Judge St (Option Found) := do
  let host (x : Types.Origin) : Trace := { origin := x }
  match t with
  -- What is known of its value beside the type, `Cx.see` says: that can be unknown by itself.
  | .local x => return some { type := ← look (.declared x), load := .local_ x }
  | .decl d args => ofDecl c n d args (← isOwn t on own)
  | .host (.cls (.engine k)) x (.signal t) =>
    return some { type := t, load := .of (Builtin.Host.signal k x t.ty), trace := host { signal := .host } }
  | .host (.cls (.engine k)) x (.prop t _ get _ index _) =>
    let p ← Engine.property k x t get index (← Engine.receiver c on)
    return some { type := p.type, load := .of p.form }
  | .host (.builtin b) x (.prop t ..) =>
    return some { type := t, load := .of (Builtin.Host.member b (← .fact (.text x)) t.ty).1 }
  -- A value of the engine's type, as `Vector2.ZERO`. An `int` of one is known below.
  | .host (.builtin b) x (.const t none) =>
    return some { type := t, load := .free (Builtin.Host.constant b (← .fact (.text x)) t.ty) }
  | .host _ _ (.const t v) | .global _ (.const t v) =>
    match h : t, v with
    | .builtin .int, some v => return some { type := t, load := .free (by subst h; exact .int v) }
    | .enum_ (.engine o x) [], some v => return some { type := t, load := .free (by subst h; exact .openEnum (.int v)) }
    | _, _ => Check.unwritten "constants" (c.at_ n)
  | .host _ _ (.method _) | .host _ _ (.enum_ _) | .host _ _ (.cls _) => return none
  -- Of a script in another language (§7.3.1).
  | .host _ _ _ => Check.unwritten "engine" (c.at_ n)
  -- Of a scene that cannot be read nobody knows more than that its root is a node.
  | .autoload x k => return some { type := .cls (k.getD (.engine Front.Word.Node)) [], load := .autoload x }
  | .singleton (.engine k) => return some { type := .cls (.engine k) [], load := .free (Builtin.Host.singleton k) }
  | .language x => match Builtin.constant x with
    | some f => return some { type := .builtin .float, load := .free f }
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
  let s : Rows.Sig := { req := req.map TyN.ty, opt := opt.map TyN.ty, rest := rest.map TyN.ty, result := result.ty }
  let type := View.mkFunc false req opt rest result
  if e.static then
    -- Who calls the value does not know the class, which has to be initialized first (§5.2.1).
    if !(o.kind matches .struct_) then if !(← around c.site.decl).contains p then Check.unwritten "classes" (c.at_ n)
    return { type, load := .function d s }
  match o.kind with
  -- A value keeps what it was taken from (§4.2.3 point 2), so it is made by an entry of its own.
  | .struct_ => Check.unwritten "functions" (c.at_ n)
  | .iface => return { type, load := .method d p (.iface p []) s }
  | _ => return { type, load := .method d p (.cls (.script p) []) s }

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
  let some (of, names) ← casesOf t | return none
  let isValue ← match next with
    | [] | .subscript .. :: _ => pure true
    | .member _ (some x) :: _ => ofTable t names x.name
    | _ => pure false
  if !isValue then return none
  let type : View := .dict (.builtin .string) of
  match t with
  | .decl d _ => return some { type, load := .table d }
  | .type (.enum_ (.engine o x) _) =>
    -- No script declares it, so it is made where it stands.
    let cases := ((← .fact (.hostEnum o x)).map (·.cases)).getD []
    let mut items := []
    for (n, k) in cases do items := items ++ [(← .fact (.text n), k)]
    return (engineTable o x items).map fun form => { type := .dict (.builtin .string) (.enum_ (.engine o x) []), load := .free form }
  | _ => return none
where
  engineTable (o : Option NameId) (x : NameId) (items : List (String × Int64)) :
      Option (Form [] (.dict (.builtin .string) (.enum_ (.engine o x) []))) :=
    let E : Ty := .enum_ (.engine o x) []
    let D : Ty := .dict (.builtin .string) E
    let made : Form [D] D := items.foldr
      (fun (n, k) f => .seq (Builtin.of3 (Library.dict_set · _ E) (.arg 0) (.text n) (.openEnum (.int k))) f)
      (.seq (Builtin.of1 (Library.dict_freeze · _ E) (.arg 0)) (.arg 0))
    some (.keep (.row (Library.dict_new · _ E) .nil) made)

/-- What `t` is as a value though it has none of its own: a function, or an enum. In front of
arguments it is what the call goes to. -/
def asValue (c : Cx) (n : UInt32) (t : Thing) (next : List Link) : Judge St (Option Found) := do
  match next with
  | .call .. :: _ | .typeArgs .. :: _ => return none
  | _ => match t with
    | .decl d args => match ← decl? d with
      | some e => if e.kind == .func then some <$> function c n d e args else return none
      | none => return none
    | .host (.cls (.engine k)) x (.method f) =>
      if f.static then Check.unwritten "functions" (c.at_ n)
      let (req, opt) := f.params.partition (·.default.isNone)
      let type := View.mkFunc false (req.map (·.type)) (opt.map (·.type)) f.rest f.result
      return some { type, load := .of (Builtin.Host.asValue k x type.ty) }
    | .host _ _ (.method _) | .global _ (.utility _) | .language _ => Check.unwritten "functions" (c.at_ n)
    | .new _ => Check.unwritten "classes" (c.at_ n)
    | .type (.decl d []) =>
      -- The class of a file is its script (§2.3 point 5).
      if next.isEmpty && (← decl? d).any (fun e => e.kind == .cls && e.parent.isNone) then
        let script : View := .cls (.engine Front.Word.Script) []
        return some { type := script, load := .free (Builtin.preloaded script.ty (← .fact (.path d.file))) }
      else table t next
    | t => table t next

/-! ## Its code -/

/-- A local that has its value: the flow keeps what it is called now. -/
def ofLocal (vals : Array (Option Any)) (x : LocalId) (t : Ty) : Option (Val t) :=
  (vals.getD x none).bind fun ⟨_, v⟩ => v.checked t

/-- `on` as an `R`, for an operation of the language or the engine. That keeps an object no
longer than it runs, but wants a reference that is counted, and so `self` becomes one. -/
def asIs (c : Cx) (n : UInt32) (R : Ty) (on : Any) : W Any := do
  if on.1 = R then return on
  let on ← match on.1 with
    | .record [0xFFFFFFFF] [C] => Rows.hold c.N C (c.loc n) on
    | _ => pure on
  if on.1 = R then return on
  let row : Row [on.1] R := { name := `view, op := fun _ r => pure (.view r), moves := true }
  return ⟨R, ← row.run c.N (.cons on.2 .nil) (c.loc n)⟩

def Load.run (c : Cx) (n : UInt32) (on : Option Any) (vals : Array (Option Any)) : {t : View} → Load t → W (Option (Val t.ty))
  | t, .local_ x => pure (ofLocal vals x t.ty)
  | t, .member x k C => on.mapM fun on => Rows.read c.N x k C on t.ty (c.loc n)
  | t, .getter x k C => on.mapM fun on => do
    let on ← Rows.place c.N C true (c.loc n) on
    let row := Rows.call x (.slot `get k C) (some on.1) { req := [], result := t.ty } [] c.N
    row.run c.N (.cons on.2 .nil) (c.loc n)
  | t, .static x ensure => do
    if let some C := ensure then let _ ← (Rows.ensure C c.N).run c.N .nil (c.loc n)
    some <$> Rows.readStatic c.N x t.ty (c.loc n)
  | t, .staticGet f way ensure => do
    if let some C := ensure then let _ ← (Rows.ensure C c.N).run c.N .nil (c.loc n)
    some <$> (Rows.call f way none { req := [], result := t.ty } [] c.N).run c.N .nil (c.loc n)
  | t, .constant _ code x ensure => match code with
    | some f => some <$> f.run c.N (c.loc n) .nil
    | none => do
      if let some C := ensure then let _ ← (Rows.ensure C c.N).run c.N .nil (c.loc n)
      some <$> Rows.readStatic c.N x t.ty (c.loc n)
  | t, .table x => some <$> Rows.readStatic c.N x t.ty (c.loc n)
  | t, .field S x => match on.bind fun on => on.2.checked S with
    | some v => some <$> (Rows.field S t.ty x c.N).run c.N (.cons v .nil) (c.loc n)
    | none => pure none
  | t, .case tag => some <$> (Rows.make [] t.ty (c.N.field tag)).run c.N .nil (c.loc n)
  | t, .signal s C => on.mapM fun on => do
    (Rows.signal s C t.ty c.N).run c.N (.cons (← Rows.asReceiver c.N C false (c.loc n) on) .nil) (c.loc n)
  | t, .function d s => some <$> (Rows.function d .entry s t.ty c.N).run c.N .nil (c.loc n) "f"
  | t, .method d p C s => on.mapM fun on => do
    (Rows.method d p C s t.ty c.N).run c.N (.cons (← Rows.asReceiver c.N C false (c.loc n) on) .nil) (c.loc n) "f"
  | t, .autoload x => some <$> (request (r := t.ty) c.N (.num `autoload x.toNat) [] [] { fails := true, tag := "ok" }
      (text := fun _ => s!"autoload.{c.N.field x}")).run c.N .nil (c.loc n)
  | _, .free f => some <$> f.run c.N (c.loc n) .nil
  | _, .of (R := R) f => match on with
    | none => pure none
    | some on => do
      let ⟨_, on⟩ ← asIs c n R on
      match on.checked R with
      | some on => some <$> f.run c.N (c.loc n) (.cons on .nil)
      | none => return none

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

/-- The value of what the name or link `n` stands for, if it is one. `on` is the node before
the dot; without one, a member is that of `self`. `own`: the name stands alone or behind
`self`. `next`: the links behind it. Without one it has to be a value. `later`: it is read behind
this. -/
def step (c : Cx) (n : UInt32) (on : Option UInt32) (own : Bool) (next : List Link)
    (later : Judge St Bool := pure false) : Step :=
  Step.maybe n on.toList (α := fun t => Load t × Bool)
    (do
      let t ← look (.thing n)
      match ← valueOf c n t on own with
      | some f => return some ⟨f.type, f.trace, f.load, ← later⟩
      | none => match ← asValue c n t next with
        | some f => return some ⟨f.type, f.trace, f.load, false⟩
        | none => if next.isEmpty then nomatch ← noValue c n t else return none)
    fun _ (l, late) xs vals => if late then pure none else l.run c n (match on with | some _ => xs.head?.join | none => c.self) vals

/-- What the name `x` alone stands for (§2.3). `called`: arguments stand behind it. -/
def name (c : Cx) (n : UInt32) (x : NameId) (called : Bool := false) : Step :=
  Step.means n do
    if let some j := c.unlessType then j
    if called then if let some t ← calledByName x then return t
    match (← look (.named x)).head? with
    | some y => return .local y
    | none => bareIn c.here n x

/-- What the member `x` of `base` stands for. `thing`: `base` is a name or a member itself, and
can stand for a type. Else it is a value, and the state says so: whether a static property stands behind
its own class is asked of what `base` stands for (`isOwn`). -/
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
  Step.leaf n (α := fun _ => Unit) (if c.site.self then pure ⟨c.view, ()⟩ else .refuse .noSelf (c.at_ n)) fun t _ _ => do
    let some on := c.self | return none
    let ⟨_, x⟩ ← Rows.hold c.N t.ty (c.loc n) on
    return x.checked t.ty

/-- `$Path` and `%Unique`. -/
def path (c : Cx) (n : UInt32) (path : Option String) : Step :=
  (Step.leaf n (Engine.written c n path) fun _ f vals => Load.run c n c.self vals (.of f)).seq
    (Step.trace n (pure { node := path }))

end Read

end Check
