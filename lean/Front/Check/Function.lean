import Front.Check.Flow
import Front.Check.Mention

/-
Lambdas (§3.3 point 5), and the parameters of every body.

A lambda is an entry of its own. What it uses of the code around it stands in front of its
parameters, and the request that makes the function value keeps copies of that
(tests/core-e/pending/closure.e). A place in the code has the entry of the function around it.

The body is checked where the lambda stands, in the state of the code around it: the locals
there are captured ones, of the types that they can be read as at that moment, and nobody can
assign them. Its code goes to a writer of its own. Behind it, the state is what it was before.

What it captures, the body tells once it is checked: the names in it are gone through in the
order of the source, and the first mention of each counts.

Where nothing says what it gives, its `return`s do (§3.2.2). Then the body is gone through twice, the
first time to find that out, without a report and without code. A lambda in it is only looked at
too in the first round, and not again before the second. So each body is gone through twice at
most, however deep it stands in others.
-/

namespace Check
open Types CoreK Out
open Syntax (Mention)
open CoreE (EVar)

local infixr:60 " ≫ " => Step.seq

/-- The node of a body, to which its `return`s leave, and the block of the parameters (§2.3.2). -/
def Walk.root : Syntax.Block → UInt32
  | .present l _ => l.id
  | .missing _ => 0

/-! ## Parameters -/

/-- A parameter: its name, the block that it belongs to by its node (§2.3.2), and its type. -/
structure Input where
  name : Option NameId
  node : UInt32
  type : Judge St View

def inputLocal (x : NameId) (node : UInt32) (t : Known View) : Local :=
  { decl := { name := x, kind := .param, node, block := node }, type := t, constant := .error (.syntax node), alias := .ok none }

/-- The parameters as locals, each a variable of the code. The entry has its own copies (§8.2.2), so
nobody else can take them away. -/
def Step.inputs (N : Names) (xs : List Input) : Step where
  run v s := xs.foldl (init := s) fun s x =>
    let (t, ds) := x.type.run v s
    let (val, s) := s.emit (match t with
      | .ok t => do
        let i ← N.id t.ty
        let y ← modifyGet (·.fresh ((x.name.map N.field).getD "p") i)
        return some ⟨t.ty, .ofVar t.ty y i⟩
      | .error _ => pure none : W (Option Any))
    match x.name with
    | none => s.say ds
    | some n => (s.declare (inputLocal n x.node t)
        { empty := .ok false, held := .ok {} } val).say ds
  keeps {v w s t} h l := by
    induction xs generalizing s t with
    | nil => exact l
    | cons x xs ih =>
      simp only [List.foldl_cons]
      refine ih ?_
      cases x.name with
      | none => exact (l.emit _ _).say (x.type.quiet h l)
      | some n =>
        have k : Local.Le (inputLocal n x.node (x.type.run v s).1) (inputLocal n x.node (x.type.run w t).1) :=
          ⟨rfl, fun _ e => x.type.known h l e, fun _ e => e, fun _ e => e⟩
        exact St.Le.say (St.Le.declare (l.emit _ _) k (fun _ e => e) (fun _ e => e) _ _) (x.type.quiet h l)

/-! ## The state inside -/

/-- What tests have shown of a whole local, is its type inside. -/
def Flow.inside (f : Flow) : Flow := { f.forget (·.fields.isEmpty) with live := .ok true }

theorem Flow.Le.inside {f g : Flow} (h : Flow.Le f g) : Flow.Le f.inside g.inside := fun k i m => by
  have h := h.forget (·.fields.isEmpty)
  cases k with
  | live => exact m
  | empty x => exact h (.empty x) i m
  | held x => exact h (.held x) i m
  | shown p => exact h (.shown p) i m
  | rest => exact h .rest i m

/-- The local `x` as the lambda has it. -/
def captured (f : Flow) (x : LocalId) (l : Local) : Local :=
  { l with
    decl := { l.decl with kind := if l.decl.kind matches .const then .const else .captured }
    type := match f.at_ (.shown ⟨x, []⟩) with
      | .ok (some s) => .ok s.view
      | .ok none => l.type
      | .error r => .error r }

theorem captured_le {f g : Flow} (h : Flow.Le f g) (x : LocalId) {a b : Local} (l : Local.Le a b) :
    Local.Le (captured f x a) (captured g x b) where
  decl := by simp only [captured, l.decl]
  type i e := by
    simp only [captured] at e ⊢
    cases k : f.at_ (.shown ⟨x, []⟩) with
    | error r => simp [k] at e
    | ok s => rw [h _ _ k]; rw [k] at e; cases s with
      | none => exact l.type i e
      | some s => exact e
  constant := l.constant
  alias := l.alias

/-- `names`: what the locals are called inside. -/
def St.inside (s : St) (names : Flow.Called) : St :=
  match s with
  | { slots, locals, names := ns, flow, exits, reports, code } =>
    { slots, names := ns, exits, reports, code, locals := locals.mapIdx (captured flow), flow := flow.inside.revalue names }

theorem St.inside_local (s : St) (c : Flow.Called) (y : LocalId) :
    (s.inside c).local y = if y < s.locals.size then captured s.flow y (s.local y) else s.local y := by
  unfold St.local St.inside
  by_cases h : y < s.locals.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]

theorem St.Le.local_ {s t : St} (l : St.Le s t) (y : LocalId) (h : y < s.locals.size) : Local.Le (s.local y) (t.local y) where
  decl := by
    have e := Except.ok.inj (l.at_ .locals _ rfl)
    have k : y < t.locals.size := l.count ▸ h
    have := congrArg (fun a : Array LocalDecl => a[y]?) e
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem k, Option.map_some, Option.some.injEq] at this
    simpa [St.local, Array.getD, h, k] using this.symm
  type := l.at_ (.declared y)
  constant := l.at_ (.constant y)
  alias := l.at_ (.alias y)

theorem St.Le.inside {s t : St} (l : St.Le s t) (c d : Flow.Called) : St.Le (s.inside c) (t.inside d) where
  at_ q x e := by
    have at_ (y : LocalId) : Local.Le ((s.inside c).local y) ((t.inside d).local y) := by
      rw [St.inside_local, St.inside_local, ← l.count]
      by_cases h : y < s.locals.size
      · simp only [h, ite_true]; exact captured_le l.now y (l.local_ y h)
      · have n : ∀ {u : St}, u.locals.size = s.locals.size → u.local y = ⟨default, unset, unset, unset⟩ := fun e => by
          simp [St.local, Array.getD, e, h]
        simp only [h, ite_false, n rfl, n l.count.symm]
        exact ⟨rfl, fun _ e => e, fun _ e => e, fun _ e => e⟩
    cases q with
    | now k => exact (l.now.inside.revalue c d) k x e
    | declared y => exact (at_ y).type x e
    | constant y => exact (at_ y).constant x e
    | alias y => exact (at_ y).alias x e
    | locals =>
      have old := Except.ok.inj (l.at_ .locals _ rfl)
      have map (u : St) (c : Flow.Called) : (u.inside c).locals.map (·.decl) =
          (u.locals.map (·.decl)).map fun d => { d with kind := if d.kind matches .const then .const else .captured } := by
        simp only [St.inside, Array.map_map]
        apply Array.ext <;> simp [captured]
      simp only [St.at_, Except.ok.injEq] at e ⊢
      rw [map] at e ⊢
      rw [old]; exact e
    | _ => exact l.at_ _ x e
  reports := l.reports

/-- Behind the lambda: what was checked in it stays, and the locals and all that is known of them are
those of before. -/
def St.back (s : St) (locals : Array Local) (names : Std.HashMap NameId (List LocalId)) (flow : Flow) : St :=
  match s with
  | { slots, exits, reports, code, .. } => { slots, locals, names, flow, exits, reports, code }

theorem St.Le.back {s t s' t' : St} (k : St.Le s' t') (l : St.Le s t) :
    St.Le (s'.back s.locals s.names s.flow) (t'.back t.locals t.names t.flow) where
  at_ q x e := by
    cases q with
    | declared y => exact l.at_ (.declared y) x e
    | constant y => exact l.at_ (.constant y) x e
    | alias y => exact l.at_ (.alias y) x e
    | locals => exact l.at_ .locals x e
    | named n => exact l.at_ (.named n) x e
    | now key => exact l.now key x e
    | type n => exact k.at_ (.type n) x e
    | got n => exact k.at_ (.got n) x e
    | worth n => exact k.at_ (.worth n) x e
    | trace n => exact k.at_ (.trace n) x e
    | path n => exact k.at_ (.path n) x e
    | goal n => exact k.at_ (.goal n) x e
    | thing n => exact k.at_ (.thing n) x e
    | callee n => exact k.at_ (.callee n) x e
    | way w i key => exact k.at_ (.way w i key) x e
    | ways w => exact k.at_ (.ways w) x e
  reports := k.reports

/-! ## The code -/

namespace Function

/-- Something of the code around, which the entry has a variable for. -/
structure Outside where
  /-- A local, or a part of one that a test has shown to be something. None is `self`. -/
  path : Option Path
  /-- What it is where the lambda stands. -/
  val  : Any
  var  : EVar

/-- `self` is the second variable of the entry, behind the context, whether it is captured or not. -/
def selfVar : EVar := 1

structure Entered where
  /-- The writer of the code around, without its tables. -/
  outer : Emit.Writer
  all   : List Outside
  names : Flow.Called
  /-- The number of the first parameter. -/
  first : EVar

/-- A variable for a value of the type `t` that somebody else has. -/
def borrowed (N : Names) (hint : String) (t : Ty) : W (EVar × Any) := do
  let i ← N.id t
  let x ← modifyGet (·.fresh hint i)
  return (x, ⟨t, .ofVar t x i⟩)

/-- A writer for the entry, with a variable for all that it could use. `self` is a `C`, whose number
is `i`. -/
def enter (N : Names) (self : Option Any) (i : TyId) (locals : Array NameId) (f : Flow) : W Entered := do
  let outer ← modifyGet fun w => match w with
    | { tables, builtins, numbers, frames, .. } =>
      ({ w with tables := {}, builtins := #[], numbers := {}, frames }, { tables, builtins, numbers })
  let c ← modifyGet fun w => let (c, tables) := w.tables.named "Ctx"; (c, { w with tables })
  let ctx ← modifyGet (·.fresh "ctx" c)
  modify ({ · with ctx })
  let x ← modifyGet (·.fresh "self" i)
  let mut all := match self with | some val => [{ path := none, val, var := x }] | none => []
  let mut vals := #[]
  for y in List.range f.now.size do
    let val := match f.seen ⟨y, []⟩ with
      | some { what := .ok (some _), val, .. } => val
      | _ => f.vals.getD y none
    match val with
    | some val =>
      let (var, x) ← borrowed N (N.field (locals.getD y 0)) val.1
      all := { path := some ⟨y, []⟩, val, var } :: all
      vals := vals.push (some x)
    | none => vals := vals.push none
  let mut seen := []
  for s in f.shown do
    if !s.path.fields.isEmpty then
      if let some val := s.val then
        let (var, x) ← borrowed N "part" val.1
        all := { path := some s.path, val, var } :: all
        seen := (s.path, x) :: seen
  return { outer, all, names := { vals, kept := #[], seen := fun p => seen.lookup p }, first := .ofNat (← get).vars.size }

/-- A name alone means a member of `self`. -/
def ofSelf (v : Front.DeclView) : Thing → Bool
  | .decl d _ => (v.decl? d).any fun e => !e.static && (e.kind matches .var | .func | .signal | .field)
  | .host (.cls _) _ (.method f) => !f.static
  | .host (.cls _) _ (.prop ..) | .host (.cls _) _ (.signal _) => true
  | _ => false

/-- What the entry uses of all that it could, each at its first mention. `s` is the state behind the
body, and tells what the names in it mean. -/
def captures (v : Front.DeclView) (s : St) (all : List Outside) (ms : List Mention) : List Outside :=
  (ms.foldl (init := []) fun got m =>
    let add (p : Option Path) := if got.any (·.path == p) then got else (all.find? (·.path == p)).toList ++ got
    match m with
    | .self => add none
    | .name n _ => match (s.slot n).thing with
      | .ok (.local y) => add (some ⟨y, []⟩)
      | .ok t => if ofSelf v t then add none else got
      | .error _ => got
    | .member n => match (s.slot n).path with
      | .ok (some p) => if p.fields.isEmpty then got else add (some p)
      | _ => got
    | .lambda _ => got).reverse

def valsOf : (xs : List Any) → Vals (xs.map (·.1))
  | [] => .nil
  | ⟨_, x⟩ :: xs => .cons x (valsOf xs)

/-- The entry is finished, and the code around goes on with a function value of it: an `F`, which
gives an `r`. `key` and `name` are those of the entry, and `count` is how many parameters it has. -/
def leave (N : Names) (loc : Loc) (key : Lean.Name) (name : String) (into : Entered) (used : List Outside) (count : Nat) (F r : Ty) :
    W (Val F) := do
  let output ← if r = .void then pure [] else (fun i => [i]) <$> N.id r
  let borrow (i : TyId) : W TyId := do
    if !(← get).tables.owns i then return i
    modifyGet fun w => let (b, tables) := w.tables.type (.borrow i) {}; (b, { w with tables })
  let typeOf (x : EVar) : W TyId := return (← get).types.getD x.toNat 0
  let kept ← used.mapM fun o => return (o.var, ← borrow (← typeOf o.var))
  let own ← (List.range count).mapM fun i => do
    let x := into.first + .ofNat i
    return (x, ← typeOf x)
  let params := ((← get).ctx, ← typeOf (← get).ctx) :: kept ++ own
  modify fun w => match w with
    | { tables, builtins, numbers, frames, last, holes, leads, vars, labels, .. } =>
      let body := Emit.finish leads (Emit.wrap holes holes.size frames ((last.map Emit.Last.whole).getD (.ret [])))
      let entry : DraftEntry := { name, params, outputs := output, body, vars := vars.mapIdx fun i n => s!"{n}_{i}", labels }
      let (_, contracts) := tables.contracts.get ⟨key, #[]⟩ fun _ =>
        { name, typeParams := #[], inputs := (params.map (·.2)).toArray, outputs := output.toArray, delta := some true, thread := none
          version := none, exits := #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩], effects := #[] }
      let tables := { tables with contracts, entries := tables.entries.push entry }.raised "CallDepth"
      { into.outer with tables, builtins, numbers }
  -- `self` is only lent to a method, and the function keeps it (§4.2.2).
  let xs ← used.mapM fun o => match o.path with
    | none => match o.val.1 with
      | .record [0xFFFFFFFF] [C] => Rows.hold N C loc o.val
      | _ => pure o.val
    | some _ => pure o.val
  (Rows.closure key name (xs.map (·.1)) F N).run N (valsOf xs) loc "f"

end Function

/-! ## The step -/

/-- The lambda `n`, whose body has the node `fn`. `m` declares its `count` parameters and checks the
body, both in `Cx.ofLambda`, and `type` tells what it is, asked behind it. `ms` is what it mentions. -/
def Cx.lambda (c : Cx) (n fn : UInt32) (count : Nat) (ms : Unit → List Mention) (type : Judge St ((_ : View) × Ty)) (m : Step) :
    Step where
  run v s :=
    let (locals, names, flow) := (s.locals, s.names, s.flow)
    let into := s.emit (Function.enter c.N c.self c.kept (locals.map (·.decl.name)) flow)
    let s := m.run v (into.2.inside into.1.names)
    let used := Function.captures v s into.1.all (ms ())
    let s := (s.without ⟨fn, .out⟩).back locals names flow
    let i := (c.lambdas ()).idxOf n
    Step.wrote n s (type.run v s) fun t r => some <$>
      Function.leave c.N (c.loc n) (.num (`in ++ c.entry) i) s!"{c.N.row c.entry}.in._{i}" into.1 used count t.ty r
  keeps {v w s t} h l := by
    have k := m.keeps h ((l.emit (Function.enter c.N c.self c.kept (s.locals.map (·.decl.name)) s.flow)
      (Function.enter c.N c.self c.kept (t.locals.map (·.decl.name)) t.flow)).inside
        (s.emit (Function.enter c.N c.self c.kept (s.locals.map (·.decl.name)) s.flow)).1.names
        (t.emit (Function.enter c.N c.self c.kept (t.locals.map (·.decl.name)) t.flow)).1.names)
    have b := (k.without ⟨fn, .out⟩).back l
    exact Step.wrote_le b n _ _ (fun _ e => type.known h b e) (type.quiet h b)

/-- The locals inside, where nobody wants the code. -/
def Flow.Called.nameless : Flow.Called := { vals := #[], kept := #[], seen := fun _ => none }

/-- The body of the lambda with the node `fn`, only to see what is in it: `m` as in `Cx.lambda`. What it
says and writes is dropped, and the nodes keep what became of them. -/
def Step.glance (fn : UInt32) (m : Step) : Step where
  run v s :=
    let (locals, names, flow, reports) := (s.locals, s.names, s.flow, s.reports)
    let s := s.emit fun w => (w, {})
    let u := ((m.run v (s.2.inside .nameless)).without ⟨fn, .out⟩).back locals names flow
    { u with reports, code := s.1 }
  keeps h l := by
    have k := (((m.keeps h ((l.emit (fun w => (w, ({} : Emit.Writer))) (fun w => (w, {}))).inside .nameless .nameless)).without ⟨fn, .out⟩).back l)
    exact ⟨fun q x e => k.at_ q x e, l.reports⟩

/-! ## Its signature (§3.2.2) -/

/-- What the place of the lambda `n` wants: the parameters, the tail and the result, if it is a
function that is wanted there. -/
def wanted (n : UInt32) : Judge St (Option (List View × Option View × View)) := do
  return match (← look (.goal n)).map strip with
    | some (.func _ req opt rest r) => some (req ++ opt, rest, r)
    | _ => none
where
  strip : View → View
    | .option t => strip t
    | t => t

/-- The type that was found for the parameter, or for the result, at the node `n`. -/
def signed (n : UInt32) : Judge St View := do
  match ← look (.goal n) with
  | some t => return t
  | none => .stop (.syntax n)

/-- Where the value of the node `n`, a `t`, comes from. -/
def originAt (n : UInt32) (t : View) : Judge St Types.Origin := do if asksOrigin t then return (← look (.trace n)).origin else return {}

/-- What the reached ones of these `return`s have in common. -/
def returned (c : Cx) (n : UInt32) (rs : List (UInt32 × Syntax.Expr)) : Judge St View := do
  let mut ss := []
  for (r, e) in rs do
    if (← look (.goal r)).isSome then
      let s ← match ← look (.got e.id) with
        | .val t => pure (.val e.id t (← originAt e.id t))
        | .waits s => pure s
        | .no r => .stop r
      ss := ss ++ [s]
  if ss.isEmpty then return .void
  let t ← together c.where_ n ss
  if !Shape.anyNamed ss then return t.unnamed
  match viewOf t ss with
  | some t => return t
  | none => Check.unwritten "goals" (c.at_ n)

/-- The context of the body `b` of a lambda. -/
def Cx.ofLambda (c : Cx) (b : Syntax.Block) : Cx :=
  let fn := Walk.root b
  { c with
    self := c.self.map fun _ => ⟨c.view.ty, .ofVar c.view.ty Function.selfVar c.kept⟩
    inside := { fn, gives := some (signed fn), block := fn, depth := c.inside.depth } }

/-- A lambda, whose body `b` is checked by `body` in a context that comes from `c.ofLambda b`. -/
def Cx.lambdaOf (c : Cx) (l : Syntax.Loc) (async : Bool) (name : Option Syntax.Ident) (ps : Syntax.Params) (ret : Option Syntax.TypeExpr)
    (b : Syntax.Block) (body : Cx → Step) : Step :=
  let n := l.id
  let later (part : String) : Judge St View := Check.unwritten part (c.at_ n)
  let params := match ps with | .present _ ps => ps | .missing _ => []
  let ms (_ : Unit) : List Mention := Mention.params ps (Mention.block b [])
  let odd := params.any fun | .mk _ rest _ _ _ elided default => rest || elided || default.isSome
  if async then c.unwritten "tasks" n
  else if !c.Δ.isEmpty then c.unwritten "calls" n
  else if odd || (c.entry matches .anonymous) || (c.site.self && !(c.view matches .cls ..))
    || name.any (fun x => (ms ()).any fun | .name _ y => y == x.name | _ => false) then c.unwritten "functions" n
  else if (ps matches .missing _) || (b matches .missing _) then c.hole n
  else
    let fn := Walk.root b
    let inner := c.ofLambda b
    -- The types first, since a type that is written means what it does outside.
    let sign (p : Syntax.Param × Nat) : Step := match p with
      | (.mk k _ x t _ _ _, i) => .want k.id <| some <$> match t with
        | some t => c.written t
        | none => do
          match ← wanted n with
          | none => .refuse (.needsType ((x.map (·.name)).getD 0)) ⟨c.site.piece, .name k.id⟩
          | some (ts, rest, _) =>
            let some t := ts[p.2]? <|> rest | .refuse (.needsType ((x.map (·.name)).getD 0)) ⟨c.site.piece, .name k.id⟩
            if Infer.settled t.ty then return t else later "functions"
    let returns := Syntax.returnsBlock b
    -- None if the `return`s decide.
    let said : Judge St (Option View) := match ret with
      | some t => some <$> c.written t true
      | none => do
        match ← wanted n with
        | some (_, _, r) => if Infer.settled r.ty then return some r
        | none => pure ()
        return if returns.isEmpty then some .void else none
    -- Its `return`s could decide, which the syntax tells. Then they are looked at, once.
    let looked := ret.isNone && !returns.isEmpty
    let glanced : Cx := { inner with self := none, inside := { inner.inside with gives := none } }
    let checked : Cx := { inner with inside := { inner.inside with seen := looked } }
    let type : Judge St ((_ : View) × Ty) := do
      let ts ← params.mapM fun | .mk k .. => signed k.id
      let r ← signed fn
      return ⟨.mkFunc false ts [] none r, r.ty⟩
    let declared (p : Syntax.Param) : Step := match p with
      | .mk k _ x _ _ _ _ =>
        (match x with | some x => inner.fresh k.id x.name | none => .stay) ≫ .inputs c.N [{ name := x.map (·.name), node := fn, type := signed k.id }]
    .each (params.zipIdx.map sign)
      ≫ (if !looked || c.inside.seen then .stay else .glance fn (.each (params.map declared) ≫ body glanced))
      ≫ .want fn (do match ← said with | some t => return some t | none => some <$> returned c n returns)
      -- Who only looks at the function around this one, wants no more than the type.
      ≫ if c.inside.gives.isNone then .leaf n (α := fun _ => Ty) type fun _ _ _ => pure none else
        c.lambda n fn params.length ms type
        (.each (params.map declared) ≫ .alone (c.loc n) (body checked ≫ inner.ends (c.at_ n)
          ≫ { run := fun _ s => s.ends ⟨fn, .out⟩ (.ret []), keeps := fun _ l => l.ends _ _ _ }))

end Check
