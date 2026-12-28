module

public import Front.Check.Flow
public import Front.Check.Infer
public import Front.Check.Mention

public section

/-
Lambdas (§3.3 point 5), and the parameters of every body.

The body is checked where the lambda stands, in the state of the code around it: the locals
there are captured ones, of the types that they can be read as at that moment, and nobody can
assign them. On leaving the lambda the outer locals are restored.

Where nothing says what it gives, its `return`s do (§3.2.2). Then the body is gone through twice, the
first time to find that out, without reporting errors. A lambda in it is only looked at
too in the first round, and not again before the second. So each body is gone through twice at
most, however deep it stands in others.
-/

namespace Check
open Types CoreK Out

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

/-- Parameters are assigned locals at the start of the body. -/
def Step.inputs (xs : List Input) : Step where
  run v s := xs.foldl (init := s) fun s x =>
    let (t, ds) := x.type.run v s
    match x.name with
    | none => s.say ds
    | some n => (s.declare (inputLocal n x.node t)
        { empty := .ok false, held := .ok {} }).say ds

/-! ## The state inside -/

/-- What tests have shown of a whole local, is its type inside. -/
def Flow.inside (f : Flow) : Flow := { f.forget (·.fields.isEmpty) with live := .ok true }

/-- The local `x` as the lambda has it. -/
def captured (f : Flow) (x : LocalId) (l : Local) : Local :=
  { l with
    decl := { l.decl with kind := if l.decl.kind matches .const then .const else .captured }
    type := match f.at_ (.shown ⟨x, []⟩) with
      | .ok (some s) => .ok s.view
      | .ok none => l.type
      | .error r => .error r }

/-- A lambda sees the captured locals as narrowed at its definition. -/
def St.inside (s : St) : St :=
  { s with locals := s.locals.mapIdx (captured s.flow), flow := s.flow.inside }

theorem St.inside_local (s : St) (y : LocalId) :
    s.inside.local y = if y < s.locals.size then captured s.flow y (s.local y) else s.local y := by
  unfold St.local St.inside
  by_cases h : y < s.locals.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]

/-- Behind the lambda: what was checked in it stays, and the locals and all that is known of them are
those of before. -/
def St.back (s : St) (locals : Array Local) (names : Std.HashMap NameId (List LocalId)) (flow : Flow) : St :=
  { s with locals, names, flow }

/-- The first pass infers a lambda's result without reporting errors twice.
Both passes keep the information on the inner nodes. -/
def Step.inLambda (n : UInt32) (body : Syntax.Block) (m : Step) (inferResult : Bool := false) : Step where
  run v s :=
    let inside := (m.run v s.inside).without ⟨Walk.root body, .out⟩
    let t := inside.back s.locals s.names s.flow
    if inferResult then { t with reports := s.reports }
    else t.put n { t.slot n with nested := some (.lambda ⟨body, s.locals.size, inside.locals⟩) }

/-- `m` looks at something before its turn. Only what it leaves at the nodes stays. -/
def Step.glance (m : Step) : Step where
  run v s := { (m.run v s).back s.locals s.names s.flow with exits := s.exits, reports := s.reports }

/-! ## Its signature (§3.2.2) -/

/-- What the place of the lambda `n` wants, if it is a function that is wanted there. -/
def wanted (n : UInt32) : Judge St (Option (List View × Option View × View)) :=
  return (← look (.goal n)).bind Infer.function?

/-- The type that was found for the parameter, or for the result, at the node `n`. -/
def signed (n : UInt32) : Judge St View := do
  match ← look (.goal n) with
  | some t => return t
  | none => .stop (.syntax n)

/-- What the lambda `n` gives, by the reached ones of these `return`s: what the call around it makes of them and of the other
arguments, or what they have in common. -/
def returned (c : Cx) (n : UInt32) (rs : List (UInt32 × Syntax.Expr)) : Judge St View := do
  let mut ss := []
  for (r, e) in rs do
    if (← look (.goal r)).isSome then
      ss := ss ++ [← Step.shape e.id]
  if ss.isEmpty then return .void
  let asked : Option View ← match ← wanted n with
    | some (_, _, r) => Infer.known c.where_ r
    | none => pure none
  let t ← asked.elim (together c.where_ n ss) (pure ·.ty)
  if !Shape.anyNamed ss then return t.unnamed
  match viewOf t ss with
  | some t => return t
  | none => Check.unwritten "goals" (c.at_ n)

/-- The context of the body `b` of a lambda. -/
def Cx.ofLambda (c : Cx) (b : Syntax.Block) (async : Bool := false) : Cx :=
  let fn := Walk.root b
  { c with
    inAssert := false
    inside := { fn, lambda := true, async, gives := some (signed fn), block := fn } }

/-- A lambda, whose body `b` is checked by `body` in a context that comes from `c.ofLambda b`. -/
def Cx.lambdaOf (c : Cx) (l : Syntax.Loc) (async : Bool) (name : Option Syntax.Ident) (ps : Syntax.Params) (ret : Option Syntax.TypeExpr)
    (b : Syntax.Block) (body : Cx → Step) : Step :=
  let n := l.id
  let later (part : String) : Judge St View := Check.unwritten part (c.at_ n)
  let params := match ps with | .present _ ps => ps | .missing _ => []
  let odd := params.any fun | .mk _ rest _ _ _ elided default => rest || elided || default.isSome
  if odd || name.any (fun x => (Syntax.Mention.params ps (Syntax.Mention.block b [])).contains x.name) then c.unwritten "functions" n
  else if (ps matches .missing _) || (b matches .missing _) then c.hole n
  else
    let fn := Walk.root b
    let inner := c.ofLambda b async
    -- The types first, since a type that is written means what it does outside.
    let sign (p : Syntax.Param × Nat) : Step := match p with
      | (.mk k _ x t _ _ _, i) => .want k.id <| some <$> match t with
        | some t => c.written t
        | none => do
          let unsaid := .refuse (.needsType ((x.map (·.name)).getD 0)) ⟨c.site.piece, .name k.id⟩
          let some (ts, rest, _) ← wanted n | unsaid
          let some t := ts[i]? <|> rest | unsaid
          if ← Infer.circular t then later "functions"
          else (← Infer.known c.where_ t).elim unsaid pure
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
    let glanced : Cx := { inner with inside := { inner.inside with gives := none } }
    let checked : Cx := { inner with inside := { inner.inside with seen := looked } }
    let type : Judge St View := do
      let ts ← params.mapM fun | .mk k .. => signed k.id
      return .mkFunc async ts [] none (← signed fn)
    let declared (p : Syntax.Param) : Step := match p with
      | .mk k _ x _ _ _ _ =>
        (match x with | some x => inner.fresh k.id x.name | none => .stay) ≫ .inputs [{ name := x.map (·.name), node := fn, type := signed k.id }]
    .each (params.zipIdx.map sign)
      ≫ (if !looked || c.inside.seen then .stay else .inLambda n b (.each (params.map declared) ≫ body glanced) true)
      ≫ .want fn (do match ← said with | some t => return some t | none => some <$> returned c n returns)
      ≫ (if c.inside.gives.isNone then .stay else
          .inLambda n b (.each (params.map declared) ≫ body checked ≫ inner.ends (c.at_ n)))
      ≫ .maybe n (do return some (← type, {}))

end Check
