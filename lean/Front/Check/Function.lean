import Front.Check.Flow
import Front.Check.Mention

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
  keeps {v w s t} h l := by
    induction xs generalizing s t with
    | nil => exact l
    | cons x xs ih =>
      simp only [List.foldl_cons]
      refine ih ?_
      cases x.name with
      | none => exact l.say (x.type.quiet h l)
      | some n =>
        have k : Local.Le (inputLocal n x.node (x.type.run v s).1) (inputLocal n x.node (x.type.run w t).1) :=
          ⟨rfl, fun _ e => x.type.known h l e, fun _ e => e, fun _ e => e⟩
        exact St.Le.say (St.Le.declare l k (fun _ e => e) (fun _ e => e)) (x.type.quiet h l)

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

/-- A lambda sees the captured locals as narrowed at its definition. -/
def St.inside (s : St) : St :=
  { s with locals := s.locals.mapIdx (captured s.flow), flow := s.flow.inside }

theorem St.inside_local (s : St) (y : LocalId) :
    s.inside.local y = if y < s.locals.size then captured s.flow y (s.local y) else s.local y := by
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

theorem St.Le.inside {s t : St} (l : St.Le s t) : St.Le s.inside t.inside where
  at_ q x e := by
    have at_ (y : LocalId) : Local.Le (s.inside.local y) (t.inside.local y) := by
      rw [St.inside_local, St.inside_local, ← l.count]
      by_cases h : y < s.locals.size
      · simp only [h, ite_true]; exact captured_le l.now y (l.local_ y h)
      · have n : ∀ {u : St}, u.locals.size = s.locals.size → u.local y = ⟨default, unset, unset, unset⟩ := fun e => by
          simp [St.local, Array.getD, e, h]
        simp only [h, ite_false, n rfl, n l.count.symm]
        exact ⟨rfl, fun _ e => e, fun _ e => e, fun _ e => e⟩
    cases q with
    | now k => exact l.now.inside k x e
    | declared y => exact (at_ y).type x e
    | constant y => exact (at_ y).constant x e
    | alias y => exact (at_ y).alias x e
    | locals =>
      have old := Except.ok.inj (l.at_ .locals _ rfl)
      have map (u : St) : u.inside.locals.map (·.decl) =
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
  { s with locals, names, flow }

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
    | read n => exact k.at_ (.read n) x e
    | outcome n => exact k.at_ (.outcome n) x e
    | way w i key => exact k.at_ (.way w i key) x e
    | ways w => exact k.at_ (.ways w) x e
  reports := k.reports

/-- The first pass infers a lambda's result without reporting errors twice.
Both passes keep the information on the inner nodes. -/
def Step.inLambda (fn : UInt32) (m : Step) (inferResult : Bool := false) : Step where
  run v s :=
    let t := ((m.run v s.inside).without ⟨fn, .out⟩).back s.locals s.names s.flow
    if inferResult then { t with reports := s.reports } else t
  keeps h l := by
    have k := ((m.keeps h l.inside).without ⟨fn, .out⟩).back l
    by_cases e : inferResult
    · simp only [e, ↓reduceIte]
      exact ⟨fun q x g => k.at_ q x g, l.reports⟩
    · simp only [e, Bool.false_eq_true, ↓reduceIte]
      exact k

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

/-- What the reached ones of these `return`s have in common. -/
def returned (c : Cx) (n : UInt32) (rs : List (UInt32 × Syntax.Expr)) : Judge St View := do
  let mut ss := []
  for (r, e) in rs do
    if (← look (.goal r)).isSome then
      ss := ss ++ [← Step.shape e.id]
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
    inside := { fn, gives := some (signed fn), block := fn, depth := c.inside.depth } }

/-- A lambda, whose body `b` is checked by `body` in a context that comes from `c.ofLambda b`. -/
def Cx.lambdaOf (c : Cx) (l : Syntax.Loc) (async : Bool) (name : Option Syntax.Ident) (ps : Syntax.Params) (ret : Option Syntax.TypeExpr)
    (b : Syntax.Block) (body : Cx → Step) : Step :=
  let n := l.id
  let later (part : String) : Judge St View := Check.unwritten part (c.at_ n)
  let params := match ps with | .present _ ps => ps | .missing _ => []
  let odd := params.any fun | .mk _ rest _ _ _ elided default => rest || elided || default.isSome
  if async then c.unwritten "tasks" n
  else if !c.Δ.isEmpty then c.unwritten "calls" n
  else if odd || (c.site.self && !(c.view matches .cls ..))
    || name.any (fun x => (Syntax.Mention.params ps (Syntax.Mention.block b [])).contains x.name) then c.unwritten "functions" n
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
    let glanced : Cx := { inner with inside := { inner.inside with gives := none } }
    let checked : Cx := { inner with inside := { inner.inside with seen := looked } }
    let type : Judge St View := do
      let ts ← params.mapM fun | .mk k .. => signed k.id
      return .mkFunc false ts [] none (← signed fn)
    let declared (p : Syntax.Param) : Step := match p with
      | .mk k _ x _ _ _ _ =>
        (match x with | some x => inner.fresh k.id x.name | none => .stay) ≫ .inputs [{ name := x.map (·.name), node := fn, type := signed k.id }]
    .each (params.zipIdx.map sign)
      ≫ (if !looked || c.inside.seen then .stay else .inLambda fn (.each (params.map declared) ≫ body glanced) true)
      ≫ .want fn (do match ← said with | some t => return some t | none => some <$> returned c n returns)
      ≫ (if c.inside.gives.isNone then .stay else
          .inLambda fn (.each (params.map declared) ≫ body checked ≫ inner.ends (c.at_ n)))
      ≫ .typed n type

end Check
