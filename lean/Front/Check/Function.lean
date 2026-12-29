module

public import Front.Check.Flow
public import Front.Check.Infer
public import Front.Check.Exits

public section

/-
Lambdas (§3.3 point 5), and the parameters of every body.

The body is checked where the lambda stands, in the state of the code around it: the locals
there are captured ones, of the types that they can be read as at that moment, and nobody can
assign them. On leaving the lambda the outer locals are restored.

Where nothing says what it gives, its `return`s do (§3.2.2). Then the body is gone through twice, the
first time to find that out, without reporting errors. A lambda in it is only looked at
too in the first round, and not again before the second.

The parameters of a lambda can wait for what it gives itself (§3.5.4 point 2). Then the first round has
their types open, and there is another one each time that a `return` has told something new of them. A call
within, whose types are known by then, is not looked at again. One that is still open is, so where every
level has another round, each doubles the work of those within.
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

def selfLocal (x : NameId) (node block : UInt32) (t : Known View) : Local :=
  { decl := { name := x, kind := .self, node, block }, type := t, constant := .error (.syntax node), alias := .ok none }

/-- Parameters are assigned locals at the start of the body. -/
def Step.inputs (xs : List Input) : Step where
  run v s := xs.foldl (init := s) fun s x =>
    let (t, ds) := x.type.run v s
    match x.name with
    | none => s.say ds
    | some n => (s.declare (inputLocal n x.node t)
        { empty := .ok false, held := .ok {} }).say ds

def Step.selfInput (x : NameId) (node block : UInt32) (type : Judge St View) : Step where
  run v s :=
    let (t, ds) := type.run v s
    (s.declare (selfLocal x node block t) { empty := .ok false, held := .ok {} }).say ds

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
def Step.inLambda (n : UInt32) (body : Syntax.Block) (defaults : List (Option Syntax.Expr))
    (m : Step) (inferResult : Bool := false) (markGlanced : Bool := false) : Step where
  run v s :=
    let inside := (m.run v s.inside).without ⟨Walk.root body, .out⟩
    let t := inside.back s.locals s.names s.flow
    if inferResult then
      let t := if markGlanced then t.put n { t.slot n with glanced := true } else t
      { t with reports := s.reports }
    else
      let self := ((inside.locals.toList.drop s.locals.size).findIdx? (·.decl.kind == .self)).map (s.locals.size + ·)
      t.put n { t.slot n with nested := some (.lambda ⟨body, defaults, self, s.locals.size, inside.locals⟩) }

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

/-- What the lambda `n` gives, by `rs`: what the call around it makes of them and of the other arguments, or what they have in
common. -/
def returned (c : Cx) (n : UInt32) (rs : List Syntax.Exit) : Judge St View := do
  let ss ← Step.given rs
  if ss.isEmpty then return .void
  let asked : Option View ← match ← wanted n with
    | some (_, _, r) => Infer.known c.where_ r (forReturn := true)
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
    inConst := false
    inside := { fn, lambda := true, async, gives := some (signed fn), block := fn } }

/-- A lambda, whose body `b` is checked by `body` in a context that comes from `c.ofLambda b`. -/
def Cx.lambdaOf (c : Cx) (l : Syntax.Loc) (async : Bool) (name : Option Syntax.Ident) (ps : Syntax.Params) (ret : Option Syntax.TypeExpr)
    (b : Syntax.Block) (defaultSteps : List (Option (Cx → Step))) (body : Cx → Step) : Step :=
  let n := l.id
  let params := match ps with | .present _ ps => ps | .missing _ => []
  if (ps matches .missing _) || (b matches .missing _) then c.hole n
  else
    let fn := Walk.root b
    let inner := c.ofLambda b async
    let hasRest := params.any fun | .mk _ rest .. => rest
    let fixedParams := if hasRest then params.dropLast else params
    let restParam := if hasRest then params.getLast? else none
    let defaults := params.map fun | .mk _ _ _ _ _ _ d => d
    let least := (fixedParams.takeWhile fun | .mk _ _ _ _ _ _ d => d.isNone).length
    let hang (j : Judge St View) : Judge St View :=
      if name.isNone then j
      else { run := fun v s => match j.run v s with
          | (.error (.here p), ds) =>
            if p == c.at_ n && !ds.any (·.isError) && !s.reports.any (fun d => d.isError && d.at_ == .code p) then
              ((Judge.refuse .untyped (c.at_ n) : Judge St View).run v s)
            else (.error (.here p), ds)
          | r => r }
    let fromPlace (s : St) (i : Nat) : Option View :=
      ((s.slot n).goal.toOption.bind (·.bind Infer.function?)).bind fun (ts, rest, _) => ts[i]? <|> rest
    let restPlaces (s : St) (i : Nat) : Option (List View) :=
      ((s.slot n).goal.toOption.bind (·.bind Infer.function?)).map fun (ts, rest, _) => ts.drop i ++ rest.toList
    let oneView : List View → Option View
      | [] => none
      | t :: ts => if ts.all (·.ty == t.ty) then some (ts.foldl View.agree t) else none
    let sign (p : Syntax.Param × Nat) : Step := match p with
      | (.mk k rest x t _ _ default, i) => match t with
        | some t => .want k.id do
            let u ← c.written t
            if rest && !(u.ty matches .array _ | .builtin .bareArray) then
              .refuse (.mismatch u.ty (.builtin .bareArray)) (c.at_ (Front.Written.ofType t).at_)
            return some u
        | none =>
          let unsaid : Judge St (Option View) := do
            discard <| look (.goal n)
            .refuse (.needsType ((x.map (·.name)).getD 0)) ⟨c.site.piece, .name k.id⟩
          if rest then
            Step.on (fun s => restPlaces s i) fun
              | none | some [] => .want k.id unsaid
              | some ws =>
                .want k.id do
                  if c.inside.gives.isNone && (← ws.anyM Infer.circular) then
                    match oneView ws with
                    | some w => return some (.array w)
                    | none => unsaid
                  else
                    let us ← ws.mapM (Infer.known c.where_)
                    if us.any Option.isNone then unsaid
                    else match oneView (us.filterMap id) with
                      | some u => return some (.array u)
                      | none => unsaid
          else
            Step.on (fun s => fromPlace s i) fun
              | none => if default.isSome then .stay else .want k.id unsaid
              | some w =>
                if default.isSome then
                  Step.put (do
                    if c.inside.gives.isNone && (← Infer.circular w) then return some w
                    else Infer.known c.where_ w) fun r s =>
                    match r, (s.slot k.id).goal with
                    | .ok none, .ok (some u) =>
                      if Infer.settled u.ty then s else s.put k.id { s.slot k.id with goal := .ok none }
                    | .ok none, .ok none => s
                    | _, _ => s.put k.id { s.slot k.id with goal := r }
                else
                  .want k.id do
                    if c.inside.gives.isNone && (← Infer.circular w) then return some w
                    else match ← Infer.known c.where_ w with
                      | some u => return some u
                      | none => unsaid
    let returns := Syntax.lambdaExits ps b
    -- None if the `return`s decide.
    let said : Judge St (Option View) := match ret with
      | some t => some <$> c.written t true
      | none => do
        match ← wanted n with
        | some (_, _, r) => if Infer.settled r.ty then return some r
        | none => pure ()
        return if returns.isEmpty then some .void else none
    let type : Judge St View := do
      let fixed ← fixedParams.mapM fun | .mk k .. => signed k.id
      let tail ← restParam.mapM fun | .mk k .. => return Front.restElem (← signed k.id)
      return .mkFunc async (fixed.take least) (fixed.drop least) tail (← signed fn)
    let shadowed := name.any fun x => params.any fun | .mk _ _ y .. => y.any (·.name == x.name)
    let own (t : Judge St View) : Step := match name, shadowed with
      | some x, false => .selfInput x.name n n t
      | _, _ => .stay
    let paramStep (passCx : Cx) : (Syntax.Param × Option (Cx → Step)) × Nat → Step
      | ((.mk k _ x t _ _ default, step), i) =>
        let checkDefault : Step := match default, step with
          | some e, some m =>
            { run := fun v s =>
                let openHere := ((s.slot k.id).goal.toOption.bind id).any (!Infer.settled ·.ty)
                if openHere then
                  -- Still evaluate the default for `?` early exits without leaking its type (§3.4.4, §3.5.4 point 4).
                  let t := (passCx.valueFor e.id (pure none) (m passCx)).run v s
                  { t with flow := s.flow }
                else
                let given := t.isSome || match fromPlace s i with
                  | none => false
                  | some w => ((do return (← Infer.known c.where_ w).isSome).run v s).1 matches .ok true
                let t := (if given then passCx.valueFor e.id (some <$> signed k.id) (m passCx)
                  else passCx.valueFor e.id (pure none) (m passCx) ≫ .want k.id (some <$> look (.type e.id))).run v s
                -- A call that gives the argument does not come through here.
                { t with flow := s.flow } }
          | _, _ => .stay
        checkDefault
          ≫ (match x with | some x => passCx.fresh k.id x.name | none => .stay)
          ≫ .inputs [{ name := x.map (·.name), node := fn, type := signed k.id }]
    let paramWork := (params.zip defaultSteps).zipIdx
    let inferParam := params.any fun | .mk _ _ _ t _ _ d => t.isNone && d.isSome
    let glanced : Cx := { inner with inside := { inner.inside with gives := none, seen := c.inside.seen } }
    let check (s : St) : Step :=
      let needsReturn := !(ret.isSome || returns.isEmpty ||
        ((s.slot n).goal.toOption.bind (·.bind Infer.function?)).any fun (_, _, r) => Infer.settled r.ty)
      let openParam := params.any fun | .mk k .. => ((s.slot k.id).goal.toOption.bind id).any (!Infer.settled ·.ty)
      let waiting := params.any fun | .mk k .. => (s.slot k.id).goal matches .error _
      if c.inside.gives.isNone && waiting then .stay else
        let wasGlanced := (s.slot n).glanced
        let seen := c.inside.seen && !((s.slot fn).goal matches .ok none)
        let glanceBody := needsReturn && (openParam || !seen)
        let glanceParams := !glanceBody && !openParam && inferParam && c.inside.gives.isNone
        let checkedParams : Cx := { inner with inside := { inner.inside with seen := needsReturn || (inferParam && seen) } }
        let checkedBody : Cx := { inner with inside := { inner.inside with seen := needsReturn || (c.inside.seen && wasGlanced) } }
        (if glanceBody then
            .inLambda n b defaults (.each (paramWork.map (paramStep glanced)) ≫ own (.stop (.here (c.at_ n))) ≫ body glanced) true true
          else if glanceParams then
            .inLambda n b defaults (.each (paramWork.map (paramStep glanced))) true
          else .stay)
        ≫ (if openParam then
            if ret.isSome || returns.isEmpty then .want fn said else .stay
          else
            .want fn do
              if let some t ← said then return some t
              -- Without the type of a parameter there is one thing to write, and it is not the result.
              for .mk k .. in params do discard <| look (.goal k.id)
              some <$> hang (returned c n returns))
        ≫ (if c.inside.gives.isNone || openParam then .stay else
            .inLambda n b defaults (.each (paramWork.map (paramStep checkedParams)) ≫ own type ≫ body checkedBody ≫ inner.ends (c.at_ n)))
        ≫ (if openParam then .stay else .maybe n (do return some (← type, {})))
    .each (params.zipIdx.map sign) ≫ .on id check

end Check
