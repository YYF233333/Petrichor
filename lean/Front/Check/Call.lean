import Front.Check.Read
import Front.Check.Written
import Front.Check.Tasks
import Front.Check.Operator
import Front.Check.Infer
import Front.Check.ByName
import Front.Check.Dest
import Front.Check.Bind

/-
Calls (§3.3). What a call goes to is found first (`callee`), so each argument knows what its
place wants. Then the arguments are worked out in the order of the source, and `finish` writes
the call. The type of a call follows from what it goes to alone, so a wrong argument makes one
error and no second.

An operation of the language or the engine can have several signatures. Then the arguments are
looked at first, with the type that all signatures want at a place, if it is one, and one of
the signatures is chosen for them (`Front.Check.Choice`).

Not yet, and each says so: type arguments that are left out, functions of a declaration with
type parameters, `async` functions, the fields that `C.new(...)` gives by name.
-/

namespace Check.Call
open Types CoreK Out Syntax
open Front (HostMember)

/-- An argument as the source has it: the node of its value, what it is if it is a literal, and
its name with the node that writes it. -/
structure Given extends Engine.Arg where
  name : Option (NameId × UInt32) := none
  /-- What its place takes helps it, also where that is known only in part: a lambda, and `f.bind(x)`. -/
  partly : Bool := false
  deriving Inhabited

/-! ## What it goes to -/

section
variable (c : Cx) (n : UInt32)

/-- The call is right in itself, but this checker cannot do it yet. -/
def missing {α : Type} (part : String) : Judge St α := Check.unwritten part (c.at_ n)

/-- The function or method `d` of a script. `own`: nothing stands before its name, or `super`,
which goes to the method itself. -/
def ofFunction (d : DeclId) (e : Front.Decl) (args : List View) (super : Bool) : Judge St Callee := do
  if e.async then missing c n "tasks"
  if !args.isEmpty || !e.typeParams.isEmpty then missing c n "calls"
  if super && !e.body then
    let some name := e.name | .stop (.syntax n)
    .refuse (.noBody name) (c.at_ n)
  let (params, least, rest) ← Read.takes d args e.params 0
  let result ← Read.typeAt d .result args
  let some p := e.parent | .stop (.syntax n)
  let some o ← decl? p | .stop (.syntax n)
  let as := args.map TyN.ty
  let target : Target ← match o.kind with
    | .struct_ => pure (if e.static then .static d none else .direct d (.struct_ p as))
    | .iface => pure (.method d p (.iface p as))
    | _ =>
      let C : Ty := .cls (.script p) as
      if e.static then pure (.static d (if ← c.runsIn p then none else some C))
      else pure (if super then .direct d C else .method d p C)
  return { target, params, least, rest, result }

/-- What is made of fields with names, those of the struct or the case `d`. -/
def ofFields (d : DeclId) (args : List View) (tag : Option NameId) (result : View) : Judge St Callee := do
  if !args.isEmpty then missing c n "calls"
  let mut fields := []
  let mut names := []
  let mut params := []
  for f in ← .fact (.members d) do
    let some e ← decl? f | continue
    let some x := e.name | continue
    if e.kind == .field then
      fields := fields ++ [f]
      names := names ++ [(x, e.init)]
      params := params ++ [← Read.typeAt f .value args]
  return { target := .build fields tag, params, least := 0, result, fields := names }

/-- What the type variables `ts` of an entry have to be able to do (§2.7.1, §3.2.4, §3.5.2). -/
def asks (spot : CoreK.Spot) (ts : List Ty) : List Builtin.Ask → Judge St Unit
  | [] => pure ()
  | .has i cap :: more => do
    -- A value that is left out has to come from somewhere, so that is about the arguments.
    cap_2_7_2_1 c.Δ ⟨c.site.piece, if cap == .default then .node n else spot⟩ (ts.getD i .void) cap
    asks spot ts more
  | .equals a b :: more => do
    let (x, y) := (ts.getD a .void, ts.getD b .void)
    if (← Operator.equal c (c.at_ n) x y).isNone then .refuse (.noOperator .equal x y) (c.at_ n)
    asks spot ts more
  | .into a b :: more => do
    let (x, y) := (ts.getD a .void, ts.getD b .void)
    if x ≠ .variant then if !(← Choice.fits c.Δ (.val n x.unnamed {}) y) then .refuse (.mismatch x y) (c.at_ n)
    asks spot ts more

/-- An operation of the language or the engine, if there is one that takes so many arguments. `all`:
where there are several, the error is that none takes these arguments, also if only one takes so
many. -/
def ofEntries (spot : CoreK.Spot) (es : List Builtin.Entry) (on : Option Ty) (given : Nat) (alone : Bool := false) (all : Bool := false) : Judge St Callee := do
  let many (e : Builtin.Entry) : Nat := (e.params (List.replicate e.vars .void)).length
  let fits := es.filter fun e => e.least ≤ given && (e.rest || given ≤ many e)
  -- The types that the receiver does not tell are open.
  let known (e : Builtin.Entry) : List Ty :=
    let ts := (on.bind e.known).getD []
    ts ++ (List.range (e.vars - ts.length)).map fun i => Infer.opened n (ts.length + i)
  if fits.any (·.extra.isSome) then missing c n "tasks"
  match fits, es with
  | [], [] => missing c n "engine"
  | [e], _ =>
    if all && es.length > 1 then return open_ es
    let ts := known e
    let waits := !Infer.allSettled ts
    if !waits then asks c n spot ts e.asks
    let ps := (e.params ts).map Ty.unnamed
    return { target := .oneOf [e], spot, least := e.least, result := (e.result ts).unnamed, waits
             params := if e.rest then ps.dropLast else ps, rest := if e.rest then ps.getLast? else none }
  | [], [e] => .refuse (.argCount e.least (if e.rest then none else some (many e)) given) (c.at_ n)
  | [], _ :: _ =>
    if all then return open_ es
    .refuse (.argCount ((es.map (·.least)).foldl min given) none given) (c.at_ n)
  | fits, _ =>
    -- What the arguments are for, as far as all agree.
    let wants := (fits.filter fun e => !e.exact && !e.bound).map fun e => Builtin.spread e.rest (e.params (known e)) given
    let params := (List.range given).map fun i => match wants.map (·[i]?) with
      | some t :: ts => if ts.all (· == some t) then t.unnamed else .void
      | _ => .void
    return { open_ (if all then es else fits) with params, alone }
where
  /-- The arguments decide which of them it is. -/
  open_ (es : List Builtin.Entry) : Callee :=
    { target := .oneOf es, spot, params := List.replicate given .void, least := given, result := .void, waits := true }

/-- What the thing `t` is called for with these arguments, the last `named` of which have names. `on` is
the node before the dot. -/
def ofThing (t : Thing) (base : UInt32) (on : Option UInt32) (super : Bool) (args : List Engine.Arg) (named : Nat := 0) : Judge St Callee := do
  let given := args.length
  -- The name of what is called, and of a conversion its argument.
  let spot : CoreK.Spot := .name base
  let argOr : CoreK.Spot := (args.head?.map (.node ·.node)).getD (.node n)
  match t with
  | .decl d args =>
    let some e ← decl? d | .stop (.syntax n)
    match e.kind with
    | .func => ofFunction c n d e args super
    | .case => match e.parent, e.name with
      | some p, some x =>
        if (← .fact (.members d)).isEmpty then value else ofFields c n d args (some x) (.enum_ (.script p) args)
      | _, _ => .stop (.syntax n)
    | _ => value
  | .type (.decl d args) =>
    let some e ← decl? d | .stop (.syntax n)
    match e.kind with
    | .struct_ =>
      if !e.typeParams.isEmpty then missing c n "calls"
      ofFields c n d (args.map Ty.unnamed) none (.struct_ d (args.map Ty.unnamed))
    | .enum_ => ofEntries c n argOr (Builtin.explicit (.enum_ (.script d) args)) none given
    | _ => .refuse (.notCallable (.cls (.script d) args)) (c.at_ n)
  | .type (.type (.struct_ d args)) => ofFields c n d (args.map Ty.unnamed) none (.struct_ d (args.map Ty.unnamed))
  | .type (.type t) => match t with
    | .builtin b =>
      return { ← ofEntries c n argOr (Builtin.explicit t ++ Builtin.Host.create b (← .fact (.builtin b))) none given false true with
        meant := ByName.ofPair b args }
    | t => match Builtin.explicit t with
      | [] => .refuse (.notCallable t) (c.at_ n)
      | es => ofEntries c n argOr es none given
  | .type .array => bare .bareArray given
  | .type .dict => bare .bareDict given
  | .type .packedScene | .type .result | .type .task | .type .settled | .type .void | .type (.cap _) => missing c n "names"
  | .new { cls := .engine k, .. } => return { ← ofEntries c n spot [.plain [] _ (Builtin.Host.new k)] none (given - named) with makes := .plain }
  | .new k@{ cls := .script d, init, .. } =>
    let some e ← decl? d | .stop (.syntax n)
    if e.annotations.contains (← .fact (.name "abstract")) then .refuse (.abstractNew (.cls (.script d) (k.args.map TyN.ty))) (c.at_ n)
    if !k.args.isEmpty then missing c n "calls"
    let result : View := .cls (.script d) k.args
    match init with
    | none => return { target := .create k, params := [], least := 0, result, makes := .delivered }
    | some (m, args) =>
      let some i ← decl? m | .stop (.syntax n)
      if !args.isEmpty then missing c n "calls"
      let (params, least, rest) ← Read.takes m args i.params 0
      return { target := .create k, params, least, rest, result, makes := .delivered }
  | .host (.cls (.engine k)) x (.method f) =>
    if let some e ← Engine.tried k x f then return ← ofEntries c n spot [e] none given
    if k = Front.Word.PackedScene && x = Front.Word.instantiate then
      return { ← ofEntries c n spot (Builtin.Host.instantiatedAny f).toList none (given - named) with makes := .delivered }
    let of ← if f.static then pure .void else Engine.receiver c on
    let k ← ofEntries c n spot (Builtin.Host.ofClass k x f (← Engine.around c n k x f of on args)).toList none given
    return { k with meant := ← ByName.names c n f of args }
  | .host (.builtin b) x (.method f) =>
    let name ← .fact (.text x)
    let of ← if f.static then pure (.builtin b) else Engine.receiver c on
    let e := if of.ty = .builtin b then Builtin.Host.method b name f
      else match of.ty with
        | .func .. => Builtin.onFunction of.ty name f
        | .signal () ps => Builtin.Host.onSeen _ _ (toRaw ps) (Builtin.Host.method b name f)
        | t => Builtin.Host.onContainer t b name f
    ofEntries c n spot e.toList (some of.ty) given
  | .global x (.utility f) => ofEntries c n spot (Builtin.Host.utility (← .fact (.text x)) f given).toList none given
  | .language x => match on with
    | some on => do
        -- An enum's name can be its table too, whose methods are not its own.
        if let .type t ← look (.thing on) then if Builtin.hasStatic t x then return ← ofType t x
        let t ← look (.type on)
        if t matches .func .. then if x == Front.Word.bind then
          return { target := .bind, params := List.replicate given .void, least := given, result := .void, waits := true }
        if let .packedScene u := t then if x == Front.Word.instantiate then
          return { ← ofEntries c n spot [Builtin.instantiated u.ty] (some t.ty) (given - named) with makes := .delivered }
        ofEntries c n spot (Builtin.methods t.ty x) (some t.ty) given
    | none =>
      if let some w := wrapOf x then
        if given != 1 then .refuse (.argCount 1 (some 1) given) (c.at_ n)
        return { target := .wrap w, params := [.void], least := 1, result := .void, waits := true }
      if x = Front.Word.preload then ofEntries c n spot (← Engine.preload c args).toList none given
      else ofEntries c n spot (Builtin.called x given (← Engine.aroundCalled x args)) none given (x = Front.Word.len)
  | .host _ _ (.method _) => missing c n "engine"
  | _ => value
where
  wrapOf (x : NameId) : Option Wrap :=
    if x = Front.Word.Some then some .some else if x = Front.Word.Ok then some .ok else if x = Front.Word.Err then some .err else none
  /-- A function that the type `t` has by itself. -/
  ofType (t : Front.Named) (x : NameId) : Judge St Callee := do
    if x = Front.Word.try_from then
      let u ← Written.put c.site.piece base t []
      cap_2_7_2_1 c.Δ ⟨c.site.piece, .name base⟩ u .toVariant
      ofEntries c n (.name base) [.plain [.variant] _ (Builtin.of1 (Library.value_decode · u) (.arg 0))] none args.length
    else ofEntries c n (.name base) (Builtin.statics t x {}) none args.length
  /-- With one argument its type says what that means (§3.1.2). The others are the engine's own. -/
  bare (b : Builtin) (given : Nat) : Judge St Callee := do
    if given = 1 then
      -- Of a packed array the engine puts the items into a new one.
      let packed := (Builtin.Host.create b (← .fact (.builtin b))).filter fun e => match e.params [] with
        | [.builtin p] => p.elem?.isSome
        | _ => false
      ofEntries c n ((args.head?.map (.node ·.node)).getD (.node n)) (packed.map ({ · with exact := true }) ++ Builtin.explicit (.builtin b)) none given false true
    else ofEntries c n (.node n) (Builtin.Host.create b (← .fact (.builtin b))) none given
  /-- It has a value. A function value is called by its method `call` (§3.3 point 1). -/
  value {α : Type} : Judge St α := do
    match ← Read.valueOf c n t on on.isNone with
    | some f => .refuse (.notCallable f.type.ty) (c.at_ base)
    | none => missing c n "calls"

/-- The arguments go with the parameters, by number and by name. `damaged`: the parser has
skipped something among them. -/
def counted (k : Callee) (args : List Given) (damaged : Bool) : Judge St Callee := do
  match k.target with
  | .build .. =>
    named k (if damaged then args.filter (·.name.isSome) else args) []
    let left := k.fields.filter fun (x, optional) => !optional && !args.any (·.name.any (·.1 == x))
    if !left.isEmpty && !damaged then .refuse (.missingFields (left.map (·.1))) (c.at_ n)
    return k
  | target =>
    let names := args.filterMap (·.name)
    if let ((x, at_) :: _, .nothing) := (names, k.makes) then .refuse (.namedArg x none) ⟨c.site.piece, .name at_⟩
    let given := args.length - names.length
    if !damaged && (given < k.least || (k.rest.isNone && given > k.params.length)) then
      .refuse (.argCount k.least (if k.rest.isNone then some k.params.length else none) given) (c.at_ n)
    return { k with sets := ← setting k.result names [] }
where
  /-- The members of a new `t` with these names, and what goes there. -/
  setting (t : View) : List (NameId × UInt32) → List NameId → Judge St (List (NameId × View))
    | [], _ => pure []
    | (x, at_) :: xs, seen => do
      if seen.contains x then .refuse (.duplicate x) ⟨c.site.piece, .name at_⟩
      let (_, u) ← Dest.named c at_ t x
      return (x, u) :: (← setting t xs (x :: seen))
  /-- Each has the name of a field, and each field one. -/
  named (k : Callee) : List Given → List NameId → Judge St Unit
    | [], _ => pure ()
    | g :: gs, seen => match g.name with
      | none => .refuse (.unnamedField (k.fields.map (·.1))) (c.at_ g.node)
      | some (x, at_) => do
        if !k.fields.any (·.1 == x) then .refuse (.namedArg x (some (k.fields.map (·.1)))) ⟨c.site.piece, .name at_⟩
        if seen.contains x then .refuse (.duplicate x) ⟨c.site.piece, .name at_⟩
        named k gs (x :: seen)

end

/-! ## Its code -/

/-- Operands of any type as the receivers of an entry, which wants these types. -/
def receivers (c : Cx) (n : UInt32) (on : Option Any) : (ts : List Ty) → W (Option (Vals ts))
  | [] => return some .nil
  | [t] => do
    let some on := on | return none
    return (← Read.asIs c n t on).2.checked t |>.map (.cons · .nil)
  | _ => return none

/-- The fields `ds` of the types `ts`: what the arguments give, in the order of the
declaration, and the default of the others. The arguments have all run before. -/
def filled (c : Cx) (n : UInt32) (names : List NameId) (args : List (Given × Option Any)) : List DeclId → (ts : List Ty) → W (Option (Vals ts))
  | [], [] => return some .nil
  | d :: ds, t :: ts => do
    let given := args.find? fun (g, _) => g.name.map (·.1) == names.head?
    let v ← match given with
      | some (_, x) => pure (x.bind fun x => x.2.checked t)
      | none => some <$> (Rows.call d .default none { req := [], result := t } [] c.N).run c.N .nil (c.loc n)
    let rest ← filled c n names.tail args ds ts
    return do return .cons (← v) (← rest)
  | _, _ => return none

/-- Before a direct call on the object `on`, a `C` of the class `p`: the script instance that the
reference was formed with is still there (§4.2.2 point 2). A slot asks that itself. -/
def lives (N : Names) (p : DeclId) (C : Ty) (on : Any) (loc : CoreK.Loc) : W Unit := do
  let f : Form [on.1] .void := .case
    (.row (fun N => reading N (Rows.key `alive p) fun _ => Rows.bindingLive p C) (.cons (.arg 0) .nil)) (fun _ => .bool)
    (.raise "BindingTerminated" (.cons .unit .nil))
  let _ ← f.run N loc (.cons on.2 .nil)

/-- The call to `k`, with the object or value before the dot, or `self`, and the arguments,
each of the type that its place wants. `none` if one of them is a gap. -/
def start (c : Cx) (n : UInt32) (k : Callee) (on : Option Any) (args : List (Given × Option Any)) : W (Option (Val k.result.ty)) := do
  let N := c.N
  let loc := c.loc n
  let xs := (args.filter (·.1.name.isNone)).map (·.2)
  let ts := ((List.range xs.length).filterMap fun i => k.param i).map TyN.ty
  let fixed := k.params.map TyN.ty
  let sig (r : Ty) : Rows.Sig := { req := fixed.take k.least, opt := fixed.drop k.least, rest := k.rest.map TyN.ty, result := r }
  match k.target with
  | .static d ensure =>
    let some vs := Vals.of xs ts | return none
    if let some C := ensure then let _ ← (Rows.ensure C N).run N .nil loc
    some <$> (Rows.call d .entry none (sig k.result.ty) ts N).run N vs loc
  | .direct d C =>
    let some vs := Vals.of xs ts | return none
    let some on := on | return none
    let on ← match C with
      | .cls (.script p) _ =>
        let on ← Rows.place N C true loc on
        if !c.live || (← get).epoch != 0 then lives N p C on loc
        pure on
      | _ => pure on
    some <$> (Rows.call d .entry (some on.1) (sig k.result.ty) ts N).run N (.cons on.2 vs) loc
  | .method d p C =>
    let some vs := Vals.of xs ts | return none
    let some on := on | return none
    let on ← Rows.place N C true loc on
    some <$> (Rows.call d (.slot `call p C) (some on.1) (sig k.result.ty) ts N).run N (.cons on.2 vs) loc
  | .create { cls := .script p, .. } =>
    let some vs := Vals.of xs ts | return none
    some <$> (Rows.call p .create none (sig k.result.ty) ts N).run N vs loc
  | .build fields tag =>
    let some vs ← filled c n (k.fields.map (·.1)) args fields fixed | return none
    some <$> (Rows.make fixed k.result.ty ((tag.map N.field).getD "")).run N vs loc
  | .oneOf [e] =>
    let known := (on.bind fun on => e.known on.1).getD []
    let some f := e.form known xs.length | return none
    let some vs := Vals.of xs (Builtin.spread e.rest (e.params known) xs.length) | return none
    let some rs ← receivers c n on (e.receiver known) | return none
    return (← f.run N loc (rs.append vs)).checked k.result.ty
  | _ => return none

/-- The whole call. In the order of the source, the arguments with names go to the members `sets` of the
object that it has made. -/
def write (c : Cx) (n : UInt32) (k : Callee) (on : Option Any) (args : List (Given × Option Any)) (sets : List Dest := []) : W (Option (Val k.result.ty)) := do
  let some made ← start c n k on args | return none
  if k.makes = .nothing then return some made
  for (d, _, a) in sets.zip (args.filter (·.1.name.isSome)) do
    match a with
    | some a => d.write c n ⟨_, made⟩ a
    | none => lost n ()
  if k.makes = .plain then return some made
  some <$> (Rows.deliver k.result.ty c.N).run c.N (.cons made .nil) (c.loc n)

/-! ## The steps -/

/-- What the call `n` of the thing at `base` goes to. -/
def callee (c : Cx) (n base : UInt32) (on : Option UInt32) (super damaged : Bool) (args : List Given) : Step :=
  Step.calls n do
    let t ← look (.thing base)
    counted c n (← ofThing c n t base on super (args.map (·.toArg)) (args.filter (·.name.isSome)).length) args damaged

/-- The argument `g`, which stands at the place `i` of the call `n`. `m` works it out. It
becomes what its place wants, or waits where the signature is not chosen yet. -/
def argument (c : Cx) (n : UInt32) (i : Nat) (g : Given) (m : Step) : Step :=
  let goal : Judge St (Option View) := do
    -- As with the `int` of `func(int) -> U`.
    return ((← look (.callee n)).param i (g.name.map (·.1))).filter fun t => t ≠ .void && (g.partly || Infer.settled t.ty)
  (Step.want g.node goal).seq <| m.seq <|
    (Step.tells do ByName.argument c n i g.toArg (← look (.callee n)).meant).seq <|
    .by_ g.node n (fun k => if k.waits && !k.alone then .mark g.node else c.value g.node) fun k {v s r} h => by
      split
      · exact Step.only_mark _ h
      · exact Step.only_deliver _ _ _ h

/-- The call of the one signature that was found, once its arguments have run. -/
def written (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) : Step where
  run v s :=
    let xs := s.anys (args.map (·.node))
    let r := match on with | some on => (s.anys [on]).head?.join | none => c.self
    let found : Judge St ((t : View) × { k : Callee // k.result = t } × List Dest) := do
      let k ← look (.callee n)
      let names := if k.makes = .nothing then [] else args.filterMap (·.name)
      return ⟨k.result, ⟨k, rfl⟩, ← names.mapM fun (x, at_) => (·.1) <$> Dest.named c at_ k.result x⟩
    Step.wrote n s (found.run v s) fun _ (⟨k, h⟩, sets) => do return h ▸ (← write c n k r (args.zip xs) sets)
  keeps m l := Step.wrote_le l n _ _ (fun _ e => Judge.known _ m l e) (Judge.quiet _ m l)

/-- One of the signatures `es` at the type of the receiver, for the arguments `ss`. What the
types of the receiver leave open, the arguments tell, and then the place of the call. -/
def candidates (c : Cx) (n : UInt32) (on : Option Ty) (ss : List Shape) : List Builtin.Entry → Judge St (List Choice.Candidate)
  | [] => pure []
  | e :: es => do
    let known := (on.bind e.known).getD []
    let count := e.vars - known.length
    let types : Option (List Ty) ←
      if count = 0 then pure (some known)
      else
        let opened := known ++ (List.range count).map fun i => Infer.opened n (known.length + i)
        -- A literal that is compared with a known type is made for it: `xs.find([1])` (§3.5.1).
        let ss := (ss.zip (Builtin.spread e.rest (e.params opened) ss.length)).map fun (s, p) =>
          if !(Operator.isLiteral s || s matches .none _) then s else
          let like : Builtin.Ask → Option Ty
            | .equals a b => if p = Infer.opened n a then known[b]? else if p = Infer.opened n b then known[a]? else none
            | _ => none
          match e.asks.findSome? like with
          | some t => .val s.at_ t.unnamed {}
          | none => s
        -- What is compared with a known type is one of it, if nothing else tells: `xs.find(Some([]))`.
        let like := e.asks.filterMap fun
          | .equals a b => if known.length ≤ a && b < known.length then some (Infer.Tell.to_ a (known.getD b .void))
            else if known.length ≤ b && a < known.length then some (Infer.Tell.to_ b (known.getD a .void)) else none
          | _ => none
        let tells := Infer.ofAll n (Builtin.spread e.rest (e.params opened) ss.length) ss ++ like
        if es.isEmpty then do
          let goal ← look (.goal n)
          let tells := match goal with
            | some t => if Infer.settled t.ty then tells ++ Infer.outward n (e.result opened) t.ty else tells
            | none => tells
          pure (some (known ++ (← Infer.solve c.where_ n [] ss tells known.length count)))
        else pure ((Infer.guess tells known.length count).map (known ++ ·))
    let more ← candidates c n on ss es
    return match types.bind fun ts => (e.form ts ss.length).map fun form =>
        ({ wants := _, gives := _, form, exact := e.exact, own := e.own, types := ts, asks := e.asks } : Choice.Candidate) with
      | some k => k :: more
      | none => more

/-- An array literal in the constructor of a packed array is that packed array, and not an array
to convert (§3.3 point 2). -/
def ofPacked (ss : List Shape) (ks : List Choice.Candidate) : List Choice.Candidate :=
  match ss with
  | [.array ..] => match ks.filter fun k => Builtin.isPacked k.gives && k.wants = [k.gives] with
    | [] => ks
    | same => same
  | _ => ks

/-- Where a function is wanted whose result nobody looks at, an async one goes to the signature for
one, and any other to that for its result, which can be none (§3.4.1). -/
def ofKind (c : Cx) (es : List Builtin.Entry) (ss : List Shape) : Judge St (List Builtin.Entry) := do
  if !es.any (·.bound) then return es
  match ss with
  | .val m f@(.func true ..) _ :: _ =>
    if !(← look (.trace m)).bound then .refuse (.mismatch f.ty (((es.filter (!·.bound)).flatMap (·.params [.void])).headD .void)) (c.at_ m)
    return es.filter (·.bound)
  | .val _ (.func false _ _ _ r) _ :: _ => return (es.filter (!·.bound)).map (·.at_ [r.ty])
  | _ => return (es.filter (!·.bound)).map (·.at_ [.void])

/-- A signature that is only for arguments of just its types goes first, and is none for others.
`null` has no type, and `int(null)` is one of a `Variant`. -/
def exactly (es : List Builtin.Entry) (ss : List Shape) : List Builtin.Entry :=
  if !es.any (·.exact) then es else
  let ts := ss.mapM fun | .val _ t _ => some t.ty | _ => none
  match ts.bind fun ts => es.find? fun e => e.exact && e.params [] = ts with
  | some e => [e]
  | none => if ss matches [.none _] then es else es.filter (!·.exact)

/-- The one of these signatures that takes the operands `ss` of the call `n` best, at the types that
they tell. `on` is the node of the value before the dot, the first operand of each. -/
def choice (c : Cx) (n : UInt32) (on : Option UInt32) (es : Judge St (CoreK.Spot × List Builtin.Entry)) (ss : List Shape) : Judge St ((t : View) × Operator.Ready ss t) := do
  let (spot, es) ← es
  let es := exactly (← ofKind c es (ss.drop on.toList.length)) (ss.drop on.toList.length)
  let recv ← match on with
    | some on => (some ·.ty) <$> look (.type on)
    | none => pure none
  let ks ← candidates c n recv (ss.drop on.toList.length) es
  let k ← Choice.choose c.where_ n (ofPacked ss (ks.map (·.bare ss))) ss (es.length ≤ 1 || ss matches [.array ..])
  asks c n spot k.types k.asks
  Operator.ready c n ss k

/-- The call of that signature. -/
def among (c : Cx) (n : UInt32) (on : Option UInt32) (args : List UInt32) (es : Judge St (CoreK.Spot × List Builtin.Entry)) : Step :=
  Step.parts n (on.toList ++ args) (α := Operator.Ready) (choice c n on es) fun _ _ a ps => a.run c n ps

/-- The signatures that the callee has, and where an error about its types stands. -/
def entries (n : UInt32) : Judge St (CoreK.Spot × List Builtin.Entry) := do
  let k ← look (.callee n)
  let .oneOf es := k.target | .stop (.syntax n)
  return (k.spot, es)

/-- The call of the signature that takes the arguments best. -/
def chosen (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) : Step := among c n on (args.map (·.node)) (entries n)

/-- `Some(x)` and its kin, which wait for their type. -/
def wrapped (w : Wrap) (n e : UInt32) : Step :=
  match w with
  | .some => .wraps n e (.some n) .some
  | .ok => .wraps n e (.ok n) .ok
  | .err => .wraps n e (.err n) .err

/-- The call itself, once its arguments have run. -/
def finish (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) : Step :=
  .by_ n n (fun k => match k.target with
      | .wrap w => wrapped w n ((args.head?.map (·.node)).getD n)
      | .bind => c.binds n (on.getD n) (args.map (·.node))
      | _ => if k.waits then chosen c n on args else written c n on args) fun k {v s r} h => by
    split
    · rename_i w _
      cases w <;> exact Step.only_wraps _ _ _ _ h
    · exact Step.only_parts _ _ _ _ h
    · split
      · exact Step.only_parts _ _ _ _ h
      · simp only [written]
        exact Step.only_wrote h (Step.wrote_form n s _ _)

end Check.Call
