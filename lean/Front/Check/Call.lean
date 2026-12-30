module

public import Front.Check.Read
public import Front.Check.Written
public import Front.Check.Tasks
public import Front.Check.Operator
public import Front.Check.Infer
public import Front.Check.ByName
public import Front.Check.Dest
public import Front.Check.Bind

public section

/-
Calls (§3.3). What a call goes to is found first (`callee`), so each argument knows what its
place wants. After checking the arguments, `finish` records the result type.
An argument error does not change the result type of a resolved call.

An operation of the language or the engine can have several signatures. Then the arguments are
looked at first, with the type that all signatures want at a place, if it is one, and one of
the signatures is chosen for them (`Front.Check.Choice`).

-/

namespace Check.Call
open Types CoreK Out Syntax
open Front (HostMember)
open Taken (asks received)

/-- What the source says of a lambda. -/
structure Lambda where
  /-- Each parameter by its node, whether it has a type, and whether it takes the rest. -/
  params : List (UInt32 × Bool × Bool)
  by_    : Teller

/-- An argument as the source has it: the node of its value, what it is if it is a literal, and
its name with the node that writes it. -/
structure Given extends Engine.Arg where
  name : Option (NameId × UInt32) := none
  /-- What its place takes helps it, also where that is known only in part: a lambda, and `f.bind(x)`. -/
  partly : Bool := false
  lambda : Option Lambda := none
  nested : Bool := false
  deriving Inhabited

/-! ## What it goes to -/

section
variable (c : Cx) (n : UInt32)

/-- The call is right in itself, but this checker cannot do it yet. -/
def missing {α : Type} (part : String) : Judge St α := Check.unwritten part (c.at_ n)

/-- The function or method `d` of a script. A static method on a value is
selected by the class of that value (§2.6.3 point 2). -/
def ofFunction (d : DeclId) (e : Front.Decl) (args : List View) (super : Bool) (on : Option UInt32 := none) : Judge St Callee := do
  let own := e.typeParams.length
  let count := (← paramsAt d).length
  if ← Read.omits on then missing c n "calls"
  let infers := args.length != count
  let outer := args
  let args := if infers then outer ++ (List.range own).map fun i => (Infer.opened n i).unnamed else args
  if super && !e.body then
    let some name := e.name | .stop (.syntax n)
    .refuse (.noBody name) (c.at_ n)
  let (s, fn) ← Read.scriptFunction d e args
  let some p := e.parent | .stop (.syntax n)
  let some o ← decl? p | .stop (.syntax n)
  let target : Target ← match o.kind with
    | .struct_ => pure (.structMethod fn e.static)
    | .iface => pure (.method p fn)
    | _ =>
      if !e.static then pure (if super then .direct p fn else .method p fn)
      else do
        let chosen ← match on with
          | none => if super then pure false else c.selectsStatic p
          | some m => do pure !((← look (.thing m)) matches .type _)
        pure (.static p fn chosen)
  return { target, params := s.req ++ s.opt, least := s.req.length, rest := s.rest, result := callResult s.async s.ret
           waits := infers, infers := if infers then some { decl := d, outer, super } else none }

/-- What is made of fields with names, those of the struct or the case `d`. -/
def ofFields (d : DeclId) (args : List View) (tag : Option NameId) (result : View) : Judge St Callee := do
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

/-- A new object of the class `d` at the type arguments `args`, for which `init` runs. -/
def ofNew (d : DeclId) (args : List View) (init : Option (DeclId × List View)) : Judge St Callee := do
  let k : Callee := { target := .create d, params := [], least := 0, result := .cls (.script d) args, setsMembers := true }
  let some (m, args) := init | return k
  let some i ← decl? m | .stop (.syntax n)
  let (params, least, rest) ← Read.takes m args i.params 0
  return { k with params, least, rest }

/-- The method `x` changes the container `t` that it is called on, as the engine describes it. The language
gives them no method of its own that does. -/
def changes (t : View) (x : NameId) (method : Option Front.HostFunc) : Judge St Bool := do
  let kind : Option Builtin := match t with
    | .array _ | .builtin .bareArray => some .bareArray
    | .dict .. | .builtin .bareDict => some .bareDict
    | .builtin b => if b.elem?.isSome then some b else none
    | _ => none
  let some b := kind | return false
  if let some f := method then return f.changes
  match ← .fact (.hostMember (.builtin b) x) with
  | some (_, .method f) => return f.changes
  | _ => return false

/-- An operation of the language or the engine, if there is one that takes so many arguments. `all`:
where there are several, the error is that none takes these arguments, also if only one takes so
many. `changes`: it is a method that changes the container on which it is called. -/
def ofEntries (spot : CoreK.Spot) (es : List Builtin.Entry) (on : Option Ty) («given» : Nat) (alone : Bool := false) (all : Bool := false)
    (changes : Bool := false) : Judge St Callee := do
  let many (e : Builtin.Entry) : Nat := (e.params (List.replicate e.vars .void)).length
  let fits := es.filter fun e => e.least ≤ given && (e.rest || given ≤ many e)
  -- The types that the receiver does not tell are open.
  let known (e : Builtin.Entry) : List Ty :=
    let ts := (on.bind e.known).getD []
    ts ++ (List.range (e.vars - ts.length)).map fun i => Infer.opened n (ts.length + i)
  if fits.any (·.extra == some .self) && c.lexicalObject.isNone then .refuse .noSelf ⟨c.site.piece, spot⟩
  match fits, es with
  | [], [] => missing c n "engine"
  | [e], _ =>
    if all && es.length > 1 then return open_ es
    let ts := known e
    let waits := !Infer.allSettled ts
    if !waits then discard <| asks c n spot ts none e.asks
    let ps := (e.params ts).map Ty.unnamed
    return { target := target [e], types := ts, spot, least := e.least, result := (e.result ts).unnamed, waits
             params := if e.rest then ps.dropLast else ps, rest := if e.rest then ps.getLast? else none }
  | [], [e] => .refuse (.argCount e.least (if e.rest then none else some (many e)) given) (c.at_ n)
  | [], e :: rest =>
    if all then return open_ es
    let least := rest.foldl (fun n x => min n x.least) e.least
    let most := if es.any (·.rest) then none else some (rest.foldl (fun n x => max n (many x)) (many e))
    .refuse (.argCount least most given) (c.at_ n)
  | fits, _ =>
    -- What the arguments are for, as far as all agree.
    let wants := (fits.filter fun e => !e.exact).map fun e => Builtin.spread e.rest (e.params (known e)) given
    let params := (List.range given).map fun i => match wants.map (·[i]?) with
      | some t :: ts => if ts.all (· == some t) then t.unnamed else .void
      | _ => .void
    return { open_ (if all then es else fits) with params, alone }
where
  /-- The arguments decide which of them it is. -/
  open_ (es : List Builtin.Entry) : Callee :=
    { target := target es, spot, params := List.replicate given .void, least := given, result := .void, waits := true }
  target (es : List Builtin.Entry) : Target :=
    let onValue := es.any fun e => !(e.receiver (List.replicate e.vars .void)).isEmpty
    .oneOf es (if !onValue then .unused else if changes then .changed else .read)

/-- A Callable local retains the signature shared by all incoming paths (§3.7.1). -/
def calledAs (on : UInt32) (t : View) : Judge St View := do
  if t == .builtin .bareCallable then return (← look (.trace on)).sig.getD t
  return t

def fromCallable {Γ : List Ty} (f : Ty) (a : Form Γ (.builtin .bareCallable)) : Form Γ f :=
  Builtin.promised "CastFailed" (Builtin.of1 (Library.func_from_callable f) a)

/-- What the thing `t` is called for with these arguments, the last `named` of which have names. `on` is
the node before the dot. -/
def ofThing (t : Thing) (base : UInt32) (on : Option UInt32) (super : Bool) (args : List Engine.Arg) (named : Nat := 0)
    (items : Bool := false) : Judge St Callee := do
  let given := args.length
  -- The name of what is called, and of a conversion its argument.
  let spot : CoreK.Spot := .name base
  -- Argument checking depends on the signature even when the origin of the receiver is unknown.
  let method (es : List Builtin.Entry) (of : View) (x : NameId) (f : Option Front.HostFunc) : Judge St Callee := do
    let writes ← changes of x f
    if writes then
      if let some receiver := on then
        if ← Judge.look (fun s : St => .ok ((s.slot receiver).trace.toOption.any (·.const))) then
          .report ⟨.notWritable .const, .code (c.at_ receiver), []⟩
    ofEntries c n spot es (some of.ty) given (changes := writes)
  let argOr : CoreK.Spot := (args.head?.map (.node ·.node)).getD (.node n)
  let explicit (t : Ty) : Judge St Callee := do
    if let .enum_ (.script d) _ := t then
      if !(← widen.plain (.script d)) then .refuse (.notCallable t) (c.at_ base)
    match Builtin.explicit t with
    | [] => .refuse (.notCallable t) (c.at_ base)
    | es => ofEntries c n argOr es none given
  match t with
  | .remote send =>
    let some m := on | .stop (.syntax n)
    let .decl d args ← look (.thing m) | .stop (.syntax n)
    let some e ← decl? d | .stop (.syntax n)
    let some name := e.name | .stop (.syntax n)
    let some (.script g shown types) ← openedBy (← walkBound) d e args (rpc := true) |
      .refuse (.notRpc name) ⟨c.site.piece, .name m⟩ [.code (← placeOf d)]
    let (params, least, rest) ← Read.takes g types shown.params 0
    let peer : List View := if send == Front.Word.rpc_id then [.builtin .int] else []
    return { target := .remote send (← .fact (.text name)), params := peer ++ params, least := peer.length + least, rest, result := .void }
  | .decl d args =>
    let some e ← decl? d | .stop (.syntax n)
    match e.kind with
    | .func =>
      if !super && e.name == some Front.Word._init then .refuse .initCall ⟨c.site.piece, .name base⟩
      ofFunction c n d e args super on
    | .case => match e.parent, e.name with
      | some p, some x =>
        if (← .fact (.members d)).isEmpty then value
        else if !(← Read.omits on) then ofFields d args (some x) (.enum_ (.script p) args)
        else
          let some o ← decl? p | .stop (.syntax n)
          let own := o.typeParams.length
          let outer := args.take (args.length - own)
          let all := outer ++ (List.range own).map fun i => (Infer.opened n i).unnamed
          return { ← ofFields d all (some x) (.enum_ (.script p) all) with
            waits := true, infers := some { decl := p, outer, super := false } }
      | _, _ => .stop (.syntax n)
    | _ => value
  | .type (.decl d args) =>
    let some e ← decl? d | .stop (.syntax n)
    match e.kind with
    | .struct_ =>
      let outer := args.map Ty.unnamed
      let all := outer ++ (List.range e.typeParams.length).map fun i => (Infer.opened n i).unnamed
      let k ← ofFields d all none (.struct_ d all)
      return if e.typeParams.isEmpty then k else { k with waits := true, infers := some { decl := d, outer, super := false } }
    | .enum_ => explicit (.enum_ (.script d) args)
    | _ => .refuse (.notCallable (.cls (.script d) args)) (c.at_ base)
  | .type (.type (.struct_ d args)) => ofFields d (args.map Ty.unnamed) none (.struct_ d (args.map Ty.unnamed))
  | .type (.type t) => match t with
    | .builtin b =>
      return { ← ofEntries c n argOr (Builtin.explicit t ++ Builtin.Host.create b (← .fact (.builtin b))) none given false true with
        meant := ByName.ofPair b args }
    | t => explicit t
  | .type .array => bare .bareArray given
  | .type .dict => bare .bareDict given
  | .type .packedScene | .type .result | .type .task | .type .settled | .type .void | .type (.cap _) => missing c n "names"
  | .new { cls := .engine k, .. } => return { ← ofEntries c n spot [.plain [] _ (Builtin.Host.new k)] none (given - named) with setsMembers := true }
  | .new { cls := .script d, args := of, init } =>
    let some e ← decl? d | .stop (.syntax n)
    if e.annotations.contains (← .fact (.name "abstract")) then .refuse (.abstractNew (.cls (.script d) (of.map TyN.ty))) (c.at_ n)
    if !(← Read.omits on) then return ← ofNew n d of init
    let own := e.typeParams.length
    let outer := of.take (of.length - own)
    let of := outer ++ (List.range own).map fun i => (Infer.opened n i).unnamed
    return { ← ofNew n d of (← nearestInit (← walkBound) (.script d) of) with waits := true, infers := some { decl := d, outer, super := false } }
  | .host (.cls (.engine k)) x (.method f) =>
    if super && f.virtual then .refuse (.noBody x) (c.at_ n)
    if !super && x = Front.Word._init then .refuse .initCall ⟨c.site.piece, .name base⟩
    if let some e ← Read.tried k x f then return ← ofEntries c n spot [e] none given
    if k = Front.Word.PackedScene && x = Front.Word.instantiate then
      return { ← ofEntries c n spot (Builtin.Host.ofClass k x f).toList none (given - named) with setsMembers := true }
    let of ← if f.static then pure .void else Engine.receiver c on
    let k ← ofEntries c n spot (Builtin.Host.ofClass k x f (← Engine.around c n k x f of on args)).toList none given
    return { k with meant := ← ByName.names c n f of args (isRpc x) }
  | .host (.builtin b) x (.method f) =>
    let of ← if f.static then pure (.builtin b) else Engine.receiver c on
    method (← Taken.ofHost b x f of).toList of x (some f)
  | .global x (.utility f) => ofEntries c n spot (Builtin.Host.utility (← .fact (.text x)) f given).toList none given
  | .language x => match on with
    | some on => do
        let x := if items then Front.Word.call else x
        -- An enum's name can be its table too, whose methods are not its own.
        if let .type t ← look (.thing on) then if Builtin.hasStatic t x then return ← ofType t x
        let t ← look (.type on)
        if x == Front.Word.call || x == Front.Word.callv then
          let f ← calledAs on t
          if let .func async _ _ _ r := f then
            if x == Front.Word.callv then
              if given != 1 then .refuse (.argCount 1 (some 1) given) (c.at_ n)
              return { target := .unpack, params := [.void], least := 1, result := callResult async r, waits := true }
            if t == .builtin .bareCallable then
              let es := (Builtin.methods f.ty x).filterMap fun e =>
                Builtin.Host.onView (.builtin .bareCallable) f.ty (fromCallable f.ty) (some e)
              return ← method es t x none
        if let (.signal _ ps, some op) := (t.ty, Builtin.connection? x) then
          return { target := .connection op ps, least := 1, result := (Builtin.connectionResult op).unnamed
                   params := if op == .connect then [.void, .builtin .int] else [.void] }
        if t matches .func .. then if x == Front.Word.bind then
          return { target := .bind, params := List.replicate given .void, least := given, result := .void, waits := true }
        if let .packedScene u := t then if x == Front.Word.instantiate then
          return { ← ofEntries c n spot (Builtin.ofScene u.ty x) (some t.ty) (given - named) with setsMembers := true }
        method (Builtin.methods t.ty x { self := c.lexicalObject.map TyN.ty }) t x none
    | none =>
      if let some w := wrapOf x then
        if given != 1 then .refuse (.argCount 1 (some 1) given) (c.at_ n)
        let inner := (← look (.goal n)).bind (wrapped w)
        return { target := .wrap w, params := [inner.getD .void], least := 1, result := .void, waits := true }
      if x = Front.Word.preload then ofEntries c n spot (← Engine.preload c args).toList none given
      else ofEntries c n spot (Builtin.called x given (← Engine.aroundCalled c x args)) none given (x = Front.Word.len)
  | .host _ _ (.method _) => missing c n "engine"
  -- Its read has said already what is wrong with a key of another type.
  | .key _ => .refuse (.notCallable (← look (.type base)).ty) (c.at_ base)
  | _ => value
where
  wrapOf (x : NameId) : Option Wrap :=
    if x = Front.Word.Some then some .some else if x = Front.Word.Ok then some .ok else if x = Front.Word.Err then some .err else none
  /-- What `e` is for in `Some(e)`, `Ok(e)` or `Err(e)`, where a `t` is wanted (§3.2.1). -/
  wrapped : Wrap → (t : View) → Option View
    | .some, .option t => some t
    | .some, _ => none
    | .ok, t => match t.peel.2 with | .result a _ => some a | _ => none
    | .err, t => match t.peel.2 with | .result _ b => some b | _ => none
  /-- A function that the type `t` has by itself. -/
  ofType (t : Front.Named) (x : NameId) : Judge St Callee := do
    if x = Front.Word.try_from then
      let ts ← match t with
        | .decl d outer => do
          let some e ← decl? d | .stop (.syntax n)
          if e.typeParams.isEmpty then pure [] else do
            let target ← Written.put c.site.piece base t ((List.range e.typeParams.length).map (Infer.opened base))
            let place ← Infer.place base (.result target (.struct_ Front.conversionError [])) (goal := n)
            Infer.decided c.where_ base d e.typeParams outer [] place
        | _ => pure []
      let u ← Written.put c.site.piece base t ts
      cap_2_7_2_1 c.Δ ⟨c.site.piece, (on.elim (.name base) .node)⟩ u .toVariant
      ofEntries c n (.name base) [.plain [.variant] _ (Builtin.of1 (Library.value_decode u) (.arg 0))] none args.length
    else if t matches .task && [Front.Word.of, Front.Word.all, Front.Word.any].contains x then
      return { target := .observe x, params := [.void], least := 1, result := .void, waits := true }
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
    match ← Read.valueOf c n t on with
    | some f => .refuse (.notCallable f.type.ty) (c.at_ base)
    | none => missing c n "calls"

/-- The arguments go with the parameters, by number and by name. `damaged`: the parser has
skipped something among them. -/
def counted (k : Callee) (args : List Given) (damaged : Bool) : Judge St Callee := do
  match k.target with
  | .build .. =>
    -- Each of them is a mistake of its own.
    let bare := if damaged then [] else args.filter (·.name.isNone)
    if !bare.isEmpty then .each (bare.map fun g => .refuse (.unnamedField (k.fields.map (·.1))) (c.at_ g.node))
    named k (args.filterMap (·.name)) []
    let left := k.fields.filter fun (x, optional) => !optional && !args.any (·.name.any (·.1 == x))
    if !left.isEmpty && !damaged then .refuse (.missingFields (left.map (·.1))) (c.at_ n)
    for t in k.params do c.where_.holds n t.ty
    return k
  | target =>
    let names := args.filterMap (·.name)
    if let ((x, at_) :: _, false) := (names, k.setsMembers) then .refuse (.namedArg x none) ⟨c.site.piece, .name at_⟩
    let given := args.length - names.length
    if !damaged && (given < k.least || (k.rest.isNone && given > k.params.length)) then
      .refuse (.argCount k.least (if k.rest.isNone then some k.params.length else none) given) (c.at_ n)
    return { k with sets := ← setting k.result names [] }
where
  /-- The members of a new `t` with these names, and what goes there. -/
  setting (t : View) : List (NameId × UInt32) → List NameId → Judge St (List (NameId × Setting))
    | [], _ => pure []
    | (x, at_) :: xs, seen => do
      if seen.contains x then .refuse (.duplicate x) ⟨c.site.piece, .name at_⟩
      let u ← Dest.named c at_ t x
      return (x, u) :: (← setting t xs (x :: seen))
  /-- Each has the name of a field, and each field one. -/
  named (k : Callee) : List (NameId × UInt32) → List NameId → Judge St Unit
    | [], _ => pure ()
    | (x, at_) :: xs, seen => do
      if !k.fields.any (·.1 == x) then .refuse (.namedArg x (some (k.fields.map (·.1)))) ⟨c.site.piece, .name at_⟩
      if seen.contains x then .refuse (.duplicate x) ⟨c.site.piece, .name at_⟩
      named k xs (x :: seen)

end

/-! ## The steps -/

/-- What the arguments whose places are open in `k` can tell, of each lambda first what it gives. -/
def toldBy (k : Callee) (args : List Given) : List Told :=
  args.zipIdx.flatMap fun (g, i) =>
    match (k.param i (g.name.map (·.1))).filter (!Infer.settled ·.ty) with
    | none => []
    | some t => match g.lambda, Infer.function? t with
      | some l, some (ts, rest, r) =>
        let entries := l.params.zipIdx.flatMap fun ((k, typed, isRest), i) =>
          let ps := if isRest then ts.drop i ++ rest.toList else (ts[i]? <|> rest).toList
          ps.map fun p => (k, typed, isRest, p)
        let (typed, bare) := entries.partition (·.2.1)
        { arg := g.node, by_ := l.by_, place := r, after := bare.map (·.2.2.2) }
          :: typed.map fun (k, _, isRest, p) => { arg := g.node, by_ := .param k isRest, place := p }
      | _, _ => [{ arg := g.node, place := t, by_ := if g.nested then .nested else .value }]

/-- `base` is the method `callv` of a function whose signature is known, which stands at `on`. -/
def takesItems (s : St) (base : UInt32) (on : Option UInt32) : Bool :=
  ((s.slot base).thing matches .ok (.language Front.Word.callv)) && on.any fun m => match (s.slot m).got.type, (s.slot m).trace with
    | .ok (.func ..), _ => true
    | .ok (.builtin .bareCallable), .ok trace => trace.sig.isSome
    | _, _ => false

/-- What the call `n` of the thing at `base` goes to. -/
def callee (c : Cx) (n base : UInt32) (on : Option UInt32) (super damaged : Bool) (args : List Given) (items : Bool := false) : Step :=
  Step.calls n do
    let t ← look (.thing base)
    let k ← counted c n (← ofThing c n t base on super (args.map (·.toArg)) (args.filter (·.name.isSome)).length items) args damaged
    return { k with told := toldBy k args, items }

/-- What works an argument out. -/
structure Work where
  node : UInt32
  step : Step
  /-- Of a lambda, the types that its parameters have written. -/
  written : Option Step := none

/-- A call at `T` can itself give an input for `T`. For places like `Both[T, U]`,
start with the call for which the other arguments leave the fewest types open. -/
def next (told : List Told) (done : List UInt32) (args : List Work) : Option Work :=
  let known := (Infer.lookedAt told done).flatMap (Infer.opens ·.place.ty)
  let depth (a : Work) : Nat := match told.find? (·.arg == a.node) with
    | none => 0
    | some t => match t.by_, t.place with
      | .nested, .param _ => 0
      | .nested, _ => 1 + ((Infer.opens t.place.ty).eraseDups.filter (!known.contains ·)).length
      | _, _ => Infer.depth told (told.length + 1) t.after
  args.minOn? depth

def pendingOpens (n : UInt32) (told : List Told) (args : List Work) : List Nat :=
  (told.filter fun t => !(t.by_ matches .param ..) && args.any (·.node == t.arg)).flatMap
    (fun t => (Infer.opens t.place.ty).filterMap fun (m, i) => if m == n then some i else none) |>.eraseDups

def nextReady (n : UInt32) (told : List Told) (done : List UInt32) (args : List Work) : Option Work :=
  let pending := pendingOpens n told args
  let ready := args.filter fun a =>
    match told.find? fun t => !(t.by_ matches .param ..) && t.arg == a.node with
    | none => true
    | some t =>
      let waits := (t.after.flatMap (Infer.opens ·.ty)).filterMap fun (m, i) => if m == n then some i else none
      !waits.any pending.contains
  next told done ready

def nextSCC (n : UInt32) (told : List Told) (args : List Work) : List Nat × List Work :=
  let pending := pendingOpens n told args
  let ofCall (ts : List View) : List Nat :=
    (ts.flatMap (Infer.opens ·.ty)).filterMap fun (m, i) => if m == n then some i else none
  let edges : List (Nat × Nat) :=
    (told.filter fun t => !(t.by_ matches .param ..) && args.any (·.node == t.arg)).flatMap fun t =>
      let ws := (ofCall t.after).filter pending.contains
      let ps := (ofCall [t.place]).filter pending.contains
      ws.flatMap fun w => ps.map (w, ·)
  let reach (rev : Bool) (start : Nat) : List Nat :=
    let rec go : Nat → List Nat → List Nat
      | 0, acc => acc
      | k + 1, acc =>
        let more := edges.filterMap fun (u, v) =>
          if rev then if acc.contains v && !acc.contains u then some u else none
          else if acc.contains u && !acc.contains v then some v else none
        if more.isEmpty then acc else go k (acc ++ more.eraseDups)
    go pending.length [start]
  let sccVars := match pending.find? fun v => (reach true v).all (reach false v).contains with
    | some v => reach true v
    | none => pending
  let sccArgs := args.filter fun a =>
    match told.find? fun t => !(t.by_ matches .param ..) && t.arg == a.node with
    | none => false
    | some t =>
      let ps := (ofCall [t.place]).filter pending.contains
      let ws := (ofCall t.after).filter pending.contains
      ps.any sccVars.contains && ws.all sccVars.contains
  (sccVars, if sccArgs.isEmpty then args else sccArgs)

/-- The argument `g`, which stands at the place `i` of the call `n`. `m` works it out. It
becomes what its place wants, or waits where the signature is not chosen yet. -/
def argument (c : Cx) (n : UInt32) (i : Nat) (g : Given) (m : Step) : Step :=
  let goal : Judge St (Option View) := do
    let k ← look (.callee n)
    let some t := k.param i (g.name.map (·.1)) | return none
    if t = .void then return none
    -- A peer's result fills a gap. Keep the type the argument gave on its own.
    if g.nested then
      if k.looking || k.exact.isEmpty then return some t
      if let some u ← Judge.look fun s : St => .ok (s.slot g.node).got.own then return some u
    let sub := if g.lambda.isSome then k.knownSubst else k.exact
    let t := if sub.isEmpty then t else t.subst sub
    if g.nested || Infer.settled t.ty then return some t
    -- As with the `int` of `func(int) -> U`.
    if !g.partly then return none
    let some goal ← look (.goal n) | return some t
    return some (t.subst (Infer.placed n k.result.ty goal.ty))
  (Step.want g.node goal).seq <| m.seq <|
    (Step.report do ByName.argument c n i g.toArg (← look (.callee n)).meant).seq <|
    .record g.node do
      if (← look (.callee n)).open_ then return .waits (← Step.shape g.node)
      return .made (← made c.where_ g.node)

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
        let ss ← (ss.zip (Builtin.spread e.rest (e.params opened) ss.length)).mapM fun (s, p) => do
          if !Operator.waits s && !Operator.writesNone s then return s
          let like : Builtin.Ask → Option Ty
            | .equals a b => if p = Infer.opened n a then known[b]? else if p = Infer.opened n b then known[a]? else none
            | _ => none
          match e.asks.findSome? like with
          | some t => return .val s.at_ (← Operator.beside c s t).unnamed {}
          | none => return s
        -- What is compared with a known type is one of it, if nothing else tells: `xs.find(Some([]))`.
        let like := e.asks.filterMap fun
          | .equals a b => if known.length ≤ a && b < known.length then some (Infer.Tell.to_ a (known.getD b .void))
            else if known.length ≤ b && a < known.length then some (Infer.Tell.to_ b (known.getD a .void)) else none
          | _ => none
        let tells := Infer.ofAll n (Builtin.spread e.rest (e.params opened) ss.length) ss ++ like
        if es.isEmpty then
          pure (some (known ++ (← Infer.solve c.where_ n [] ss (tells ++ (← Infer.place n (e.result opened))) known.length count)))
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

/-- A signature that is only for arguments of just its types goes first, and is none for others.
`null` has no type, and `int(null)` is one of a `Variant`. -/
def exactly (es : List Builtin.Entry) (ss : List Shape) : List Builtin.Entry :=
  if !es.any (·.exact) then es else
  let ts := ss.mapM Choice.alone
  match ts.bind fun ts => es.find? fun e => e.exact && e.params [] = ts with
  | some e => [e]
  | none => if ss matches [.none _] then es else es.filter (!·.exact)

/-- The one of these signatures that takes the operands `ss` of the call `n` best, at the types that
they tell. `of` is the type of the first operand, if that is what it is called on. An error about its types stands at `spot`. -/
def choice (c : Cx) (n : UInt32) (spot : CoreK.Spot) (es : List Builtin.Entry) (of : Option Ty) (ss : List Shape) :
    Judge St ((t : View) × Operator.Use ss t) := do
  let args := ss.drop of.toList.length
  let es := exactly es args
  let ks ← candidates c n of args es
  let k ← Choice.choose c.where_ n (ofPacked ss ks) ss (es.length ≤ 1 || ss matches [.array ..])
  let items ← asks c n spot k.types args.head? k.asks
  let peers := if k.asks.any (· matches .equals ..) then
    match of with
    | some (.array t) | some (.dict _ t) => [.void, t]
    | _ => []
    else []
  Operator.whole c n ss { k with items } (peers := peers)

/-- The signature `e` at the types `ts`, which the callee has settled for `given` arguments. They are what it wants already. -/
def settled (c : Cx) (n : UInt32) (e : Builtin.Entry) (ts : List Ty) («given» : Nat) (ss : List Shape) :
    Judge St ((t : View) × Operator.Use ss t) := do
  let some form := e.form ts given | .stop (.syntax n)
  Operator.whole c n ss (({ wants := _, gives := _, form } : Choice.Candidate).bare ss)

/-- The call of one of these signatures, which are called on nothing. -/
def among (c : Cx) (n : UInt32) (args : List UInt32) (es : List Builtin.Entry) : Step :=
  Step.parts n 0 args (choice c n (.node n) es none)

/-- The operation that the call `n` is, on the value of the node `on` before the dot, or on `self`, and on the arguments. -/
def chosen (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) (k : Callee) (es : List Builtin.Entry)
    (receiver : Receiver) : Judge St Chosen := do
  let first : Option Shape ← match receiver, on with
    | .unused, _ => pure none
    | _, some m => some <$> Step.shape m
    | _, none => pure (some (.val n c.view {}))
  let args := args.filter (·.name.isNone)
  let extra := match es with
    | [e] => (c.extraOperand e.extra).toList.map fun t => Shape.val n t {}
    | _ => []
  let ss := first.toList ++ extra ++ (← args.mapM fun g => Step.shape g.node)
  let ⟨t, use⟩ ← match k.waits, es with
    -- What is wrong with the source, the callee and the arguments have said.
    | false, [e] => (settled c n e k.types args.length ss).silent
    | _, es => do
      let of : Option Ty ← match first with
        | none => pure none
        | some (.val _ t _) => pure (some t.ty)
        | some _ => .stop (.syntax n)
      choice c n k.spot es of ss
  return ⟨ss, t, use⟩

/-- The call `n` of what `f` is, whose type arguments the arguments and the place of the call tell (§3.5.4).
From there on it is the call with these written out. -/
def inferred (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) (k : Callee) (f : Inferred) : Judge St Callee := do
  let some e ← decl? f.decl | .stop (.syntax n)
  let ss ← args.mapM fun g => Step.shape g.node
  let exact := k.exact.filterMap fun (p, t) => (Infer.openedAs n (.param p)).map (Infer.Tell.same · t.ty)
  let told := exact ++ (args.zip ss).zipIdx.flatMap fun ((g, s), i) =>
    (k.param i (g.name.map (·.1))).elim [] fun p => Infer.tells n p.ty s
  let place ← Infer.place n k.result.ty
  let ts ← Infer.decided c.where_ n f.decl e.typeParams (f.outer.map TyN.ty) ss (told ++ place)
  let all := f.outer ++ ts.map Ty.unnamed
  -- The number of the arguments has been checked, but not to which members those with names go.
  match e.kind, k.target with
  | .func, _ => ofFunction c n f.decl e all f.super on
  | .struct_, _ => counted c n (← ofFields f.decl all none (.struct_ f.decl all)) args true
  | .enum_, .build fields _ =>
    let params ← fields.mapM fun fd => Read.typeAt fd .value all
    counted c n { k with params, result := .enum_ (.script f.decl) all, waits := false, infers := none } args true
  | _, _ => counted c n (← ofNew n f.decl all (← nearestInit (← walkBound) (.script f.decl) all)) args true

def observation (c : Cx) (n : UInt32) (x : NameId) (args : List Given) : Judge St Chosen := do
  let [a] := args | .stop (.syntax n)
  let s ← Step.shape a.node
  let arg ← match s with
    | .array .. => pure none
    | _ => some <$> (do return (← decide c.where_ s none).type)
  let result ← match x, arg with
    | Front.Word.of, some (.signal names ps) => Judge.walk fun v => .ok (some (v.hier.awaited names ps))
    | _, _ => pure none
  let names := match result with | some (.record ns _) => ns | _ => []
  let [entry] := Builtin.ofTasks x { argument := arg.map TyN.ty, names }
    | .refuse (.mismatch (arg.map TyN.ty |>.getD .void) (.builtin .bareSignal)) (c.at_ a.node)
  let some form := entry.form [] 1 | .stop (.syntax n)
  let ⟨t, use⟩ ← Operator.whole c n [s] { wants := _, gives := _, form } (result.map .task)
  return ⟨[s], t, use⟩

/-- `f.callv(xs)` for an array that is there already, whose items become the arguments one by one (§3.3 point 1). An array says
of its items what they are, and those of a bare one are looked at as it runs. -/
def unpacked (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) : Judge St Chosen := do
  let (some m, [a]) := (on, args) | .stop (.syntax n)
  let f ← Step.shape m
  let .val _ receiver _ := f | missing c n "functions"
  let .func async req opt rest r ← calledAs m receiver | missing c n "functions"
  let xs ← Step.shape a.node
  let given := (← decide c.where_ xs none).type.ty
  let at_ := c.at_ a.node
  let change (s t : Ty) : Judge St (Option (How s t)) := convert { at_, Δ := c.Δ, is := s, wants := t } s t
  let ps := (req ++ opt).map TyN.ty
  let F : Ty := .mkFunc async (req.map TyN.ty) (opt.map TyN.ty) (rest.map TyN.ty) r.ty
  let result := (callResult async r).ty
  -- No array of these items gets past a parameter that takes none of them.
  let rec passing {s : Ty} (pass : (p : Ty) → Judge St (Option (Form [s] p))) : List Ty → Judge St (List (Builtin.Passing s))
    | [] => pure []
    | p :: ps => do
      let some form ← pass p | return []
      return { form } :: (← passing pass ps)
  let behind {s : Ty} (pass : (p : Ty) → Judge St (Option (Form [s] p))) (hows : List (Builtin.Passing s)) :
      Judge St (Option (Builtin.Passing s)) := do
    let (some w, true) := (rest, hows.length == ps.length) | return none
    return (← pass w.ty).map ({ param := w.ty, form := · })
  let form : (xs : Ty) → Judge St (Form [F, xs] result)
    | .array s => do
      let pass (p : Ty) := return (← change s p).map (·.unary)
      let hows ← passing pass ps
      if let some p := if hows.length < req.length then ps[hows.length]? else none then .refuse (.mismatch s p) at_
      pure (Builtin.callItems (Builtin.of1 (Library.array_duplicate s) (.arg 1)) req.length hows (← behind pass hows))
    | t => do
      let some h ← change t (.builtin .bareArray) | .refuse (.mismatch t (.builtin .bareArray)) at_
      let pass (p : Ty) : Judge St (Option (Form [.variant] p)) := return if ← received c p then some (receive "CallArgs" p) else none
      let hows ← passing pass ps
      if let some p := if hows.length < req.length then ps[hows.length]? else none then .refuse (.lacks p .native) at_
      let bare : Form [F, t] (.builtin .bareArray) := .on (.cons (.arg 1) .nil) h.unary
      pure (Builtin.callItems (Builtin.of1 (Library.array_duplicate .variant) (Builtin.of1 Builtin.asArray bare)) req.length hows (← behind pass hows))
  let call ← form given
  let k : Choice.Candidate := if receiver == .builtin .bareCallable then
      { wants := [.builtin .bareCallable, given], gives := result,
        form := .on (.cons (fromCallable F (.arg 0)) (.cons (.arg 1) .nil)) call }
    else { wants := _, gives := _, form := call }
  let ⟨t, use⟩ ← Operator.whole c n [f, xs] k (some (callResult async r))
  return ⟨[f, xs], t, use⟩

def openOneOf (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) (es : List Builtin.Entry)
    (receiver : Receiver) : Judge St (List Ty) := do
  let first : Option Operator.PrelimArg ← match receiver, on with
    | .unused, _ => pure none
    | _, some m => some <$> Operator.prelimArg m
    | _, none => pure (some (.shape (.val n c.view {})))
  let args := args.filter (·.name.isNone)
  let argShapes ← args.mapM fun g => Operator.prelimArg g.node
  let onTy : Option Ty := match first with
    | some (.shape (.val _ t _)) => if Infer.settled t.ty then some t.ty else none
    | _ => none
  let mut results : List Ty := []
  for e in es do
    let maxArgs := (e.params (List.replicate e.vars .void)).length
    if args.length < e.least || (!e.rest && args.length > maxArgs) then continue
    let known := (onTy.bind e.known).getD []
    let opened := known ++ (List.range (e.vars - known.length)).map fun i => Infer.opened n (known.length + i)
    let extra := (c.extraOperand e.extra).toList.map fun t => Operator.PrelimArg.shape (.val n t {})
    let ss := first.toList ++ extra ++ argShapes
    let ps := e.receiver opened ++ (c.extraOperand e.extra).toList.map TyN.ty ++ Builtin.spread e.rest (e.params opened) args.length
    if ps.length != ss.length then continue
    let mut ok := true
    for (s, p) in ss.zip ps do
      if !(← Operator.prelimMatches c s p (forCall := true) (exact := e.exact)) then
        ok := false
        break
    if !ok then continue
    let res := e.result opened
    if !Infer.settled res then return []
    if !results.contains res then results := results ++ [res]
  return results

/-- Record the operation and the result once the arguments are known. `Some`, `Ok` and `Err` can wait
for a target type. Where the callee has settled the signature, an error in an argument leaves the result known. -/
def finish (c : Cx) (n : UInt32) (on : Option UInt32) (args : List Given) : Step :=
  Step.on (fun s => (s.slot n).callee) fun
    | .error r => .record n (.stop r)
    | .ok k =>
      if let some f := k.infers then
        let taken : List Step := args.zipIdx.map fun (g, i) => c.valueFor g.node (do return (← look (.callee n)).param i (g.name.map (·.1))) .stay
        (Step.calls n (inferred c n on args k f)).seq <|
          -- Where the call is only looked at, whoever checks it asks for the form that they have now (`Infer.known`).
          (if c.inside.gives.isNone then Step.stay else Step.each taken).seq <|
          .typed n (do return (← look (.callee n)).result)
      else match k.target with
      | .wrap w => .record n do
        let e ← Step.shape ((args.head?.map (·.node)).getD n)
        return .waits (match w with
          | .some => .some n e
          | .ok => .ok n e
          | .err => .err n e)
      | .bind => Bind.step c n (on.getD n :: args.map (·.node))
      | .connection op ps =>
        (Step.chooses n 0 do
          let some m := on | .stop (.syntax n)
          let ss ← (m :: args.map (·.node)).mapM Step.shape
          let _ :: .val _ f _ :: _ := ss | .stop (.syntax n)
          let form := Builtin.connectionForm op ps f.ty (args.length == 2)
          let ⟨t, use⟩ ← Operator.whole c n ss { wants := _, gives := _, form }
          return ⟨ss, t, use⟩).seq (.typed n (pure k.result))
      | .unpack => (Step.chooses n 0 (unpacked c n on args)).seq (.typed n (pure k.result))
      | .observe x =>
        (Step.chooses n 0 (observation c n x args)).seq <|
          .typed n (do return (← look (.chosen n 0)).type)
      | .oneOf es receiver =>
        if c.inside.gives.isNone && k.waits then
          Step.on id fun s =>
            let recvOpen := match receiver, on with
              | .unused, _ => false
              | _, some m => Operator.hasPrelim s m
              | _, none => !Infer.settled c.view.ty
            let argOpen := args.any fun g => g.name.isNone && Operator.hasPrelim s g.node
            if recvOpen || argOpen then
              Step.put (openOneOf c n on args es receiver) fun res s =>
                match res with
                | .ok [t] => s.put n { s.slot n with got := .val t.unnamed, choices := [] }
                | .ok rs => s.put n { s.slot n with got := .no (.syntax n), choices := rs }
                | .error r => s.put n { s.slot n with got := .no r, choices := [] }
            else
              (Step.chooses n 0 (chosen c n on args k es receiver)).seq <|
                .typed n (return (← look (.chosen n 0)).type)
        else
          (Step.chooses n 0 (chosen c n on args k es receiver)).seq <|
            .typed n (if k.waits then return (← look (.chosen n 0)).type else pure k.result)
      | _ => .typed n (pure k.result)

end Check.Call
