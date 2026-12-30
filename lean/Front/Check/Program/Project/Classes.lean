module

public import Front.Check.Program.Project.Solve
public import Front.Check.Program.Project.Exports
public import Front.Check.Program.Project.Properties
public import Front.Check.Scene
public import Front.Check.FoldRow

public section

/-
The classes and interfaces of the scripts as their programs are written from them (`Front.Check.Program.Class`): what each declares
itself, and what its objects have in the slots of all that stands above it.

This rests on declarations of other files too. Where one of those has an error, or a conversion is not there that the rules on
overriding promise, a class lacks something. Then there is a reason in its place (`Described.why`), and no program is written
from the class or from one below it.
-/

namespace Front.Check.Program
open Types Out

/-! ## What other files see -/

section
variable (v : DeclView)

mutual

def constText : ConstVal → String
  | .later => "later"
  | .none => "None"
  | .some x => s!"Some({constText x})"
  | .bool b => toString b
  | .int n => toString n
  | .float bits => s!"float({bits})"
  | .string s => s.quote
  | .stringName s => s!"&{s.quote}"
  | .nodePath s => s!"^{s.quote}"
  | .value t => s!"{builtinText t}()"
  | .enum_ e n => s!"{v.shown none (.enum_ e [])}({n})"
  | .ok x => s!"Ok({constText x})"
  | .err x => s!"Err({constText x})"
  | .fields d xs => s!"{v.shownDecl none d []}({commas (constTexts xs)})"
  | .resource file => s!"preload({(v.fact (.path file)).quote})"
  | .object i => s!"object({i})"
  | .array of xs => s!"{(of.map (v.shown none)).getD ""}[{commas (constTexts xs)}]"
  | .dict of kvs => s!"{(of.map fun (k, t) => v.shown none k ++ ": " ++ v.shown none t).getD ""}\{{commas (pairTexts kvs)}}"
  | .parts t xs => s!"{builtinText t}({commas (constTexts xs)})"
  | .preload t path => s!"preload({path.quote}): {v.shownTy none t}"
  | .script d => s!"script({v.shownDecl none d []})"

def constTexts : List ConstVal → List String
  | [] => []
  | x :: xs => constText x :: constTexts xs

def pairTexts : List (ConstVal × ConstVal) → List String
  | [] => []
  | (k, x) :: rest => s!"{constText k}: {constText x}" :: pairTexts rest

end

/-- What a constant is another name for. -/
def namedText : Named → String
  | .type t => v.shownTy none t
  | .decl d outer => v.shownDecl none d (outer.map (v.shownTy none))
  | .array => "Array"
  | .dict => "Dictionary"
  | .packedScene => "PackedScene"
  | .result => "Result"
  | .task => "Task"
  | .settled => "Settled"
  | .void => "void"
  | .cap c => reprStr c

/-- What the declaration `d` tells whoever uses it. Of a body, a default and an initial value it tells only that they are
there. The names of parameters matter to a signal alone (§3.4.3). -/
def declText (d : DeclId) (e : Decl) : String :=
  let type (p : Part) : String := ((v.item (.type d p)).map (v.shown none)).getD "?"
  let marks := ([(e.pub, "pub"), (e.static, "static"), (e.async, "async"), (e.init, "init"), (e.body, "body"),
    -- Whether its entry counts as a layer of calls depends on which kind it is (`Emit.Callee.getter`).
    (e.getter == some .inline, "get"), (e.getter matches some (.named _), "get="),
    (e.setter == some .inline, "set"), (e.setter matches some (.named _), "set=")].filter (·.1)).map (·.2)
  let notes := ((e.annotations.map v.text).filter (· != "warning_ignore")).map ("@" ++ ·)
  let params := e.params.zipIdx.map fun (p, i) =>
    let name := if e.kind == .signal then (p.name.map v.text).getD "" ++ ": " else ""
    s!"{if p.rest then "..." else ""}{name}{type (.param i)}{if p.optional then " = ..." else ""}"
  let ends : List String := match e.kind with
    | .func => ["->", type .result]
    | .var | .field => [type .value]
    | .case => [match v.item (.const d) with | .value x => constText v x | _ => ""]
    | .const => match v.item (.alias d none) with
      | .named n => ["is", namedText v n]
      | _ => [type .value, match v.item (.const d) with | .value x => constText v x | _ => ""]
    | _ => []
  " ".intercalate <| [v.pathText d, reprStr e.kind] ++ marks ++ notes ++ e.typeParams.map v.text ++ [args params] ++ ends

/-- `Class.surface` of `m`, one of the declarations `made` of its file. A class or an interface in it is there by its own line,
and has a text of its own for what is in it. `missing` are the variables that it asks a value for (`Check.asksOf`). That and
what its construction leaves without one (`Item.required`) decide in other files whether a `new` or a scene gives enough. So
the text can change with nothing but the code of an accessor. -/
def surfaceOf (made : List Made) (m : Made) (missing : List String) : String :=
  let sorted (ss : List String) : List String := ss.mergeSort (· ≤ ·)
  let above := match m.decl.kind with
    | .iface => sorted ((v.item (.iface m.id)).says.parents.map fun p => v.shownTy none p.ty)
    | _ =>
      let up := (v.item (.cls m.id)).says
      v.shownTy none up.base.ty :: sorted (up.implements.map fun p => v.shownTy none p.ty)
  let related := [Part.parent, .owner].map fun p => ((v.item (.type m.id p)).map (v.shown none)).getD ""
  let left := sorted ((v.item (.required m.id)).map fun d => v.shownDecl none d [])
  let inside := made.filter fun k => homeOf v k.id == some m.id
  "\n".intercalate <| declText v m.id m.decl :: " ".intercalate (above ++ related) ::
    s!"missing [{commas (sorted missing)}] left [{commas left}]" :: sorted (inside.map fun k => declText v k.id k.decl)

end

/-! ## A class by itself -/

/-- Those that are there, and why the others are not. -/
def parted {α : Type} (xs : List (Except Reason α)) : List α × List Reason :=
  (xs.filterMap (·.toOption), xs.filterMap fun | .error why => some why | .ok _ => none)

def isMarked (v : DeclView) (e : Decl) (note : String) : Bool := (e.annotations.map v.text).contains note

/-- `asked` are the variables that its class asks a value for. -/
def memberOf (v : DeclView) (bodies : Check.Bodies) (asked : List DeclId) (d : DeclId) (e : Decl) (n : NameId) : Except Reason Member := do
  let some t := v.item (.type d .value) | .error (.item (.type d .value))
  let source ← Check.firstValue v d
  let first : Initial := match source with
    | .written => .written
    | .ready => .ready
    | .late | .missing => .empty
    | .default => .default
  let through (a : Option Accessor) : Option Through := a.map fun | .inline => .code | .named n => .func (v.text n)
  let reflect := Check.isShownTo v e
  let computed := reflect && e.getter.isSome && e.parent.any fun k => !Check.readsSlot bodies d (Check.accessorsIn v d k)
  return {
    decl := d, name := v.text n, type := t.ty, getter := through e.getter, setter := through e.setter, first
    reflect, computed, required := asked.contains d
    assemble := reflect && source == .missing && (t.ty matches .struct_ ..) }

def numbered? (v : DeclView) (d : DeclId) : Option Numbered := do
  let some { kind := .enum_, payload := false, typeParams := [], .. } := v.decl? d | none
  let .ok cases := ((Check.Read.numbers d).run v ()).1 | none
  return { decl := d, name := (← v.typeSym? d).text, cases }

def signatureOf (v : DeclView) (d : DeclId) (e : Decl) (n : NameId) : Except Reason Func := do
  let some s := v.sigView? d |
    .error (.item (((e.parts.map (Item.type d)).find? fun i => i.failed (v.item i)).getD (.type d .result)))
  return {
    toFuncSig := s.sig
    decl := d, name := v.text n, kind := if e.static then .static else .method, body := e.body
    typeParams := v.scopeIds d }

def dataType? (v : DeclView) (d : DeclId) : Option (Except Reason (DeclId × DataType)) := do
  let some { kind, payload, .. } := v.decl? d | none
  guard (kind == .struct_ || kind == .enum_ && payload)
  let name ← v.typeName? d
  let typeParams := v.scopeIds d
  let args : List Ty := typeParams.map .param
  let fields (o : DeclId) : Except Reason Fields := (v.membersOf o .field).mapM fun (x, f) => do
    let some t := v.item (.type f .value) | .error (.item (.type f .value))
    return { decl := f, name := v.text x, type := t.ty, written := (v.decl? f).any (·.init) }
  return do
    if kind == .struct_ then
      let funcs ← (v.membersOf d .func).mapM fun (n, m) => do
        let some e := v.decl? m | .error (.internal (declPlace v m))
        signatureOf v m e n
      return (d, { type := .struct_ d args, name, layout := .record (← fields d), funcs, typeParams })
    let cases ← (v.membersOf d .case).mapM fun (x, k) => do return (v.text x, ← fields k)
    return (d, { type := .enum_ (.script d) args, name, layout := .sum cases, typeParams })

def hostedSignal (v : DeclView) (d : DeclId) (e : Decl) (n : NameId) : Except Reason HostedSignal := do
  let some (.signal (some names) ps) := v.signalView? d |
    .error (.item (((e.parts.map (Item.type d)).find? fun i => i.failed (v.item i)).getD (.type d (.param 0))))
  return { decl := d, name := v.text n, names := names.map v.text, type := .signal () (ps.map (·.ty)) }

def rpcOf (v : DeclView) (owner : TypeName) (m : Made) : Option CoreK.HostRpc := do
  let i ← m.decl.annotations.idxOf? Word.rpc
  let .mk _ _ _ args ← m.body? (.annotation i)
  let .ok values := (argued v ⟨m.id, .annotation i⟩ Word.rpc args).1 | none
  let words := values.filterMap fun | .string s => some s | _ => none
  return {
    owner := (Sym.of owner .self).text, name := v.text (← m.decl.name)
    mode := (words.findSome? (Check.rpcModes.lookup ·)).getD 2
    callLocal := words.findSome? (Check.rpcCalls.lookup ·)
    transferMode := words.findSome? (Check.rpcTransfers.lookup ·)
    channel := values.findSome? fun | .int n | .enum_ _ n => some n | _ => none }

/-- A named enum has a single read-only dictionary, stored like any other container constant. -/
def storedTable? (v : DeclView) (e : Numbered) : Option Member := do
  let name := v.text (← (← v.decl? e.decl).name)
  let type : Ty := .dict (.builtin .string) (.enum_ (.script e.decl) [])
  let init ← frozenContainer? (declPlace v e.decl) type (Check.Read.enumTable e.decl e.cases)
  return { decl := e.decl, name, type, first := .constant init, required := false, reflect := false }

/-- Resource containers keep their paths at the value use (§6.6.3). -/
def storedConstant? (v : DeclView) (d : DeclId) (e : Decl) (n : NameId) : Option Member := do
  guard (e.kind == .const)
  let some t := v.item (.type d .value) | none
  let .value value := v.item (.const d) | none
  let at_ := declPlace v d
  guard (inlineConstant? at_ t.ty value).isNone
  let first : Initial := if !Check.Folding.ready value && holdsContainer value &&
      (frozenContainer? at_ t.ty value).isSome then .empty else .loaded
  return { decl := d, name := v.text n, type := t.ty, first, required := false, reflect := false }

def hostPublisher (v : DeclView) (c : DeclId) (isIface : Bool) (d : DeclId) (e : Decl) (f : Func) :
    Except Reason (Option DeclId) :=
  if isIface || f.kind != .method then pure none
  else if f.layered then pure (if e.body then some d else none)
  else
    let args : List View := (v.scopeIds c).map .param
    let run : Check.J Unit (Option DeclId) := do
      match ← Check.openedBy v.walkBound d e args with
      | some (.script m _ _) => return some m
      | some (.host _) => return some (← Check.firstOf v.walkBound d e args).1
      | _ => return none
    (run.run v ()).1

/-- The function `d` of the class `c`, or of the interface `c`. -/
def funcOf (v : DeclView) (c : DeclId) (isIface : Bool) (d : DeclId) (e : Decl) (n : NameId) : Except Reason Func := do
  let f ← signatureOf v d e n
  let kind : FuncKind := if e.isInit then .init else if e.isStaticInit then .staticInit else f.kind
  let f := { f with kind }
  if (← hostPublisher v c isIface d e f) != some d then return f
  return { f with publish := some fun t => (Check.asCallable t).map fun ⟨_, how⟩ => { form := how.unary } }

/-- The class or interface `m` of the file `path`, whose declarations are `made` and whose groups of exports `headings`, but for
what its objects have in slots. Then the exported variables without a row, and why something else is not there. -/
def classOf (defaults : DeclId → ConstVal) (v : DeclView) (bodies : Check.Bodies) (path : String) (made : List Made) (headings : List Exports.Note) (m : Made) :
    Option (Class × List DeclId × List Reason) := do
  let d := m.id
  let isIface := m.decl.kind == .iface
  let bound := v.classDepth (.script d) + 1
  let named : List (DeclId × Decl × NameId) := (v.fact (.members d)).filterMap fun k => do
    let e ← v.decl? k
    return (k, e, ← e.name)
  let (asks, whyAsks) := parted ((named.filter fun (_, e, _) => e.kind == .var && isIface).map fun (k, e, n) => askedOf v k e n)
  let (ofClass, vars) := (named.filter fun (_, e, _) => e.kind == .var && !isIface).partition (·.2.1.static)
  let (asked, whyAsked) := Check.asksOf v bodies d
  let (ofItself, whyItself) := parted (ofClass.map fun (k, _, _) => return (k, ← Check.asks v bodies d k))
  let (members, whyMembers) := parted (vars.map fun (k, e, n) => memberOf v bodies asked k e n)
  let inheritedReads := ((Check.classesFrom v v.walkBound d []).1.tail.flatMap (Check.variablesOf v)).filterMap fun x => do
    let e ← v.decl? x
    guard (e.getter.isSome && Check.isShownTo v e && Check.readsSlot bodies x (Check.accessorsIn v x d))
    return v.text (← e.name)
  let (statics, whyStatics) := parted (ofClass.map fun (k, e, n) => memberOf v bodies ((ofItself.filter (·.2)).map (·.1)) k e n)
  let enums := (v.fact (.members d)).filterMap (numbered? v)
  let (values, whyValues) := parted ((v.fact (.members d)).filterMap (dataType? v))
  let constants := if isIface then [] else named.filterMap fun (k, e, n) => storedConstant? v k e n
  let needs := asked.filterMap fun k => do
    let e ← v.decl? k
    let owner ← e.parent
    if owner == d then none else return (k, (Sym.of (← v.typeName? owner) (.member (v.text (← e.name)))).text)
  let (funcs, whyFuncs) := parted ((named.filter (·.2.1.kind == .func)).map fun (k, e, n) => funcOf v d isIface k e n)
  let (signals, whySignals) := parted <| named.filterMap fun (k, e, n) =>
    if e.kind == .signal && isMarked v e "reflect" then some (hostedSignal v k e n) else none
  let name ← v.typeName? d
  let (properties, unshown) := exportsOf defaults v name d made headings
  let rpcs := made.filterMap fun m => if m.decl.parent == some d then rpcOf v name m else none
  let parent := if isIface then none else some (v.item (.cls d)).says.base.cls
  let bases := if isIface then [] else engineAbove v bound (.script d)
  let counts := bases.head? == some "Object" || bases.contains "RefCounted"
  let (initializer, whyInit) := if isIface then (none, []) else
    match ((Check.nearestInit (σ := Unit) v.walkBound (.script d) ((v.scopeIds d).map .param)).run v ()).1 with
    | .ok answer => (answer, [])
    | .error r => (none, [r])
  let startup := (funcs.find? (·.kind == .staticInit)).map (·.decl)
  return ({
    decl := d, name, path, outer := homeOf v d, display := v.shownDecl none d []
    typeParams := v.scopeIds d, parentArgs := if isIface then [] else (v.item (.cls d)).says.base.args
    parent, counts, initializer := initializer.map (·.1), initArgs := (initializer.map fun (_, args) => args.map (·.ty)).getD []
    startup, isAbstract := isMarked v m.decl "abstract"
    implements := (if isIface then (v.item (.iface d)).says.parents else (v.item (.cls d)).says.implements).map fun i => (i.iface, i.args)
    members, enums, values, signals, statics := enums.filterMap (storedTable? v) ++ constants ++ statics
    needs := needs.map Prod.fst, inheritedReads, funcs, asks, fills := [], properties, rpcs
    surface := surfaceOf v made m (needs.map Prod.snd ++ (members.filter (·.required)).map (·.name)) }, unshown,
    whyValues ++ whyMembers ++ whyStatics ++ whyAsked ++ whyItself ++ whyAsks ++ whyFuncs ++ whySignals ++ whyInit)

/-! ## What it has in the slots above it -/

/-- What the objects of `c` have in the slot of `g`, which `k` declares: the nearest function of its name. None if there is
none with a body. `askedArgs` are the type arguments that `k` has for `c`. -/
def fillOf (v : DeclView) (cs : Classes) (c k : Class) (askedArgs : List Ty) (g : Func) : Option (Except Reason Fill) := do
  let (runsArgs, f) ← (cs.lineAt c).findSome? fun (h, args) => (h.funcs.find? (·.name == g.name)).map (args, ·)
  if !f.body then none
  -- Both in the type parameters of `c`. Those of an override are those of `g`, by their places (§2.6.3 point 1).
  let σ : Subst Unit := k.typeParams.zip askedArgs
  let asks := g.toFuncSig.subst σ
  let ofAsked : List Ty := (g.typeParams.drop k.typeParams.length).map .param
  let own := f.toFuncSig.subst (f.typeParams.zip (runsArgs ++ ofAsked))
  if own = asks then return .ok { asked := g.decl, askedArgs, runs := f.decl, runsArgs, adapt := none }
  let at_ := declPlace v c.decl
  let Δ := v.env c.decl ++ ((v.env g.decl).drop k.typeParams.length).map fun p =>
    { p with bound := { p.bound with uppers := p.bound.uppers.map (Upper.subst σ) } }
  return do
    let params ← match asks.rest, own.rest with
      | some wG, some wF =>
        (List.range (max asks.params.length own.params.length)).mapM fun i =>
          turned v at_ (asks.params[i]?.getD wG) (own.params[i]?.getD wF) Δ
      | _, _ =>
        asks.params.zipIdx.mapM fun (s, i) => match own.params[i]? <|> own.rest with
          | some t => turned v at_ s t Δ
          | none => .error (.internal at_)
    let rest ← match asks.rest, own.rest with
      | some wG, some wF => turned v at_ wG wF Δ
      | _, _ => pure none
    let result ← turned v at_ own.ret asks.ret Δ
    return { asked := g.decl, askedArgs, runs := f.decl, runsArgs, adapt := some { params, rest, result } }

/-- Whether an interface of `c` asks for a method that its engine class has and no script. Nothing here can say what is in that
slot. -/
def hostServes (v : DeclView) (cs : Classes) (c : Class) : Bool :=
  !c.isIface && !c.isAbstract && (cs.ifaces c).any fun i => i.funcs.any fun g => (cs.nearest? c g.name).isNone &&
    (v.fact (.hostMember (.cls (.engine (nativeBase v.hier (.script c.decl)))) (v.name g.name))).isSome

def fillsOf (v : DeclView) (cs : Classes) (c : Class) : List Fill × List Reason :=
  if c.isIface then ([], []) else
  let before : List (DeclId × List Ty) := match c.base.bind cs.find? with
    | some b => (cs.aboveAt b).map fun (k, args) => (k.decl, args.map (Ty.subst (b.typeParams.zip c.parentArgs)))
    | none => []
  parted <| (cs.aboveAt c).flatMap fun (k, args) =>
    let new := k.funcs.filter fun g => g.slotted && (c.funcs.any (·.name == g.name) || !before.contains (k.decl, args))
    new.filterMap (fillOf v cs c k args)

/-! ## All of them -/

structure Described where
  classes : Classes
  /-- Why something of a class is not in it. -/
  lacks   : Std.HashMap DeclId (List Reason)
  /-- The exported variables that have no row in `Class.properties`. That keeps their files from getting a program
  (`Scripts.limits`). -/
  unshown : List DeclId

/-- For `Classes.defaults`. What is not certain is not in it. -/
def Scripts.defaults (s : Scripts) (v : DeclView) (cs : Classes) : Std.HashMap DeclId DeclDefault :=
  (s.all.flatMap (·.made)).foldl (init := {}) fun all m =>
    let has (t : View) : Option Bool := ((Check.hasDefault [] t).run v {}).1.toOption
    let found : Option DeclDefault := do
      match m.decl.kind with
      | .struct_ =>
        unless ← has (.struct_ m.id []) do return .absent
        let (_, { layout := .record fs, typeParams, .. }) ← cs.values.get? m.id | none
        return .record typeParams fs
      | .enum_ => return if ← has (.enum_ (.script m.id) []) then .zero else .absent
      | _ => none
    (found.map (all.insert m.id ·)).getD all

/-- The classes of every file with a tree. -/
def Scripts.described (s : Scripts) (known : Known) : Described :=
  let v := s.view known
  let defaults := Exports.defaultsOf s v
  let found := (s.all.drop 1).flatMap fun script => match script.text with
    | .read _ nodes => (script.made.filter (·.decl.kind matches .cls | .iface)).filterMap
        (classOf defaults v known.body? script.path script.made (Exports.headings v script nodes))
    | _ => []
  let alone := Classes.of (found.map (·.1))
  let whole := found.map fun (c, _, why) =>
    let (fills, more) := fillsOf v alone c
    let (serves, others) := parted (servesOf v alone c)
    ({ c with fills, serves }, why ++ more ++ others)
  { classes := { Classes.of (whole.map (·.1)) with defaults := s.defaults v alone }
    unshown := found.flatMap (·.2.1), lacks := whole.foldl (init := {}) fun lacks (c, why) => lacks.insert c.decl why }

/-- Why the class lacks something, itself or in what stands above it. -/
def Described.why (x : Described) (c : Class) : List Reason :=
  (x.classes.line c ++ x.classes.ifaces c).flatMap fun k => x.lacks.getD k.decl []

end Front.Check.Program
