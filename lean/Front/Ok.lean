import Front.Resolve

/-
What the answers meet, and who sees to it.

`FactsOk` is C++'s part. Each condition holds of the outline, the name tables
and the engine's tables by the way they are built, and the tests of that side
check it on real data.

`ItemsOk` is Lean's own part. Every item that a call gives meets its condition,
given the facts and the items it asked for (`solveBase_ok` and the others in
Problems), and C++ hands items back unchanged. So a view in which every item has
been worked out meets them all, whatever errors the project has.

Together they give the premise of the type relations, `Shaped v.hier`. What the
constraints add is a result, for one declaration at a time: `Legal`.
-/

namespace Front
open Types

namespace DeclKind

/-- It declares a type. -/
def isType : DeclKind → Bool
  | .cls | .struct_ | .iface | .enum_ => true
  | _ => false

/-- It can have type parameters (§2.7.1). -/
def isGeneric (k : DeclKind) : Bool := k.isType || k == .func

/-- `k` can stand directly in a declaration of kind `p`. -/
def inside (k p : DeclKind) : Bool :=
  match p, k with
  | .cls, .case | .cls, .field => false
  | .cls, _ => true
  | .struct_, .field | .struct_, .func | .iface, .var | .iface, .func | .iface, .signal
  | .enum_, .case | .case, .field => true
  | _, _ => false

end DeclKind

/-! ## C++'s part -/

/-- Every type in it. -/
def HostFunc.tys (f : HostFunc) : List Ty :=
  f.params.map (·.type.ty) ++ (f.rest.map TyN.ty).toList ++ if f.result = .void then [] else [f.result.ty]

def HostMember.tys : HostMember → List Ty
  | .method f => f.tys
  | .prop r w _ _ _ _ => r.ty :: (w.map TyN.ty).toList
  | .signal t | .const t _ => [t.ty]
  | .enum_ _ | .cls _ | .unknown => []

/-- The class exists, here or on the host's side. -/
def DeclView.declared (v : DeclView) (c : ClassRef) : Prop := (v.cls? c).isSome = true

/-- No declaration around `d` has type parameters. -/
def DeclView.free (v : DeclView) (d : DeclId) : Prop := ∀ a ∈ v.around d, a = d ∨ v.arity a = 0

/-- The class of a file, or of the host. -/
def DeclView.topClass (v : DeclView) (c : ClassRef) : Prop :=
  v.declared c ∧ ∀ d, c = .script d → (v.decl? d).isSome = true → v.free d

/-- An enum of the engine that the relations know. -/
def DeclView.openEnum (v : DeclView) (o : Option NameId) (n : NameId) : Prop :=
  ∃ e, v.fact (.hostEnum o n) = some e ∧ e.bitfield = false

/-- A premise that no Lean code establishes, so `Front/Proof/Sample.lean` shows a
project that meets it together with `ItemsOk`. -/
structure FactsOk (v : DeclView) : Prop where
  /-- The words of the language have the first numbers, in their order. -/
  words : ∀ i s, words[i]? = some s → v.fact (.text (.ofNat i)) = s ∧ v.name s = .ofNat i
  /-- The interner gives each text one number. It has 2^32, so this is said of
  `_0`, `_1`, ... as far as a signal has parameters, and of what is declared. -/
  positional : ∀ i < 65536, v.fact (.text (v.hier.positional i)) = s!"_{i}"
  names : ∀ d e n, v.decl? d = some e → e.name = some n → v.name (v.fact (.text n)) = n
  /-- A path extends its parent's, which got the smaller number. -/
  parent : ∀ d e p, v.decl? d = some e → e.parent = some p →
    p.file = d.file ∧ p.path < d.path ∧ ∃ pe, v.decl? p = some pe ∧ e.kind.inside pe.kind = true
  /-- Only a class stands in no other declaration. -/
  top : ∀ d e, v.decl? d = some e → e.parent = none → e.kind = .cls
  generic : ∀ d e, v.decl? d = some e → e.kind.isGeneric = false → e.typeParams = []
  members : ∀ d m, m ∈ v.fact (.members d) ↔ ∃ e, v.decl? m = some e ∧ e.parent = some d
  /-- Directly in `d`, or a case of an anonymous enum there (§2.1.4). -/
  named : ∀ d n m, m ∈ v.fact (.named d n) ↔ ∃ e p, v.decl? m = some e ∧ e.name = some n ∧
    e.parent = some p ∧ (p = d ∨ e.kind = .case ∧
      ∃ pe, v.decl? p = some pe ∧ pe.kind = .enum_ ∧ pe.name = none ∧ pe.parent = some d)
  /-- Both lists are in the order of the source, so the first of a name is the
  same in either. -/
  order : ∀ d n, (v.fact (.named d n)).filter (fun m => (v.decl? m).any (·.parent == some d)) =
    (v.fact (.members d)).filter (fun m => (v.decl? m).any (·.name == some n))
  /-- The enum's kind (§2.1.4): only then have its cases fields. -/
  payload : ∀ d e, v.decl? d = some e → e.kind = .enum_ → e.payload = false →
    ∀ c, c ∈ v.fact (.members d) → v.fact (.members c) = []
  hostUp : ∀ c h b, v.fact (.hostClass c) = some h → h.base = some b →
    ∃ g, v.fact (.hostClass b) = some g ∧ g.depth < h.depth
  hostRoot : ∀ c h, v.fact (.hostClass c) = some h → (h.base = none ↔ c = Front.object.cls)
  hostEngine : ∀ n h b, v.fact (.hostClass (.engine n)) = some h → h.base = some b → ∃ m, b = .engine m
  /-- A script is of this language or of another. -/
  hostScript : ∀ d, (v.fact (.hostClass (.script d))).isSome = true → v.decl? d = none
  object : ∃ h, v.fact (.hostClass Front.object.cls) = some h ∧ h.depth = 0
  /-- `RefCounted` and `Node` extend `Object`, `Resource` extends `RefCounted`,
  `PackedScene` extends `Resource` (engine 6b1d992, the `GDCLASS` lines of
  core/object/ref_counted.h, scene/main/node.h, core/io/resource.h,
  scene/resources/packed_scene.h). -/
  core : ∀ c b, (c, b) ∈ [(Word.RefCounted, Word.Object), (Word.Node, Word.Object),
      (Word.Resource, Word.RefCounted), (Word.PackedScene, Word.Resource)] →
    ∃ h, v.fact (.hostClass (.engine c)) = some h ∧ h.base = some (.engine b)
  global : ∀ n g, g ∈ v.fact (.global n) →
    match g with
    | .decl d => (∃ e, v.decl? d = some e ∧ e.kind.isType = true) ∧ v.free d
    | .autoload (some c) | .host c => v.topClass c
    | .enum_ bitfield => bitfield = false → v.openEnum none n
    | .const t _ => ShapedTy v.hier [] t.ty
    | .utility f => ∀ t ∈ f.tys, ShapedTy v.hier [] t
    | .autoload none => True
  hostMember : ∀ h n o m, v.fact (.hostMember h n) = some (o, m) →
    (∀ t ∈ m.tys, ShapedTy v.hier [] t) ∧
    match m, h, o with
    | .enum_ false, .builtin b, _ => v.openEnum (some (builtinName b)) n
    | .enum_ false, _, some (.engine c) => v.openEnum (some c) n
    | .cls c, _, _ => (v.fact (.hostClass c)).isSome = true
    | _, _, _ => True
  resource : ∀ w p c, v.fact (.resource w p) = .script c → v.topClass c
  /-- `struct ConversionError` and `enum CancelReason` (§2.6.1), which C++ reads
  from a text of its own, the prelude, like any script. No other meaning can take
  their names (§2.1.1). -/
  prelude : (v.fact (.global Word.ConversionError)).head? = some (.decl Front.conversionError) ∧
    (v.fact (.global Word.CancelReason)).head? = some (.decl Front.cancelReason)
  conversionError : ∃ n f, v.struct? Front.conversionError = some ⟨[], [⟨n, false⟩]⟩ ∧
    v.firstOf .field (v.fact (.named Front.conversionError n)) = some f ∧
    v.item (.type f .value) = some (.builtin .string)
  cancelReason : ∃ a b c, v.enum? Front.cancelReason = some ⟨[], .plain [a, b, c]⟩ ∧
    v.caseNumber? Front.cancelReason a = some 0 ∧
    v.caseNumber? Front.cancelReason b = some 1 ∧
    v.caseNumber? Front.cancelReason c = some 2
  /-- Every class of a script is counted, and every struct and enum. -/
  classes : ∃ ds : List DeclId, ds.length ≤ (v.fact .counts).classes ∧
    ∀ d e, v.decl? d = some e → e.kind = .cls → d ∈ ds
  datas : ∃ ds : List DeclId, ds.length ≤ (v.fact .counts).datas ∧
    ∀ d e, v.decl? d = some e → e.kind = .struct_ ∨ e.kind = .enum_ → d ∈ ds

theorem FactsOk.text_inj {v : DeclView} (ok : FactsOk v) {d d' : DeclId} {e e' : Decl} {n n' : NameId}
    (h : v.decl? d = some e) (h' : v.decl? d' = some e') (hn : e.name = some n) (hn' : e'.name = some n')
    (t : v.fact (.text n) = v.fact (.text n')) : n = n' := by
  rw [← ok.names d e n h hn, ← ok.names d' e' n' h' hn', t]

/-! ## Lean's part -/

/-- A named type or declaration that exists, with legal type arguments so
far. -/
def NamedOk (v : DeclView) (Δ : Env) : Named → Prop
  | .type t => ShapedTy v.hier Δ t
  | .decl d outer => (∃ e, v.decl? d = some e ∧ e.kind.isType = true) ∧
      outer.length + v.arity d = (v.env d).length ∧ ∀ a ∈ outer, ShapedTy v.hier Δ a
  | _ => True

/-- A class above one of this language: of this language too, or the
engine's (§2.1.1). -/
def BaseOk (v : DeclView) (c : DeclId) (b : ClassApp) : Prop :=
  ShapedTy v.hier (v.env c) b.ty ∧ ∀ d, b.cls = .script d → (v.decl? d).isSome = true

/-- The interfaces `is` above `d`, whose own depth is `n`. -/
def IfacesOk (v : DeclView) (d : DeclId) (is : List IfaceApp) (n : Nat) : Prop :=
  ∀ i ∈ is, ShapedTy v.hier (v.env d) i.ty ∧ ∃ e, v.iface? i.iface = some e ∧ e.depth < n

/-- What an answer to an item meets. An item without a condition here says
nothing that the relations rest on. -/
def Item.Ok (v : DeclView) : (i : Item) → i.Ans → Prop
  | .alias k _, .named x => NamedOk v (v.env k) x
  | .base c, some b => BaseOk v c b
  | .params d, h => ∀ b ∈ h.says, ∀ u ∈ b.uppers, ShapedTy v.hier (v.env d) u.ty
  | .cls c, h => BaseOk v c h.says.base ∧ IfacesOk v c h.says.implements h.says.depth ∧
      ∃ e, v.cls? h.says.base.cls = some e ∧ e.depth < h.says.depth
  | .iface i, h => IfacesOk v i h.says.parents h.says.depth
  | .type d p, some t => p = .result ∧ t = .void ∨ ShapedTy v.hier (v.env d) t.ty
  | _, _ => True

/-- Every item is worked out, on what is declared. -/
structure ItemsOk (v : DeclView) : Prop where
  names : ∀ i, v.stratum i = 1 → i.Ok v (v.item i)
  params : ∀ d, (Item.params d).Ok v (v.item (.params d))
  cls   : ∀ d e, v.decl? d = some e → e.kind = .cls → (Item.cls d).Ok v (v.item (.cls d))
  iface : ∀ d e, v.decl? d = some e → e.kind = .iface → (Item.iface d).Ok v (v.item (.iface d))
  types : ∀ d p, (Item.type d p).Ok v (v.item (.type d p))

/-! ## Constraints: a result

§2.7.2, §2.7.3, §2.6.1. The relations do not need them, the program does. They
are checked once the types are known, on the entries as written: a constraint
that fails takes no edge away (§2.6.2). -/

/-- What `d` names as a type, if it is a constant that does (§2.3). Of anything else there is
no item to ask for. -/
def DeclView.aliased (v : DeclView) (d : DeclId) (e : Decl) : Option Named :=
  if e.kind != .const || e.typed then none
  else match v.item (.alias d none) with
    | .named x => some x
    | _ => none

/-- The types that the parts of `d` have. An alias of a declaration whose own
arguments are still to come has none: they are checked where they come. -/
def DeclView.partTys (v : DeclView) (d : DeclId) (e : Decl) : List Ty :=
  let params := (List.range e.params.length).map fun i => v.partTy d (.param i)
  match e.kind with
  | .func => (if v.partTy d .result = .void then [] else [v.partTy d .result]) ++ params
  | .signal => params
  | .const =>
    match v.aliased d e with
    | some (.type t) => [t]
    | some _ => []
    | none => [v.partTy d .value]
  | .var | .field => [v.partTy d .value]
  | _ => []

/-- What stands in the header of `d` above it. -/
def DeclView.upperTys (v : DeclView) (d : DeclId) (e : Decl) : List Ty :=
  match e.kind with
  | .cls => (v.item (.cls d)).says.base.ty :: (v.item (.cls d)).says.implements.map IfaceApp.ty
  | .iface => (v.item (.iface d)).says.parents.map IfaceApp.ty
  | _ => []

/-- A header or part of `d` has an error that has been reported. -/
def DeclView.faulty (v : DeclView) (d : DeclId) (e : Decl) : Bool :=
  (e.kind == .cls && (v.item (.cls d)).fault) || (e.kind == .iface && (v.item (.iface d)).fault) ||
  (v.around d).any (fun a => v.arity a != 0 && (v.item (.params a)).fault) ||
  match e.kind with
  | .func => (v.sigView? d).isNone
  | .signal => (v.paramViews d e).isNone
  | .const => (v.aliased d e).isNone && (v.item (.type d .value)).isNone
  | .var | .field => (v.item (.type d .value)).isNone
  | .case => !(e.parent.bind v.decl?).any (·.payload) && !(v.item (.const d) matches .value (.int _))
  | _ => false

/-- The declaration has no fault, and the types in its header and its parts are
legal with their constraints. -/
def LegalAlone (v : DeclView) (d : DeclId) : Prop :=
  ∃ e, v.decl? d = some e ∧ v.faulty d e = false ∧ WfEnv v.hier (v.env d) ∧
    ∀ t ∈ v.upperTys d e ++ v.partTys d e, WfTy v.hier (v.env d) t

/-- `legal d`. A value of a struct or an enum holds what stands in it, so its
fields and cases are legal too.

- Who works it out: a call of its own, after all types are known (stratum 4),
  which nothing waits for that an inference could need. It gets the head of `d`,
  and asks `legal` for the fields and cases, whose heads it does not get.
- Who reports a violation: the call for the declaration in whose head it stands,
  at the type argument as written. If it stands in an alias that the head
  names, that is the alias: the call asks for `legal` of the alias, and on
  `false` answers `false` with it as the reason.
- Of a class whose header has no fault, the call asks `DeclView.twoMeanings` as
  well, which needs the `extends` as written. Where it names an alias, the call
  reports that at the alias and answers `false`.
- Who asks: the check of a unit, before it gives Core-E, for every declaration
  whose name its program mentions, in its own file or another. On `false` it
  gives no Core-E and no error of its own, and names `d` as the reason. So
  Lean stops the unit, and C++ sees from the recorded answer when to check it
  again. -/
def Legal (v : DeclView) (d : DeclId) : Prop :=
  LegalAlone v d ∧ ∀ e, v.decl? d = some e →
    (e.kind = .struct_ ∨ e.kind = .case → ∀ f ∈ v.membersOf d .field, LegalAlone v f.2) ∧
    (e.kind = .enum_ → v.membersOf d .case ≠ [] ∧ ∀ c ∈ v.membersOf d .case, LegalAlone v c.2 ∧
      ∀ f ∈ v.membersOf c.2 .field, LegalAlone v f.2)

/-- The members whose `legal` that of `d` asks for. -/
def DeclView.legalParts (v : DeclView) (d : DeclId) : List DeclId :=
  (v.decl? d).elim [] fun e =>
    match e.kind with
    | .struct_ | .case => (v.membersOf d .field).map (·.2)
    | .enum_ => (v.membersOf d .case).map (·.2)
    | _ => []

/-- `Legal` as a program, from `WfTy` and `WfEnv` as programs. It says yes or
no. What to report on a no, and where, is the checker's. -/
def DeclView.legal (v : DeclView) (wfTy : Env → Ty → Bool) (wfEnv : Env → Bool) (d : DeclId) : Bool :=
  (v.decl? d).any fun e =>
    !v.faulty d e && wfEnv (v.env d) && (v.upperTys d e ++ v.partTys d e).all (wfTy (v.env d)) &&
    (e.kind != .enum_ || !(v.membersOf d .case).isEmpty) && (v.legalParts d).all fun m => v.item (.legal m)

/-- What a unit without errors has established of the declarations `ds` that
its program names. The proof that its Core-E passes `checkE` starts from this
and `Shaped v.hier`. -/
def Backed (v : DeclView) (ds : List DeclId) : Prop := ∀ d ∈ ds, v.item (.legal d) = true

/-- What `WfHier` says of the declaration `d`. -/
structure WfDecl (H : Hier) (d : DeclId) : Prop where
  cls : ∀ e, H.cls? (.script d) = some e → WfEnv H e.typeParams ∧
    (∀ b, e.base = some b → WfTy H e.typeParams b.ty) ∧ ∀ i ∈ e.implements, WfTy H e.typeParams i.ty
  iface : ∀ e, H.iface? d = some e → WfEnv H e.typeParams ∧ ∀ i ∈ e.parents, WfTy H e.typeParams i.ty
  struct_ : ∀ e, H.struct? d = some e → WfEnv H e.typeParams ∧
    ∀ f ∈ e.fields, WfTy H e.typeParams (H.fieldTy d f.name)
  plain : ∀ ps cs, H.enum? d = some ⟨ps, .plain cs⟩ → WfEnv H ps ∧ cs ≠ [] ∧
    ∀ c ∈ cs, (H.caseNumber? d c).isSome = true
  payload : ∀ ps cs, H.enum? d = some ⟨ps, .payload cs⟩ → WfEnv H ps ∧ cs ≠ [] ∧
    ∀ c ∈ cs, ∀ f ∈ c.2, WfTy H ps f.2

/-! ## Goals -/

/-- The premise of the type relations. -/
def HierShapedGoal : Prop := ∀ v, FactsOk v → ItemsOk v → Shaped v.hier

/-- A written type that resolves names only what exists, with legal
arguments. -/
def ResolveOkGoal : Prop :=
  ∀ (v : DeclView) (sc : Scope) (find : Find) (w : Written) (x : Named), FactsOk v →
    (∀ i, v.stratum i = 1 → i.Ok v (v.item i)) →
    (∀ n y, (n, y) ∈ sc.locals → NamedOk v (v.env sc.decl) y) →
    v.resolve sc find w = .ok x → NamedOk v (v.env sc.decl) x

/-- Every call gives an answer that meets its item's condition. It needs the
facts and, of the items, only the names (stratum 1). -/
structure SolveOk (v : DeclView) : Prop where
  alias  : ∀ k u w, (Item.alias k u).Ok v (v.solveAlias k u w).1
  base   : ∀ c e w, v.decl? c = some e → (Item.base c).Ok v (v.solveBase c w).1
  params : ∀ d ws, (Item.params d).Ok v (v.solveParams d ws).1
  cls    : ∀ c e ws, v.decl? c = some e → e.kind = .cls → (Item.cls c).Ok v (v.solveCls c ws).1
  iface  : ∀ i ws, (Item.iface i).Ok v (v.solveIface i ws).1
  type   : ∀ d p w, (Item.type d p).Ok v (v.solveType d p w).1
  /-- So does the answer to an item that leads back to itself. -/
  cycle  : ∀ i : Item, i.Ok v (onCycle i)

/-- A declaration that `legal` has accepted is as the relations want it, whatever
errors the rest of the project has. -/
def LegalWfGoal : Prop := ∀ v, FactsOk v → ∀ d, Legal v d → WfDecl v.hier d

def LegalGoal : Prop :=
  ∀ v wfTy wfEnv, (∀ Δ t, wfTy Δ t = true ↔ WfTy v.hier Δ t) → (∀ Δ, wfEnv Δ = true ↔ WfEnv v.hier Δ) → ∀ d,
    (∀ m ∈ v.legalParts d, v.item (.legal m) = true ↔ Legal v m) → (v.legal wfTy wfEnv d = true ↔ Legal v d)

/-- So a project without an error in a header is. -/
def WfHierGoal : Prop :=
  ∀ v, FactsOk v → ItemsOk v → (∀ d e, v.decl? d = some e → e.kind.isType = true → Legal v d) → WfHier v.hier

def SolveOkGoal : Prop :=
  ∀ v, FactsOk v → (∀ i, v.stratum i = 1 → i.Ok v (v.item i)) → SolveOk v

end Front
