import Front.Check.Decl.Names
import Front.Check.Member
import Types.Dec.Wf

/-
Whether the types that a declaration writes keep the constraints of what they name
(§2.6.1, §2.7.2, §2.7.3): the call for the item `legal`, and what a type written in code
needs too.

Nothing here follows from another error: a demand is made of a type argument once the
argument and the constraints are known, and a no is certain.
-/

namespace Check
open Out Types
open Front (DeclView Decl Head Item Written Named)

section
variable {σ : Type} [Info σ]

/-! ## Types that are written -/

/-- The type parameters in scope in `d`, once no constraint around it has an error. -/
def scopeEnv (d : DeclId) : J σ Env :=
  .rests (fun v => ((v.around d).filter (v.arity · != 0)).map Item.params) (·.env d)
    { firm := fun v i m => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp m; rfl
      same := fun {v w} h ok => by
        refine ⟨?_, Front.env_same h fun a m n => ok (.params a) ?_⟩
        · simp only [Front.around_same h.facts, Front.arity_same h.facts]
        · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m, by simpa using n⟩) }

/-- The answer of a lookup of types. `why` is where an error in it was reported, if it is not
the lookup that says so. -/
def looked {α : Type} (why : Reason) (f : DeclView → DeclView.Res α)
    (stays : ∀ {v w}, v.Mends w → Front.Stays (f v) (f w)) : J σ α where
  run v _ := (match f v with | .ok x => .ok x | .error (.quiet r) => .error r | .error _ => .error why, [])
  known {v w s t a} m _ h := by
    rcases stays m with ⟨r, e⟩ | e
    · simp [e] at h
    · rw [← e]; exact h
  quiet _ _ := .refl _

def namedBy (why : Reason) (sc : Front.Scope) (find : Front.Find) (w : Written) : J σ Named :=
  looked why (·.resolve sc find w) fun m => Front.resolve_stays m sc find w

def typeBy (why : Reason) (sc : Front.Scope) (void : Bool) (w : Written) : J σ Ty :=
  looked why (·.typeAt sc void w) fun m => Front.typeAt_stays m sc void w

mutual

/-- `w` and every type that is written in it, each before its parts. -/
def typesIn : Written → List Written
  | w@(.name ..) | w@(.preload ..) | w@(.value _) | w@(.hole _) => [w]
  | w@(.member _ o _) | w@(.option _ o) => w :: typesIn o
  | w@(.apply _ o args) => w :: (typesIn o ++ writtenIn args)
  | w@(.func _ _ req opt rest ret) => w :: (writtenIn req ++ writtenIn opt ++ writtenAt rest ++ writtenAt ret)

def writtenIn : List Written → List Written
  | [] => []
  | w :: ws => typesIn w ++ writtenIn ws

def writtenAt : Option Written → List Written
  | none => []
  | some w => typesIn w

end

/-- Every name with type arguments in a written type, and the arguments. -/
def applied (w : Written) : List (Written × List Written) :=
  (typesIn w).filterMap fun | .apply _ o args => some (o, args) | _ => none

/-- The names in a written type that are looked up from where it stands. -/
def roots (w : Written) : List NameId := (typesIn w).filterMap fun | .name _ n => some n | _ => none

/-! ## Constraints -/

/-- `s ≤ t` (§2.6.2). -/
def below (Δ : Env) (s t : Ty) : J σ Bool :=
  .rests (Front.orderReads Δ s t) (fun v => sub v.hier Δ s t) (Front.sub_reads Δ s t)

def _root_.Types.Cap.ability : Cap → Ability
  | .default => .default
  | .ord => .ord
  | .native => .native
  | .toVariant => .data
  | .nativeKey => .nativeKey

/-- `Env.builds`: by its constraints, only a type of which a value can be built stands for the
parameter. -/
def builds (Δ : Env) (p : TypeParamId) : Bool :=
  (Δ.bound? p).any fun b => !b.uppers.isEmpty || b.caps.any (· matches .default | .native | .nativeKey)

/-- §2.7.1.3: a class or an interface that has the name of a capability and hides it, which the
error of a type argument points to. -/
def hides (u : Ty) : J σ (List Stand) := do
  let some d := (match u with | .cls (.script d) _ | .iface d _ => some d | _ => none) | return []
  let some e ← decl? d | return []
  let some n := e.name | return []
  if (Front.languageType (← text n)) matches some (.cap _) then return [.code (← placeOf d)] else return []

/-- The type argument `t` at `at_` against one constraint, a type. -/
def upper_2_7_2_1 (Δ : Env) (at_ : Place) (t u : Ty) : J σ Unit := do
  if !(← below Δ t u) then .refuse (.notBelow t u) at_ (← hides u)

/-- Against a capability. A generic body can make the default value of an `X: Default`, so there
a value has to be one that can be built (§3.6.2). -/
def cap_2_7_2_1 (Δ : Env) (at_ : Place) (t : Ty) (c : Cap) : J σ Unit := do
  .demand (Front.mayHave Δ c.facet t) Front.mayHave_no (.lacks t c.ability) at_
  if c == .default then .demand (Front.mayBuild Δ (builds Δ) t) Front.mayBuild_no (.lacks t .finite) at_

/-- Where a type is written: in which tree, and how its names are looked up. `why` is as for
`looked`. -/
structure Spelt where
  piece : Piece
  why   : Reason
  scope : Front.Scope
  find  : Front.Find := .types
  /-- The head of an inner class stands in the class around it too. -/
  around : List DeclId := []

/-- The type arguments `args` of `x`, each with the node where it is written. -/
def meet (p : Piece) (Δ : Env) (x : Named) (args : List (UInt32 × Ty)) : J σ Unit := do
  match x with
  | .decl d outer =>
    let bounds := (← .item (.params d)).says
    let σ' : Subst Unit := (← paramsAt d).zip (outer ++ args.map (·.2))
    .each <| (args.zip bounds).flatMap fun ((n, t), b) =>
      let at_ : Place := ⟨p, .node n⟩
      b.uppers.map (fun u => upper_2_7_2_1 Δ at_ t (u.ty.subst σ')) ++ b.caps.map (cap_2_7_2_1 Δ at_ t)
  | .packedScene => .each <| args.map fun (n, t) => upper_2_7_2_1 Δ ⟨p, .node n⟩ t (.cls (.engine Front.Word.Node) [])
  | _ => return

/-- §2.7.2.1, §2.6.1, §3.6.2: the type arguments `args` of `of` keep every constraint, and the
root of a scene is a `Node`. The errors stand at the arguments. -/
def argsMeet_2_7_2_1 (at_ : Spelt) (Δ : Env) (of : Written) (args : List Written) : J σ Unit := do
  let { piece := p, why, scope := sc, find, .. } := at_
  match ← namedBy why sc find of with
  | x@(.decl ..) | x@.packedScene => meet p Δ x (← args.mapM fun w => return (w.at_, ← typeBy why sc false w))
  | _ => return

/-- A step of a path: its node, the path up to there, and how it is looked up. -/
structure PathStep where
  node : UInt32
  upTo : Written
  find : Front.Find

mutual

/-- The paths in a written type, each from its first name on: its own first, which can be empty, and
then those of its arguments. Whatever `find` is for the type itself, its arguments are types. -/
def paths (find : Front.Find) : Written → List (List PathStep)
  | w@(.name n _) | w@(.preload n _) => [[⟨n, w, find⟩]]
  | w@(.member n o _) => match paths find o with
    | own :: more => (own ++ [⟨n, w, find⟩]) :: more
    | [] => [[⟨n, w, find⟩]]
  | .option _ o => paths find o
  | .apply _ o args => paths find o ++ pathsIn args
  | .func _ _ req opt rest ret => [] :: (pathsIn req ++ pathsIn opt ++ pathsAt rest ++ pathsAt ret)
  | .value _ | .hole _ => [[]]

def pathsIn : List Written → List (List PathStep)
  | [] => []
  | w :: ws => paths .types w ++ pathsIn ws

def pathsAt : Option Written → List (List PathStep)
  | none => []
  | some w => paths .types w

end

def symbolOf (at_ : Spelt) (s : PathStep) : J σ (Option Symbol) :=
  looked at_.why (·.symbol at_.scope s.find s.upTo) fun m => Front.symbol_stays m at_.scope s.find s.upTo

/-- What each name in a written type stands for, by its node. -/
def symbolsOf (at_ : Spelt) (w : Written) : J σ (List (UInt32 × Symbol)) := do
  return (← (paths at_.find w).flatten.mapM fun s => return (← symbolOf at_ s).map (s.node, ·)).filterMap id

/-- §2.4.1: the place has the right to each step of the paths in a written type. What follows one that
is refused is not looked at (§2.3.4). -/
def rights_2_4_1 (at_ : Spelt) (w : Written) : J σ Unit :=
  .each <| (paths at_.find w).map fun path => do
    for s in path do
      if let some (.decl d) ← symbolOf at_ s then
        if let some e ← decl? d then
          if let some n := e.name then
            mayName_2_4_1 { piece := at_.piece, decl := at_.scope.decl, self := false } s.node n d e at_.around

/-- What has to hold of a type wherever it is written, beside that its names are there: the place may
use them, and each type argument keeps the constraints of what it is for. -/
def spelt (at_ : Spelt) (Δ : Env) (w : Written) : List (J σ Unit) :=
  rights_2_4_1 at_ w :: (applied w).map fun (of, args) => argsMeet_2_7_2_1 at_ Δ of args

/-! ## Two constraints of one parameter -/

/-- No type has both the constraints `s` and `t`, whatever errors there are elsewhere. As in
`Front.meetOpen` it is asked beforehand whether anything could be in the way. Two classes that
exclude each other in the same scope are, but not these two themselves. -/
def apart (Δ : Env) (s t : Ty) (v : DeclView) : Bool :=
  Front.cleanEnv Δ v && Front.openUp Δ (Front.steps v.hier Δ s) s v && Front.openUp Δ (Front.steps v.hier Δ t) t v &&
    (!Front.basesMeet v.hier Δ s t || Front.scopeMeets Δ v && !canMeet v.hier Δ s t)

theorem apart_no {Δ : Env} {s t : Ty} {v w : DeclView} (h : v.Mends w) (n : apart Δ s t v = true) :
    apart Δ s t w = true := by
  simp only [apart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at n ⊢
  obtain ⟨⟨⟨e, a⟩, b⟩, n⟩ := n
  have oa := Front.openUp_sound h _ _ a
  have ob := Front.openUp_sound h _ _ b
  refine ⟨⟨⟨Front.cleanEnv_same h e, ?_⟩, ?_⟩, n.imp (fun n => ?_) fun ⟨m, n⟩ => ⟨Front.scopeMeets_same h e m, ?_⟩⟩
  · rw [← Front.steps_same h (Front.clean_low oa.1)]; exact Front.openUp_same h _ _ a
  · rw [← Front.steps_same h (Front.clean_low ob.1)]; exact Front.openUp_same h _ _ b
  · rw [← Front.basesMeet_same h oa.1.1 ob.1.1]; exact n
  · refine Bool.eq_false_iff.mpr fun c => Bool.eq_false_iff.mp n ?_
    exact (canMeet_iff h.shaped.1 _ _ _).mpr
      (Front.canMeet_back h (Front.cleanEnv_sound e) oa ob ((canMeet_iff h.shaped.2 _ _ _).mp c))

/-- §2.7.3.1: no two constraints of a type parameter exclude each other. The error stands at the
later one. -/
def constraints_2_7_3_1 (d : DeclId) (Δ : Env) (h : Head) : J σ Unit :=
  .each <| (DeclView.writtenBounds h.typeParams).map fun ws => do
    let ts ← ws.mapM fun w => return (w.at_, ← namedBy (.item (.params d)) { decl := d } .types w, w)
    let mut before : List (UInt32 × Ty) := []
    let mut found : List (Judge σ Unit) := []
    for (n, x, w) in ts do
      unless x matches .cap _ do
        let t ← typeBy (.item (.params d)) { decl := d } false w
        let at_ : Place := ⟨.decl d, .node n⟩
        found := found ++ before.map fun (m, s) =>
          .refuted (fun v => if apart Δ s t v then some (.boundsExclude s t, [.code ⟨.decl d, .node m⟩]) else none)
            (fun h x k => by
              split at k
              · rename_i a
                cases k
                exact ⟨_, by rw [ite_eq_left (apart_no h a)], rfl⟩
              · cases k)
            at_
        before := before ++ [(n, t)]
    .each found

/-! ## A declaration -/

/-! Every type that the head of `d` writes, with where it is written. -/

/-- Of the head of a class what stands around it. -/
def outside (e : Decl) : List DeclId := if e.kind == .cls then e.parent.toList else []

def writtenBounds (d : DeclId) (e : Decl) (h : Head) : List (Spelt × Written) :=
  (DeclView.writtenBounds h.typeParams).flatten.map fun w =>
    ({ piece := .decl d, why := .item (.params d), scope := { decl := d }, around := outside e }, w)

def writtenBase (d : DeclId) (e : Decl) (h : Head) : List (Spelt × Written) :=
  (DeclView.writtenBase h.extends_).toList.map fun w =>
    ({ piece := .decl d, why := .item (.base d), scope := { decl := d, under := some d }, around := outside e }, w)

/-- Of a class those after `implements`, of an interface those after `extends`. -/
def writtenIfaces (d : DeclId) (e : Decl) (h : Head) : List (Spelt × Written) :=
  let i : Item := if e.kind == .iface then .iface d else .cls d
  (Written.ofTypes h.interfaces).map fun w =>
    ({ piece := .decl d, why := .item i, scope := { decl := d }, around := outside e }, w)

/-- The type of each part. The initializer of a constant is one if the constant names a type
(§2.3.7), and stands in a tree of its own. Then `named`. -/
def writtenParts (d : DeclId) (e : Decl) (h : Head) (pre : NameId) (named : Bool) : List (Spelt × Written) :=
  (e.parts.filterMap fun p => (h.typeOf p).map fun t =>
    ({ piece := .decl d, why := .item (.type d p), scope := { decl := d } }, .ofType t)) ++
  (if named then h.init.toList else []).map fun x =>
    ({ piece := .body ⟨d, .init⟩, why := .item (.alias d none), scope := { decl := d }, find := .all }, .ofExpr pre x)

def written (d : DeclId) (e : Decl) (h : Head) (pre : NameId) (named : Bool) : List (Spelt × Written) :=
  writtenBounds d e h ++ writtenBase d e h ++ writtenIfaces d e h ++ writtenParts d e h pre named

/-- The constant `d` names a type. -/
def isAlias (d : DeclId) (e : Decl) : J σ Bool := if e.kind == .const then isType d e else pure false

/-- What is wrong with the types in the head of `d`. -/
def heads (d : DeclId) (e : Decl) (h : Head) : J σ Unit := do
  let Δ ← scopeEnv d
  let named ← isAlias d e
  .each <| constraints_2_7_3_1 d Δ h ::
    (written d e h Front.Word.preload named).flatMap fun (at_, w) => spelt at_ Δ w

end

/-! ## The call -/

/-- `v`, but an alias that breaks a constraint has failed. So a lookup in it finds the first such
alias that a type goes through. -/
def lawful (v : DeclView) : DeclView where
  fact := v.fact
  item
    | .alias k u => if v.item (.legal k) then v.item (.alias k u) else .failed
    | i => v.item i

/-- Why the answer for `d` is no though its own head breaks nothing: something in it has an
error, or an alias that it names or one of its parts is not legal. -/
def notLegal (v : DeclView) (d : DeclId) (e : Decl) (h : Head) : List Reason :=
  let failed := ((if (v.aliased d e).isSome then [] else e.parts.map (Item.type d)) ++ (match e.kind with
      | .cls => [.cls d] | .iface => [.iface d]
      | .case => if (e.parent.bind v.decl?).any (·.payload) then [] else [.const d]
      | _ => [])).filter
    fun i => i.failed (v.item i)
  failed.map .item ++
  ((written d e h Front.Word.preload (v.aliased d e).isSome).filterMap fun (at_, w) =>
    match (lawful v).resolve at_.scope at_.find w with
    | .error (.quiet (.item (.alias k _))) => if v.item (.legal k) then none else some (.item (.legal k))
    | _ => none) ++
  ((v.legalParts d).filter fun m => !v.item (.legal m)).map fun m => .item (.legal m)

/-- The call for `legal d` (`Front.Legal`). `wfEnv` and `wfTy` decide the answer. What they refuse
has been reported at a type argument, or somewhere else for one of the reasons. If neither is so,
the compiler is wrong, and says it. -/
def solveLegal (v : DeclView) (d : DeclId) (h : Head) : Answer (.legal d) :=
  match v.decl? d with
  | none => { ans := false, because := [.syntax d.file] }
  | some e =>
    let (x, ds) := (Judge.once (heads d e h)).run v ()
    let because := (match x with | .error (.here _) | .ok _ => [] | .error r => [r]) ++ notLegal v d e h ++
      -- The file's own call reports it (`meanings_2_3_7`).
      (if e.kind == .cls && !v.faulty d e then (v.twoMeanings d (DeclView.writtenBase h.extends_)).toList else [])
    let lawful := !v.faulty d e && wfEnv v.hier (v.env d) &&
      (v.upperTys d e ++ v.partTys d e).all (wfTy v.hier (v.env d))
    if !ds.isEmpty || !because.isEmpty then { ans := false, diags := ds, because }
    else if lawful then { ans := true }
    else { ans := false, diags := [⟨.internal "legal", .code (declPlace v d), []⟩] }

end Check
