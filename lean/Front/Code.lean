import Front.Naming
import Front.Place
import CoreE.Syntax

/-
Core-E of code that has errors: the same terms with gaps, each with the reason
why nothing could be made there. It is a type of its own, so neither the lowering
nor anything after it can be handed a gap (§8.1.3), and `Draft.program?` is the
only way from it to Core-E.

The checker always makes a `Draft`. The rules that follow the order of execution
(whether a local is assigned, whether every path returns) read it, gaps and all.
-/

namespace Out
open CoreK (TyId Atom)
open CoreE (EVar Label JParam Op)

inductive Code where
  | atom (a : Atom)
  | values (es : List Code)
  | let_ (xs : List EVar) (e body : Code)
  | seq (a b : Code)
  | scope (name : String) (e : Code)
  | op (o : Op) (es : List Code) (loc : CoreK.Loc)
  | await (e : Code) (loc : CoreK.Loc)
  | case (e : Code) (arms : List (String × List EVar × Code))
  | join (defs : List (Label × List JParam × Code)) (e : Code)
  | jump (h : Label) (es : List Code)
  | ret (es : List Code)
  | fail (loc : CoreK.Loc) (e : Code)
  | replace (x : EVar) (e : Code)
  /-- Nothing is known of what stands here but `parts`, which run first, in
  order. It may do anything that code can do: assign, leave, not end. -/
  | gap (why : Reason) (parts : List Code)
  deriving Inhabited

/-- Core-E still has its places as text. This goes when it takes `CoreK.Loc`. -/
def locText (l : CoreK.Loc) : String := reprStr l

/-! ## Without gaps -/

mutual

/-- The Core-E that it is, if it has no gap. -/
def Code.expr? : Code → Option CoreE.Expr
  | .atom a => some (.atom a)
  | .values es => return .values (← Code.exprs? es)
  | .let_ xs e body => return .let_ xs (← e.expr?) (← body.expr?)
  | .seq a b => return .seq (← a.expr?) (← b.expr?)
  | .scope name e => return .scope name (← e.expr?)
  | .op o es loc => return .op o (← Code.exprs? es) (locText loc)
  | .await e loc => return .await (← e.expr?) (locText loc)
  | .case e arms => return .case (← e.expr?) (← Code.arms? arms)
  | .join defs e => return .join (← Code.defs? defs) (← e.expr?)
  | .jump h es => return .jump h (← Code.exprs? es)
  | .ret es => return .ret (← Code.exprs? es)
  | .fail loc e => return .fail (locText loc) (← e.expr?)
  | .replace x e => return .replace x (← e.expr?)
  | .gap .. => none

def Code.exprs? : List Code → Option (List CoreE.Expr)
  | [] => some []
  | e :: es => return (← e.expr?) :: (← Code.exprs? es)

def Code.arms? : List (String × List EVar × Code) → Option (List (String × List EVar × CoreE.Expr))
  | [] => some []
  | (tag, xs, e) :: rest => return (tag, xs, ← e.expr?) :: (← Code.arms? rest)

def Code.defs? : List (Label × List JParam × Code) → Option (List (Label × List JParam × CoreE.Expr))
  | [] => some []
  | (h, ps, e) :: rest => return (h, ps, ← e.expr?) :: (← Code.defs? rest)

end

mutual

/-- The reasons of the gaps, in the order of the code. -/
def Code.gaps : Code → List Reason
  | .atom _ => []
  | .values es | .op _ es _ | .jump _ es | .ret es => Code.gapsIn es
  | .let_ _ a b | .seq a b => a.gaps ++ b.gaps
  | .scope _ e | .await e _ | .fail _ e | .replace _ e => e.gaps
  | .case e arms => e.gaps ++ Code.gapsOfArms arms
  | .join defs e => Code.gapsOfDefs defs ++ e.gaps
  | .gap why parts => why :: Code.gapsIn parts

def Code.gapsIn : List Code → List Reason
  | [] => []
  | e :: es => e.gaps ++ Code.gapsIn es

def Code.gapsOfArms : List (String × List EVar × Code) → List Reason
  | [] => []
  | (_, _, e) :: rest => e.gaps ++ Code.gapsOfArms rest

def Code.gapsOfDefs : List (Label × List JParam × Code) → List Reason
  | [] => []
  | (_, _, e) :: rest => e.gaps ++ Code.gapsOfDefs rest

end

/-! ## A program -/

structure DraftEntry where
  name    : String
  params  : List (EVar × TyId)
  outputs : List TyId
  body    : Code
  vars    : Array String
  labels  : Array String
  deriving Inhabited

structure Draft where
  /-- Σ, whose `entries` stay empty. -/
  sigma   : CoreK.Program
  entries : List DraftEntry
  /-- The declarations that the code or Σ names, each once, and the structs and
  enums that stand in a field of one of them, down to the last
  (`Draft.namesAll`). A unit runs only if all of them are legal (`Front.Legal`).

  A demand (`Judge.demand`) may have passed over a field with an error: with
  `struct S: var x = nowhere`, the use of `S` where an ordered type is wanted
  reports nothing. `S` is not legal then, and as it is among the names, there is
  no code that rests on the doubt. -/
  names   : List Types.DeclId
  deriving Inhabited

def DraftEntry.entry? (e : DraftEntry) : Option CoreE.EEntry :=
  e.body.expr?.map fun body =>
    { name := e.name, params := e.params, outputs := e.outputs, body, vars := e.vars, labels := e.labels }

def Draft.program? (d : Draft) : Option CoreE.EProgram :=
  (d.entries.mapM DraftEntry.entry?).map fun es => { sigma := d.sigma, entries := es.toArray }

/-! ### The names in it -/

mutual

/-- The structs and enums of scripts that a type names. -/
def datas : Types.Ty → List Types.DeclId
  | .struct_ s ts => s :: datasIn ts
  | .enum_ (.script e) ts => e :: datasIn ts
  | .enum_ (.engine ..) ts | .cls _ ts | .iface _ ts | .signal _ ts | .record _ ts => datasIn ts
  | .packedScene t | .option t | .task t | .settled t | .array t => datas t
  | .result s t | .dict s t => datas s ++ datas t
  | .func _ ps qs r t => datasIn ps ++ datasIn qs ++ datasOf r ++ datas t
  | .void | .variant | .builtin _ | .param _ => []

def datasIn : List Types.Ty → List Types.DeclId
  | [] => []
  | t :: ts => datas t ++ datasIn ts

def datasOf : Option Types.Ty → List Types.DeclId
  | none => []
  | some t => datas t

end

/-- What a value of the struct or enum `d` holds, by type. -/
def held (v : Front.DeclView) (d : Types.DeclId) : List Types.Ty :=
  ((v.struct? d).elim [] fun e => e.fields.map fun f => v.hier.fieldTy d f.name) ++
  (v.enum? d).elim [] fun e => match e.cases with
    | .payload cs => cs.flatMap (·.2.map (·.2))
    | .plain _ => []

/-- `names` has every declaration of a script that Σ lists, and all that these
hold. Σ lists the types of the code, since a program names a type by its row. -/
def Draft.namesAll (v : Front.DeclView) (d : Draft) : Bool :=
  d.names.all (fun n => (held v n).all fun t => (datas t).all d.names.contains) &&
  d.sigma.typeDecls.all fun t =>
    !t.name.startsWith "script." || d.names.any fun n => (v.typeSym? n).any (·.text == t.name)

def Draft.gaps (d : Draft) : List Reason := d.entries.flatMap (·.body.gaps)

/-! ### A program is a draft without gaps -/

mutual
theorem Code.expr?_isSome : (c : Code) → (c.expr?.isSome = true ↔ c.gaps = [])
  | .atom _ => by simp [Code.expr?, Code.gaps]
  | .values es | .op _ es _ | .jump _ es | .ret es => by
    have h := Code.exprs?_isSome es
    cases e : Code.exprs? es <;> simp_all [Code.expr?, Code.gaps]
  | .let_ _ a b | .seq a b => by
    have h := a.expr?_isSome
    have k := b.expr?_isSome
    cases e : a.expr? <;> cases f : b.expr? <;> simp_all [Code.expr?, Code.gaps]
  | .scope _ a | .await a _ | .fail _ a | .replace _ a => by
    have h := a.expr?_isSome
    cases e : a.expr? <;> simp_all [Code.expr?, Code.gaps]
  | .case a arms => by
    have h := a.expr?_isSome
    have k := Code.arms?_isSome arms
    cases e : a.expr? <;> cases f : Code.arms? arms <;> simp_all [Code.expr?, Code.gaps]
  | .join defs a => by
    have h := a.expr?_isSome
    have k := Code.defs?_isSome defs
    cases e : a.expr? <;> cases f : Code.defs? defs <;> simp_all [Code.expr?, Code.gaps]
  | .gap _ _ => by simp [Code.expr?, Code.gaps]

theorem Code.exprs?_isSome : (es : List Code) → ((Code.exprs? es).isSome = true ↔ Code.gapsIn es = [])
  | [] => by simp [Code.exprs?, Code.gapsIn]
  | a :: es => by
    have h := a.expr?_isSome
    have k := Code.exprs?_isSome es
    cases e : a.expr? <;> cases f : Code.exprs? es <;> simp_all [Code.exprs?, Code.gapsIn]

theorem Code.arms?_isSome : (arms : List (String × List EVar × Code)) →
    ((Code.arms? arms).isSome = true ↔ Code.gapsOfArms arms = [])
  | [] => by simp [Code.arms?, Code.gapsOfArms]
  | (_, _, a) :: rest => by
    have h := a.expr?_isSome
    have k := Code.arms?_isSome rest
    cases e : a.expr? <;> cases f : Code.arms? rest <;> simp_all [Code.arms?, Code.gapsOfArms]

theorem Code.defs?_isSome : (defs : List (Label × List JParam × Code)) →
    ((Code.defs? defs).isSome = true ↔ Code.gapsOfDefs defs = [])
  | [] => by simp [Code.defs?, Code.gapsOfDefs]
  | (_, _, a) :: rest => by
    have h := a.expr?_isSome
    have k := Code.defs?_isSome rest
    cases e : a.expr? <;> cases f : Code.defs? rest <;> simp_all [Code.defs?, Code.gapsOfDefs]
end

theorem Draft.program?_isSome (d : Draft) : d.program?.isSome = true ↔ d.gaps = [] := by
  have : ∀ es : List DraftEntry, (es.mapM DraftEntry.entry?).isSome = true ↔ es.flatMap (·.body.gaps) = [] := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      have h := e.body.expr?_isSome
      cases f : e.body.expr? <;> cases g : es.mapM DraftEntry.entry? <;>
        simp_all [DraftEntry.entry?, List.mapM_cons]
  simp only [Draft.program?, Draft.gaps, Option.isSome_map]
  exact this d.entries

end Out
