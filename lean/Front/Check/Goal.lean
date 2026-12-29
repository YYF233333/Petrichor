module

public import Front.Check.Conv
public import Front.Check.Shape
public import Types.Dec.Common
public import Types.Proof.Dec.Shape

public section

/-
How a value that waits becomes one of a type (§3.2.1), and which type it gets where nobody
wants one (§3.2.3).

- `Build s t` (`Front.Check.Chosen`) records the conversion, for the code and for constants.
  `fit` reports any mismatch at the part of the expression that caused it.
- `together`: the type that the sources have in common, as the type layer decides it.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

/-! ## How it becomes a value of a type -/

/-- Both, each with its own errors. -/
@[inline] def _root_.Out.Judge.both {σ α β : Type} (j : Judge σ α) (k : Judge σ β) : Judge σ (α × β) where
  run v s := match j.run v s, k.run v s with
    | (.ok a, ds), (.ok b, es) => (.ok (a, b), ds ++ es)
    | (.error r, ds), (_, es) | (.ok _, ds), (.error r, es) => (.error r, ds ++ es)

/-- What `j` finds, where somebody else reports why it finds nothing. -/
def _root_.Out.Judge.silent {α : Type} (j : Out.Judge St α) : Out.Judge St α where
  run v s := ((j.run v s).1, [])

/-- What `j` finds, or `x` where it finds nothing. Somebody else reports why. -/
def _root_.Out.Judge.orElse {α : Type} (x : α) (j : Out.Judge St α) : Out.Judge St α where
  run v s := match j.run v s with
    | (.ok a, _) => (.ok a, [])
    | (.error _, _) => (.ok x, [])

/-- Where the code is, for the places of errors. -/
structure Where where
  piece : Piece
  Δ     : Env := []

def Where.at_ (w : Where) (n : UInt32) : Place := ⟨w.piece, .node n⟩

/-- A new value has a `t` in it, so there has to be one. Whoever has a value of a type parameter has been given it (§3.6.2). -/
def Where.holds (w : Where) (n : UInt32) (t : Ty) : Judge St Unit :=
  .demand (Front.mayBuild w.Δ (fun _ => true) t) (.lacks t .finite) (w.at_ n)

/-- The source has a form that the type layer decides on. -/
def shapedSrc (H : Hier) (Δ : Env) : Src → Bool
  | .val _ t => t == .void || shapedTy H Δ t
  | .none => true
  | .some g | .ok g | .err g => shapedSrc H Δ g
  | .array es => es.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e
  | .dict ks vs => (ks.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e) && vs.attach.all fun ⟨e, _⟩ => shapedSrc H Δ e

theorem shapedSrc_sound {H : Hier} {Δ : Env} : ∀ {g : Src}, shapedSrc H Δ g = true → ShapedSrc H Δ g
  | .val _ t, h => .val fun n => (shapedTy_iff ..).mp (by simpa [shapedSrc, n] using h)
  | .none, _ => .none
  | .some g, h => .some (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .ok g, h => .ok (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .err g, h => .err (shapedSrc_sound (by simpa [shapedSrc] using h))
  | .array es, h => .array fun e m => shapedSrc_sound (by simp only [shapedSrc, List.all_eq_true] at h; exact h ⟨e, m⟩ (List.mem_attach ..))
  | .dict ks vs, h => by
    simp only [shapedSrc, Bool.and_eq_true, List.all_eq_true] at h
    exact .dict (fun e m => shapedSrc_sound (h.1 ⟨e, m⟩ (List.mem_attach ..))) fun e m => shapedSrc_sound (h.2 ⟨e, m⟩ (List.mem_attach ..))

/-- `common`, where the type layer has decided it: on types that a project can have. Others
come from no checked code. -/
def commonIn (Δ : Env) (gs : List Src) (v : DeclView) : Option Ty :=
  if shapedEnv v.hier Δ && gs.all (shapedSrc v.hier Δ) then common v.hier Δ gs else none

/-- The type that all sources have in common (§3.2.3); `none` if there is none. It rests on
the headers of the classes in them. Most groups are of one type, and need no question. -/
def commonOf (Δ : Env) (ss : List Shape) : Judge St (Option Ty) :=
  match oneType (Shape.allSrcs ss) with
  | some t => pure (some t)
  | none => .rests (Front.commonReads Δ (Shape.allSrcs ss)) (commonIn Δ (Shape.allSrcs ss))
where
  oneType : List Src → Option Ty
    | .val _ t :: gs => if gs.all fun g => match g with | .val _ u => u == t | _ => false then some t else none
    | _ => none

mutual

/-- Every part has a value; a call of a function that gives nothing has none (§3.1.1). -/
def valued (w : Where) : Shape → Judge St Unit
  | .val n t _ => if t = .void then .refuse .noValue (w.at_ n) else pure ()
  | .none _ => pure ()
  | .some _ s | .ok _ s | .err _ s => valued w s
  | .array _ es => valuedAll w es
  | .dict _ ks vs => do let _ ← .both (valuedAll w ks) (valuedAll w vs)
  | .cond _ a b => do let _ ← .both (valued w a) (valued w b)

def valuedAll (w : Where) : List Shape → Judge St Unit
  | [] => pure ()
  | s :: ss => do let _ ← .both (valued w s) (valuedAll w ss)

end

/-- The type of `ss` together, or the error at the node `n`. -/
def together (w : Where) (n : UInt32) (ss : List Shape) : Judge St Ty := do
  valuedAll w ss
  match ← commonOf w.Δ ss with
  | some t => return t
  | none =>
    -- Nothing disagrees, so there is too little to tell: `[]`, `[None]`, `Ok(1)`.
    if (Shape.outlines ss).isSome then .refuse .untyped (w.at_ n)
    -- What each is by itself, or each part of the only one. `[]` is an array at least.
    let own ← (match ss with | [.array _ es] => es | [.cond _ a b] => [a, b] | _ => ss).mapM fun s => do
      match ← commonOf w.Δ [s], s with
      | some t, _ => return [t]
      | none, .array .. => return [.builtin .bareArray]
      | none, .dict .. => return [.builtin .bareDict]
      | none, s => return Shape.allTypes [s]
    let ts := match own.flatten.eraseDups with
      | a :: b :: ts => a :: b :: ts
      | _ => (Shape.allTypes ss).eraseDups
    if ts.length < 2 then .refuse .untyped (w.at_ n) else .refuse (.noCommonType ts) (w.at_ n)

/-- `n` layers around a type. -/
@[expose] def layers : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .option (layers n t)

def How.layers {t : Ty} : (n : Nat) → How t (Check.layers n t)
  | 0 => .same
  | n + 1 => .wrap (How.layers n)

mutual

/-- How `s` becomes a `t`. Where a part does not, the error stands at that part, and each has
its own. -/
def fit (w : Where) : (s : Shape) → (t : Ty) → Judge St (Build s t)
  | .val _ (.task _) _, .task (.record [] []) => return .val (.row Builtin.sameAs)
  | .val n s o, t => do
    if s = .void then .refuse .noValue (w.at_ n)
    match ← convert { origin := o, at_ := w.at_ n, Δ := w.Δ, is := s.ty, wants := t } s.ty t with
    | some h => return .val h
    | none => .refuse (.mismatch s.ty t) (w.at_ n)
  | .none _, .option _ => pure .none
  | .none _, .variant => pure .nil
  | .none n, t => .refuse (.mismatch (.option .void) t) (w.at_ n)
  | .cond _ a b, t => do
    let (a, b) ← .both (fit w a t) (fit w b t)
    return .cond a b
  | .some n s, .option t => do w.holds n t; return .some (← fit w s t)
  -- It gets its type alone, and that converts.
  | .some n s, t => return .lifted (← lone w n 1 s t)
  | .ok n s, .result a _ => do w.holds n a; return .ok (← fit w s a)
  | .err n s, .result _ e => do w.holds n e; return .err (← fit w s e)
  | .ok n s, .option t => return .wrap (← fit w (.ok n s) t)
  | .err n s, .option t => return .wrap (← fit w (.err n s) t)
  | .ok n s, t => .refuse (.mismatch (.result (s.types.headD .void) .void) t) (w.at_ n)
  | .err n s, t => .refuse (.mismatch (.result .void (s.types.headD .void)) t) (w.at_ n)
  | .array n es, .option t => return .wrap (← fit w (.array n es) t)
  | .array _ es, .array t => return .array .array (← fitAll w es t)
  | .array _ es, .builtin .bareArray => return .array .bare (← fitAll w es .variant)
  | .array _ es, .variant => return .then_ (.array .bare (← fitAll w es .variant)) (.row (Library.variant_of _))
  | .array n es, .builtin b =>
    match e : b.elem? with
    | some c => do return .array (.packed e) (← fitAll w es (.builtin c))
    | none => alone n (.array n es) (.builtin b)
  | .array n es, t => alone n (.array n es) t
  | .dict n ks vs, .option t => return .wrap (← fit w (.dict n ks vs) t)
  | .dict _ ks vs, .dict k v => do
    let (ks, vs) ← .both (fitAll w ks k) (fitAll w vs v)
    return .dict .dict ks vs
  | .dict _ ks vs, .builtin .bareDict => do
    let (ks, vs) ← .both (fitAll w ks .variant) (fitAll w vs .variant)
    return .dict .bare ks vs
  | .dict _ ks vs, .variant => do
    let (ks, vs) ← .both (fitAll w ks .variant) (fitAll w vs .variant)
    return .then_ (.dict .bare ks vs) (.row (Library.variant_of _))
  | .dict n ks vs, t => alone n (.dict n ks vs) t
termination_by s t => (sizeOf s, 0, sizeOf t)
where
  /-- It has no place in a `t`, so it needs a type of its own, which then does not convert:
  an array or a dictionary goes to no other form of type. -/
  alone (n : UInt32) (s : Shape) (t : Ty) : Judge St (Build s t) := do
    let u ← together w n [s]
    .refuse (.mismatch u t) (w.at_ n)

/-- How `s` with `k` calls of `Some` around it, the outermost at the node `n`, becomes a `t`
that has no layer for them. -/
def lone (w : Where) (n : UInt32) (k : Nat) : (s : Shape) → (t : Ty) → Judge St (Build s t)
  | .cond _ a b, t => do
    let (a, b) ← .both (lone w n k a t) (lone w n k b t)
    return .cond a b
  | .some _ s, t => return .lifted (← lone w n (k + 1) s t)
  | s, t => do
    let u ← together w s.at_ [s]
    let b ← fit w s u
    let origin := match s with | .val _ _ o => o | _ => {}
    match ← convert { origin, at_ := w.at_ n, Δ := w.Δ, is := layers k u, wants := t } (layers k u) t with
    | some h => return .then_ b (.seq (.layers k) h)
    | none => .refuse (.mismatch (layers k u) t) (w.at_ n)
termination_by s t => (sizeOf s, 1, sizeOf t)

def fitAll (w : Where) : (ss : List Shape) → (t : Ty) → Judge St (BuildAll ss t)
  | [], _ => pure .nil
  | s :: ss, t => do
    let (b, bs) ← .both (fit w s t) (fitAll w ss t)
    return .cons b bs
termination_by ss t => (sizeOf ss, 0, sizeOf t)

end

/-! ## The names of signals

A type that a place wants has its names. One that is found from the sources keeps those that
all sources give (§3.2.4, `Hier.named`). A part that is missing gives no names and takes none
away: in `Ok(left) if c else Err(right)` each arm of the `Result` has one source. -/

mutual

/-- The names of a signal's parameters stand in it; with `inClass`, in an argument of a class
or an interface. -/
def hasNames (inClass : Bool) : View → Bool
  | .void | .variant | .builtin _ | .param _ => false
  | .signal names ts => (!inClass && names.isSome) || hasNamesAny inClass ts
  | .cls _ ts | .iface _ ts => hasNamesAny false ts
  | .struct_ _ ts | .enum_ _ ts | .record _ ts => hasNamesAny inClass ts
  | .packedScene t | .option t | .task t | .settled t | .array t => hasNames inClass t
  | .result a b | .dict a b => hasNames inClass a || hasNames inClass b
  | .func _ ps qs none r => hasNamesAny inClass ps || hasNamesAny inClass qs || hasNames inClass r
  | .func _ ps qs (some t) r => hasNamesAny inClass ps || hasNamesAny inClass qs || hasNames inClass t || hasNames inClass r

def hasNamesAny (inClass : Bool) : List View → Bool
  | [] => false
  | t :: ts => hasNames inClass t || hasNamesAny inClass ts

end

/-- `s` without its conditions. -/
def Shape.arms : Shape → List Shape
  | .cond _ a b => a.arms ++ b.arms
  | s => [s]

/-- What the sources `ss` of a `t` put into its parts: into the only one, or into the first and the second. -/
def partsOf (t : Ty) (ss : List Shape) : List Shape × List Shape :=
  let arms := ss.flatMap Shape.arms
  match t with
  | .option _ => (arms.flatMap fun | .none _ => [] | .some _ s => [s] | .val n (.option u) o => [.val n u o] | s => [s], [])
  | .array _ => (arms.flatMap fun | .array _ es => es | .val n (.array u) o => [.val n u o] | _ => [], [])
  | .result .. =>
    (arms.flatMap fun | .ok _ s => [s] | .val n (.result u _) o => [.val n u o] | _ => [],
     arms.flatMap fun | .err _ s => [s] | .val n (.result _ u) o => [.val n u o] | _ => [])
  | .dict .. =>
    (arms.flatMap fun | .dict _ ks _ => ks | .val n (.dict u _) o => [.val n u o] | _ => [],
     arms.flatMap fun | .dict _ _ vs => vs | .val n (.dict _ u) o => [.val n u o] | _ => [])
  | _ => ([], [])

/-- `t`, with the names that `ss` give together. `none` if they have to be looked for in the
bases of a class, as those of a `Box[Signal[int]]` that becomes a `Base[Signal[int]]`. -/
def viewOf : Ty → List Shape → Option View
  | .option t, ss => return .option (← viewOf t (partsOf (.option t) ss).1)
  | .array t, ss => return .array (← viewOf t (partsOf (.array t) ss).1)
  | .result a b, ss => do
    let (xs, ys) := partsOf (.result a b) ss
    return .result (← viewOf a xs) (← viewOf b ys)
  | .dict a b, ss => do
    let (xs, ys) := partsOf (.dict a b) ss
    return .dict (← viewOf a xs) (← viewOf b ys)
  | t, ss =>
    let views := (ss.flatMap Shape.arms).filterMap fun | .val _ u _ => some u | _ => none
    if views.any fun u => hasNames true u && u.ty ≠ t then none else some (noDecls.named views t)

mutual

def Shape.named : Shape → Bool
  | .val _ t _ => hasNames false t
  | .none _ => false
  | .some _ s | .ok _ s | .err _ s => s.named
  | .array _ es => Shape.anyNamed es
  | .dict _ ks vs => Shape.anyNamed ks || Shape.anyNamed vs
  | .cond _ a b => a.named || b.named

def Shape.anyNamed : List Shape → Bool
  | [] => false
  | s :: ss => s.named || Shape.anyNamed ss

end

/-! ## The steps -/

/-- How `s` becomes a value: of the type that its place wants, or of its own. -/
def decide (w : Where) : Shape → Option View → Judge St Became
  | s, some t => return ⟨s, t, ← fit w s t.ty⟩
  | s, none => do
    let t ← together w s.at_ [s]
    let t ← if s.named then match viewOf t [s] with
        | some t => pure t
        | none => unwritten "goals" (w.at_ s.at_)
      else pure t.unnamed
    return ⟨s, t, ← fit w s t.ty⟩

/-- The node `n` has been worked out, and here its value is wanted. If its place wants a type
(`Step.want`), it becomes one of that. -/
def made (w : Where) (n : UInt32) : Judge St Became := Step.resolve n (decide w)

end Check
