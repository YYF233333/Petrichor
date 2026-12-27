module

public import Types.Proof.Subst
public import Std.Data.HashMap.Lemmas

public section

/- Deciding whether a type has a value that can be built (§3.6.2). -/

namespace Types.FinCheck

-- Shaped does not require the two lookups at the same DeclId to be disjoint.
inductive Head where
  | struct_ (s : DeclId)
  | enum_ (d : DeclId)
  deriving DecidableEq, Hashable

def Head.params (H : Hier) : Head → Env
  | .struct_ s => ((H.struct? s).map (·.typeParams)).getD []
  | .enum_ d => ((H.enum? d).map (·.typeParams)).getD []

def Head.ids (H : Hier) (d : Head) := (d.params H).map (·.id)

abbrev Flags := List (TypeParamId × Bool)

structure Key (H : Hier) where
  head : Head
  flags : Flags
  fits : flags.length ≤ (head.ids H).length
  scope : flags.map Prod.fst ⊆ head.ids H
  deriving DecidableEq, Hashable

/-- A positive answer is permanent. A request can become unnecessary as
other rows succeed, so keep it as a hint only for recursive calls. -/
structure Cache (H : Hier) where
  yes : Std.HashMap (Key H) Unit := {}
  hints : Std.HashMap (Key H) TypeParamId := {}

/-- During a pass a row can return false (none) or request an argument. -/
abbrev Seen (H : Hier) := Std.HashMap (Key H) (Option TypeParamId)

variable {H : Hier}

inductive Answer (m : Cache H) (v : Seen H) where
  | value (b : Bool)
  | ask (p : TypeParamId)
  | need (k : Key H) (fresh : k ∉ v) (unknown : k ∉ m.yes)

variable {m : Cache H} {v : Seen H}

theorem lookup_mem {α : Type} {p : TypeParamId} {xs : List (TypeParamId × α)}
    {a : α} (h : xs.lookup p = some a) : (p, a) ∈ xs := by
  obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.mp h
  simp [e]

def Key.add (k : Key H) (p : TypeParamId) (b : Bool) (hp : p ∈ k.head.ids H)
    (h : k.flags.length < (k.head.ids H).length) : Key H :=
  ⟨k.head, (p, b) :: k.flags, h, List.cons_subset.mpr ⟨hp, k.scope⟩⟩

/-- Follow the argument requests recorded for this declaration. The argument
computations stay suspended until a field actually asks for them. -/
def follow (m : Cache H) (v : Seen H) (args : List (TypeParamId × (Unit → Answer m v)))
    (k : Key H) (scope : ∀ p a, args.lookup p = some a → p ∈ k.head.ids H)
    (n : Nat) (len : k.flags.length + n = (k.head.ids H).length) : Answer m v :=
  if hy : k ∈ m.yes then .value true else
  match hv : v[k]? with
  | none => .need k (by simp [Std.HashMap.mem_iff_isSome_getElem?, hv]) hy
  | some none => .value false
  | some (some p) =>
    match n with
    | 0 => .value false
    | n + 1 =>
      match ha : args.lookup p with
      | none => .value false
      | some a =>
        match a () with
        | .value b =>
          follow m v args (k.add p b (scope p a ha) (by omega)) scope
            n (by simp only [Key.add, List.length_cons]; omega)
        | r => r

def call (m : Cache H) (v : Seen H) (d : Head) (args : List (Unit → Answer m v)) : Answer m v :=
  let ids := d.ids H
  follow m v (ids.zip args) ⟨d, [], Nat.zero_le _, List.nil_subset _⟩
    (fun _ _ h => (List.of_mem_zip (lookup_mem h)).1) ids.length (Nat.zero_add _)

/-- Scan a conjunction (true) or disjunction (false) in declaration order. -/
def scan {α : Type} (all : Bool) (f : α → Answer m v) : List α → Answer m v
  | [] => .value all
  | x :: xs =>
    match f x with
    | .value b => if b == all then scan all f xs else .value b
    | r => r

mutual
def eval (m : Cache H) (v : Seen H) (env : TypeParamId → Answer m v) : Ty → Answer m v
  | .param p => env p
  | .result a b =>
    match eval m v env a with
    | .value false => eval m v env b
    | r => r
  | .record _ ts => scan true (fun a => a ()) (suspend m v env ts)
  | .struct_ s args => call m v (.struct_ s) (suspend m v env args)
  | .enum_ (.script d) args =>
    if H.isPlainEnum (.script d) then .value true
    else call m v (.enum_ d) (suspend m v env args)
  | .enum_ e _ => .value (H.isPlainEnum e)
  | t => .value t.isLeaf

def suspend (m : Cache H) (v : Seen H) (env : TypeParamId → Answer m v) :
    List Ty → List (Unit → Answer m v)
  | [] => []
  | t :: ts => (fun _ => eval m v env t) :: suspend m v env ts
end

def param (fs : Flags) (p : TypeParamId) : Answer m v :=
  match fs.lookup p with
  | some b => .value b
  | none => .ask p

def body (m : Cache H) (v : Seen H) (k : Key H) : Answer m v :=
  let read := eval m v (param k.flags)
  match k.head with
  | .struct_ s =>
    match H.struct? s with
    | some e => scan true (fun f => read (H.fieldTy s f.name)) e.fields
    | none => .value false
  | .enum_ d =>
    match H.enum? d with
    | some ⟨_, .payload cs⟩ =>
      scan false (fun c => scan true (fun f => read f.2) c.2) cs
    | _ => .value false

/- The bound is used only in the termination proof. Even without Shaped, the
two UInt32s in an ID and each declaration's own parameter list are finite. -/
private theorem bounded (H : Hier) :
    ∃ n, ∀ {α : Type} (m : Std.HashMap (Key H) α), m.size ≤ n := by
  let words := (List.range (2 ^ 32)).map UInt32.ofNat
  have word (i : UInt32) : i ∈ words :=
    List.mem_map.mpr ⟨i.toNat, List.mem_range.mpr i.toNat_lt, UInt32.ofNat_toNat⟩
  let heads := words.flatMap fun i => words.flatMap fun j =>
    [Head.struct_ ⟨i, j⟩, Head.enum_ ⟨i, j⟩]
  have head (d : Head) : d ∈ heads := by
    cases d with
    | struct_ s | enum_ s =>
      exact List.mem_flatMap.mpr ⟨s.file, word _, List.mem_flatMap.mpr ⟨s.path, word _, by simp⟩⟩
  have lists (ids : List TypeParamId) (n : Nat) : ∃ l : List Flags,
      ∀ fs : Flags, fs.length ≤ n → fs.map Prod.fst ⊆ ids → fs ∈ l := by
    induction n with
    | zero => exact ⟨[[]], fun fs h _ => by simp_all⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨[] :: ids.flatMap (fun p => l.flatMap fun fs =>
        [(p, false) :: fs, (p, true) :: fs]), ?_⟩
      rintro (_ | ⟨⟨p, b⟩, fs⟩) h s
      · exact .head _
      · obtain ⟨hp, hs⟩ := List.cons_subset.mp s
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr
          ⟨fs, hl fs (Nat.le_of_succ_le_succ h) hs, by cases b <;> simp⟩⟩)
  let all := heads.flatMap fun d =>
    (lists (d.ids H) (d.ids H).length).choose.filterMap fun fs =>
      if h : fs.length ≤ (d.ids H).length ∧ fs.map Prod.fst ⊆ d.ids H then
        some (Key.mk d fs h.1 h.2) else none
  refine ⟨all.length, fun {α} m => ?_⟩
  rw [← Std.HashMap.length_keys]
  apply Std.HashMap.nodup_keys.length_le_of_subset
  intro k _
  refine List.mem_flatMap.mpr ⟨k.head, head _, List.mem_filterMap.mpr ⟨k.flags,
    (lists _ _).choose_spec k.flags k.fits k.scope, ?_⟩⟩
  simp [k.fits, k.scope]

def current (Φ : TypeParamId → Bool) (t : Ty) (m : Cache H) (v : Seen H) :
    List (Key H) → Answer m v
  | [] => eval m v (fun p => .value (Φ p)) t
  | k :: _ => body m v k

/-- A success or a new request can invalidate earlier failures. Drop the
affected rows before the next field or alternative can consult them. -/
def clear (v : Seen H) (rows : List (Key H)) : Seen H :=
  rows.foldl (fun a k => a.erase k) v

theorem lookup_clear {k : Key H} {rows : List (Key H)} :
    (clear v rows)[k]? = if k ∈ rows then none else v[k]? := by
  induction rows generalizing v with
  | nil => simp [clear]
  | cons x xs ih =>
    change (clear (v.erase x) xs)[k]? = _
    rw [ih, Std.HashMap.getElem?_erase]
    simp only [List.mem_cons, beq_iff_eq]
    grind

inductive Update where
  | yes
  | hint (p : TypeParamId)

def Cache.publish (m : Cache H) (k : Key H) : Update → Cache H
  | .yes => { m with yes := m.yes.insert k () }
  | .hint p => { m with hints := m.hints.insert k p }

/-- Each pending row is fresh in the positive table. This makes every
success a strict increase, even when it invalidates earlier failures. -/
structure Pending (m : Cache H) (v : Seen H) (stack retry : List (Key H)) : Prop where
  todo : ∀ k ∈ stack, k ∈ v ∧ k ∉ m.yes ∧ k ∉ retry
  nodup : stack.Nodup
  seen : ∀ k ∈ retry, k ∈ v

variable {stack retry : List (Key H)} {k : Key H}

theorem Pending.push (p : Pending m v stack retry) (fresh : k ∉ v) (unknown : k ∉ m.yes) :
    Pending m (v.insert k m.hints[k]?) (k :: stack) retry := by
  refine ⟨?_, List.nodup_cons.mpr ⟨fun hk => fresh (p.todo k hk).1, p.nodup⟩,
    fun j hj => Std.HashMap.mem_insert.mpr (.inr (p.seen j hj))⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | h
  · exact ⟨Std.HashMap.mem_insert_self, unknown, fun h => fresh (p.seen _ h)⟩
  · obtain ⟨mem, rest⟩ := p.todo _ h
    exact ⟨Std.HashMap.mem_insert.mpr (.inr mem), rest⟩

theorem Pending.pop (p : Pending m v (k :: stack) retry) (a : Option TypeParamId) :
    Pending m (v.insert k a) stack (k :: retry) := by
  obtain ⟨head, tail⟩ := List.nodup_cons.mp p.nodup
  refine ⟨?_, tail, List.forall_mem_cons.mpr ⟨Std.HashMap.mem_insert_self,
    fun j hj => Std.HashMap.mem_insert.mpr (.inr (p.seen j hj))⟩⟩
  intro j hj
  obtain ⟨mem, h, out⟩ := p.todo j (.tail _ hj)
  exact ⟨Std.HashMap.mem_insert.mpr (.inr mem), h, by simp [out]; intro e; exact head (e ▸ hj)⟩

theorem Pending.save (p : Pending m v (k :: stack) retry) (a : Update) :
    Pending (m.publish k a) (clear v (k :: retry)) stack [] := by
  obtain ⟨head, tail⟩ := List.nodup_cons.mp p.nodup
  refine ⟨?_, tail, by simp⟩
  intro j hj
  obtain ⟨mem, h, out⟩ := p.todo j (.tail _ hj)
  have ne : k ≠ j := fun eq => head (eq.symm ▸ hj)
  refine ⟨?_, ?_, by simp⟩
  · rw [Std.HashMap.mem_iff_isSome_getElem?, lookup_clear]
    simpa [Ne.symm ne, out, ← Std.HashMap.mem_iff_isSome_getElem?] using mem
  · cases a <;> simp [Cache.publish, Std.HashMap.mem_insert, ne, h]

/-- Start a row at false. If a recursive call needs an argument, learn the
request and try the row again. The recursive instance may now succeed without
forcing that argument in the caller. After a new fact, keep only active rows. -/
def search (Φ : TypeParamId → Bool) (t : Ty) (m : Cache H) (v : Seen H)
    (stack retry : List (Key H)) (p : Pending m v stack retry) : Bool :=
  match current Φ t m v stack with
  | .need k fresh unknown =>
    search Φ t m (v.insert k m.hints[k]?) (k :: stack) retry (p.push fresh unknown)
  | .value false =>
    match stack with
    | k :: ks => search Φ t m (v.insert k none) ks (k :: retry) (p.pop _)
    | [] => false
  | .value true =>
    match stack with
    | k :: ks => search Φ t (m.publish k .yes) (clear v (k :: retry)) ks [] (p.save _)
    | [] => true
  | .ask x =>
    match stack with
    | k :: ks =>
      if k ∈ m.hints then search Φ t m (v.insert k (some x)) ks (k :: retry) (p.pop _)
      else search Φ t (m.publish k (.hint x)) (clear v (k :: retry)) ks [] (p.save _)
    | [] => false
termination_by ((bounded H).choose - m.yes.size, (bounded H).choose - m.hints.size,
  (bounded H).choose - v.size, stack.length)
decreasing_by
  all_goals simp [Prod.lex_def, Cache.publish]
  · have h := (bounded H).choose_spec (v.insert k m.hints[k]?)
    simp only [Std.HashMap.size_insert, fresh, ↓reduceIte] at h ⊢
    omega
  · simp [Std.HashMap.size_insert, (p.todo k (.head _)).1]
  · left
    have h := (bounded H).choose_spec (m.yes.insert k ())
    simp only [Std.HashMap.size_insert, (p.todo k (.head _)).2.1, ↓reduceIte] at h ⊢
    omega
  · simp [Std.HashMap.size_insert, (p.todo k (.head _)).1]
  · left
    have h := (bounded H).choose_spec (m.hints.insert k x)
    have fresh : k ∉ m.hints := by assumption
    simp only [Std.HashMap.size_insert, fresh, ↓reduceIte] at h ⊢
    omega

end Types.FinCheck

/-- Decides `Finite` for the parameters that `Φ` accepts. -/
def Types.finite (H : Types.Hier) (Φ : Types.TypeParamId → Bool) (t : Types.Ty) : Bool :=
  Types.FinCheck.search (H := H) Φ t {} {} [] [] ⟨by simp, by simp, by simp⟩
