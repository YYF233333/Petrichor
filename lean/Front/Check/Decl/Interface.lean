import Front.Check.Decl.Above

/-
What interfaces ask for (§2.1.3, §2.6.3 point 4), and the methods without a body that a
class leaves to the ones below it (§2.1.1 point 5).

Every requirement is compared with every one of its name, so none has to be chosen first
where several interfaces have it. A class answers for the interfaces that it names itself,
and for those of the abstract classes right above it, which could leave them open. The first
class above that is not abstract has answered for its own.
-/

namespace Check
open Out Types
open Front (DeclView Decl DeclKind HostMember)

section
variable {σ : Type} [Info σ]

/-! ## Requirements -/

/-- The member `member` of the interface `iface` at `args`. -/
structure Need where
  name   : NameId
  iface  : DeclId
  member : DeclId
  decl   : Decl
  args   : List View
  deriving DecidableEq

def Need.said (r : Need) : J σ SaidAt := do
  return ⟨.script r.iface r.member r.decl, ← argsAt r.iface r.args⟩

/-- What the interface `i` says itself, each name once. -/
def ownNeeds (i : DeclId) (args : List View) : J σ (List Need) := do
  let mut found := []
  for m in ← .fact (.members i) do
    if let some e ← decl? m then
      if let some n := e.name then
        if !found.any fun (r : Need) => r.name == n then found := found ++ [⟨n, i, m, e, args⟩]
  return found

/-- With what its parents ask for and it does not restate. `k` is above its depth. -/
def needsOf : Nat → DeclId → List View → J σ (List Need)
  | 0, _, _ => pure []
  | k + 1, i, args => do
    let own ← ownNeeds i args
    let ids ← paramsAt i
    let mut all := own
    for j in (← .item (.iface i)).says.parents do
      for r in ← needsOf k j.iface (through ids args j.args) do
        if !(own.any fun o => o.name == r.name) && !all.contains r then all := all ++ [r]
    return all

/-- The same for a list of interfaces that a declaration names, whose scope is `ids`, at
`args`. -/
def needsIn (is : List IfaceApp) (ids : List TypeParamId) (args : List View) : J σ (List Need) := do
  let mut all := []
  for j in is do
    for r in ← needsOf ((← .item (.iface j.iface)).says.depth + 1) j.iface (through ids args j.args) do
      if !all.contains r then all := all ++ [r]
  return all

/-! ## Interfaces above an interface -/

/-- None of `ms` does what each of the others asks for. -/
def noneServes (c : DeclId) (ms : List SaidAt) (v : DeclView) : Bool :=
  !ms.isEmpty && ms.all fun a => ms.any fun b => (shortOf c a b v).isSome

theorem noneServes_no (p43 : Decided) {c : DeclId} {ms : List SaidAt} {v w : DeclView} (h : v.Mends w)
    (n : noneServes c ms v = true) : noneServes c ms w = true := by
  simp only [noneServes, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at n ⊢
  exact ⟨n.1, fun a m => let ⟨b, k, s⟩ := n.2 a m; ⟨b, k, shortOf_no p43 h s⟩⟩

/-- §2.1.3.2: where the parents of an interface ask for different things under one name, one
of these does for all, or the interface says itself what does. What it says itself does for
each parent. -/
def parents_2_1_3_2 (p43 : Decided) (d : DeclId) (e : Decl) : J σ Unit := do
  if e.kind != .iface then return
  let ids ← paramsAt d
  let own ← ownNeeds d (ids.map .param)
  let above ← needsIn (← .item (.iface d)).says.parents ids (ids.map .param)
  let at_ ← placeOf d
  .each <|
    (above.map (·.name)).eraseDups.map fun n => do
      let rs := above.filter (·.name == n)
      match own.find? (·.name == n) with
      | some m => .each <| rs.map fun r => do
          does p43 d n ⟨.script d m.member m.decl, []⟩ (← r.said) (← placeOf m.member) [.code (← placeOf r.member)]
      | none =>
        let said ← rs.mapM Need.said
        let also ← rs.mapM fun r => return Stand.code (← placeOf r.member)
        .refuted (fun v => if noneServes d said v then some (.parentsClash n, also) else none)
          (fun h x k => by
            split at k
            · rename_i s
              cases k
              exact ⟨_, by rw [ite_eq_left (noneServes_no p43 h s)], rfl⟩
            · cases k)
          at_

/-! ## Interfaces and abstract methods above a class -/

def isAbstract (e : Decl) : J σ Bool := do return e.annotations.contains (← .fact (.name "abstract"))

/-- The class `c` at `args`, and the abstract classes right above it. -/
def openAbove : Nat → DeclId → List View → J σ (List (DeclId × List View))
  | 0, c, _ => .stop (.item (.cls c))
  | k + 1, c, args => do
    match ← .item (.base c) with
    | none => .stop (.item (.base c))
    | some ⟨.script b, as⟩ =>
      match ← decl? b with
      | some o =>
        if ← isAbstract o then
          return (c, args) :: (← openAbove k b (through (← paramsAt c) args as))
        return [(c, args)]
      | none => return [(c, args)]
    | some _ => return [(c, args)]

/-- The member may be used by everyone that may use its class (§2.4.4): it is `pub`, or
overrides a method that is. -/
def isPublic (e : Decl) : J σ Bool := do
  if e.pub then return true
  let some c := e.parent | return false
  mayUse.overrides (some e) c

/-- A name that the class `c` leaves open, and the place of the declaration that asks for it. If
`by_` is there, a member from above has the name, and it depends on their types whether it
serves. -/
structure Lack where
  name : NameId
  at_  : Place
  by_  : Option (SaidAt × SaidAt) := none

def Lack.is (c : DeclId) (v : DeclView) (l : Lack) : Bool :=
  match l.by_ with
  | none => true
  | some (mine, theirs) => (shortOf c mine theirs v).isSome

theorem Lack.is_no (p43 : Decided) {c : DeclId} {v w : DeclView} (h : v.Mends w) {l : Lack} (n : l.is c v = true) :
    l.is c w = true := by
  unfold Lack.is at n ⊢
  split
  · rfl
  · rename_i e; simp only [e] at n; exact shortOf_no p43 h n

/-- What a class leaves open of `ls`. -/
def openOf (c : DeclId) (ls : List Lack) (v : DeclView) : Option (Issue × List Stand) :=
  match ls.filter (·.is c v) with
  | [] => none
  | l :: ls => some (.unimplemented ((l :: ls).map (·.name)).eraseDups, (l :: ls).map fun l => .code l.at_)

theorem openOf_no (p43 : Decided) {c : DeclId} {ls : List Lack} {v w : DeclView} (h : v.Mends w) (x : Issue × List Stand)
    (n : openOf c ls v = some x) : ∃ y, openOf c ls w = some y ∧ y.1.code = x.1.code := by
  unfold openOf at n ⊢
  split at n
  · cases n
  · rename_i l _ s
    cases n
    have m := List.mem_filter.mp (s ▸ List.mem_cons_self : l ∈ ls.filter (·.is c v))
    have m : l ∈ ls.filter (·.is c w) := List.mem_filter.mpr ⟨m.1, Lack.is_no p43 h m.2⟩
    obtain ⟨_, _, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
    rw [e]
    exact ⟨_, rfl, rfl⟩

/-- §2.1.1.5, §2.1.3.3, §2.6.3.4: a class has a public member for whatever its interfaces ask
for, and a body for each method that a class above it left without, or it is `@abstract`. The
error stands at the class for what is missing, and for a member that a class above has and that
does not serve; at the member, if the class has one itself that does not. -/
def serves_2_1_3_3 (p43 : Decided) (d : DeclId) (e : Decl) : J σ Unit := do
  if e.kind != .cls then return
  let args := (← paramsAt d).map .param
  let all ← openAbove (← walkBound) d args
  let mayLeave ← isAbstract e
  let mut lacks : List Lack := []
  let mut own : List (Judge σ Unit) := []
  -- The classes from which `all` has come so far, so that a member of one of them has been
  -- compared with what is asked there.
  for ((c, as), i) in all.zipIdx do
    for m in ← .fact (.members c) do
      if let some x ← decl? m then
        if let some n := x.name then
          if isInstance x && (← isAbstract x) then
            if let some (.script k _ _) ← inherited n (← walkBound) (.script d) args then
              if k == m then lacks := lacks ++ [⟨n, ← placeOf m, none⟩]
    for r in ← needsIn (← .item (.cls c)).says.implements (← paramsAt c) as do
      let asked ← placeOf r.member
      let theirs ← r.said
      match ← inherited r.name (← walkBound) (.script d) args with
      | none => lacks := lacks ++ [⟨r.name, asked, none⟩]
      | some (.host _ m) => lacks := lacks ++ [⟨r.name, asked, some (⟨.host m, []⟩, theirs)⟩]
      | some (.script m x bs) =>
        let some o ← scopeOf x | return
        let mine : SaidAt := ⟨.script o m x, ← argsAt o bs⟩
        let isPub ← isPublic x
        if o == d then
          let at_ ← placeOf m
          own := own ++ [if isPub then does p43 d r.name mine theirs at_ [.code asked]
            else .refuse (.override r.name .pub) at_ [.code asked]]
        else if !(all.take (i + 1)).any fun a => a.1 == o then
          lacks := lacks ++ [⟨r.name, asked, if isPub then some (mine, theirs) else none⟩]
  let ls := if mayLeave then [] else lacks
  .each (own ++ [.refuted (openOf d ls) (openOf_no p43) (← placeOf d)])

end

end Check
