/-
The one way in: what becomes of the sources of a program, each with its reading if there is one.

Whatever wants a program takes it from `entry`. `accepted_means` says what stands behind `accepted`, and holds for whatever the functions
of `Meaning.Judge` do: they only propose. `Proof.illegal_means` says the same of `illegal`.
-/
import Meaning.Judge.Claims
import Meaning.Judge.Covered

namespace Meaning
open Judge

/-- §2.1.1.1 A file as it is handed in: its path below `res://`, its bytes, and its reading. -/
structure Text where
  path : String
  bytes : ByteArray
  reading : Option String := none

/-- §1.4.2 A clause or a form, and where it stands: the number of the file, and the bytes of it. -/
structure Spot where
  what : String
  file : Nat
  byte : Nat
  /-- The byte behind it. -/
  stop : Nat
  deriving Repr, BEq

/-- §1.4.1.2a What `entry` says of sources. -/
inductive Verdict where
  /-- They are this program. -/
  | accepted (p : Program)
  /-- The language refuses them by these clauses: chapter 1 does, or it is proved that no program is a reading of them. -/
  | illegal (why : List Spot)
  /-- They have these forms, of which the functions or the verifier have no rules. That speaks for nothing and against nothing. -/
  | unsettled (forms : List Spot)
  /-- The reading of this file goes against its source, the declarations or the trees, in these lines of the reading. -/
  | misread (why : String) (file : Nat) (lines : List Nat)
  /-- What the functions propose is refused by these clauses, and nothing says that everything else is refused too. -/
  | rejected (why : List Spot)

/-- §1.3.1a The tree of a file with the spelling of its names. A number that the file does not have is spelled as no name can be. -/
def _root_.Grammar.Source.source (s : Grammar.Source) : Source := ⟨s.root, fun n => (s.names[n.toNat]?).getD "?"⟩

/-- §1.4.2 A file that chapter 1 has read. -/
structure Opened where
  text : Text
  source : Grammar.Source

/-- §1.4.1 All files by chapter 1, or the first that it refuses. `i`: the number of the first. -/
def opened (i : Nat) : List Text → Except Spot (List Opened)
  | [] => .ok []
  | f :: fs => match Grammar.read f.bytes with
    | .error e => .error ⟨e.clause, i, e.place, e.place + 1⟩
    | .ok s => (opened (i + 1) fs).map (⟨f, s⟩ :: ·)

/-- §1.4.2 The bytes of a node of the file. -/
def Opened.bytes (o : Opened) (node : UInt32) : Nat × Nat :=
  let word (i : Nat) := o.source.words[i]?
  (((o.source.firsts[node.toNat]?.bind fun w => word w.toNat).map (·.place)).getD 0,
   ((o.source.stops[node.toNat]?.bind fun w => word (w.toNat - 1)).map (·.stop)).getD 0)

/-- §1.4.2 -/
def spot (os : List Opened) (what : String) (file : Nat) (node : UInt32) : Spot :=
  let (byte, stop) := ((os[file]?).map (·.bytes node)).getD (0, 0)
  ⟨what, file, byte, stop⟩

/-- §2.1.1.1 A file for the functions. `read`: whether there is any reading, and what this one says. -/
def Opened.input (o : Opened) (read : Option Said) : Input := { path := o.text.path, root := o.source.root, text := o.source.source.text, said := read }

/-- §1.3.1a -/
def names (os : List Opened) : Names :=
  Names.of (os.flatMap fun o => o.source.names.toList
    ++ ((o.text.reading.getD "").splitToList fun c => !(c.isAlphanum || c == '_')).filter isName)

/-- §2.1.1.4 The declarations that claims name, with nothing in them. -/
def declarations (os : List Opened) : Program :=
  outline (names os) (os.zipIdx.map fun (o, i) => shellsOf (names os) i (o.input (some {})))

/-- §2.3.4 Why the claims of a file stand for nothing: they name something that the rules do not have, or these lines are wrong. -/
inductive Miss where
  | open_ (s : Spot)
  | wrong (why : String) (file : Nat) (line : Nat)

/-- §2.3.4 What the claims of a file stand for among the declarations. No reading claims nothing. -/
def Opened.claims (o : Opened) (os : List Opened) (i : Nat) : Except Miss (List Told) :=
  match o.text.reading with
  | none => .ok []
  | some reading =>
    let places := Places.of o.text.bytes o.source
    match Reading.read reading with
    | .error (line, why) => .error (.wrong why i line)
    | .ok r => match Reading.attach (Reading.Lines.of o.text.bytes o.source) r with
      | .error (line, why) => .error (.wrong why i line)
      | .ok all =>
        let P := declarations os
        match P.files[i]?.bind (·.classes.head?) with
        | none => .error (.open_ ⟨"a file without a class", i, 0, 0⟩)   -- `shellsOf` gives each file one.
        | some own =>
          let text := o.source.source.text
          let own' := (rootItems o.source.root).filterMap fun
            | .var _ _ _ _ (some x) .. | .const _ _ _ (some x) .. | .func _ _ _ _ _ (some x) .. => some (text x.name)
            | _ => none
          match ({ P, id := (names os).id, own, names := own' } : Scope).claims places.parens all with
          | .error (a, open_, why) => .error (if open_ then .open_ (let place := ((places.words[a.first.toNat]?).map (·.place)).getD 0; ⟨why, i, place, place + 1⟩) else .wrong why i a.line)
          | .ok told => match again told with
            | some line => .error (.wrong "this part has a claim already" i line)
            | none => .ok told

/-- §2.3.4 The claims of each file from the one with the number `i` on. -/
def claimed (all : List Opened) (i : Nat) : List Opened → Except Miss (List (Opened × List Told))
  | [] => .ok []
  | o :: os => match o.claims all i with
    | .error e => .error e
    | .ok t => (claimed all (i + 1) os).map ((o, t) :: ·)

/-- §2.3.4 The lines of the reading of the file `i` that say something else than the trees of `p`. -/
def Opened.against (o : Opened) (p : Program) (i : Nat) (told : List Told) : List Nat :=
  (disagreements p (Places.of o.text.bytes o.source) ((p.files[i]?).map File.shows |>.getD []) told).map (·.1)

/-- §1.3.1a §2.1.1.4 Whether a program has the names, the classes of files and their keys as `entry` numbers them. No source says any of that, and nobody can see it in a
program that runs: two programs that differ in it alone are one. -/
def Numbered (os : List Opened) (p : Program) : Prop :=
  let heads (p : Program) := p.files.map fun f => f.classes.head?.map fun k => (k.id, k.key)
  p.names = (names os).table ∧ heads p = heads (declarations os)

/-- §1.4.1.2a What the functions propose, held against the verifier and the readings. `proved`: what they refuse, every program goes against. -/
def settled (all : List (Opened × List Told)) (proved : Bool) (r : Filled) : Verdict :=
  let os := all.map (·.1)
  let lacks (w : Why) := (r.lacks.filter (·.why == w)).map fun l => spot os l.what l.file l.node
  if !(lacks .refused).isEmpty then if proved then .illegal (lacks .refused) else .rejected (lacks .refused) else
  match r.lacks.find? (·.why == .misread) with
  | some l => .misread s!"§{l.what} at the byte {(spot os l.what l.file l.node).byte}" l.file []
  | none =>
  if !(lacks .unsettled).isEmpty then .unsettled (lacks .unsettled) else
  let report := r.program.report (os.map (·.source.source))
  let breaches := report.breaches.map fun b => spot os b.rule b.file b.node
  if !report.breaches.isEmpty then if proved && report.outside.isEmpty then .illegal breaches else .rejected breaches else
  if !report.outside.isEmpty then .unsettled (report.outside.map fun l => spot os l.why l.file l.node) else
  match all.zipIdx.find? fun ((o, told), i) => !(o.against r.program i told).isEmpty with
  | some ((o, told), i) => .misread "the trees say something else" i (o.against r.program i told)
  | none => .accepted r.program

/-- §1.4.1.2a What becomes of the files of a program. -/
def entry (files : List Text) : Verdict :=
  match opened 0 files with
  | .error e => .illegal [e]
  | .ok os => match claimed os 0 os with
    | .error (.open_ s) => .unsettled [s]
    | .error (.wrong why file line) => .misread why file [line]
    | .ok all =>
      let read := all.any fun (_, told) => !told.isEmpty   -- A reading that chooses nothing is none.
      let inputs := all.map fun (o, told) => o.input (if read then some (said (Places.of o.text.bytes o.source).parens told) else none)
      settled all (coveredFile (names os) inputs) (fill (names os) inputs)

/-! ## What `accepted` means -/

theorem opened_all : ∀ {fs : List Text} {i : Nat} {os : List Opened}, opened i fs = .ok os →
    os.map (·.text) = fs ∧ ∀ o ∈ os, Grammar.read o.text.bytes = .ok o.source
  | [], _, _, h => by cases h; simp
  | f :: fs, i, os, h => by
    unfold opened at h
    split at h
    · cases h
    · rename_i s e
      cases x : opened (i + 1) fs with
      | error => rw [x] at h; cases h
      | ok os' =>
        rw [x] at h; cases h
        obtain ⟨a, b⟩ := opened_all x
        exact ⟨by simp [a], by simpa using ⟨e, b⟩⟩

theorem claimed_all {whole : List Opened} : ∀ {os : List Opened} {i : Nat} {all : List (Opened × List Told)}, claimed whole i os = .ok all →
    all.map (·.1) = os ∧ ∀ o told j, ((o, told), j) ∈ all.zipIdx i → o.claims whole j = .ok told
  | [], _, _, h => by cases h; simp
  | o :: os, i, all, h => by
    unfold claimed at h
    split at h
    · cases h
    · rename_i t e
      cases x : claimed whole (i + 1) os with
      | error => rw [x] at h; cases h
      | ok all' =>
        rw [x] at h; cases h
        obtain ⟨a, b⟩ := claimed_all x
        refine ⟨by simp [a], fun o' told j m => ?_⟩
        simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at m
        rcases m with ⟨⟨rfl, rfl⟩, rfl⟩ | m
        · exact e
        · exact b o' told j m

theorem settled_accepted {all : List (Opened × List Told)} {b : Bool} {r : Filled} {p : Program} (h : settled all b r = .accepted p) :
    (p.report ((all.map (·.1)).map (·.source.source))).accepted ∧ ∀ o told i, ((o, told), i) ∈ all.zipIdx → o.against p i told = [] := by
  unfold settled at h
  extract_lets os lacks report breaches' at h
  split at h
  · split at h <;> cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  rename_i breaches
  split at h
  · cases h
  rename_i outside
  split at h
  · cases h
  rename_i against
  cases h
  have v : report.accepted := by simp only [Report.accepted, Bool.and_eq_true]; exact ⟨by simpa using breaches, by simpa using outside⟩
  refine ⟨v, fun o told i m => ?_⟩
  simpa using List.find?_eq_none.mp against _ m

/-- **Nothing is accepted without the verifier.** Chapter 1 reads each file, the verifier finds nothing against `p` as the trees of just these sources and leaves
nothing out, and where a file has a reading, its claims stand for something and `p` says the same as each. -/
theorem accepted_means {files : List Text} {p : Program} (h : entry files = .accepted p) : ∃ os : List Opened,
    os.map (·.text) = files ∧ (∀ o ∈ os, Grammar.read o.text.bytes = .ok o.source) ∧
    (p.report (os.map (·.source.source))).accepted ∧
    ∀ o i, (o, i) ∈ os.zipIdx → ∃ told, o.claims os i = .ok told ∧ o.against p i told = [] := by
  unfold entry at h
  split at h
  · cases h
  rename_i os o
  split at h
  · cases h
  · cases h
  rename_i all c
  obtain ⟨a, b⟩ := opened_all o
  obtain ⟨a', c⟩ := claimed_all c
  obtain ⟨v, s⟩ := settled_accepted h
  rw [a'] at v
  refine ⟨os, a, b, v, fun x i m => ?_⟩
  rw [← a', List.zipIdx_map] at m
  obtain ⟨⟨⟨y, told⟩, j⟩, n, e⟩ := List.mem_map.mp m
  cases e
  exact ⟨told, c _ _ _ n, s _ _ _ n⟩

/-- info: 'Meaning.accepted_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted_means

end Meaning
