module

public import Front.Check.Program.Body.Sequence

public section

/- Operations on typed dictionaries (§4.5.1). A lookup by key uses the
table relation. A lookup by value uses the same comparison as an array. -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {k v : Ty}

def containsKey (d : Form Γ (.dict k v)) (key : Form Γ k) : Form Γ bool :=
  .case (of2 (Library.dict_key k v) d key) .option (.cons (.bool false) (.cons (.bool true) .nil))

def hasAll (k v : Ty) : Form [.dict k v, .array k] bool :=
  let i : Form [.dict k v, .array k, int] int := .arg 2
  let more := lt i (of1 (Library.array_size k) (.arg 1))
  let hit := containsKey (v := v) (.arg 0) (of2 (arrayRead k) (.arg 1) i)
  .loop (.cons (.int 0) .nil) (choose more hit (.bool false)) (.cons (add i (.int 1)) .nil) (negated more)

def findKey (k v s : Ty) : Form [.dict k v, s] (.option k) :=
  let index : Form [.dict k v, s] int := .on
    (.cons (of1 (Library.dict_values k v) (.arg 0)) (.cons (.arg 1) (.cons (.int 0) .nil)))
    (find (array v) s false)
  .scope <| .keep index <| choose (lt (.arg 2) (.int 0)) (.row makeNone .nil)
    (of1 makeSome (of2 (arrayRead k) (of1 (Library.dict_keys k v) (.arg 0)) (.arg 2)))

/-- Both the receiver and the explicit default, if given, have already
been evaluated. The dictionary can be read-only on a hit. -/
def getOrPut (k v : Ty) : Form [.dict k v, k, v] v :=
  .case (of2 (Library.dict_value k v) (.arg 0) (.arg 1)) .option
    (.cons (.seq (dictPut (k := k) (v := v) (.arg 0) (.arg 1) (.arg 2)) (.arg 2)) (.cons (.arg 3) .nil))

/-- Make an implicit default only on a miss. Look up the key again after
the default expression, before committing the new entry. -/
def getOrAdd (k v : Ty) (fresh : Form [] v) : Form [.dict k v, k] v :=
  .case (of2 (Library.dict_value k v) (.arg 0) (.arg 1)) .option
    (.cons (.on (.cons (.arg 0) (.cons (.arg 1) (.cons (.on .nil fresh) .nil)))
      (getOrPut k v)) (.cons (.arg 2) .nil))

def commitTable (a b : Form Γ (.dict k v)) : Form Γ .void :=
  .scope (.seq (of2 (Library.dict_swap_all k v) a b) .unit)

/-- A bare source uses the host key relation. It need not have a type
that is legal as a key of a language dictionary. -/
structure Entries (d j w : Ty) where
  keys : Form [d] (.array j)
  read : Form [d, j] w

def entries? : (d : Ty) → Option ((j w : Ty) × Entries d j w)
  | .dict j w => some ⟨j, w, of1 (Library.dict_keys j w) (.arg 0), dictAt (k := j) (v := w) (.arg 0) (.arg 1)⟩
  | .builtin .bareDict => some ⟨.variant, .variant, rawKeys, readBareDict⟩
  | _ => none

/-- Read with the original key, then use the converted one for both
lookup and insertion. Even an entry that loses a collision has to
satisfy the destination type (§4.5.1). -/
def addEntries {d src j w : Ty} (source : Entries src j w) (key : Form [j] k) (value : Form [w] v)
    (place : Form [d, k, v, bool] .void) : Form [d, src, bool] .void :=
  let i : Form [d, src, bool, .array j, int] int := .arg 4
  let more := lt i (of1 (Library.array_size j) (.arg 3))
  let original := of2 (arrayRead j) (.arg 3) i
  let converted : Form [d, src, bool, .array j, int, j] k := .on (.cons (.arg 5) .nil) key
  let read : Form [d, src, bool, .array j, int, j] w := .on (.cons (.arg 1) (.cons (.arg 5) .nil)) source.read
  let entry := Form.keep original <| .on
    (.cons (.arg 0) (.cons converted (.cons (.on (.cons read .nil) value) (.cons (.arg 2) .nil)))) place
  .keep (.on (.cons (.arg 1) .nil) source.keys) (traverse (.int 0) more (add i (.int 1)) entry)

def putEntry (k v : Ty) : Form [.dict k v, k, v, bool] .void :=
  let skip : Form [.dict k v, k, v, bool] bool :=
    choose (.arg 3) (.bool false) (containsKey (k := k) (v := v) (.arg 0) (.arg 1))
  choose skip .unit (dictPut (k := k) (v := v) (.arg 0) (.arg 1) (.arg 2))

/-- The receiver determines the key relation, the tags of the private
copy and the way it replaces the original contents. -/
structure Destination (d k v : Ty) where
  writable : Form [d] bool
  prepare : Bool → Form [d] d
  put : Form [d, k, v, bool] .void
  commit : Form [d, d] .void

def typedDestination (k v : Ty) : Destination (.dict k v) k v where
  writable := of1 (Library.dict_writable k v) (.arg 0)
  prepare assign := if assign then newDict k v [] else of1 (Library.dict_duplicate k v) (.arg 0)
  put := putEntry k v
  commit := commitTable (.arg 0) (.arg 1)

/-- A shallow copy keeps the hidden tags. Both inputs of the final
assign have those tags (Godot 6b1d992, core/variant/dictionary.cpp:441-454,
625-628). Keep old values alive until all new entries are visible. -/
def bareDestination : Destination (.builtin .bareDict) .variant .variant where
  writable := negated (of1 ⟨`Dictionary.is_read_only⟩ (.arg 0))
  prepare assign :=
    if assign then .keep (copyBare (.arg 0)) (.seq (of1 (⟨`Dictionary.clear⟩ : Row [.builtin .bareDict] .void) (.arg 1)) (.arg 1))
    else copyBare (.arg 0)
  put := choose (.arg 3) (of3 Library.dict_raw_set (.arg 0) (.arg 1) (.arg 2))
    (of3 Library.dict_raw_insert (.arg 0) (.arg 1) (.arg 2))
  commit := .scope (.keep (copyBare (.arg 0)) (of2 ⟨`Dictionary.assign⟩ (.arg 0) (.arg 1)))

def destination? : (d : Ty) → Option ((k v : Ty) × Destination d k v)
  | .dict k v => some ⟨k, v, typedDestination k v⟩
  | .builtin .bareDict => some ⟨.variant, .variant, bareDestination⟩
  | _ => none

def merge {d src j w : Ty} (dest : Destination d k v) (source : Entries src j w)
    (key : Form [j] k) (value : Form [w] v) (assign : Bool) : Form [d, src, bool] .void :=
  require (.on (.cons (.arg 0) .nil) dest.writable) "ReadOnly" <| .scope <|
    .keep (.on (.cons (.arg 0) .nil) (dest.prepare assign)) <|
    .seq (.on (.cons (.arg 3) (.cons (.arg 1) (.cons (.arg 2) .nil)))
      (addEntries source key value dest.put)) (.on (.cons (.arg 0) (.cons (.arg 3) .nil)) dest.commit)

private def checkEmptyKey (k v : Ty) : Form [.dict k v] .void :=
  match k with
  | .option t => .seq (containsKey (k := .option t) (v := v) (.arg 0) (.row makeNone .nil)) .unit
  | _ => .unit

/-- An exact copy can retain a key that was freed. Asking for its value by key fails
in the engine (6b1d992 core/variant/dictionary.cpp:229-232). -/
private def assignSame (k v : Ty) : Form [.dict k v, .dict k v] .void :=
  let d := TyN.dict k v
  let i : Form [d, d, d, .array k, .array v, int] int := .arg 5
  let more := lt i (of1 (Library.array_size k) (.arg 3))
  let key := of2 (arrayRead k) (.arg 3) i
  let value := of2 (arrayRead v) (.arg 4) i
  let check := traverse (.int 0) more (add i (.int 1)) (.seq key (.seq value .unit))
  require (of1 (Library.dict_writable k v) (.arg 0)) "ReadOnly" <| .scope <|
    .keep (of1 (Library.dict_duplicate k v) (.arg 1)) <|
    .seq (.on (.cons (.arg 2) .nil) (checkEmptyKey k v)) <|
    .keep (of1 (Library.dict_keys k v) (.arg 2)) <| .keep (of1 (Library.dict_values k v) (.arg 2)) <|
    .seq check (commitTable (.arg 0) (.arg 2))

def assignTable {d src j w : Ty} (dest : Destination d k v) (source : Entries src j w)
    (key : Form [j] k) (value : Form [w] v) : Form [d, src] .void :=
  if h : d = .dict k v ∧ src = .dict k v then
    .on (.cons (.arg 0 (by simp [h.1])) (.cons (.arg 1 (by simp [h.2])) .nil)) (assignSame k v)
  else .on (.cons (.arg 0) (.cons (.arg 1) (.cons (.bool true) .nil))) (merge dest source key value true)

end Check.Builtin.Container
