import Front.Check.Program.Body.Sequence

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
def getOrAdd (k v : Ty) : Form [.dict k v, k] v :=
  .case (of2 (Library.dict_value k v) (.arg 0) (.arg 1)) .option
    (.cons (.on (.cons (.arg 0) (.cons (.arg 1) (.cons (.row (Library.value_default v) .nil) .nil)))
      (getOrPut k v)) (.cons (.arg 2) .nil))

def commitTable (a b : Form Γ (.dict k v)) : Form Γ .void :=
  .scope (.seq (of2 (Library.dict_swap_all k v) a b) .unit)

/-- Read with the original key, then use the converted one for both
lookup and insertion. Even an entry that loses a collision has to
satisfy the destination type (§4.5.1). -/
def merge {j w : Ty} (key : Form [j] k) (value : Form [w] v) (assign : Bool) :
    Form [.dict k v, .dict j w, bool] .void :=
  let d := TyN.dict k v
  let src := TyN.dict j w
  let i : Form [d, src, bool, d, .array j, int] int := .arg 5
  let more := lt i (of1 (Library.array_size j) (.arg 4))
  let original := of2 (arrayRead j) (.arg 4) i
  let converted : Form [d, src, bool, d, .array j, int, j] k := .on (.cons (.arg 6) .nil) key
  let item : Form [d, src, bool, d, .array j, int, j, k] v :=
    .on (.cons (dictAt (k := j) (v := w) (.arg 1) (.arg 6)) .nil) value
  let put : Form [d, src, bool, d, .array j, int, j, k, v] .void :=
    dictPut (k := k) (v := v) (.arg 3) (.arg 7) (.arg 8)
  let skip : Form [d, src, bool, d, .array j, int, j, k, v] bool :=
    choose (.arg 2) (.bool false) (containsKey (k := k) (v := v) (.arg 3) (.arg 7))
  let entry := Form.keep original (.keep converted (.keep item (choose skip .unit put)))
  let start : Form [d, src, bool] d :=
    if assign then newDict k v [] else of1 (Library.dict_duplicate k v) (.arg 0)
  require (of1 (Library.dict_writable k v) (.arg 0)) "ReadOnly" <| .scope <|
    .keep start <| .keep (of1 (Library.dict_keys j w) (.arg 1)) <|
    .seq (traverse (.int 0) more (add i (.int 1)) entry) (commitTable (.arg 0) (.arg 3))

def assignTable {j w : Ty} (key : Form [j] k) (value : Form [w] v) : Form [.dict k v, .dict j w] .void :=
  if h : k = j ∧ v = w then commitTable (.arg 0) (.arg 1 (by simp [h.1, h.2]))
  else .on (.cons (.arg 0) (.cons (.arg 1) (.cons (.bool true) .nil))) (merge key value true)

end Check.Builtin.Container
